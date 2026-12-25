module

public import PlanarDrift.Proofs.Bg.Elementary.DyadicPartition
public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Density.Averages.Cells

/-! The kernels of `r 𝐞_r` and `k_r`, §10.4: the bounds of the derivatives of order at most
two, the cut-off to a dyadic annulus, and the sum over the annuli. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensAv

/-- The properties of the kernels which are used, §10.4; `L` is the length `r`. -/
structure IsDecayKernel (C L : ℝ) (K : Plane → Plane) : Prop where
  contDiffAt : ∀ x ≠ 0, ContDiffAt ℝ 2 K x
  integrable : Integrable K
  bound : ∀ i ≤ 2, ∀ x ≠ 0, ‖iteratedFDeriv ℝ i K x‖ ≤
    C * (‖x‖ ^ (1 + i))⁻¹ * Real.exp (-(‖x‖ / (4 * L)))

lemma mul_exp_le (t : ℝ) : t * Real.exp (-(t / 2)) ≤ 4 * Real.exp (-(t / 4)) := by
  have h1 : t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have h2 : Real.exp (-(t / 2)) = Real.exp (-(t / 4)) * Real.exp (-(t / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (t / 4) * Real.exp (-(t / 4)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(t / 4))
  calc t * Real.exp (-(t / 2)) = 4 * (t / 4 * Real.exp (-(t / 4))) * Real.exp (-(t / 4)) := by
        rw [h2]; ring
    _ ≤ 4 * (Real.exp (t / 4) * Real.exp (-(t / 4))) * Real.exp (-(t / 4)) := by gcongr
    _ = _ := by rw [h3]; ring

lemma mul_log_exp_le {t : ℝ} (ht : 0 < t) :
    t * ((1 + Real.posLog t⁻¹) * Real.exp (-(t / 2))) ≤ 5 * Real.exp (-(t / 4)) := by
  have h1 : Real.posLog t⁻¹ ≤ t⁻¹ := by
    rw [Real.posLog]
    exact max_le (by positivity) ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
  have h2 : t * Real.posLog t⁻¹ ≤ 1 := by
    calc _ ≤ t * t⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ ht.ne'
  have h3 : Real.exp (-(t / 2)) ≤ Real.exp (-(t / 4)) := Real.exp_le_exp.2 (by linarith)
  have h4 := mul_exp_le t
  have h5 := Real.exp_pos (-(t / 2))
  calc _ = t * Real.exp (-(t / 2)) + t * Real.posLog t⁻¹ * Real.exp (-(t / 2)) := by ring
    _ ≤ 4 * Real.exp (-(t / 4)) + 1 * Real.exp (-(t / 4)) := by gcongr
    _ = _ := by ring

/-- The kernel of a component of `r 𝐞_r`. -/
theorem exists_isDecayKernel_yukawa : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ i : Fin 2,
    IsDecayKernel C L fun x => (L⁻¹ * yukawa (L ^ 2)⁻¹ x) • EuclideanSpace.single i (1 : ℝ) := by
  obtain ⟨hY, ⟨C₀, h₀⟩, hn⟩ := Bg.YukawaDeriv.proof
  obtain ⟨C₁, h₁⟩ := hn 1 le_rfl
  obtain ⟨C₂, h₂⟩ := hn 2 (by norm_num)
  refine ⟨5 * |C₀| + 4 * |C₁| + 4 * |C₂| + 1, by positivity, fun L hL i => ?_⟩
  have hθ : 0 < (L ^ 2)⁻¹ := by positivity
  have hs : √(L ^ 2)⁻¹ = L⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hL.le]
  have hYc : ∀ x ≠ 0, ContDiffAt ℝ 2 (yukawa (L ^ 2)⁻¹) x := fun x hx =>
    (((hY _ hθ).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top))
  set T : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (L⁻¹ • EuclideanSpace.single i (1 : ℝ)) with hT
  have e : (fun x => (L⁻¹ * yukawa (L ^ 2)⁻¹ x) • EuclideanSpace.single i (1 : ℝ)) =
      T ∘ yukawa (L ^ 2)⁻¹ := by
    funext x
    simp [hT, smul_smul, mul_comm]
  have hTn : ‖T‖ ≤ L⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
    simp [hT, norm_smul, abs_of_pos hL, mul_comm]
  rw [e]
  refine ⟨fun x hx => T.contDiff.contDiffAt.comp x (hYc x hx),
    T.integrable_comp (Kernels.integrable_yukawa hθ), fun j hj x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  refine (T.norm_iteratedFDeriv_comp_left (hYc x hx) hj').trans ?_
  set t := L⁻¹ * ‖x‖ with ht
  have ht0 : 0 < t := by positivity
  have e4 : ‖x‖ / (4 * L) = t / 4 := by rw [ht]; field_simp
  have hE := Real.exp_pos (-(t / 4))
  have hLx : L⁻¹ = t * ‖x‖⁻¹ := by rw [ht]; field_simp
  rw [e4]
  have a0 := abs_nonneg C₀
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  -- the derivatives of positive order
  have hpos : ∀ (j : ℕ) (C' : ℝ), ‖iteratedFDeriv ℝ j (yukawa (L ^ 2)⁻¹) x‖ ≤
      C' / ‖x‖ ^ j * Real.exp (-(√(L ^ 2)⁻¹ * ‖x‖ / 2)) →
      ‖T‖ * ‖iteratedFDeriv ℝ j (yukawa (L ^ 2)⁻¹) x‖ ≤
        4 * |C'| * (‖x‖ ^ (1 + j))⁻¹ * Real.exp (-(t / 4)) := fun j C' h => by
    rw [hs, ← ht] at h
    calc _ ≤ L⁻¹ * (|C'| / ‖x‖ ^ j * Real.exp (-(t / 2))) := by
          gcongr
          exact h.trans (by gcongr; exact le_abs_self _)
      _ = |C'| * (‖x‖ ^ (1 + j))⁻¹ * (t * Real.exp (-(t / 2))) := by
          rw [hLx, pow_add, pow_one]; field_simp
      _ ≤ |C'| * (‖x‖ ^ (1 + j))⁻¹ * (4 * Real.exp (-(t / 4))) :=
          mul_le_mul_of_nonneg_left (mul_exp_le t) (by positivity)
      _ = _ := by ring
  interval_cases j
  · have h := h₀ _ x hθ hx
    rw [hs, ← ht] at h
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Kernels.yukawa_pos hθ hx).le]
    have hlog : 0 ≤ 1 + Real.posLog t⁻¹ := by
      have : 0 ≤ Real.posLog t⁻¹ := Real.posLog_nonneg
      linarith
    calc _ ≤ L⁻¹ * (|C₀| * (1 + Real.posLog t⁻¹) * Real.exp (-(t / 2))) := by
          have := Kernels.yukawa_pos hθ hx
          gcongr
          exact h.trans (by gcongr; exact le_abs_self _)
      _ = |C₀| * ‖x‖⁻¹ * (t * ((1 + Real.posLog t⁻¹) * Real.exp (-(t / 2)))) := by
          rw [hLx]; ring
      _ ≤ |C₀| * ‖x‖⁻¹ * (5 * Real.exp (-(t / 4))) :=
          mul_le_mul_of_nonneg_left (mul_log_exp_le ht0) (by positivity)
      _ = 5 * |C₀| * (‖x‖ ^ (1 + 0))⁻¹ * Real.exp (-(t / 4)) := by simp; ring
      _ ≤ _ := by gcongr; linarith
  · exact (hpos 1 C₁ (h₁ _ x hθ hx)).trans (by gcongr; linarith)
  · exact (hpos 2 C₂ (h₂ _ x hθ hx)).trans (by gcongr; linarith)

/-- The kernel of `k_r`. -/
theorem exists_isDecayKernel_rot : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L →
    IsDecayKernel C L fun x => rot (∇ (yukawa (L ^ 2)⁻¹) x) := by
  obtain ⟨hY, -, hn⟩ := Bg.YukawaDeriv.proof
  obtain ⟨C₁, h₁⟩ := hn 1 le_rfl
  obtain ⟨C₂, h₂⟩ := hn 2 (by norm_num)
  obtain ⟨C₃, h₃⟩ := hn 3 (by norm_num)
  refine ⟨|C₁| + |C₂| + |C₃| + 1, by positivity, fun L hL => ?_⟩
  have hθ : 0 < (L ^ 2)⁻¹ := by positivity
  have hs : √(L ^ 2)⁻¹ = L⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hL.le]
  have hYc : ∀ x ≠ 0, ContDiffAt ℝ 2 (fderiv ℝ (yukawa (L ^ 2)⁻¹)) x := fun x hx =>
    (((hY _ hθ).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).fderiv_right (m := 2)
      (WithTop.coe_le_coe.2 le_top))
  let T : (Plane →L[ℝ] ℝ) →L[ℝ] Plane := LinearMap.toContinuousLinearMap
    { toFun := fun φ => rot ((InnerProductSpace.toDual ℝ Plane).symm φ)
      map_add' := fun a b => by rw [map_add, Spaces.rot_add]
      map_smul' := fun c a => by
        rw [LinearIsometryEquiv.map_smulₛₗ, Spaces.rot_smul]; simp }
  have hT : ∀ φ, T φ = rot ((InnerProductSpace.toDual ℝ Plane).symm φ) := fun _ => rfl
  have e : (fun x => rot (∇ (yukawa (L ^ 2)⁻¹) x)) = T ∘ fderiv ℝ (yukawa (L ^ 2)⁻¹) := by
    funext x
    rw [Function.comp_apply, hT, gradient]
  have hTn : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
    rw [hT, Spaces.norm_rot, LinearIsometryEquiv.norm_map, one_mul]
  have hint : Integrable fun x => rot (∇ (yukawa (L ^ 2)⁻¹) x) := by
    simpa only [Spaces.rotL_apply] using
      Spaces.rotL.integrable_comp (Kernels.integrable_gradient_yukawa hθ)
  refine ⟨fun x hx => ?_, hint, fun j hj x hx => ?_⟩
  · rw [e]; exact T.contDiff.contDiffAt.comp x (hYc x hx)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  rw [e]
  refine (T.norm_iteratedFDeriv_comp_left (hYc x hx) hj').trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg C₃
  have hpos : ∀ (j : ℕ) (C' : ℝ), ‖iteratedFDeriv ℝ (j + 1) (yukawa (L ^ 2)⁻¹) x‖ ≤
      C' / ‖x‖ ^ (j + 1) * Real.exp (-(√(L ^ 2)⁻¹ * ‖x‖ / 2)) →
      ‖T‖ * ‖iteratedFDeriv ℝ (j + 1) (yukawa (L ^ 2)⁻¹) x‖ ≤
        |C'| * (‖x‖ ^ (1 + j))⁻¹ * Real.exp (-(‖x‖ / (4 * L))) := fun j C' h => by
    rw [hs] at h
    calc _ ≤ 1 * (|C'| / ‖x‖ ^ (j + 1) * Real.exp (-(L⁻¹ * ‖x‖ / 2))) := by
          gcongr
          exact h.trans (by gcongr; exact le_abs_self _)
      _ ≤ 1 * (|C'| / ‖x‖ ^ (j + 1) * Real.exp (-(‖x‖ / (4 * L)))) := by
          have : 0 < L⁻¹ * ‖x‖ := by positivity
          have : Real.exp (-(L⁻¹ * ‖x‖ / 2)) ≤ Real.exp (-(‖x‖ / (4 * L))) := by
            refine Real.exp_le_exp.2 ?_
            rw [show ‖x‖ / (4 * L) = L⁻¹ * ‖x‖ / 4 by field_simp]
            linarith
          gcongr
      _ = _ := by rw [add_comm 1 j]; ring
  interval_cases j
  · exact (hpos 0 C₁ (h₁ _ x hθ hx)).trans (by gcongr; linarith)
  · exact (hpos 1 C₂ (h₂ _ x hθ hx)).trans (by gcongr; linarith)
  · exact (hpos 2 C₃ (h₃ _ x hθ hx)).trans (by gcongr; linarith)

/-! ### Dyadic annuli -/

/-- The cut-off to an annulus, §10.4: `χ(2^{-k-1} ·)` has its support in `2^k < |x| < 2^{k+2}`. -/
lemma ring_facts {χ : Plane → ℝ} (hχ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} χ) (k : ℤ) {x : Plane}
    (hx : x ∈ tsupport fun x : Plane => χ (((2 : ℝ) ^ (k + 1))⁻¹ • x)) :
    2 ^ k < ‖x‖ ∧ ‖x‖ < 4 * 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have h1 : ((2 : ℝ) ^ (k + 1))⁻¹ • x ∈ tsupport χ := by
    have : (tsupport fun x : Plane => χ (((2 : ℝ) ^ (k + 1))⁻¹ • x)) ⊆
        (fun x : Plane => ((2 : ℝ) ^ (k + 1))⁻¹ • x) ⁻¹' tsupport χ := by
      refine closure_minimal (fun y hy => subset_tsupport _ hy)
        ((isClosed_tsupport χ).preimage (by fun_prop))
    exact this hx
  have h3 := hχ.support h1
  rw [mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg h2.le] at h3
  obtain ⟨h4, h5⟩ := h3
  rw [lt_inv_mul_iff₀ h2] at h4
  rw [inv_mul_lt_iff₀ h2] at h5
  rw [zpow_add₀ two_ne_zero, zpow_one] at h4 h5
  constructor <;> linarith

/-- The kernel in an annulus is smooth, with the bounds of §10.4. -/
theorem exists_ring_bound {χ : Plane → ℝ} (hχ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} χ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (C L : ℝ) (K : Plane → Plane) (k : ℤ), 0 < C → 0 < L →
      IsDecayKernel C L K →
      ContDiff ℝ 2 (fun x => χ (((2 : ℝ) ^ (k + 1))⁻¹ • x) • K x) ∧
      ∀ i ≤ 2, ∀ x, (2 ^ k) ^ i * ‖iteratedFDeriv ℝ i
        (fun x => χ (((2 : ℝ) ^ (k + 1))⁻¹ • x) • K x) x‖ ≤
          M * C * (2 ^ k)⁻¹ * Real.exp (-(2 ^ k / (4 * L))) := by
  obtain ⟨M, hM, hχM⟩ := exists_bound_of_test hχ
  refine ⟨4 * M, by positivity, fun C L K k hC hL hK => ?_⟩
  set s : ℝ := 2 ^ k with hs
  have hs0 : 0 < s := by positivity
  have hsk : (2 : ℝ) ^ (k + 1) = 2 * s := by rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  set X : Plane → ℝ := fun x => χ (((2 : ℝ) ^ (k + 1))⁻¹ • x) with hX
  have hXc : ContDiff ℝ 2 X := hχ2.comp (by fun_prop)
  have hout : ∀ x ∉ tsupport X, (fun x => X x • K x) =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    rw [hy, zero_smul]
  have hin : ∀ x ∈ tsupport X, s < ‖x‖ := fun x hx => (ring_facts hχ k hx).1
  have hne : ∀ x ∈ tsupport X, x ≠ 0 := fun x hx h => by
    have := hin x hx
    rw [h, norm_zero] at this
    linarith
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun i hi x => ?_⟩
  · by_cases hx : x ∈ tsupport X
    · exact hXc.contDiffAt.smul (hK.contDiffAt x (hne x hx))
    · exact (contDiffAt_const (c := (0 : Plane))).congr_of_eventuallyEq (hout x hx)
  by_cases hx : x ∈ tsupport X
  swap
  · rw [(hout x hx).iteratedFDeriv ℝ i |>.eq_of_nhds]
    simp only [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  have hx0 := hne x hx
  have hU : IsOpen ({0}ᶜ : Set Plane) := isOpen_compl_singleton
  have hKU : ContDiffOn ℝ 2 K {0}ᶜ := fun y hy => (hK.contDiffAt y hy).contDiffWithinAt
  have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have h1 := norm_iteratedFDerivWithin_smul_le hXc.contDiffOn hKU hU.uniqueDiffOn
    (mem_compl_singleton_iff.2 hx0) hi'
  rw [iteratedFDerivWithin_of_isOpen i hU (mem_compl_singleton_iff.2 hx0)] at h1
  have hE : Real.exp (-(‖x‖ / (4 * L))) ≤ Real.exp (-(s / (4 * L))) := by
    have := (hin x hx).le
    gcongr
  have h2 : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDerivWithin ℝ j X {0}ᶜ x‖ * ‖iteratedFDerivWithin ℝ (i - j) K {0}ᶜ x‖ ≤
      (i.choose j : ℝ) * (M * C * (s ^ i)⁻¹ * s⁻¹ * Real.exp (-(s / (4 * L)))) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hj2 : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast (by omega : j ≤ 2)
    rw [iteratedFDerivWithin_of_isOpen j hU (mem_compl_singleton_iff.2 hx0),
      iteratedFDerivWithin_of_isOpen (i - j) hU (mem_compl_singleton_iff.2 hx0), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have b1 : ‖iteratedFDeriv ℝ j X x‖ ≤ (s ^ j)⁻¹ * M := by
      have h := norm_iteratedFDeriv_affine (hχ2.of_le hj2) 0 ((2 : ℝ) ^ (k + 1))⁻¹ x
      simp only [zero_add] at h
      rw [hX, h, hsk, abs_of_pos (by positivity), ← inv_pow]
      gcongr
      · linarith
      · exact hχM j (by omega) _
    have b2 : ‖iteratedFDeriv ℝ (i - j) K x‖ ≤
        C * (s ^ (1 + (i - j)))⁻¹ * Real.exp (-(s / (4 * L))) := by
      refine (hK.bound (i - j) (by omega) x hx0).trans ?_
      have := (hin x hx).le
      gcongr
    calc _ ≤ (s ^ j)⁻¹ * M * (C * (s ^ (1 + (i - j)))⁻¹ * Real.exp (-(s / (4 * L)))) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      _ = M * C * (s ^ (j + (1 + (i - j))))⁻¹ * Real.exp (-(s / (4 * L))) := by
          rw [pow_add s j, mul_inv]; ring
      _ = _ := by
          rw [show j + (1 + (i - j)) = i + 1 by omega, pow_succ, mul_inv]
          simp only [mul_assoc]
  have h3 := h1.trans (Finset.sum_le_sum h2)
  rw [← Finset.sum_mul] at h3
  have h4 : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) ≤ 4 := by
    have : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [this]
    calc (2 : ℝ) ^ i ≤ 2 ^ 2 := by gcongr; norm_num
      _ = 4 := by norm_num
  calc _ ≤ s ^ i * (4 * (M * C * (s ^ i)⁻¹ * s⁻¹ * Real.exp (-(s / (4 * L))))) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by field_simp

/-- The integral is at most the sum over the annuli. -/
theorem enorm_integral_le_tsum {χ : Plane → ℝ} (hχ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hsum : ∀ x ≠ 0, ∑ᶠ j : ℤ, χ ((2 : ℝ) ^ (-j) • x) = 1) {F : Plane → ℝ}
    (hF : Integrable F) (x : Plane) :
    ‖∫ y, F y‖ₑ ≤ ∑' k : ℤ, ‖∫ y, χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * F y‖ₑ := by
  have h1 : ∀ w ≠ 0, HasSum (fun k : ℤ => χ (((2 : ℝ) ^ (k + 1))⁻¹ • w)) 1 := fun w hw => by
    have h2 := hsum w hw
    have hfin : (Function.support fun j : ℤ => χ ((2 : ℝ) ^ (-j) • w)).Finite := by
      by_contra h
      rw [finsum_of_infinite_support h] at h2
      exact zero_ne_one h2
    have h3 : HasSum (fun j : ℤ => χ ((2 : ℝ) ^ (-j) • w)) 1 := by
      rw [← h2, finsum_eq_sum _ hfin]
      refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
      by_contra h
      exact hj (hfin.mem_toFinset.2 h)
    have h4 := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 h3
    simpa only [Function.comp_def, Equiv.coe_addRight, zpow_neg] using h4
  have hae : ∀ᵐ y, y - x ≠ 0 := by
    have : ∀ᵐ y : Plane, y ≠ x := by simp [ae_iff]
    exact this.mono fun y hy => sub_ne_zero.2 hy
  have hm : ∀ k : ℤ, AEStronglyMeasurable
      (fun y => χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * F y) volume := fun k =>
    (hχ.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable.mul hF.1
  have h5 : ∑' k : ℤ, ∫⁻ y, ‖χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * F y‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum fun k => (hm k).enorm]
    have : ∫⁻ y, ∑' k : ℤ, ‖χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * F y‖ₑ = ∫⁻ y, ‖F y‖ₑ := by
      refine lintegral_congr_ae (hae.mono fun y hy => ?_)
      simp only [enorm_mul]
      rw [ENNReal.tsum_mul_right]
      have h6 : ∑' k : ℤ, ‖χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x))‖ₑ = 1 := by
        simp only [fun k : ℤ => Real.enorm_eq_ofReal (hχ0 (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)))]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hχ0 _) (h1 _ hy).summable, (h1 _ hy).tsum_eq,
          ENNReal.ofReal_one]
      rw [h6, one_mul]
    rw [this]
    exact hF.2.ne
  have h7 : ∫ y, F y = ∑' k : ℤ, ∫ y, χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * F y := by
    rw [← integral_tsum hm h5]
    refine integral_congr_ae (hae.mono fun y hy => ?_)
    simp only
    rw [tsum_mul_right, (h1 _ hy).tsum_eq, one_mul]
  rw [h7]
  exact enorm_tsum_le_tsum_enorm

end PlanarDrift.DensAv
