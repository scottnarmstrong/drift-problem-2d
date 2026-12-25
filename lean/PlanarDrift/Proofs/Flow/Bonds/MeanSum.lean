module

public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Bonds.Setup
public import PlanarDrift.Proofs.Flow.Bonds.SumHat
public import PlanarDrift.Proofs.Flow.Series.Data
public import PlanarDrift.Proofs.Flow.Space.Maps
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.MeanSum.Stmt` (Lemma 7.5 at `p = 0`, Lemma 7.6 (iii), (iv), `u.s7.xhat`; §7.3,
§7.5) from `Flow.FreeSum.Stmt`: the sums of the mean bond over all positions. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowBonds

theorem mean_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : (LocalSpace.one ℓ).mean = 1 := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : ∫ x in openSquare (0 : Plane) 1, (LocalSpace.one ℓ).fn x =
      ∫ _x in openSquare (0 : Plane) 1, (1 : ℝ) := by
    refine setIntegral_congr_ae (measurableSet_square 0 1) ?_
    filter_upwards [fn_ofContDiff (l := (ℓ : ℝ)) (f := fun _ => 1) contDiff_const] with x hx h
    have h2 : x ∈ openSquare 0 (ℓ : ℝ) := fun i => (h i).trans_le (by linarith)
    rw [LocalSpace.one, hx, indicator_of_mem h2]
  rw [LocalSpace.mean, h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Hoelder.volume_openSquare]
  simp

theorem abs_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V →L[ℝ] ℝ} {c : ℝ}
    (h : ‖f‖ ≤ c) (u : V) : |f u| ≤ c * ‖u‖ :=
  (f.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg u))

theorem isSummableBond_free {ℓ : ℝ} {γ B A M C₀ : ℝ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (h : Small γ B A M C₀ R T) : IsSummableBond R ∧ IsSummableBond (meanBond γ R T) :=
  ⟨isSummableBond_of_isBond (B := B) h.one_le fun x => (h.bond.norm_le x).trans
      (mul_le_mul_of_nonneg_left (weight_mono le_rfl (by norm_num) (by norm_num) h.M_pos le_rfl x)
        h.B_nonneg),
    isSummableBond_of_isBond h.one_le h.isBond_mean.norm_le⟩

/-- The sums at one length satisfy the relations of `SumPair`. -/
theorem sumPair_of {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {σ K F B A M C₀ : ℝ} (hK : 1 ≤ K) (hF1 : 1 ≤ F)
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ} (hr : IsReflection s ρ)
    (hT : ∀ w, T (s w) = ρ (T w)) (hI : ∀ u, I u = u.integral) (hm : ∀ w, m w = w.mean)
    (h : Small (1 - (K ^ 2)⁻¹) B A M C₀ R T) (hR : IsFreeBond σ K ℓ R)
    (h1 : ∀ u : SourceSpace,
      ‖∑' x, R x u - (K ^ 2 * u.integral) • LocalSpace.one ℓ‖ ≤ F * ‖u‖)
    (h2 : ∀ u : SourceSpace, u.IsOdd → ∀ i : Fin 2,
      (∑' x : Fin 2 → ℤ, (x i : ℝ) • R x u).osc ≤ F * ‖u‖)
    (h3 : ∀ u, meanFunctional K R u = u.integral) :
    SumPair K F (1 - (K ^ 2)⁻¹) T s ρ I m (sumBond R) (sumBond (meanBond (1 - (K ^ 2)⁻¹) R T))
      (firstBond R) (firstBond (meanBond (1 - (K ^ 2)⁻¹) R T)) := by
  obtain ⟨hs, hsm⟩ := isSummableBond_free h
  have hB := Flow.SpaceBasic.proof
  have r1 := sumBond_reflect hs (hr.free hB hℓ hR)
  have r2 := sumBond_reflect hsm (mean_reflect (hr.free hB hℓ hR) hT h.summable_inner
    h.summable_born)
  exact
    { one_le := hF1
      nonneg := h.nonneg
      le_one := h.le_one
      error := fun u => by rw [← (hs.hasSum u).tsum_eq, hI]; exact h1 u
      first := fun i u hu => by
        rw [← (hs.hasSum_first i u).tsum_eq]
        exact h2 u ((hr.isOdd_iff hB u).2 hu) i
      mean := fun u => by
        have h4 := h3 u
        rw [meanFunctional_eq hs hm, ← hI, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h4
        exact h4
      S_ρ := fun u => (r1 u).1
      Z_ρ := fun i u => (r1 u).2 i
      Sm_ρ := fun u => (r2 u).1
      Zm_ρ := fun i u => (r2 u).2 i
      eq_S := hs.sum_eq hsm h.equation_left
      eq_Z := hs.first_eq hsm h.equation_left }

/-- The functionals of the mean bond, §7.3. -/
theorem functional_eq {ℓ : ℕ} {K F B A M C₀ : ℝ} (hK : 1 ≤ K)
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} {J : Fin 2 → SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ}
    {n : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ} (hJ : ∀ i u, J i u = u.moment i)
    (hm : ∀ w, m w = w.mean) (hn : ∀ i w, n i w = w.moment i)
    (h : Small (1 - (K ^ 2)⁻¹) B A M C₀ R T)
    (hp : SumPair K F (1 - (K ^ 2)⁻¹) T s ρ I m (sumBond R)
      (sumBond (meanBond (1 - (K ^ 2)⁻¹) R T)) (firstBond R)
      (firstBond (meanBond (1 - (K ^ 2)⁻¹) R T)))
    (h4 : ∀ i u, momentFunctional K R i u = u.moment i) :
    (∀ u, meanFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) u =
      psi (1 - (K ^ 2)⁻¹) T I (sumBond (meanBond (1 - (K ^ 2)⁻¹) R T)) u) ∧
    ∀ i u, momentFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) i u = u.moment i +
      (1 - (K ^ 2)⁻¹) * (J i (T (sumBond (meanBond (1 - (K ^ 2)⁻¹) R T) u)) +
        I (T (firstBond (meanBond (1 - (K ^ 2)⁻¹) R T) i u))) := by
  obtain ⟨hs, hsm⟩ := isSummableBond_free h
  have hK2 : K ^ 2 ≠ 0 := by positivity
  refine ⟨fun u => ?_, fun i u => ?_⟩
  · rw [meanFunctional_eq hsm hm, hp.mean_Sm, inv_mul_cancel_left₀ hK2]
  · have h5 : ∀ u, m (firstBond R i u) + n i (sumBond R u) = K ^ 2 * J i u := fun u => by
      have h6 := h4 i u
      rw [momentFunctional_eq hs hm (hn i), ← hJ, inv_mul_eq_iff_eq_mul₀ hK2] at h6
      exact h6
    rw [momentFunctional_eq hsm hm (hn i), inv_mul_eq_iff_eq_mul₀ hK2]
    have z1 := congrArg m (hp.eq_Z i u)
    have z2 := congrArg (n i) (hp.eq_S u)
    simp only [map_add, map_smul, smul_eq_mul] at z1 z2
    have h7 := h5 u
    rw [hJ] at h7
    linear_combination z1 + z2 + h7 +
      (1 - (K ^ 2)⁻¹) * h5 (T (sumBond (meanBond (1 - (K ^ 2)⁻¹) R T) u)) +
      (1 - (K ^ 2)⁻¹) * hp.mean (T (firstBond (meanBond (1 - (K ^ 2)⁻¹) R T) i u))

end PlanarDrift.FlowBonds

namespace PlanarDrift

open FlowBonds

theorem Flow.MeanSum.proof_of (hFS : Flow.FreeSum.Stmt) : Flow.MeanSum.Stmt := by
  have hB := Flow.SpaceBasic.proof
  obtain ⟨D, hD⟩ := hFS
  obtain ⟨n₀, C₀, hS⟩ := exists_small
    (Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof)
  intro L
  obtain ⟨C, g₀, Z, hg₀, hZ⟩ := hS L (D + 288) (D + 6)
  refine ⟨C, g₀, hg₀, fun g σ K K' A ℓ R R' T Rm Rm' hg h2 hT hRm hRm' => ?_⟩
  obtain ⟨dZ, -, hΛ, hsm, hSm⟩ := hZ g σ K A ℓ hg h2.range
  obtain ⟨-, -, -, -, hSm'⟩ := hZ g σ K' A ℓ hg h2.range'
  replace hSm := hSm R T h2.free hT
  replace hSm' := hSm' R' T h2.free' hT
  have hℓ := h2.range.three_le
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hK : 1 ≤ K := h2.range.length_mem.1
  have hK' : 1 ≤ K' := h2.range'.length_mem.1
  have hA := h2.range.size_nonneg
  have hε : 0 < g ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos h2.range.g_mem.1 _
  set ε := g ^ (49 / 100 : ℝ) with hεdef
  -- the constants
  have hZ2 := dZ.two_le
  have hZ1 : 1 ≤ Z g := by linarith
  have hZ288 : 288 ≤ Z g := by
    have := dZ.const_le
    push_cast at this
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  set F := Z g ^ (D + 1) with hFdef
  have hF1 : 1 ≤ F := one_le_pow₀ hZ1
  have hDF : D * (ℓ : ℝ) ^ D ≤ F := dZ.const_mul_le (by omega)
  set d := (K ^ 2)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  set q := A * (3 * (ℓ : ℝ) ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hℓ2 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := le_self_pow₀ hℓ1 two_ne_zero
  have hAq : A ≤ q := le_mul_of_one_le_right hA (by linarith only [hℓ1, hℓ2])
  set Λ := logs C g with hΛdef
  have F0 : 0 ≤ F := zero_le_one.trans hF1
  have Z0 : 0 ≤ Z g := zero_le_one.trans hZ1
  have hqZ : q ≤ Z g * ε * (Z g * Z g ^ 2) :=
    mul_le_mul dZ.size_le (mul_le_mul (le_trans (by norm_num) hZ288)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) dZ.side_le 2) (sq_nonneg _) Z0)
      (mul_nonneg zero_le_three (sq_nonneg _)) (mul_nonneg Z0 hε.le)
  have hN : 288 * F * q ≤ Z g ^ (D + 6) * ε := by
    calc _ ≤ Z g * F * (Z g * ε * (Z g * Z g ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hZ288 F0) hqZ hq0 (mul_nonneg Z0 F0)
      _ = _ := by rw [hFdef]; ring
  have k3 : 288 * F * q ≤ Λ * ε := hN.trans (mul_le_mul_of_nonneg_right hΛ hε.le)
  have k1 : 288 * F ≤ Λ := by
    calc _ ≤ Z g * F := mul_le_mul_of_nonneg_right hZ288 F0
      _ = Z g ^ (D + 2) := by rw [hFdef]; ring
      _ ≤ _ := (pow_le_pow_right₀ hZ1 (by omega)).trans hΛ
  have ksmall : F * A ≤ 1 / 2 := by
    have h1 : 288 * F * q ≤ 1 := hN.trans <| le_trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le hK) (by positivity)) hsm
    have h2 : F * A ≤ F * q := mul_le_mul_of_nonneg_left hAq F0
    have h3 : 0 ≤ F * q := mul_nonneg F0 hq0
    linarith only [h1, h2, h3]
  have b1 : ∀ c x : ℝ, c ≤ 288 → 0 ≤ x → c * F * x ≤ Λ * x := fun c x hc hx => by
    have : c * F ≤ 288 * F := mul_le_mul_of_nonneg_right hc F0
    exact mul_le_mul_of_nonneg_right (this.trans k1) hx
  have b2 : ∀ c x p : ℝ, 0 ≤ c → c ≤ 288 → 0 ≤ x → p ≤ q → 0 ≤ p →
      c * F * p * x ≤ Λ * ε * x := fun c x p hc0 hc hx hp hp0 => by
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_right hc F0) hp hp0
      (mul_nonneg (by norm_num) F0)).trans k3) hx
  -- the frame
  obtain ⟨s, ρ, hr⟩ := exists_reflection Flow.SpaceMaps.proof hℓ
  have hTs := hr.T_s hB hT
  obtain ⟨I, hI, hI9⟩ := exists_integralCLM
  choose J hJ hJ9 using exists_sourceMomentCLM
  obtain ⟨m, hm, -⟩ := exists_meanCLM (l := (ℓ : ℝ)) (Nat.cast_nonneg _)
  choose n hn _ using fun i => exists_momentCLM (l := (ℓ : ℝ)) (Nat.cast_nonneg _) i
  have hf : SumFrame A T s ρ I J m :=
    { a_nonneg := hA
      T_le := fun w => (norm_apply_le_osc T hT.one w).trans
        (mul_le_mul_of_nonneg_right hT.norm_le (osc_nonneg w))
      T_one := hT.one
      T_s := hTs
      s_one := hr.s_one hB hℓ
      norm_ρ := hr.norm_ρ
      ρ_ρ := hr.ρ_ρ hB
      I_ρ := fun u => by rw [hI, hI, hr.integral_ρ]
      I_le := abs_apply_le hI9
      J_le := fun i => abs_apply_le (hJ9 i)
      m_one := by rw [hm, mean_one hℓ] }
  -- the sums of the free bonds
  have c1 := fun u => hD σ K K' ℓ R R' h2.range.sigma_mem hK h2.le h2.le_two hℓ h2.free h2.free' u
  have c2 := fun u => hD σ K' K' ℓ R' R' h2.range.sigma_mem hK' le_rfl
    (le_mul_of_one_le_left (zero_le_one.trans hK') one_le_two) hℓ h2.free' h2.free' u
  have up : ∀ u : SourceSpace, D * (ℓ : ℝ) ^ D * ‖u‖ ≤ F * ‖u‖ := fun u =>
    mul_le_mul_of_nonneg_right hDF (norm_nonneg u)
  have up' : ∀ u : SourceSpace, D * (ℓ : ℝ) ^ D * d * ‖u‖ ≤ F * d * ‖u‖ := fun u =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDF hd0.le) (norm_nonneg u)
  have hp := sumPair_of hℓ hK hF1 hr hTs hI hm hSm h2.free
    (fun u => (c1 u).1.2.1.trans (up u)) (fun u hu i => ((c1 u).2.1 hu i).2.1.trans (up u))
    fun u => (c1 u).2.2.1
  have hp' := sumPair_of hℓ hK' hF1 hr hTs hI hm hSm' h2.free'
    (fun u => (c2 u).1.2.1.trans (up u)) (fun u hu i => ((c2 u).2.1 hu i).2.1.trans (up u))
    fun u => (c2 u).2.2.1
  obtain ⟨e1, e2⟩ := functional_eq hK hJ hm hn hSm hp fun i u => (c1 u).2.2.2 i
  obtain ⟨e1', e2'⟩ := functional_eq hK' hJ hm hn hSm' hp' fun i u => (c2 u).2.2.2 i
  obtain ⟨hs, hsm⟩ := isSummableBond_free hSm
  obtain ⟨hs', hsm'⟩ := isSummableBond_free hSm'
  rw [← hRm] at hp hsm e1 e2
  rw [← hRm'] at hp' hsm' e1' e2'
  have hdiff : SumDiff K K' F (1 - (K ^ 2)⁻¹) (1 - (K' ^ 2)⁻¹) A d T s ρ I J m (sumBond R)
      (sumBond Rm) (sumBond R') (sumBond Rm') (firstBond R) (firstBond Rm) (firstBond R')
      (firstBond Rm') :=
    { frame := hf
      pair := hp
      pair' := hp'
      small := ksmall
      d_nonneg := hd0.le
      gamma := by
        have K0 : 0 < K := zero_lt_one.trans_le hK
        have i1 : (K' ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos K0 2) (pow_le_pow_left₀ K0.le h2.le 2)
        have i2 : 0 ≤ (K' ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
        rw [abs_of_nonneg (by linarith only [i1])]
        linarith only [i2, hd]
      error := fun u => by
        rw [freeError_apply, freeError_apply, hI, ← (hs.hasSum u).tsum_eq,
          ← (hs'.hasSum u).tsum_eq]
        exact (c1 u).1.2.2.trans (up' u)
      first := fun i u hu => by
        rw [← (hs.hasSum_first i u).tsum_eq, ← (hs'.hasSum_first i u).tsum_eq]
        exact ((c1 u).2.1 ((hr.isOdd_iff hB u).2 hu) i).2.2.trans (up' u) }
  -- the sources `T x_i` and `T |x|²`
  have hTq : ∀ w : LocalSpace ℓ, ‖w‖ ≤ 3 * (ℓ : ℝ) ^ 2 → ‖T w‖ ≤ q := fun w hw =>
    (hf.T_norm_le w).trans (mul_le_mul_of_nonneg_left hw hA)
  have hv : ∀ i, ‖T (LocalSpace.coord ℓ i)‖ ≤ q := fun i =>
    hTq _ ((FlowSeries.norm_coord_le (by linarith) i).trans (by linarith only [hℓ1, hℓ2]))
  have hw := hTq _ (FlowSeries.norm_sq_le (l := (ℓ : ℝ)) (by linarith))
  have ho : ∀ i, ρ (T (LocalSpace.coord ℓ i)) = -T (LocalSpace.coord ℓ i) := fun i => by
    rw [← hTs, hr.s_coord hB hℓ, map_neg]
  refine ⟨fun u => ⟨(hsm.hasSum u).summable, ?_, ?_⟩, fun u => ⟨fun hu => ?_, ?_, ?_, fun i =>
    ⟨?_, ?_⟩⟩, fun u i hu => ⟨(hsm.hasSum_first i u).summable, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [(hsm.hasSum u).tsum_eq, e1, ← bounded_apply]
    exact (hp.bounded_le hf ksmall u).trans (b1 2 _ (by norm_num) (norm_nonneg u))
  · rw [(hsm.hasSum u).tsum_eq, (hsm'.hasSum u).tsum_eq, e1, e1', ← bounded_apply,
      ← bounded_apply]
    calc _ ≤ 6 * F * (d * ‖u‖) := (hdiff.bounded_sub_le u).trans_eq (by ring)
      _ ≤ Λ * (d * ‖u‖) := b1 6 _ (by norm_num) (by positivity)
      _ = _ := by ring
  · rw [e1]; exact hp.psi_odd hf ((hr.isOdd_iff hB u).1 hu)
  · rw [e1, ← hI]
    exact (hp.abs_psi_sub_le hf ksmall u).trans
      (b2 18 _ A (by norm_num) (by norm_num) (norm_nonneg u) hAq hA)
  · rw [e1, e1']
    calc _ ≤ 72 * F * A * (d * ‖u‖) := (hdiff.abs_psi_sub_le u).trans_eq (by ring)
      _ ≤ Λ * ε * (d * ‖u‖) := b2 72 _ A (by norm_num) (by norm_num) (by positivity) hAq hA
      _ = _ := by ring
  · rw [e2, add_sub_cancel_left, abs_mul, abs_of_nonneg hp.nonneg]
    have h5 := hf.J_le i (T (sumBond Rm u))
    have h6 := hp.norm_T_Sm_le hf ksmall u
    have h7 := hp.abs_I_T_Zm_le hf ksmall i u
    have h8 := abs_add_le (J i (T (sumBond Rm u))) (I (T (firstBond Rm i u)))
    refine (mul_le_of_le_one_left (abs_nonneg _) hp.le_one).trans ?_
    calc _ ≤ 54 * F * A * ‖u‖ := by linarith only [h5, h6, h7, h8]
      _ ≤ _ := b2 54 _ A (by norm_num) (by norm_num) (norm_nonneg u) hAq hA
  · rw [e2, e2', add_sub_add_left_eq_sub]
    calc _ ≤ 288 * F * A * (d * ‖u‖) := (hdiff.abs_moment_sub_le i u).trans_eq (by ring)
      _ ≤ Λ * ε * (d * ‖u‖) := b2 288 _ A (by norm_num) le_rfl (by positivity) hAq hA
      _ = _ := by ring
  · rw [(hsm.hasSum_first i u).tsum_eq]
    exact (hp.first_le hf ksmall i ((hr.isOdd_iff hB u).1 hu)).trans
      (b1 4 _ (by norm_num) (norm_nonneg u))
  · rw [(hsm.hasSum_first i u).tsum_eq, (hsm'.hasSum_first i u).tsum_eq]
    calc _ ≤ 20 * F * (d * ‖u‖) :=
          (hdiff.first_sub_le i ((hr.isOdd_iff hB u).1 hu)).trans_eq (by ring)
      _ ≤ Λ * (d * ‖u‖) := b1 20 _ (by norm_num) (by positivity)
      _ = _ := by ring
  · rw [linearHat_eq hsm, add_sub_cancel_left, ← hp.bounded_odd hf (ho i), norm_smul,
      Real.norm_of_nonneg hp.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) hp.le_one).trans
      ((hp.bounded_le hf ksmall _).trans ?_)
    calc _ ≤ 2 * F * q * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (hv i) (mul_nonneg zero_le_two F0)
      _ ≤ Λ * ε * 1 := b2 2 1 q (by norm_num) (by norm_num) zero_le_one le_rfl hq0
      _ = _ := mul_one _
  · rw [linearHat_eq hsm, linearHat_eq hsm', add_sub_add_left_eq_sub,
      ← hp.bounded_odd hf (ho i), ← hp'.bounded_odd hf (ho i)]
    refine (hdiff.smul_bounded_sub_le _).trans ?_
    calc _ ≤ 8 * F * d * q :=
          mul_le_mul_of_nonneg_left (hv i) (mul_nonneg (mul_nonneg (by norm_num) F0) hd0.le)
      _ = 8 * F * q * d := by ring
      _ ≤ _ := b2 8 d q (by norm_num) (by norm_num) hd0.le le_rfl hq0
  · rw [squareHat_eq hsm, add_sub_cancel_left]
    refine (hp.hatTerm_le hf ksmall hw hv ho).trans ?_
    calc _ = 18 * F * q * 1 := by ring
      _ ≤ Λ * ε * 1 := b2 18 1 q (by norm_num) (by norm_num) zero_le_one le_rfl hq0
      _ = _ := mul_one _
  · rw [squareHat_eq hsm, squareHat_eq hsm', add_sub_add_left_eq_sub]
    refine (hdiff.hatTerm_sub_le hw hv ho).trans ?_
    calc _ = 104 * F * q * d := by ring
      _ ≤ _ := b2 104 d q (by norm_num) (by norm_num) hd0.le le_rfl hq0

end PlanarDrift
