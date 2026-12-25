module

public import PlanarDrift.Proofs.Bg.Spaces.Affine
public import PlanarDrift.Proofs.Bg.SpacesNew.Local
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Defs.Gauged
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! For the target `Good.AveragesGauged`, §8.5 ("with a partition of unity"): the integral of
a component of a field, or of a function, against `g((x-a)/s)`, for a fixed test function `g` in a
ring, from the norms in the squares with centre `a + s c` and side `s/8`. The constants depend on
`g` only, because the norms do not depend on the unit of length. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.RatiosA

open Norms

variable {c a : Plane} {s B : ℝ} {ψ : Plane → ℝ}

theorem mem_square_iff (hs : 0 < s) (x : Plane) :
    s⁻¹ • (x - a) ∈ openSquare c (1 / 8) ↔ x ∈ openSquare (a + s • c) (s * (1 / 8)) := by
  rw [← mem_openSquare_aff (z := a) hs (s⁻¹ • (x - a)), smul_inv_smul₀ hs.ne', add_sub_cancel]

theorem comp_eq_zero (hψ : IsTest (openSquare c (1 / 8)) ψ) (hs : 0 < s) {x : Plane}
    (hx : x ∉ openSquare (a + s • c) (s * (1 / 8))) : ψ (s⁻¹ • (x - a)) = 0 :=
  hψ.eq_zero_of_notMem fun h => hx ((mem_square_iff hs x).1 h)

theorem avgNorm_le_const {E : Type*} [NormedAddCommGroup E] {z : Plane} {l M : ℝ} (hl : 0 < l)
    {f : Plane → E} (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : ∀ x ∈ openSquare z l, ‖f x‖ ≤ M) : avgNorm 2 z l f ≤ ENNReal.ofReal M := by
  have := isProbabilityMeasure_squareMeasure (z := z) hl
  exact (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans (avgNorm_top_le hf h)

/-- The norm of order `1/10` of a smooth function with compact support is finite. -/
theorem posNorm_test_ne_top {U : Set Plane} (hψ : IsTest U ψ) (z v : Plane) {l : ℝ} (hl : 0 < l) :
    posNorm (1 / 10) z l (fun x => ψ x • v) ≠ ∞ := by
  obtain ⟨C, hC, h⟩ := TK.PosOfDecay.proof (1 / 10) 1 (by norm_num) (by norm_num) le_rfl
  refine ne_top_of_le_ne_top ?_ (h Plane z l hl fun x => ψ x • v).2
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  obtain ⟨M, hM⟩ := hψ.compact.exists_bound_of_continuous hψ.continuous
  obtain ⟨L, hL⟩ := hψ.contDiff.lipschitzWith_of_hasCompactSupport hψ.compact (by simp)
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M * ‖v‖)) (iSup₂_le fun x _ => ?_)
    rw [← ofReal_norm, norm_smul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg v))
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := L * ‖v‖))
      (iSup₂_le fun x _ => iSup₂_le fun y _ => ?_)
    rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm (x - y), ← ENNReal.ofReal_mul (by positivity), ← sub_smul,
      norm_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    nlinarith [norm_nonneg v]

/-- One square, for a component of a field. -/
theorem exists_pair_one (hψ : IsTest (openSquare c (1 / 8)) ψ) (j : Fin 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (G : Plane → Plane), 0 < s → 0 ≤ B →
      ENNReal.ofReal s * negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤ ENNReal.ofReal B →
      |∫ x, G x j * ψ (s⁻¹ • (x - a))| ≤ K * (s * B) := by
  have key : ∀ v : Plane, ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (G : Plane → Plane), 0 < s →
      0 ≤ B → ENNReal.ofReal s * negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤ ENNReal.ofReal B →
      ∫ x, ⟪G x, ψ (s⁻¹ • (x - a)) • v⟫ ≤ K * (s * B) := by
    intro v
    have hfin := posNorm_test_ne_top hψ c v (show (0 : ℝ) < 1 / 8 by norm_num)
    set P := posNorm (1 / 10) c (1 / 8) (fun x => ψ x • v) with hP
    refine ⟨P.toReal, ENNReal.toReal_nonneg, fun a s B G hs hB h => ?_⟩
    have hl : 0 < s * (1 / 8) := by positivity
    have e1 : posNorm (1 / 10) (a + s • c) (s * (1 / 8)) (fun x => ψ (s⁻¹ • (x - a)) • v) = P := by
      rw [hP, posNorm_eq hl, posNorm_eq (show (0 : ℝ) < 1 / 8 by norm_num)]
      congr 1
      funext x
      congr 2
      rw [add_assoc, add_sub_cancel_left, smul_add, inv_smul_smul₀ hs.ne', smul_smul,
        inv_mul_cancel_left₀ hs.ne']
    have h1 := pairing_le (G := G) hl (1 / 10) (e1 ▸ hfin)
    have h2 : negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤ ENNReal.ofReal (B / s) := by
      rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (.inl (by simpa using hs))
        (.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h
    rw [e1] at h1
    have h3 := h1.trans (mul_le_mul_left h2 P)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := openSquare (a + s • c) (s * (1 / 8))) fun x hx => by
        rw [comp_eq_zero hψ hs hx, zero_smul, inner_zero_right], Hoelder.setIntegral_eq_sq_mul hl]
    calc _ ≤ (s * (1 / 8)) ^ 2 * (B / s * P.toReal) := by gcongr
      _ = 1 / 64 * (P.toReal * (s * B)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ P.toReal * (s * B) := by positivity
        linarith
  obtain ⟨K₁, hK₁, h₁⟩ := key (EuclideanSpace.single j 1)
  obtain ⟨K₂, hK₂, h₂⟩ := key (-EuclideanSpace.single j 1)
  refine ⟨K₁ + K₂, by positivity, fun a s B G hs hB h => ?_⟩
  have e : ∀ x, ⟪G x, ψ (s⁻¹ • (x - a)) • (EuclideanSpace.single j 1 : Plane)⟫ =
      G x j * ψ (s⁻¹ • (x - a)) := fun x => by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
  have g₁ := h₁ a s B G hs hB h
  have g₂ := h₂ a s B G hs hB h
  simp only [smul_neg, inner_neg_right, e, integral_neg] at g₁ g₂
  have k₁ : 0 ≤ K₁ * (s * B) := by positivity
  have k₂ : 0 ≤ K₂ * (s * B) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem gradient_comp (hψ : Differentiable ℝ ψ) (a : Plane) (s : ℝ) (x : Plane) :
    ∇ (fun x => ψ (s⁻¹ • (x - a))) x = s⁻¹ • ∇ ψ (s⁻¹ • (x - a)) := by
  have h1 : HasFDerivAt (fun x : Plane => s⁻¹ • (x - a)) (s⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul s⁻¹
  have h2 : HasFDerivAt (fun x => ψ (s⁻¹ • (x - a))) _ x :=
    (hψ (s⁻¹ • (x - a))).hasFDerivAt.comp x h1
  rw [gradient, h2.fderiv, gradient, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    map_smul]

theorem isTest_comp {U W : Set Plane} (hψ : IsTest U ψ) (hs : 0 < s)
    (h : ∀ x, s⁻¹ • (x - a) ∈ U → x ∈ W) : IsTest W fun x => ψ (s⁻¹ • (x - a)) := by
  have hc : Continuous fun x : Plane => s⁻¹ • (x - a) := by fun_prop
  refine ⟨hψ.contDiff.comp (by fun_prop), ?_, fun x hx => ?_⟩
  · exact hψ.compact.comp_homeomorph
      ((Homeomorph.addRight (-a)).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')))
  · exact h x (hψ.support (tsupport_comp_subset_preimage ψ hc hx))

/-- One square, for a function with a bound in the dual norm. -/
theorem exists_source_one (hψ : IsTest (openSquare c (1 / 8)) ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (F : Plane → ℝ), 0 < s → 0 ≤ B →
      sourceNorm (1 / 10) (a + s • c) (s * (1 / 8))
        (source (a + s • c) (s * (1 / 8)) 0 F) ≤ ENNReal.ofReal B →
      |∫ x, F x * ψ (s⁻¹ • (x - a))| ≤ K * B := by
  obtain ⟨M, hM⟩ := hψ.compact.exists_bound_of_continuous hψ.continuous
  obtain ⟨D, hD⟩ := hψ.hasCompactSupport_gradient.exists_bound_of_continuous hψ.continuous_gradient
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨M + D, by positivity, fun a s B F hs hB h => ?_⟩
  have hl : 0 < s * (1 / 8) := by positivity
  have ht : IsTest (openSquare (a + s • c) (s * (1 / 8))) fun x => ψ (s⁻¹ • (x - a)) :=
    isTest_comp hψ hs fun x => (mem_square_iff hs x).1
  have hg := gradient_comp hψ.differentiable a s
  have hf : funNorm (1 / 10) (a + s • c) (s * (1 / 8)) (fun x => ψ (s⁻¹ • (x - a)))
      (∇ fun x => ψ (s⁻¹ • (x - a))) ≤ ENNReal.ofReal (M + D) := by
    have n1 := avgNorm_le_const (z := a + s • c) hl ht.continuous.aestronglyMeasurable
      fun x _ => hM (s⁻¹ • (x - a))
    have n2 := (negNorm_le_avgNorm (z := a + s • c) hl (1 / 10) (ht.memLp_gradient 2 _)).trans
      (avgNorm_le_const (M := s⁻¹ * D) hl ht.continuous_gradient.aestronglyMeasurable fun x _ => by
        rw [hg x, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
        exact mul_le_mul_of_nonneg_left (hD _) (by positivity))
    rw [funNorm, ENNReal.ofReal_add hM0 hD0]
    refine add_le_add n1 ((mul_le_mul_right n2 _).trans ?_)
    rw [← ENNReal.ofReal_mul hl.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show s * (1 / 8) * (s⁻¹ * D) = 1 / 8 * D by field_simp]
    linarith
  have hL : ∀ (t : ℝ) φ r, source (a + s • c) (s * (1 / 8)) 0 F (t • φ) (t • r) =
      t * source (a + s • c) (s * (1 / 8)) 0 F φ r := fun t φ r => by
    rw [source, source, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, inner_zero_left]; ring
  have hN : (funNorm (1 / 10) (a + s • c) (s * (1 / 8)) (fun x => ψ (s⁻¹ • (x - a)))
      (∇ fun x => ψ (s⁻¹ • (x - a)))).toReal ≤ M + D :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hf
  have hN' := ENNReal.toReal_le_of_le_ofReal (b := M + D) (by positivity)
    ((funNorm_const_mul_le hl (1 / 10) (-1) _ _).trans (by simpa using hf))
  have h1 := le_of_sourceNorm_le hl hB hL h ht.isH10
  have h2 := le_of_sourceNorm_le hl hB hL h (ht.isH10.const_smul (-1))
  rw [hL] at h2
  have e : source (a + s • c) (s * (1 / 8)) 0 F (fun x => ψ (s⁻¹ • (x - a)))
      (∇ fun x => ψ (s⁻¹ • (x - a))) = ∫ x, F x * ψ (s⁻¹ • (x - a)) := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := openSquare (a + s • c) (s * (1 / 8))) fun x hx => by
        rw [comp_eq_zero hψ hs hx, mul_zero])
    simp only [source, Pi.zero_apply, inner_zero_left, sub_zero]
  rw [e] at h1 h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left hN hB)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hN' hB)
  rw [abs_le]
  constructor <;> linarith

/-! ### Partition of unity -/

/-- The ring in units of `s`. -/
@[expose] def ringU : Set Plane := annulus 0 (2 / 5) (5 / 2)

theorem exists_partition {g : Plane → ℝ} (hg : IsTest ringU g) :
    ∃ (S : Finset ringU) (ψ : ringU → Plane → ℝ),
      (∀ c : ringU, IsTest (openSquare (c : Plane) (1 / 8)) (ψ c)) ∧ ∀ x, g x = ∑ c ∈ S, ψ c x := by
  obtain ⟨S, ψ, h1, h2⟩ := hg.exists_sum (V := fun c : ringU => openSquare (c : Plane) (1 / 8))
    (fun c => isOpen_openSquare _ _) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, fun i => by simp⟩
  exact ⟨S, ψ, fun c => (h1 c).mono inter_subset_right, h2⟩

theorem integrable_mul_comp (hψ : IsTest (openSquare c (1 / 8)) ψ) (hs : 0 < s) {F : Plane → ℝ}
    (hF : MemLp F 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8))))) :
    Integrable fun x => F x * ψ (s⁻¹ • (x - a)) := by
  have ht : IsTest (openSquare (a + s • c) (s * (1 / 8))) fun x => ψ (s⁻¹ • (x - a)) :=
    isTest_comp hψ hs fun x => (mem_square_iff hs x).1
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    (hF.integrable_mul (ht.memLp 2 _))
  by_contra hn
  exact hx (by beta_reduce; rw [comp_eq_zero hψ hs hn, mul_zero])

theorem exists_sum_bound {g : Plane → ℝ} (hg : IsTest ringU g)
    {P : Plane → Plane → ℝ → ℝ → (Plane → ℝ) → Prop}
    (h : ∀ (c : ringU) (ψ : Plane → ℝ), IsTest (openSquare (c : Plane) (1 / 8)) ψ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (a : Plane) (s B : ℝ) (F : Plane → ℝ), 0 < s → 0 ≤ B → P c a s B F →
        |∫ x, F x * ψ (s⁻¹ • (x - a))| ≤ K * B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (F : Plane → ℝ), 0 < s → 0 ≤ B →
      (∀ c ∈ ringU, MemLp F 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) ∧
        P c a s B F) → |∫ x, F x * g (s⁻¹ • (x - a))| ≤ K * B := by
  obtain ⟨S, ψ, hψ, hsum⟩ := exists_partition hg
  choose K hK h using fun c => h c (ψ c) (hψ c)
  refine ⟨∑ c ∈ S, K c, Finset.sum_nonneg fun c _ => hK c, fun a s B F hs hB hF => ?_⟩
  simp only [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ fun c _ => integrable_mul_comp (hψ c) hs (hF c c.2).1, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun c _ => h c a s B F hs hB (hF c c.2).2)

/-- A component of a field against `g((x-a)/s)`. -/
theorem exists_pair {g : Plane → ℝ} (hg : IsTest ringU g) (j : Fin 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (G : Plane → Plane), 0 < s → 0 ≤ B →
      (∀ c ∈ ringU, MemLp G 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) ∧
        ENNReal.ofReal s * negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤ ENNReal.ofReal B) →
      |∫ x, G x j * g (s⁻¹ • (x - a))| ≤ K * (s * B) := by
  obtain ⟨K, hK, h⟩ := exists_sum_bound hg (P := fun c a s B F => ∃ G : Plane → Plane,
      (∀ x, F x = G x j) ∧ ENNReal.ofReal s * negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤
        ENNReal.ofReal (B / s)) fun c ψ hψ => by
    obtain ⟨K, hK, h⟩ := exists_pair_one hψ j
    refine ⟨K, hK, fun a s B F hs hB hP => ?_⟩
    obtain ⟨G, hG, hP⟩ := hP
    have := h a s (B / s) G hs (by positivity) hP
    rw [mul_div_cancel₀ _ hs.ne'] at this
    simpa only [hG] using this
  refine ⟨K, hK, fun a s B G hs hB hG => h a s (s * B) (fun x => G x j) hs (by positivity)
    fun c hc => ⟨Spaces.memLp_apply (hG c hc).1 j, G, fun _ => rfl, ?_⟩⟩
  rw [mul_div_cancel_left₀ _ hs.ne']
  exact (hG c hc).2

/-- A function against `g((x-a)/s)`. -/
theorem exists_source {g : Plane → ℝ} (hg : IsTest ringU g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Plane) (s B : ℝ) (F : Plane → ℝ), 0 < s → 0 ≤ B →
      (∀ c ∈ ringU, MemLp F 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) ∧
        sourceNorm (1 / 10) (a + s • c) (s * (1 / 8))
          (source (a + s • c) (s * (1 / 8)) 0 F) ≤ ENNReal.ofReal B) →
      |∫ x, F x * g (s⁻¹ • (x - a))| ≤ K * B :=
  exists_sum_bound hg (P := fun c a s B F => sourceNorm (1 / 10) (a + s • c) (s * (1 / 8))
    (source (a + s • c) (s * (1 / 8)) 0 F) ≤ ENNReal.ofReal B) fun _ _ hψ => exists_source_one hψ

end PlanarDrift.RatiosA
