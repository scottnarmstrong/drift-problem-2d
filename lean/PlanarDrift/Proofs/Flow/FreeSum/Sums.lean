module

public import PlanarDrift.Proofs.Flow.FreeSum.Gradient
public import PlanarDrift.Proofs.Flow.FreeSum.Cell
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! The sums of the free bond over all positions as functions, for `Flow.FreeSum.Stmt`
(§7.3): formulas for `∑ R x u`, for `∑ x_i R x u` with an odd source, and for the
two functionals. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeSum

open FlowBonds Kernels

variable {σ K : ℝ} {u : Plane → ℝ}

/-! ### The kernel -/

theorem mass_pos' (hσ : 0 < σ) (hK : 0 < K) : 0 < (K ^ 2)⁻¹ / σ := by positivity

theorem integrable_gk (hσ : 0 < σ) (hK : 0 < K) : Integrable (gk σ K) :=
  (integrable_yukawa (mass_pos' hσ hK)).const_mul _

theorem integral_gk (hσ : 0 < σ) (hK : 0 < K) : ∫ z, gk σ K z = K ^ 2 := by
  simp only [gk]
  rw [integral_const_mul, integral_yukawa (mass_pos' hσ hK)]
  field_simp

theorem conv_gk (u : Plane → ℝ) (x : Plane) :
    conv (gk σ K) u x = σ⁻¹ * conv (yukawa ((K ^ 2)⁻¹ / σ)) u x := by
  rw [conv, conv, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by simp only [gk, mul_assoc])

theorem conv_const_mul (κ : Plane → ℝ) (c : ℝ) (f : Plane → ℝ) (x : Plane) :
    conv κ (fun y => c * f y) x = c * conv κ f x := by
  rw [conv, conv, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)

theorem per_const_mul (c : ℝ) (F : Plane → ℝ) (y : Plane) :
    per (fun x => c * F x) y = c * per F y := tsum_mul_left

theorem per_sub_ae {F F' : Plane → ℝ} (h : Integrable F) (h' : Integrable F') :
    per (fun x => F x - F' x) =ᵐ[volume] fun y => per F y - per F' y := by
  filter_upwards [ae_summable h, ae_summable h'] with y h1 h2
  exact h1.tsum_sub h2

theorem pot_add_ae (hσ : 0 < σ) (hK : 0 < K) {f g : Plane → ℝ} (hf : Integrable f)
    (hg : Integrable g) :
    pot σ (fun x => f x + g x) K =ᵐ[volume] fun x => pot σ f K x + pot σ g K x := by
  have ig := integrable_gk hσ hK
  have h1 : conv (gk σ K) (fun x => f x + g x) =ᵐ[volume]
      fun x => conv (gk σ K) f x + conv (gk σ K) g x := by
    filter_upwards [ae_integrable_conv ig hf, ae_integrable_conv ig hg] with x h1 h2
    rw [conv, conv, conv, ← integral_add h1 h2]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  filter_upwards [per_congr h1, ae_summable (integrable_conv ig hf),
    ae_summable (integrable_conv ig hg)] with y h2 h3 h4
  rw [pot, pot, pot, h2, integral_add hf hg]
  have h5 : per (fun x => conv (gk σ K) f x + conv (gk σ K) g x) y =
      per (conv (gk σ K) f) y + per (conv (gk σ K) g) y := h3.tsum_add h4
  rw [h5]; ring

/-- `x_i (G * u) = G * (x_i u) - 2 G * (∂_i yukawa * u)`. -/
theorem coord_mul_gk (hσ : 0 < σ) (hK : 0 < K) (i : Fin 2) (hu : Integrable u)
    (hu' : Integrable fun x : Plane => x i * u x) :
    (fun x : Plane => x i * conv (gk σ K) u x) =ᵐ[volume] fun x =>
      conv (gk σ K) (fun y => y i * u y) x -
        2 * conv (gk σ K) (conv (dk ((K ^ 2)⁻¹ / σ) i) u) x := by
  filter_upwards [coord_mul_conv (mass_pos' hσ hK) i hu hu'] with x hx
  rw [conv_gk, conv_gk, conv_gk, mul_left_comm, hx]; ring

theorem integral_dk (θ : ℝ) (i : Fin 2) : ∫ z, dk θ i z = 0 := by
  have h : ∫ z, dk θ i (-z) = -∫ z, dk θ i z := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [dk]
    rw [gradient_even (yukawa_neg θ)]
    simp
  rw [integral_neg_eq_self] at h
  linarith

theorem integrable_coord_gk (hσ : 0 < σ) (hK : 0 < K) (i : Fin 2) (hu : Integrable u)
    (hu' : Integrable fun x : Plane => x i * u x) :
    Integrable (fun x : Plane => x i * conv (gk σ K) u x) ∧
      ∫ x : Plane, x i * conv (gk σ K) u x = K ^ 2 * ∫ x : Plane, x i * u x := by
  have ig := integrable_gk hσ hK
  have iD := integrable_conv (integrable_dk (mass_pos' hσ hK) i) hu
  have i1 := integrable_conv ig hu'
  have i2 := (integrable_conv ig iD).const_mul 2
  have e := coord_mul_gk hσ hK i hu hu'
  refine ⟨(i1.sub i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub i1 i2, integral_const_mul, integral_conv ig hu',
    integral_conv ig iD, integral_conv (integrable_dk (mass_pos' hσ hK) i) hu, integral_dk,
    integral_gk hσ hK]
  ring

/-! ### Sources -/

theorem isLocalFun_source (u : SourceSpace) : IsLocalFun u.fn where
  memLp := (eLpNorm_source_le u).trans_lt ENNReal.ofReal_lt_top
  zero x hx := source_outside u fun h => hx fun i => (h i).trans (by norm_num)

theorem nrm_source_le (u : SourceSpace) : nrm u.fn ≤ 3 * ‖u‖ :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNorm_source_le u)

theorem coord_source_le (u : SourceSpace) (i : Fin 2) (x : Plane) :
    ‖x i * u.fn x‖ ≤ ‖u.fn x‖ := by
  by_cases hx : x ∈ openSquare 0 2
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact (abs_coord_le hx i).trans (by norm_num)
  · simp [source_outside u hx]

theorem isLocalFun_coord (u : SourceSpace) (i : Fin 2) : IsLocalFun fun x => x i * u.fn x where
  memLp := (isLocalFun_source u).memLp.of_le
    ((Basic.measurable_coord i).aestronglyMeasurable.mul
      (stronglyMeasurable_source u).aestronglyMeasurable) (.of_forall (coord_source_le u i))
  zero x hx := by rw [(isLocalFun_source u).zero x hx, mul_zero]

theorem nrm_coord_le (u : SourceSpace) (i : Fin 2) : nrm (fun x => x i * u.fn x) ≤ 3 * ‖u‖ :=
  (ENNReal.toReal_mono (isLocalFun_source u).memLp.eLpNorm_ne_top
    (eLpNorm_mono (isLocalFun_coord u i).memLp.aestronglyMeasurable
      (coord_source_le u i))).trans (nrm_source_le u)

/-! ### The product with the window -/

theorem window_mul_eq {ω : Plane → ℝ} (hω : IsWindow ω) (f : Plane → ℝ) (x : Plane) :
    ω x * f x = (openSquare 0 3).indicator (fun x => ω x * f x) x := by
  by_cases hx : x ∈ openSquare 0 3
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx fun i =>
      (hω.test.support h i).trans (by norm_num), zero_mul]

theorem window_mul {ω : Plane → ℝ} (hω : IsWindow ω) {b : ℝ} (hb : ∀ x, ‖ω x‖ ≤ b)
    {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict (openSquare 0 3))) (i : Fin 2) :
    IsLocalFun (fun x => ω x * p x i) ∧ nrm (fun x => ω x * p x i) ≤ b * l2 3 p := by
  have hS := (LocalSpace.isOpen_square 0 3).measurableSet
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have e : (fun x => ω x * p x i) = (openSquare 0 3).indicator fun x => ω x * p x i :=
    funext (window_mul_eq hω fun x => p x i)
  have hm : AEStronglyMeasurable (fun x => ω x * p x i) (volume.restrict (openSquare 0 3)) :=
    hω.test.contDiff.continuous.aestronglyMeasurable.mul
      (LocalSpace.memLp_coord hp i).aestronglyMeasurable
  have h1 : eLpNorm (fun x => ω x * p x i) 2 volume ≤ ENNReal.ofReal (b * l2 3 p) := by
    rw [e, eLpNorm_indicator_eq_eLpNorm_restrict hS]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := p) (c := b)
      hm (.of_forall fun x => ?_) 2).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (hb x) (PiLp.norm_apply_le (p x) i) (norm_nonneg _) b0
    · rw [ENNReal.ofReal_mul b0, l2, ENNReal.ofReal_toReal hp.eLpNorm_ne_top]
  refine ⟨⟨h1.trans_lt ENNReal.ofReal_lt_top, fun x hx => ?_⟩,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg b0 (l2_nonneg _ _)) h1⟩
  exact (window_mul_eq hω (fun x => p x i) x).trans (indicator_of_notMem hx _)

/-- The sum of the translates of `x_i (G * u)`. -/
theorem per_coord (hσ : 0 < σ) (hK : 0 < K) (i : Fin 2) (hu : IsLocalFun u)
    (hu' : Integrable fun x : Plane => x i * u x) (hu0 : ∫ x, u x = 0)
    {p : Plane → Plane} (h : IsH1 (openSquare 0 3) (pot σ u K) p) {ω : Plane → ℝ}
    (hω : IsWindow ω) (hw : Integrable fun x => ω x * p x i) :
    ∀ᵐ y, per (fun x => x i * conv (gk σ K) u x) y =
      (pot σ (fun x => x i * u x) K y + K ^ 2 * ∫ x : Plane, x i * u x) -
        2 * σ * (pot σ (fun x => ω x * p x i) K y + K ^ 2 * ∫ x, ω x * p x i) := by
  have hm := mass_pos' hσ hK
  have ig := integrable_gk hσ hK
  have iD := integrable_conv (integrable_dk hm i) hu.integrable
  have hP : ∀ x, pot σ u K x = σ⁻¹ * per (conv (yukawa ((K ^ 2)⁻¹ / σ)) u) x := fun x => by
    rw [pot, hu0, mul_zero, sub_zero, ← per_const_mul]
    exact congrArg (per · x) (funext (conv_gk u))
  have g1 := gradient_eq hm hu hP h i
  have g2 : (fun x => ω x * per (conv (dk ((K ^ 2)⁻¹ / σ) i) u) x) =ᵐ[volume]
      fun x => σ * (ω x * p x i) := by
    filter_upwards [g1] with x hx
    by_cases hxS : x ∈ openSquare 0 3
    · rw [hx hxS]; field_simp
    · rw [window_mul_eq hω, window_mul_eq hω fun x => p x i, indicator_of_notMem hxS,
        indicator_of_notMem hxS, mul_zero]
  have g3 : per (conv (dk ((K ^ 2)⁻¹ / σ) i) u) =ᵐ[volume]
      per (fun x => σ * (ω x * p x i)) :=
    (Filter.EventuallyEq.of_eq (funext fun y =>
      (per_window hω (per_add _) y).symm)).trans (per_congr g2)
  have g4 := per_conv_congr ig iD (hw.const_mul σ) g3
  filter_upwards [per_congr (coord_mul_gk hσ hK i hu.integrable hu'), g4,
    per_sub_ae (integrable_conv ig hu') ((integrable_conv ig iD).const_mul 2)] with y h1 h2 h3
  rw [h1, h3, per_const_mul, h2, pot, pot, sub_add_cancel, sub_add_cancel]
  have e : conv (gk σ K) (fun x => σ * (ω x * p x i)) =
      fun x => σ * conv (gk σ K) (fun x => ω x * p x i) x := funext (conv_const_mul _ _ _)
  rw [e, per_const_mul]; ring

/-! ### The bond -/

/-- The function of which the values of the bond are the translates. -/
@[expose] noncomputable def full (σ K : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  f x + (1 - (K ^ 2)⁻¹) * conv (gk σ K) f x

theorem integrable_full (hσ : 0 < σ) (hK : 0 < K) (hu : Integrable u) :
    Integrable (full σ K u) :=
  hu.add ((integrable_conv (integrable_gk hσ hK) hu).const_mul _)

variable {ℓ : ℕ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem bond_fn (hR : IsFreeBond σ K ℓ R) (u : SourceSpace) : ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
    ∀ x, (R x u).fn y = full σ K u.fn (y + latticePoint x) := by
  filter_upwards [ae_all_iff.2 fun x => (ae_restrict_iff' (measurableSet_square 0 _)).1 (hR x u)]
    with y hy hyU x
  exact hy x hyU

theorem square_one_subset (hℓ : 3 ≤ ℓ) {y : Plane} (hy : y ∈ openSquare 0 1) :
    y ∈ openSquare 0 (ℓ : ℝ) := fun i =>
  (hy i).trans_le (by have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
                      linarith)

theorem mean_eq (hσ : 0 < σ) (hK : 0 < K) (hℓ : 3 ≤ ℓ) (hR : IsFreeBond σ K ℓ R)
    (u : SourceSpace) : meanFunctional K R u = u.integral := by
  have hu := (isLocalFun_source u).integrable
  have h1 := hasSum_cells (integrable_full hσ hK hu)
  have e : ∀ x, (R x u).mean = ∫ y in openSquare 0 1, full σ K u.fn (y + latticePoint x) :=
    fun x => setIntegral_congr_ae (measurableSet_square 0 1)
      ((bond_fn hR u).mono fun y hy hy1 => hy (square_one_subset hℓ hy1) x)
  have e2 : ∫ y, full σ K u.fn y = u.integral + (1 - (K ^ 2)⁻¹) * (K ^ 2 * u.integral) := by
    simp only [full]
    rw [integral_add hu ((integrable_conv (integrable_gk hσ hK) hu).const_mul _),
      integral_const_mul, integral_conv (integrable_gk hσ hK) hu, integral_gk hσ hK]
    rfl
  rw [meanFunctional]
  simp only [e]
  rw [h1.tsum_eq, e2]
  field_simp
  ring

theorem moment_eq (hσ : 0 < σ) (hK : 0 < K) (hℓ : 3 ≤ ℓ) (hR : IsFreeBond σ K ℓ R)
    (u : SourceSpace) (i : Fin 2) : momentFunctional K R i u = u.moment i := by
  have hu := (isLocalFun_source u).integrable
  have hu' := (isLocalFun_coord u i).integrable
  obtain ⟨j1, j2⟩ := integrable_coord_gk hσ hK i hu hu'
  have e0 : ∀ y : Plane, y i * full σ K u.fn y =
      y i * u.fn y + (1 - (K ^ 2)⁻¹) * (y i * conv (gk σ K) u.fn y) := fun y => by
    rw [full]; ring
  have h0 : Integrable fun y : Plane => y i * full σ K u.fn y :=
    (hu'.add (j1.const_mul (1 - (K ^ 2)⁻¹))).congr (.of_forall fun y => (e0 y).symm)
  have h1 := hasSum_cells h0
  have hF := integrable_full hσ hK hu
  have e : ∀ x : Fin 2 → ℤ, (x i : ℝ) * (R x u).mean + (R x u).moment i =
      ∫ y in openSquare 0 1, (y + latticePoint x) i * full σ K u.fn (y + latticePoint x) := by
    intro x
    have hb := (bond_fn hR u).mono fun y hy (hy1 : y ∈ openSquare 0 1) =>
      hy (square_one_subset hℓ hy1) x
    have e1 : (R x u).mean = ∫ y in openSquare 0 1, full σ K u.fn (y + latticePoint x) :=
      setIntegral_congr_ae (measurableSet_square 0 1) hb
    have e2 : (R x u).moment i =
        ∫ y in openSquare 0 1, y i * full σ K u.fn (y + latticePoint x) :=
      setIntegral_congr_ae (measurableSet_square 0 1) (hb.mono fun y hy hy1 => by rw [hy hy1])
    have k1 : Integrable (fun y => full σ K u.fn (y + latticePoint x))
        (volume.restrict (openSquare 0 1)) := (hF.comp_add_right _).integrableOn
    have k2 : Integrable (fun y : Plane => y i * full σ K u.fn (y + latticePoint x))
        (volume.restrict (openSquare 0 1)) := by
      refine k1.bdd_mul (c := 1) (Basic.measurable_coord i).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_square 0 1)] with y hy
      exact (abs_coord_le hy i).trans (by norm_num)
    rw [e1, e2, ← integral_const_mul, ← integral_add (k1.const_mul _) k2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [PiLp.add_apply, latticePoint]; ring
  have e2 : ∫ y : Plane, y i * full σ K u.fn y =
      u.moment i + (1 - (K ^ 2)⁻¹) * (K ^ 2 * u.moment i) := by
    simp only [e0]
    rw [integral_add hu' (j1.const_mul _), integral_const_mul, j2]
    rfl
  rw [momentFunctional]
  simp only [e]
  rw [h1.tsum_eq, e2]
  field_simp
  ring

/-! ### The formulas for the sums -/

/-- The operators of `exists_box`. -/
@[expose] def IsBox (ℓ : ℕ) (A : SourceSpace →L[ℝ] LocalSpace ℓ)
    (A₁ : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop :=
  ∀ u : SourceSpace, ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
    HasSum (fun k => u.fn (y + latticePoint k)) ((A u).fn y) ∧
    ∀ i, HasSum (fun k : Fin 2 → ℤ => (k i : ℝ) * u.fn (y + latticePoint k)) ((A₁ i u).fn y)

/-- The operators of `exists_extension`. -/
@[expose] def IsExt (ℓ : ℕ) (B : LocalSpace 3 →L[ℝ] LocalSpace ℓ)
    (B₁ : Fin 2 → LocalSpace 3 →L[ℝ] LocalSpace ℓ) : Prop :=
  ∀ (X : LocalSpace 3) (Q : Plane → ℝ), (∀ y (k : Fin 2 → ℤ), Q (y + latticePoint k) = Q y) →
    (∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = Q x) → ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      (B X).fn y = Q y ∧ ∀ i, (B₁ i X).fn y = y i * Q y

variable {A : SourceSpace →L[ℝ] LocalSpace ℓ} {A₁ : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}
  {B : LocalSpace 3 →L[ℝ] LocalSpace ℓ} {B₁ : Fin 2 → LocalSpace 3 →L[ℝ] LocalSpace ℓ}

theorem fn_one (l : ℝ) : ∀ᵐ y, y ∈ openSquare 0 l → (LocalSpace.one l).fn y = 1 := by
  filter_upwards [fn_ofContDiff (l := l) (f := fun _ => 1) contDiff_const] with y hy hyU
  rw [LocalSpace.one, hy, indicator_of_mem hyU]

theorem sum_formula (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) (hσ : 0 < σ) (hK : 0 < K)
    (hR : IsFreeBond σ K ℓ R) (hA : IsBox ℓ A A₁) (hE : IsExt ℓ B B₁) (u : SourceSpace)
    (hs : Summable fun x => R x u) {X : LocalSpace 3}
    (hX : ∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = pot σ u.fn K x) :
    ∑' x, R x u - (K ^ 2 * u.integral) • LocalSpace.one ℓ =
      A u + (1 - (K ^ 2)⁻¹) • B X - u.integral • LocalSpace.one ℓ := by
  have hu := (isLocalFun_source u).integrable
  have iv := integrable_conv (integrable_gk hσ hK) hu
  have h1 : ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → HasSum (fun x => (R x u).fn y)
      ((A u).fn y + (1 - (K ^ 2)⁻¹) * per (conv (gk σ K) u.fn) y) := by
    filter_upwards [bond_fn hR u, hA u, ae_summable iv] with y q1 q2 q3 hy
    exact hasSum_congr' ((q2 hy).1.add (q3.hasSum.mul_left (1 - (K ^ 2)⁻¹))) (q1 hy)
  have h2 : ∑' x, R x u = A u + (1 - (K ^ 2)⁻¹) • B X +
      ((1 - (K ^ 2)⁻¹) * (K ^ 2 * u.integral)) • LocalSpace.one ℓ := by
    refine data_ext hB hℓ ?_
    filter_upwards [fn_of_hasSum hs.hasSum h1, hE X _ (pot_add σ u.fn K) hX, fn_one (ℓ : ℝ),
      FlowBonds.fn_add (A u + (1 - (K ^ 2)⁻¹) • B X)
        (((1 - (K ^ 2)⁻¹) * (K ^ 2 * u.integral)) • LocalSpace.one ℓ),
      FlowBonds.fn_add (A u) ((1 - (K ^ 2)⁻¹) • B X), FlowBonds.fn_smul (1 - (K ^ 2)⁻¹) (B X),
      FlowBonds.fn_smul ((1 - (K ^ 2)⁻¹) * (K ^ 2 * u.integral)) (LocalSpace.one ℓ)]
      with y q1 q2 q3 q4 q5 q6 q7 hy
    rw [q1 hy, q4, q5, q6, q7, (q2 hy).1, q3 hy, pot, SourceSpace.integral]
    ring
  have h3 : (1 - (K ^ 2)⁻¹) * (K ^ 2 * u.integral) = K ^ 2 * u.integral - u.integral := by
    field_simp
  rw [h2, h3]
  module

theorem first_formula (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) (hσ : 0 < σ) (hK : 0 < K)
    (hR : IsFreeBond σ K ℓ R) (hA : IsBox ℓ A A₁) (hE : IsExt ℓ B B₁) (u : SourceSpace)
    (hu0 : u.integral = 0) (i : Fin 2)
    (hs : Summable fun x : Fin 2 → ℤ => (x i : ℝ) • R x u) {p : Plane → Plane}
    (h : IsH1 (openSquare 0 3) (pot σ u.fn K) p) {ω : Plane → ℝ} (hω : IsWindow ω)
    (hw : Integrable fun x => ω x * p x i) {X X₁ X₂ : LocalSpace 3}
    (hX : ∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = pot σ u.fn K x)
    (hX₁ : ∀ᵐ x, x ∈ openSquare 0 3 → X₁.fn x = pot σ (fun x => x i * u.fn x) K x)
    (hX₂ : ∀ᵐ x, x ∈ openSquare 0 3 → X₂.fn x = pot σ (fun x => ω x * p x i) K x) :
    ∃ c : ℝ, ∑' x : Fin 2 → ℤ, (x i : ℝ) • R x u = A₁ i u +
      (1 - (K ^ 2)⁻¹) • (B X₁ - (2 * σ) • B X₂ - B₁ i X) + c • LocalSpace.one ℓ := by
  have hu := (isLocalFun_source u).integrable
  have hu' := (isLocalFun_coord u i).integrable
  have iv := integrable_conv (integrable_gk hσ hK) hu
  obtain ⟨j1, -⟩ := integrable_coord_gk hσ hK i hu hu'
  set γ := 1 - (K ^ 2)⁻¹ with hγ
  have h1 : ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → HasSum (fun x : Fin 2 → ℤ => ((x i : ℝ) • R x u).fn y)
      ((A₁ i u).fn y + γ * (per (fun x => x i * conv (gk σ K) u.fn x) y -
        y i * per (conv (gk σ K) u.fn) y)) := by
    filter_upwards [bond_fn hR u, hA u, ae_summable iv, ae_summable j1,
      ae_all_iff.2 fun x : Fin 2 → ℤ => FlowBonds.fn_smul (x i : ℝ) (R x u)]
      with y q1 q2 q3 q4 q5 hy
    refine hasSum_congr' (((q2 hy).2 i).add
      ((q4.hasSum.sub (q3.hasSum.mul_left (y i))).mul_left γ)) fun x => ?_
    rw [q5 x, q1 hy x, full]
    simp only [PiLp.add_apply, latticePoint]; ring
  set a := K ^ 2 * ∫ x : Plane, x i * u.fn x with ha
  set b := K ^ 2 * ∫ x, ω x * p x i with hb
  refine ⟨γ * (a - 2 * σ * b), data_ext hB hℓ ?_⟩
  have e : A₁ i u + γ • (B X₁ - (2 * σ) • B X₂ - B₁ i X) + (γ * (a - 2 * σ * b)) •
      LocalSpace.one ℓ = A₁ i u + (γ • B X₁ + ((-(γ * (2 * σ))) • B X₂ + ((-γ) • B₁ i X +
        (γ * (a - 2 * σ * b)) • LocalSpace.one ℓ))) := by module
  rw [e]
  have w0 : ∫ x, u.fn x = 0 := hu0
  filter_upwards [fn_of_hasSum hs.hasSum h1, hE X _ (pot_add σ u.fn K) hX,
    hE X₁ _ (pot_add σ _ K) hX₁, hE X₂ _ (pot_add σ _ K) hX₂, fn_one (ℓ : ℝ),
    per_coord hσ hK i (isLocalFun_source u) hu' w0 h hω hw,
    FlowBonds.fn_add (A₁ i u) (γ • B X₁ + ((-(γ * (2 * σ))) • B X₂ + ((-γ) • B₁ i X +
        (γ * (a - 2 * σ * b)) • LocalSpace.one ℓ))),
    FlowBonds.fn_add (γ • B X₁) ((-(γ * (2 * σ))) • B X₂ + ((-γ) • B₁ i X +
        (γ * (a - 2 * σ * b)) • LocalSpace.one ℓ)),
    FlowBonds.fn_add ((-(γ * (2 * σ))) • B X₂) ((-γ) • B₁ i X +
        (γ * (a - 2 * σ * b)) • LocalSpace.one ℓ),
    FlowBonds.fn_add ((-γ) • B₁ i X) ((γ * (a - 2 * σ * b)) • LocalSpace.one ℓ),
    FlowBonds.fn_smul γ (B X₁), FlowBonds.fn_smul (-(γ * (2 * σ))) (B X₂),
    FlowBonds.fn_smul (-γ) (B₁ i X),
    FlowBonds.fn_smul (γ * (a - 2 * σ * b)) (LocalSpace.one ℓ)]
    with y q1 q2 q3 q4 q5 q6 r1 r2 r3 r4 s1 s2 s3 s4 hy
  have w1 : pot σ u.fn K y = per (conv (gk σ K) u.fn) y := by rw [pot, w0, mul_zero, sub_zero]
  rw [q1 hy, r1, r2, r3, r4, s1, s2, s3, s4, (q2 hy).2 i, (q3 hy).1, (q4 hy).1, q5 hy, q6, w1]
  ring

end PlanarDrift.FreeSum
