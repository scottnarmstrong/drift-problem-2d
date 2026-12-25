module

public import PlanarDrift.Proofs.Bg.CondOp.Operator
public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Proofs.Flow.CouplingB.Source
public import PlanarDrift.Proofs.Flow.CouplingA.Space

/-! For `Flow.FourLong.Stmt` (`u.s7.count`, §7.6): the centred corrections `𝖣'_z` under the
law, and the numbers `𝔼[∫𝖣'_0 x_j ∫𝖣'_z x_k]`. Expectations of functions of two corrections depend
on the difference of the points, and they vanish if the points have distance more than `ℓ` and the
function is linear in one of the corrections. By the symmetries, the sum over `z` is `Z₀ δ_jk`. -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowCoup (exists_integral)

namespace PlanarDrift.CouplingB

/-- What is used about the centred corrections `c b z = 𝖣'_z`, with the bound `a`. -/
structure Centred (ℓ : ℕ) (a : ℝ) (μ : Measure Drift)
    (c : Drift → (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  meas : ∀ z, StronglyMeasurable fun b => c b z
  bound : ∀ b z, ‖c b z‖ ≤ a
  one : ∀ b z, c b z (LocalSpace.one ℓ) = 0
  mean : ∀ z, ∫ b, c b z ∂μ = 0
  shift : ∀ x : Fin 2 → ℤ, μ.map (Drift.shift (latticePoint x)) = μ ∧
    ∀ᵐ b ∂μ, ∀ z, c (Drift.shift (latticePoint x) b) z = c b (z + x)
  indep : ∀ r : Fin 2 → ℤ, (ℓ : ℝ) < ‖r‖ → ∃ U V : Set Plane, IsOpen U ∧ IsOpen V ∧
    ProbabilityTheory.Indep (Drift.sigma U) (Drift.sigma V) μ ∧
    (∀ b, c (Drift.cut U b) 0 = c b 0) ∧ ∀ b, c (Drift.cut V b) r = c b r

theorem centred_of (hMC : Flow.MeanCorrection.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ]
    {Q : ℝ} (hμ : IsDriftLaw μ Q) {ℓ : ℕ} {A : ℝ} {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace}
    (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D) : Centred ℓ (2 * A) μ (centredAt μ D) := by
  obtain ⟨-, h1, h2, h3⟩ := hMC μ Q hμ ℓ A D hℓ hD
  refine ⟨fun z => (h1 z).1.sub stronglyMeasurable_const, fun b z => ((h1 z).2.2.1 b).2.1,
    fun b z => ((h1 z).2.2.1 b).2.2.2, fun z => (h1 z).2.2.2, fun x => ⟨(h2 x).1, ?_⟩,
    fun r hr => ?_⟩
  · filter_upwards [(h2 x).2] with b hb z
    rw [centredAt, hb, centredAt]
  · obtain ⟨U, V, hU, hV, hi, hu, hv⟩ := h3 {0} {r} (by simpa using hr)
    refine ⟨U, V, hU, hV, hi, fun b => ?_, fun b => ?_⟩
    · rw [centredAt, hu 0 rfl, centredAt]
    · rw [centredAt, hv r rfl, centredAt]

variable {ℓ : ℕ} {a : ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ]
  {c : Drift → (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace}

/-- A function of two operators which is a linear function of the second one, through its value at
one datum. -/
@[expose] def IsLinearIn (G : (LocalSpace ℓ →L[ℝ] SourceSpace) → ℝ) : Prop :=
  ∃ (φ : SourceSpace →L[ℝ] ℝ) (v : LocalSpace ℓ), ∀ B, G B = φ (B v)

omit [IsProbabilityMeasure μ] in
theorem Centred.strong (hc : Centred ℓ a μ c) {G : (LocalSpace ℓ →L[ℝ] SourceSpace) ×
    (LocalSpace ℓ →L[ℝ] SourceSpace) → ℝ} (hG : Continuous G) (y z : Fin 2 → ℤ) :
    StronglyMeasurable fun b => G (c b y, c b z) :=
  hG.comp_stronglyMeasurable ((hc.meas y).prodMk (hc.meas z))

theorem Centred.integral_linear (hc : Centred ℓ a μ c)
    {G : (LocalSpace ℓ →L[ℝ] SourceSpace) → ℝ} (hG : IsLinearIn G) (z : Fin 2 → ℤ) :
    ∫ b, G (c b z) ∂μ = 0 := by
  obtain ⟨φ, v, h⟩ := hG
  have hi : Integrable (fun b => c b z) μ :=
    Integrable.of_bound (hc.meas z).aestronglyMeasurable a (.of_forall fun b => hc.bound b z)
  simp only [h]
  rw [φ.integral_comp_comm (hi.apply_continuousLinearMap v),
    ← ContinuousLinearMap.integral_apply hi, hc.mean z]
  simp

omit [IsProbabilityMeasure μ] in
theorem Centred.integral_shift (hc : Centred ℓ a μ c) {G : (LocalSpace ℓ →L[ℝ] SourceSpace) ×
    (LocalSpace ℓ →L[ℝ] SourceSpace) → ℝ} (hG : Continuous G) (s w : Fin 2 → ℤ) :
    ∫ b, G (c b s, c b (s + w)) ∂μ = ∫ b, G (c b 0, c b w) ∂μ := by
  obtain ⟨h1, h2⟩ := hc.shift s
  have h3 := integral_map (μ := μ) (Drift.continuous_shift (latticePoint s)).measurable.aemeasurable
    (f := fun b => G (c b 0, c b w)) (hc.strong hG 0 w).aestronglyMeasurable
  rw [h1] at h3
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [h2] with b hb
  rw [hb, hb, zero_add, add_comm]

/-- Two corrections at a distance larger than `ℓ`. -/
theorem Centred.integral_far (hc : Centred ℓ a μ c) {G : (LocalSpace ℓ →L[ℝ] SourceSpace) ×
    (LocalSpace ℓ →L[ℝ] SourceSpace) → ℝ} (hG : Continuous G)
    (hl : ∀ A, IsLinearIn fun B => G (A, B)) {M : ℝ}
    (hM : ∀ A B, ‖A‖ ≤ a → ‖B‖ ≤ a → |G (A, B)| ≤ M) {r : Fin 2 → ℤ} (hr : (ℓ : ℝ) < ‖r‖) :
    ∫ b, G (c b 0, c b r) ∂μ = 0 := by
  obtain ⟨U, V, hU, hV, hi, h0, h1⟩ := hc.indep r hr
  have hu : Measurable (Drift.cut U) := (Drift.continuous_cut hU.measurableSet).measurable
  have hv : Measurable (Drift.cut V) := (Drift.continuous_cut hV.measurableSet).measurable
  have hs : StronglyMeasurable fun q : Drift × Drift => G (c q.1 0, c q.2 r) :=
    hG.comp_stronglyMeasurable (((hc.meas 0).comp_measurable measurable_fst).prodMk
      ((hc.meas r).comp_measurable measurable_snd))
  have h := (Bg.IndepCopy.proof Drift Drift Drift ℝ μ (Drift.cut U) (Drift.cut V)
    (fun q => G (c q.1 0, c q.2 r)) hu hv
    (ProbabilityTheory.IndepFun_iff_Indep _ _ _ |>.2 hi) ?_ hs).2
  · simp only [h0, h1] at h
    rw [h]
    simp only [hc.integral_linear (hl _) r, integral_zero]
  · simp only [h0, h1]
    exact Integrable.of_bound (hc.strong hG 0 r).aestronglyMeasurable M
      (.of_forall fun b => hM _ _ (hc.bound _ _) (hc.bound _ _))

/-! ### The numbers `𝔼[∫𝖣'_0 x_j ∫𝖣'_z x_k]` -/

/-- The number `𝔼[∫𝖣'_0 x_j ∫𝖣'_z x_k]`. -/
@[expose] noncomputable def pairMoment (μ : Measure Drift)
    (c : Drift → (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (j k : Fin 2) (z : Fin 2 → ℤ) : ℝ :=
  ∫ b, (c b 0 (LocalSpace.coord ℓ j)).integral * (c b z (LocalSpace.coord ℓ k)).integral ∂μ

theorem isLinearIn_moment {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral) (v : LocalSpace ℓ)
    (t : ℝ) : IsLinearIn fun B : LocalSpace ℓ →L[ℝ] SourceSpace => t * (B v).integral :=
  ⟨t • I, v, fun B => by rw [smul_apply, hI, smul_eq_mul]⟩

theorem Centred.pairMoment_far (hc : Centred ℓ a μ c) (j k : Fin 2) {z : Fin 2 → ℤ}
    (hz : (ℓ : ℝ) < ‖z‖) : pairMoment μ c j k z = 0 := by
  obtain ⟨I, hI⟩ := exists_integral
  refine hc.integral_far (G := fun q => (q.1 (LocalSpace.coord ℓ j)).integral *
    (q.2 (LocalSpace.coord ℓ k)).integral) ?_
    (fun A => isLinearIn_moment hI (LocalSpace.coord ℓ k) (A (LocalSpace.coord ℓ j)).integral)
    (M := (‖I‖ * (a * ‖LocalSpace.coord ℓ j‖)) * (‖I‖ * (a * ‖LocalSpace.coord ℓ k‖))) ?_ hz
  · simp only [← hI]; fun_prop
  · intro A B hA hB
    have key : ∀ {T : LocalSpace ℓ →L[ℝ] SourceSpace} (v : LocalSpace ℓ), ‖T‖ ≤ a →
        |(T v).integral| ≤ ‖I‖ * (a * ‖v‖) := fun v hT => by
      rw [← hI, ← Real.norm_eq_abs]
      exact (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ hT v) (norm_nonneg I))
    rw [abs_mul]
    exact mul_le_mul (key _ hA) (key _ hB) (abs_nonneg _) ((abs_nonneg _).trans (key _ hA))

theorem finite_box (N : ℝ) : {z : Fin 2 → ℤ | ‖z‖ ≤ N}.Finite := by
  have : {z : Fin 2 → ℤ | ‖z‖ ≤ N} = Metric.closedBall 0 N := by ext z; simp
  rw [this]
  exact (isCompact_closedBall _ _).finite_of_discrete

theorem Centred.finite_support (hc : Centred ℓ a μ c) (j k : Fin 2) :
    (Function.support (pairMoment μ c j k)).Finite :=
  (finite_box ℓ).subset fun z hz => by
    by_contra h
    exact hz (hc.pairMoment_far j k (not_le.1 h))

/-- A symmetry of the square which maps coordinates to coordinates, up to signs, acts on the
numbers. -/
theorem pairMoment_symm {Q : ℝ} (hμ : IsDriftLaw μ Q) {A : ℝ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (hD : IsCorrection ℓ A D)
    {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : O '' openSquare 0 2 = openSquare 0 2)
    (hU : ∀ v, O v ∈ openSquare 0 (ℓ : ℝ) ↔ v ∈ openSquare 0 (ℓ : ℝ)) (e : (Fin 2 → ℤ) → Fin 2 → ℤ)
    (he : ∀ z, O (latticePoint z) = latticePoint (e z)) {j k j' k' : Fin 2} {s t : ℝ}
    (hs : s * s = 1) (ht : t * t = 1) (hj : ∀ v, O v j' = s * v j) (hk : ∀ v, O v k' = t * v k)
    (z : Fin 2 → ℤ) :
    pairMoment μ (centredAt μ D) j k z = s * t * pairMoment μ (centredAt μ D) j' k' (e z) := by
  have hint : Integrable D μ :=
    Integrable.of_bound hD.measurable.aestronglyMeasurable A (.of_forall hD.norm_le)
  have hcm := (Drift.continuous_conj O).measurable
  obtain ⟨I, hI⟩ := exists_integral
  -- one correction
  have key : ∀ {j j' : Fin 2} {s : ℝ}, s * s = 1 → (∀ v, O v j' = s * v j) → ∀ z b,
      (correctionAt D (Drift.conj O b) z (LocalSpace.coord ℓ j)).integral =
        s * (correctionAt D b (e z) (LocalSpace.coord ℓ j')).integral := by
    intro j j' s hs hj z b
    rw [correctionAt, shift_conj, he, integral_of_commutes (hD.symm O hO _)
      (fn_coord_comp hj hs hU), map_smul, ← hI, map_smul, hI, smul_eq_mul, correctionAt]
  have he0 : e 0 = 0 := by
    have h1 := he 0
    have h2 : latticePoint (0 : Fin 2 → ℤ) = 0 := by ext i; simp [latticePoint]
    rw [h2, map_zero, ← h2] at h1
    funext i
    have := congrArg (fun v : Plane => v i) h1
    simp only [latticePoint] at this
    exact_mod_cast this.symm
  have hs0 : ∀ b, Drift.shift (latticePoint (0 : Fin 2 → ℤ)) b = b := fun b => by
    refine Drift.ext_ae ?_
    filter_upwards [Drift.shift_ae_eq b (latticePoint (0 : Fin 2 → ℤ))] with x hx
    rw [hx]
    congr 1
    ext i; simp [latticePoint]
  have hmean : ∀ {j j' : Fin 2} {s : ℝ}, s * s = 1 → (∀ v, O v j' = s * v j) →
      ((∫ d, D d ∂μ) (LocalSpace.coord ℓ j)).integral =
        s * ((∫ d, D d ∂μ) (LocalSpace.coord ℓ j')).integral := by
    intro j j' s hs hj
    have h1 : ∀ i, ((∫ d, D d ∂μ) (LocalSpace.coord ℓ i)).integral =
        ∫ d, (correctionAt D d 0 (LocalSpace.coord ℓ i)).integral ∂μ := fun i => by
      simp only [correctionAt, hs0]
      rw [← hI, ContinuousLinearMap.integral_apply hint,
        ← I.integral_comp_comm (hint.apply_continuousLinearMap _)]
      simp only [hI]
    have hsm : StronglyMeasurable fun d =>
        (correctionAt D d 0 (LocalSpace.coord ℓ j)).integral := by
      simp only [correctionAt, hs0, ← hI]
      exact (I.continuous.comp ((ContinuousLinearMap.apply ℝ SourceSpace
        (LocalSpace.coord ℓ j)).continuous)).comp_stronglyMeasurable hD.measurable
    have h2 := integral_map (μ := μ) hcm.aemeasurable (f := fun d =>
        (correctionAt D d 0 (LocalSpace.coord ℓ j)).integral) hsm.aestronglyMeasurable
    rw [hμ.isotropic O hO] at h2
    rw [h1, h1, h2, ← integral_const_mul]
    simp only [key hs hj, he0]
  have key' : ∀ {j j' : Fin 2} {s : ℝ}, s * s = 1 → (∀ v, O v j' = s * v j) → ∀ z b,
      (centredAt μ D (Drift.conj O b) z (LocalSpace.coord ℓ j)).integral =
        s * (centredAt μ D b (e z) (LocalSpace.coord ℓ j')).integral := by
    intro j j' s hs hj z b
    simp only [centredAt, sub_apply]
    simp only [← hI, map_sub]
    simp only [hI]
    rw [key hs hj, hmean hs hj]
    ring
  have hsm : ∀ (z : Fin 2 → ℤ) (i : Fin 2), StronglyMeasurable fun b =>
      (centredAt μ D b z (LocalSpace.coord ℓ i)).integral := fun z i => by
    simp only [← hI]
    exact (I.continuous.comp ((ContinuousLinearMap.apply ℝ SourceSpace
      (LocalSpace.coord ℓ i)).continuous)).comp_stronglyMeasurable
      ((hD.measurable.comp_measurable (Drift.continuous_shift _).measurable).sub
        stronglyMeasurable_const)
  have h2 := integral_map (μ := μ) hcm.aemeasurable (f := fun b =>
      (centredAt μ D b 0 (LocalSpace.coord ℓ j)).integral *
        (centredAt μ D b z (LocalSpace.coord ℓ k)).integral)
      ((hsm 0 j).mul (hsm z k)).aestronglyMeasurable
  rw [hμ.isotropic O hO] at h2
  rw [pairMoment, h2, pairMoment, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only
  rw [key' hs hj, key' ht hk, he0]
  ring

/-- `∑_z 𝔼[∫𝖣'_0 x_j ∫𝖣'_z x_k] = Z₀ δ_jk`. -/
theorem sum_pairMoment {Q : ℝ} (hμ : IsDriftLaw μ Q) {A : ℝ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (hD : IsCorrection ℓ A D) (j k : Fin 2) :
    ∑' z, pairMoment μ (centredAt μ D) j k z = if j = k then leadingStrength μ D else 0 := by
  have h00 : ∑' z, pairMoment μ (centredAt μ D) 0 0 z = leadingStrength μ D := rfl
  obtain ⟨O, hO, -, hOs⟩ := CovFields.exists_reflection
  obtain ⟨X, hX, -, hXs⟩ := CovFields.exists_exchange
  have hOU : ∀ v, O v ∈ openSquare 0 (ℓ : ℝ) ↔ v ∈ openSquare 0 (ℓ : ℝ) := fun v => by
    simp [openSquare, Fin.forall_fin_two, hO]
  have hXU : ∀ v, X v ∈ openSquare 0 (ℓ : ℝ) ↔ v ∈ openSquare 0 (ℓ : ℝ) := fun v => by
    simp [openSquare, Fin.forall_fin_two, hX, and_comm]
  let eO : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    ⟨fun z => ![-z 0, z 1], fun z => ![-z 0, z 1], fun z => by ext i; fin_cases i <;> simp,
      fun z => by ext i; fin_cases i <;> simp⟩
  let eX : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    ⟨fun z => ![z 1, z 0], fun z => ![z 1, z 0], fun z => by ext i; fin_cases i <;> simp,
      fun z => by ext i; fin_cases i <;> simp⟩
  have heO : ∀ z, O (latticePoint z) = latticePoint (eO z) := fun z => by
    ext i; fin_cases i <;> simp [hO, latticePoint, eO]
  have heX : ∀ z, X (latticePoint z) = latticePoint (eX z) := fun z => by
    ext i; fin_cases i <;> simp [hX, latticePoint, eX]
  have o1 : (-1 : ℝ) * -1 = 1 := by norm_num
  have h01 : ∑' z, pairMoment μ (centredAt μ D) 0 1 z = 0 := by
    have h : ∑' z, pairMoment μ (centredAt μ D) 0 1 z =
        ∑' z, -pairMoment μ (centredAt μ D) 0 1 (eO z) := tsum_congr fun z => by
      rw [pairMoment_symm hμ hD hOs hOU eO heO (j := 0) (k := 1) (j' := 0) (k' := 1) o1
        (one_mul 1) (fun v => by simp [hO]) (fun v => by simp [hO]) z]
      ring
    rw [tsum_neg, eO.tsum_eq (pairMoment μ (centredAt μ D) 0 1)] at h
    linarith
  have h10 : ∑' z, pairMoment μ (centredAt μ D) 1 0 z = 0 := by
    have h : ∑' z, pairMoment μ (centredAt μ D) 1 0 z =
        ∑' z, -pairMoment μ (centredAt μ D) 1 0 (eO z) := tsum_congr fun z => by
      rw [pairMoment_symm hμ hD hOs hOU eO heO (j := 1) (k := 0) (j' := 1) (k' := 0) (one_mul 1)
        o1 (fun v => by simp [hO]) (fun v => by simp [hO]) z]
      ring
    rw [tsum_neg, eO.tsum_eq (pairMoment μ (centredAt μ D) 1 0)] at h
    linarith
  have h11 : ∑' z, pairMoment μ (centredAt μ D) 1 1 z = leadingStrength μ D := by
    rw [← h00, ← eX.tsum_eq (pairMoment μ (centredAt μ D) 0 0)]
    refine tsum_congr fun z => ?_
    rw [pairMoment_symm hμ hD hXs hXU eX heX (j := 1) (k := 1) (j' := 0) (k' := 0) (one_mul 1)
        (one_mul 1) (fun v => by simp [hX]) (fun v => by simp [hX]) z]
    ring
  fin_cases j <;> fin_cases k
  · exact h00
  · exact h01
  · exact h10
  · exact h11

end PlanarDrift.CouplingB
