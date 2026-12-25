module

public import PlanarDrift.Proofs.Flow.CouplingA.Chain
public import PlanarDrift.Proofs.Flow.Bonds.Osc

/-! Expectations of products of two chains (§7.5): they are bounded, linear in
each functional, datum and bond, and invariant under translations; they vanish if the two
corrections of a pair are independent; and the covariance of two chains is a difference of two of
them. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le_norm)

namespace PlanarDrift.FlowCoup

variable {ℓ : ℕ} {m m' : ℕ}

/-- The facts on the centred corrections which are used here, from `Flow.MeanCorrection.Stmt`. -/
structure IsCor (μ : Measure Drift) (ℓ : ℕ) (A : ℝ) (D : Drift → Op ℓ) : Prop where
  nonneg : 0 ≤ A
  meas : ∀ z, StronglyMeasurable fun b => centredAt μ D b z
  bound : ∀ b z, ‖centredAt μ D b z‖ ≤ 2 * A ∧ centredAt μ D b z (LocalSpace.one ℓ) = 0
  mean : ∀ z, ∫ b, centredAt μ D b z ∂μ = 0
  shift : ∀ x : Fin 2 → ℤ, μ.map (Drift.shift (latticePoint x)) = μ ∧
    ∀ᵐ b ∂μ, ∀ z, centredAt μ D (Drift.shift (latticePoint x) b) z = centredAt μ D b (z + x)
  indep : ∀ x y : Fin 2 → ℤ, (ℓ : ℝ) < ‖x - y‖ → ∃ U V : Set Plane, IsOpen U ∧ IsOpen V ∧
    Indep (Drift.sigma U) (Drift.sigma V) μ ∧
    (∀ b, centredAt μ D (Drift.cut U b) x = centredAt μ D b x) ∧
    ∀ b, centredAt μ D (Drift.cut V b) y = centredAt μ D b y

theorem isCor_of (H : Flow.MeanCorrection.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ]
    {Q : ℝ} (hμ : IsDriftLaw μ Q) {A : ℝ} {D : Drift → Op ℓ} (hℓ : 1 ≤ ℓ)
    (hD : IsCorrection ℓ A D) : IsCor μ ℓ A D := by
  obtain ⟨-, h2, h3, h4⟩ := H μ Q hμ ℓ A D hℓ hD
  refine ⟨(norm_nonneg _).trans (hD.norm_le 0), fun z => (h2 z).1.sub stronglyMeasurable_const,
    fun b z => ⟨((h2 z).2.2.1 b).2.1, ((h2 z).2.2.1 b).2.2.2⟩, fun z => (h2 z).2.2.2,
    fun x => ⟨(h3 x).1, ?_⟩, fun x y hxy => ?_⟩
  · filter_upwards [(h3 x).2] with b hb z
    rw [centredAt, hb z, centredAt]
  · obtain ⟨U, V, hU, hV, hi, h5, h6⟩ := h4 {x} {y} (by rintro _ rfl _ rfl; exact hxy)
    exact ⟨U, V, hU, hV, hi, fun b => by rw [centredAt, h5 x rfl, centredAt],
      fun b => by rw [centredAt, h6 y rfl, centredAt]⟩

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {A : ℝ} {D : Drift → Op ℓ}
  {c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool} {k : Cfg ℓ m m'} {z : Fin (m + 1) → Fin 2 → ℤ}
  {z' : Fin (m' + 1) → Fin 2 → ℤ}

omit [IsProbabilityMeasure μ] in
theorem ops_meas (hc : IsCor μ ℓ A D) (s : Fin (m + 1) ⊕ Fin (m' + 1)) :
    StronglyMeasurable fun q : Drift × Drift => ops μ D c z z' q s := by
  unfold ops
  by_cases h : c s
  · simp only [h, ite_true]
    exact (hc.meas _).comp_measurable measurable_snd
  · simp only [h]
    exact (hc.meas _).comp_measurable measurable_fst

omit [IsProbabilityMeasure μ] in
theorem ops_bound (hc : IsCor μ ℓ A D) (q : Drift × Drift) (s : Fin (m + 1) ⊕ Fin (m' + 1)) :
    ‖ops μ D c z z' q s‖ ≤ 2 * A ∧ ops μ D c z z' q s (LocalSpace.one ℓ) = 0 :=
  hc.bound _ _

theorem exists_bound (H : Flow.ChainBound.Stmt) (hA : 0 ≤ A) (k : Cfg ℓ m m')
    (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ) : ∃ B : ℝ,
    ∀ D : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ, (∀ j, ‖D j‖ ≤ A ∧ D j (LocalSpace.one ℓ) = 0) →
      ‖val k z z' D‖ ≤ B := by
  refine ⟨_, fun D hD => (Real.norm_eq_abs _).trans_le (abs_val_le H hA hD k z z'
    (fun j => ‖k.β j (z j.castSucc - z j.succ)‖) (fun j => ‖k.β' j (z' j.castSucc - z' j.succ)‖)
    (fun j u => (osc_le_norm _).trans (ContinuousLinearMap.le_opNorm _ _)) (fun _ => norm_nonneg _)
    (fun j u => (osc_le_norm _).trans (ContinuousLinearMap.le_opNorm _ _)) (fun _ => norm_nonneg _)
    le_rfl le_rfl le_rfl le_rfl)⟩

theorem integrable_val (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) :
    Integrable (fun q => val k z z' (ops μ D c z z' q)) (μ.prod μ) := by
  obtain ⟨B, hB⟩ := exists_bound H (mul_nonneg zero_le_two hc.nonneg) k z z'
  exact Integrable.of_bound (val_stronglyMeasurable k z z' (ops_meas hc)).aestronglyMeasurable B
    (.of_forall fun q => hB _ (ops_bound hc q))

/-- `pairE` is the iterated integral of the definition of `pairingTerm`. -/
theorem pairE_eq (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) : pairE μ D c k z z' =
    ∫ b, ∫ b', k.ν (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) k.β z k.h) *
      k.ν' (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) k.β' z' k.h') ∂μ ∂μ :=
  integral_prod _ (integrable_val H hc)

theorem abs_pairE_le (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (w : Fin m → ℝ)
    (w' : Fin m' → ℝ)
    (hw : ∀ j u, (k.β j (z j.castSucc - z j.succ) u).osc ≤ w j * ‖u‖) (hw0 : ∀ j, 0 ≤ w j)
    (hw' : ∀ j u, (k.β' j (z' j.castSucc - z' j.succ) u).osc ≤ w' j * ‖u‖) (hw0' : ∀ j, 0 ≤ w' j)
    {N O N' O' : ℝ} (hN : ‖k.ν‖ ≤ N) (hO : k.h.osc ≤ O) (hN' : ‖k.ν'‖ ≤ N') (hO' : k.h'.osc ≤ O') :
    |pairE μ D c k z z'| ≤
      (2 * A) ^ (m + m' + 2) * ((∏ j, w j) * ∏ j, w' j) * (N * O * N' * O') := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.prod μ) (.of_forall fun q =>
    (Real.norm_eq_abs _).trans_le (abs_val_le H (mul_nonneg zero_le_two hc.nonneg)
      (ops_bound (c := c) (z := z) (z' := z') hc q) k z z' w w' hw hw0 hw' hw0' hN hO hN' hO'))
  simpa [pairE] using h

/-! ### Linearity -/

theorem pairE_sub (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) {k₁ k₂ : Cfg ℓ m m'}
    (h : ∀ E, val k z z' E = val k₁ z z' E - val k₂ z z' E) :
    pairE μ D c k z z' = pairE μ D c k₁ z z' - pairE μ D c k₂ z z' := by
  unfold pairE
  rw [← integral_sub (integrable_val H hc) (integrable_val H hc)]
  exact integral_congr_ae (.of_forall fun q => h _)

omit [IsProbabilityMeasure μ] in
theorem pairE_mul {k₁ : Cfg ℓ m m'} {a : ℝ} (h : ∀ E, val k z z' E = a * val k₁ z z' E) :
    pairE μ D c k z z' = a * pairE μ D c k₁ z z' := by
  unfold pairE
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => h _)

/-! ### Translations -/

theorem pairE_shift (hc : IsCor μ ℓ A D) (x : Fin 2 → ℤ) :
    pairE μ D c k (fun i => z i + x) (fun i => z' i + x) = pairE μ D c k z z' := by
  set f := Drift.shift (latticePoint x) with hf
  have hm : Measurable f := (Drift.continuous_shift _).measurable
  have h1 : MeasurePreserving f μ μ := ⟨hm, (hc.shift x).1⟩
  have h2 : MeasurePreserving (Prod.map f f) (μ.prod μ) (μ.prod μ) := h1.prod h1
  have h3 : ∀ᵐ q ∂(μ.prod μ), ∀ z, centredAt μ D (f q.1) z = centredAt μ D q.1 (z + x) :=
    Measure.quasiMeasurePreserving_fst.ae (hc.shift x).2
  have h4 : ∀ᵐ q ∂(μ.prod μ), ∀ z, centredAt μ D (f q.2) z = centredAt μ D q.2 (z + x) :=
    Measure.quasiMeasurePreserving_snd.ae (hc.shift x).2
  have h5 : StronglyMeasurable fun q => val k z z' (ops μ D c z z' q) :=
    val_stronglyMeasurable k z z' (ops_meas hc)
  unfold pairE
  conv_rhs => rw [← h2.map_eq, integral_map h2.measurable.aemeasurable h5.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h3, h4] with q h3 h4
  have h6 : ops μ D c (fun i => z i + x) (fun i => z' i + x) q =
      ops μ D c z z' (Prod.map f f q) := by
    funext s
    have h7 : Sum.elim (fun i => z i + x) (fun i => z' i + x) s = Sum.elim z z' s + x := by
      rcases s with i | i <;> rfl
    unfold ops
    rw [h7]
    by_cases h : c s
    · simp only [h, ite_true, Prod.map_snd, h4]
    · simp only [h, Prod.map_fst]
      exact (h3 _).symm
  rw [h6]
  simp only [val, add_sub_add_right_eq_sub]

/-! ### Independence -/

/-- Two independent centred corrections in a product of two chains. -/
theorem integral_val_eq_zero (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D)
    (E : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ) (hE : ∀ j, ‖E j‖ ≤ 2 * A ∧ E j (LocalSpace.one ℓ) = 0)
    {s t : Fin (m + 1) ⊕ Fin (m' + 1)} (hst : s ≠ t) {x y : Fin 2 → ℤ} (hxy : (ℓ : ℝ) < ‖x - y‖) :
    ∫ b, val k z z' (update (update E s (centredAt μ D b x)) t (centredAt μ D b y)) ∂μ = 0 := by
  obtain ⟨U, V, hU, hV, hi, h1, h2⟩ := hc.indep x y hxy
  have hA := mul_nonneg zero_le_two hc.nonneg
  obtain ⟨B, hB⟩ := exists_bound H hA k z z'
  set G : Drift × Drift → ℝ := fun q =>
    val k z z' (update (update E s (centredAt μ D q.2 x)) t (centredAt μ D q.1 y)) with hG
  have hGm : StronglyMeasurable G := by
    refine val_stronglyMeasurable k z z' fun r => ?_
    by_cases hr : r = t
    · subst hr
      simp only [update_self]
      exact (hc.meas _).comp_measurable measurable_fst
    · simp only [update_of_ne hr]
      by_cases hr : r = s
      · subst hr
        simp only [update_self]
        exact (hc.meas _).comp_measurable measurable_snd
      · simpa only [update_of_ne hr] using stronglyMeasurable_const
  have hGb : ∀ q, ‖G q‖ ≤ B := fun q => by
    refine hB _ fun r => ?_
    by_cases hr : r = t
    · subst hr
      simpa only [update_self] using hc.bound _ _
    · simp only [update_of_ne hr]
      by_cases hr : r = s
      · subst hr
        simpa only [update_self] using hc.bound _ _
      · simpa only [update_of_ne hr] using hE r
  have mU := (Drift.continuous_cut hU.measurableSet).measurable
  have mV := (Drift.continuous_cut hV.measurableSet).measurable
  have hind : IndepFun (Drift.cut V) (Drift.cut U) μ := hi.symm
  have key := (Bg.IndepCopy.proof Drift Drift Drift ℝ μ (Drift.cut V) (Drift.cut U) G mV mU hind
    (Integrable.of_bound (hGm.comp_measurable (mV.prodMk mU)).aestronglyMeasurable B
      (.of_forall fun b => hGb _)) hGm).2
  simp only [hG, h1, h2] at key
  rw [key]
  refine integral_eq_zero_of_ae (.of_forall fun b => ?_)
  obtain ⟨Φ, hΦ⟩ := val_slot k z z' (update E t (centredAt μ D b y)) s
  have h3 : ∀ b', val k z z' (update (update E s (centredAt μ D b' x)) t (centredAt μ D b y)) =
      Φ (centredAt μ D b' x) := fun b' => by rw [update_comm hst, hΦ]
  have h4 : Integrable (fun b' => centredAt μ D b' x) μ :=
    Integrable.of_bound (hc.meas x).aestronglyMeasurable _ (.of_forall fun b' => (hc.bound b' x).1)
  simp only [h3, Pi.zero_apply]
  rw [ContinuousLinearMap.integral_comp_comm Φ h4, hc.mean x, map_zero]

/-- The expectation for a pairing vanishes if the two points of a pair are at a distance. -/
theorem pairE_eq_zero (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D)
    {s t : Fin (m + 1) ⊕ Fin (m' + 1)} (hst : s ≠ t) (hcst : c s = c t)
    (hr : ∀ r, c r = c s → r = s ∨ r = t)
    (hd : (ℓ : ℝ) < ‖Sum.elim z z' s - Sum.elim z z' t‖) : pairE μ D c k z z' = 0 := by
  have key (e : Drift) : ∫ b, val k z z' (update (update (fun r => centredAt μ D e
      (Sum.elim z z' r)) s (centredAt μ D b (Sum.elim z z' s))) t
      (centredAt μ D b (Sum.elim z z' t))) ∂μ = 0 :=
    integral_val_eq_zero H hc _ (fun r => hc.bound _ _) hst hd
  have hi := integrable_val (c := c) (k := k) (z := z) (z' := z') H hc
  unfold pairE
  by_cases h : c s
  · rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae (.of_forall fun e => ?_)
    refine (integral_congr_ae (.of_forall fun b => ?_)).trans (key e)
    refine congrArg (val k z z') (funext fun r => ?_)
    by_cases h1 : r = t
    · subst h1
      simp [ops, ← hcst, h]
    by_cases h2 : r = s
    · subst h2
      simp [ops, h, update_of_ne h1]
    have h3 : ¬c r := fun h3 => by
      rcases hr r (h3.trans h.symm) with h4 | h4
      exacts [h2 h4, h1 h4]
    simp [ops, h3, update_of_ne h1, update_of_ne h2]
  · rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (.of_forall fun e => ?_)
    refine (integral_congr_ae (.of_forall fun b => ?_)).trans (key e)
    refine congrArg (val k z z') (funext fun r => ?_)
    have h' : c s = false := by simpa using h
    by_cases h1 : r = t
    · subst h1
      simp [ops, ← hcst, h']
    by_cases h2 : r = s
    · subst h2
      simp [ops, h', update_of_ne h1]
    have h3 : c r = true := by
      by_contra h3
      have h3 : c r = false := by simpa using h3
      rcases hr r (h3.trans h'.symm) with h4 | h4
      exacts [h2 h4, h1 h4]
    simp [ops, h3, update_of_ne h1, update_of_ne h2]

/-! ### The covariance -/

/-- The letters `AA|BB`: the two chains are independent. -/
def sep : Fin (m + 1) ⊕ Fin (m' + 1) → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The covariance of the values of two chains. -/
noncomputable def covE (μ : Measure Drift) (D : Drift → Op ℓ) (k : Cfg ℓ m m')
    (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ) : ℝ :=
  cov[fun b => k.ν (chainAt (fun _ => centredAt μ D b) k.β z k.h),
    fun b => k.ν' (chainAt (fun _ => centredAt μ D b) k.β' z' k.h'); μ]

theorem chain_memLp (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (ν : SourceSpace →L[ℝ] ℝ)
    (β : Fin m → Bond ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) (h : LocalSpace ℓ) (p : ℝ≥0∞) :
    MemLp (fun b => ν (chainAt (fun _ => centredAt μ D b) β z h)) p μ := by
  have h1 := chain_stronglyMeasurable m (fun b j => centredAt μ D b (z j))
    (fun j => β j (z j.castSucc - z j.succ)) fun j => hc.meas (z j)
  refine MemLp.of_bound (ν.continuous.comp_stronglyMeasurable
    (apply_stronglyMeasurable h1 h)).aestronglyMeasurable (‖ν‖ * _) (.of_forall fun b =>
      (ν.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_chain_le H
        (mul_nonneg zero_le_two hc.nonneg) (fun j => hc.bound b (z j)) β z
        (fun j => ‖β j (z j.castSucc - z j.succ)‖) (fun j u => (osc_le_norm _).trans
          (ContinuousLinearMap.le_opNorm _ _)) (fun _ => norm_nonneg _) h) (norm_nonneg _)))

theorem covE_eq (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) :
    covE μ D k z z' = pairE μ D (fun _ => false) k z z' - pairE μ D sep k z z' := by
  have h1 := chain_memLp H hc k.ν k.β z k.h 2
  have h2 := chain_memLp H hc k.ν' k.β' z' k.h' 2
  rw [covE, covariance_eq_sub h1 h2]
  congr 1
  · rw [pairE, integral_prod _ (integrable_val H hc)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    have h3 : ∀ b', val k z z' (ops μ D (fun _ => false) z z' (b, b')) =
      k.ν (chainAt (fun _ => centredAt μ D b) k.β z k.h) *
        k.ν' (chainAt (fun _ => centredAt μ D b) k.β' z' k.h') := fun b' => rfl
    simp only [h3, integral_const, probReal_univ, one_smul, Pi.mul_apply]
  · exact (integral_prod_mul (μ := μ) (ν := μ)
      (fun b => k.ν (chainAt (fun _ => centredAt μ D b) k.β z k.h))
      (fun b => k.ν' (chainAt (fun _ => centredAt μ D b) k.β' z' k.h'))).symm

end

end PlanarDrift.FlowCoup
