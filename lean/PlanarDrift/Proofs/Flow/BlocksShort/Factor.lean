module

public import PlanarDrift.Proofs.Flow.BlocksShort.Block
public import PlanarDrift.Proofs.Flow.SixBlocks.Summable
public import Mathlib.Probability.Independence.Integration

/-! For `Flow.BlocksShort.Stmt`, §7.6: for the consecutive divisions `AABBB`, `AAABB` and
`AABBCC` the expectation `𝔼'` of a chain is the product of the expectations of its blocks, with the
long bonds between them. -/

public section

open MeasureTheory ProbabilityTheory Set PlanarDrift.FlowDiff

namespace PlanarDrift.FlowBlocks

section indep

variable {ℓ : ℕ} {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- The expectation of the composition of two independent bounded operators. -/
theorem integral_comp_indep {U : Ω → S} {V : Ω → S'} (hU : Measurable U) (hV : Measurable V)
    (hi : IndepFun U V ν) {X : S → Oper ℓ} {Y : S' → Oper ℓ} (hX : StronglyMeasurable X)
    (hY : StronglyMeasurable Y) {a b : ℝ} (ha : ∀ s, ‖X s‖ ≤ a) (hb : ∀ s, ‖Y s‖ ≤ b)
    (β : SourceSpace →L[ℝ] LocalSpace ℓ) :
    ∫ ω, ((X (U ω)).comp β).comp (Y (V ω)) ∂ν =
      ((∫ ω, X (U ω) ∂ν).comp β).comp (∫ ω, Y (V ω) ∂ν) :=
  hi.integral_bilin_comp_comp hU.aemeasurable hV.aemeasurable
    (Integrable.of_bound hX.aestronglyMeasurable a (.of_forall ha))
    (Integrable.of_bound hY.aestronglyMeasurable b (.of_forall hb))
    ((ContinuousLinearMap.compL ℝ (LocalSpace ℓ) SourceSpace SourceSpace).comp
      ((ContinuousLinearMap.compL ℝ SourceSpace (LocalSpace ℓ) SourceSpace).flip β))

end indep

section pi

variable {ℓ : ℕ} {κ : Type*} [Fintype κ] {μ : Measure Drift} [IsProbabilityMeasure μ]

theorem integral_eval (k : κ) {X : Drift → Oper ℓ} (hX : StronglyMeasurable X) :
    ∫ b : κ → Drift, X (b k) ∂(Measure.pi fun _ => μ) = ∫ b, X b ∂μ := by
  have h1 := measurePreserving_eval (fun _ : κ => μ) k
  have h2 := integral_map (μ := Measure.pi fun _ : κ => μ) h1.measurable.aemeasurable
    (f := X) hX.aestronglyMeasurable
  rw [h1.map_eq] at h2
  exact h2.symm

theorem indep_eval : iIndepFun (fun (k : κ) (b : κ → Drift) => b k) (Measure.pi fun _ => μ) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

theorem integral_two {i j : κ} (hij : i ≠ j) {X Y : Drift → Oper ℓ} (hX : StronglyMeasurable X)
    (hY : StronglyMeasurable Y) {a : ℝ} (ha : ∀ s, ‖X s‖ ≤ a) (hb : ∀ s, ‖Y s‖ ≤ a)
    (β : SourceSpace →L[ℝ] LocalSpace ℓ) :
    ∫ b : κ → Drift, ((X (b i)).comp β).comp (Y (b j)) ∂(Measure.pi fun _ => μ) =
      ((∫ b, X b ∂μ).comp β).comp (∫ b, Y b ∂μ) := by
  rw [integral_comp_indep (measurable_pi_apply i) (measurable_pi_apply j)
    (indep_eval.indepFun hij) hX hY ha hb β, integral_eval i hX, integral_eval j hY]

theorem integral_three {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {X Y Z : Drift → Oper ℓ} (hX : StronglyMeasurable X) (hY : StronglyMeasurable Y)
    (hZ : StronglyMeasurable Z) {a : ℝ} (ha : ∀ s, ‖X s‖ ≤ a) (hb : ∀ s, ‖Y s‖ ≤ a)
    (hc : ∀ s, ‖Z s‖ ≤ a) (β β' : SourceSpace →L[ℝ] LocalSpace ℓ) :
    ∫ b : κ → Drift, ((X (b i)).comp β).comp (((Y (b j)).comp β').comp (Z (b k)))
        ∂(Measure.pi fun _ => μ) =
      ((∫ b, X b ∂μ).comp β).comp (((∫ b, Y b ∂μ).comp β').comp (∫ b, Z b ∂μ)) := by
  have h0 : Continuous fun q : Oper ℓ × Oper ℓ => (q.1.comp β').comp q.2 :=
    (continuous_fst.clm_comp continuous_const).clm_comp continuous_snd
  have h1 : StronglyMeasurable fun q : Drift × Drift => ((Y q.1).comp β').comp (Z q.2) :=
    h0.comp_stronglyMeasurable
      ((hY.comp_measurable measurable_fst).prodMk (hZ.comp_measurable measurable_snd))
  have h2 (q : Drift × Drift) : ‖((Y q.1).comp β').comp (Z q.2)‖ ≤ a * ‖β'‖ * a := by
    have := (norm_nonneg _).trans (hb q.1)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact hb _
    · exact hc _
  have h3 := integral_comp_indep (ν := Measure.pi fun _ : κ => μ) (measurable_pi_apply i)
    ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    (indep_eval.indepFun_prodMk (fun k => measurable_pi_apply k) j k i hij.symm hik.symm).symm
    hX h1 ha h2 β
  rw [integral_eval i hX, integral_two hjk hY hZ hb hc β'] at h3
  exact h3

end pi

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}

/-- The chain of one block, for one drift. -/
@[expose] noncomputable def oneBlock (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) {m : ℕ} (z : Fin (m + 1) → Fin 2 → ℤ)
    (b : Drift) : Oper ℓ := chainAt (fun _ => centredAt μ D b) (fun _ => Rm) z

omit [IsProbabilityMeasure μ] in
theorem measurable_oneBlock (hc : Cor μ ℓ A D) {m : ℕ} (z : Fin (m + 1) → Fin 2 → ℤ) :
    StronglyMeasurable (oneBlock μ D Rm z) := hc.measurable_chainAt _ _

omit [IsProbabilityMeasure μ] in
theorem norm_oneBlock_le (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) {m : ℕ} (hm : m ≤ 2)
    (z : Fin (m + 1) → Fin 2 → ℤ) (b : Drift) :
    ‖oneBlock μ D Rm z b‖ ≤ (1 + 2 * A) ^ 3 * G ^ 2 := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  have h1 := oscBd_chain hA (E := fun j => centredAt μ D b (z j)) (w := fun _ => G)
    (β := fun j => Rm (z j.castSucc - z j.succ))
    (fun j => hc.bound b _) (fun _ => by linarith) fun j u => h.osc_le _ u
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  refine (h1.norm_le (by positivity)).trans ?_
  have h2 : (2 * A) ^ (m + 1) ≤ (1 + 2 * A) ^ 3 :=
    (pow_le_pow_left₀ hA (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h3 : G ^ m ≤ G ^ 2 := pow_le_pow_right₀ hG hm
  gcongr

omit [IsProbabilityMeasure μ] in
/-- The expectation of a block does not depend on the position of its first point. -/
theorem integral_oneBlock (hc : Cor μ ℓ A D) {m : ℕ} (z : Fin (m + 1) → Fin 2 → ℤ)
    {q : Fin m → Fin 2 → ℤ} (hq : ∀ j, z j.succ = q j + z 0) :
    ∫ b, oneBlock μ D Rm z b ∂μ = meanChain μ D Rm q := by
  have h1 : z = fun j => (Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ) j + z 0 := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hq j
  have h2 := hc.integral_shift (fun _ => Rm) (Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ) (z 0)
  rw [← h1] at h2
  exact h2

/-! ### The chains written out -/

omit [IsProbabilityMeasure μ] in
theorem oneBlock_two (x y : Fin 2 → ℤ) (b : Drift) : oneBlock μ D Rm ![x, y] b =
    ((centredAt μ D b x).comp (Rm (x - y))).comp (centredAt μ D b y) := rfl

omit [IsProbabilityMeasure μ] in
theorem oneBlock_three (x y z : Fin 2 → ℤ) (b : Drift) : oneBlock μ D Rm ![x, y, z] b =
    ((centredAt μ D b x).comp (Rm (x - y))).comp
      (((centredAt μ D b y).comp (Rm (y - z))).comp (centredAt μ D b z)) := rfl

theorem chainAt_five (X : Fin 5 → (Fin 2 → ℤ) → Oper ℓ) (p : Fin 4 → Fin 2 → ℤ) :
    chainAt X (fun _ => Rm) (Fin.cons 0 p : Fin 5 → Fin 2 → ℤ) =
      ((X 0 0).comp (Rm (0 - p 0))).comp (((X 1 (p 0)).comp (Rm (p 0 - p 1))).comp
        (((X 2 (p 1)).comp (Rm (p 1 - p 2))).comp (((X 3 (p 2)).comp (Rm (p 2 - p 3))).comp
          (X 4 (p 3))))) := rfl

theorem chainAt_six (X : Fin 6 → (Fin 2 → ℤ) → Oper ℓ) (p : Fin 5 → Fin 2 → ℤ) :
    chainAt X (fun _ => Rm) (Fin.cons 0 p : Fin 6 → Fin 2 → ℤ) =
      ((X 0 0).comp (Rm (0 - p 0))).comp (((X 1 (p 0)).comp (Rm (p 0 - p 1))).comp
        (((X 2 (p 1)).comp (Rm (p 1 - p 2))).comp (((X 3 (p 2)).comp (Rm (p 2 - p 3))).comp
          (((X 4 (p 3)).comp (Rm (p 3 - p 4))).comp (X 5 (p 4)))))) := rfl

private theorem assoc_two (a b S : Oper ℓ) (x y : SourceSpace →L[ℝ] LocalSpace ℓ) :
    (a.comp x).comp ((b.comp y).comp S) = (((a.comp x).comp b).comp y).comp S := rfl

private theorem assoc_three (a b c S : Oper ℓ) (x y z : SourceSpace →L[ℝ] LocalSpace ℓ) :
    (a.comp x).comp ((b.comp y).comp ((c.comp z).comp S)) =
      (((a.comp x).comp ((b.comp y).comp c)).comp z).comp S := rfl

/-- `AABBB`. -/
theorem meanBlocks_aabbb (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) (p : Fin 4 → Fin 2 → ℤ) :
    meanBlocks μ D Rm (![0, 0, 1, 1, 1] : Fin 5 → Fin 2) p =
      ((meanChain μ D Rm ![p 0]).comp (Rm (-(p 1 - p 0)))).comp
        (meanChain μ D Rm ![p 2 - p 1, p 3 - p 1]) := by
  have h1 : ∫ b, oneBlock μ D Rm ![0, p 0] b ∂μ = meanChain μ D Rm ![p 0] :=
    integral_oneBlock hc _ (by simp)
  have h2 : ∫ b, oneBlock μ D Rm ![p 1, p 2, p 3] b ∂μ =
      meanChain μ D Rm ![p 2 - p 1, p 3 - p 1] :=
    integral_oneBlock hc _ (by simp [Fin.forall_fin_succ])
  have h3 := integral_two (μ := μ) (κ := Fin 2) (i := 0) (j := 1) (by decide)
    (measurable_oneBlock hc ![0, p 0]) (measurable_oneBlock hc ![p 1, p 2, p 3])
    (norm_oneBlock_le hc h (by norm_num) _) (norm_oneBlock_le hc h (by norm_num) _)
    (Rm (p 0 - p 1))
  rw [h1, h2] at h3
  rw [neg_sub, ← h3, meanBlocks]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  rw [chainAt_five, oneBlock_two, oneBlock_three]
  simp only [Matrix.cons_val]
  exact assoc_two _ _ _ _ _

/-- `AAABB`. -/
theorem meanBlocks_aaabb (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) (p : Fin 4 → Fin 2 → ℤ) :
    meanBlocks μ D Rm (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) p =
      ((meanChain μ D Rm ![p 0, p 1]).comp (Rm (-(p 2 - p 1)))).comp
        (meanChain μ D Rm ![p 3 - p 2]) := by
  have h1 : ∫ b, oneBlock μ D Rm ![0, p 0, p 1] b ∂μ = meanChain μ D Rm ![p 0, p 1] :=
    integral_oneBlock hc _ (by simp)
  have h2 : ∫ b, oneBlock μ D Rm ![p 2, p 3] b ∂μ = meanChain μ D Rm ![p 3 - p 2] :=
    integral_oneBlock hc _ (by simp)
  have h3 := integral_two (μ := μ) (κ := Fin 2) (i := 0) (j := 1) (by decide)
    (measurable_oneBlock hc ![0, p 0, p 1]) (measurable_oneBlock hc ![p 2, p 3])
    (norm_oneBlock_le hc h (by norm_num) _) (norm_oneBlock_le hc h (by norm_num) _)
    (Rm (p 1 - p 2))
  rw [h1, h2] at h3
  rw [neg_sub, ← h3, meanBlocks]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  rw [chainAt_five, oneBlock_two, oneBlock_three]
  simp only [Matrix.cons_val]
  exact assoc_three _ _ _ _ _ _ _

/-- `AABBCC`. -/
theorem meanBlocks_aabbcc (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) (p : Fin 5 → Fin 2 → ℤ) :
    meanBlocks μ D Rm (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) p =
      ((meanChain μ D Rm ![p 0]).comp (Rm (-(p 1 - p 0)))).comp
        (((meanChain μ D Rm ![p 2 - p 1]).comp (Rm (-(p 3 - p 2)))).comp
          (meanChain μ D Rm ![p 4 - p 3])) := by
  have h1 : ∫ b, oneBlock μ D Rm ![0, p 0] b ∂μ = meanChain μ D Rm ![p 0] :=
    integral_oneBlock hc _ (by simp)
  have h2 (x y : Fin 2 → ℤ) : ∫ b, oneBlock μ D Rm ![x, y] b ∂μ = meanChain μ D Rm ![y - x] :=
    integral_oneBlock hc _ (by simp)
  have h3 := integral_three (μ := μ) (κ := Fin 3) (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide) (measurable_oneBlock hc ![0, p 0]) (measurable_oneBlock hc ![p 1, p 2])
    (measurable_oneBlock hc ![p 3, p 4]) (norm_oneBlock_le hc h (by norm_num) _)
    (norm_oneBlock_le hc h (by norm_num) _) (norm_oneBlock_le hc h (by norm_num) _)
    (Rm (p 0 - p 1)) (Rm (p 2 - p 3))
  rw [h1, h2, h2] at h3
  rw [neg_sub, neg_sub, ← h3, meanBlocks]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  rw [chainAt_six, oneBlock_two, oneBlock_two, oneBlock_two]
  simp only [Matrix.cons_val]
  rw [assoc_two, assoc_two (centredAt μ D (b 1) (p 1))]

end PlanarDrift.FlowBlocks
