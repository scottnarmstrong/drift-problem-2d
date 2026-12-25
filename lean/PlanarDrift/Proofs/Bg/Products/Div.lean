module

public import PlanarDrift.Statements.Bg.Products
public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Node `b.h1.products`, targets `Bg.H10Mul` and `Bg.H1Div` (§6.1, §11.3, §12.3, §3.2).
A function in `H¹(U)` whose absolute value is at most `C |f|` with `f ∈ H¹₀(U)` is in `H¹₀(U)`; this
gives the parts on `H¹₀`. For the quotient a test function is supported in a bounded part
`V` of `U`,
where `1 / g` is in `H¹(V)` by the chain rule. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient ENNReal

namespace PlanarDrift

open Spaces

/-- A function in `H¹(U)` with absolute value at most `C |f|`, where `f ∈ H¹₀(U)`, is in
`H¹₀(U)`. -/
theorem Products.isH10_of_abs_le (hG : Bg.WeakGradUnique.Stmt) (hP : Bg.PositivePart.Stmt)
    (hS : Bg.H10Sandwich.Stmt) {U : Set Plane} (hU : IsOpen U) {f h : Plane → ℝ}
    {p r : Plane → Plane} (hf : IsH10 U f p) (hh : IsH1 U h r) (C : ℝ)
    (hle : ∀ᵐ x ∂volume.restrict U, |h x| ≤ C * |f x|) : IsH10 U h r := by
  have hF := (((hP U hU _ _).2 hf).add ((hP U hU _ _).2 hf.neg)).const_smul C
  have ha : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| := fun t => by
    rcases le_total t 0 with ht | ht
    · simp [ht, abs_of_nonpos]
    · simp [ht, abs_of_nonneg]
  have h1 := hS U hU _ _ _ _ ((hP U hU _ _).1 hh) hF <| by
    filter_upwards [hle] with x hx
    refine ⟨le_max_right _ _, (max_le (le_abs_self _) (abs_nonneg _)).trans ?_⟩
    simpa [ha] using hx
  have h2 := hS U hU _ _ _ _ ((hP U hU _ _).1 hh.neg) hF <| by
    filter_upwards [hle] with x hx
    refine ⟨le_max_right _ _, (max_le (neg_le_abs _) (abs_nonneg _)).trans ?_⟩
    simpa [ha] using hx
  have h3 := h1.sub h2
  have e : ((fun x => max (h x) 0) - fun x => max ((-h) x) 0) = h := by
    funext x
    rcases le_total (h x) 0 with hx | hx
    · simp [hx]
    · simp [hx]
  rw [e] at h3
  exact h3.congr_ae EventuallyEq.rfl (hG U hU _ _ _ h3.toIsH1 hh)

/-- The product of `f ∈ H¹₀(U)` and a bounded `g ∈ H¹(U)`. -/
theorem Bg.H10Mul.proof_of (hG : Bg.WeakGradUnique.Stmt) (hP : Bg.PositivePart.Stmt)
    (hS : Bg.H10Sandwich.Stmt) (hM : Bg.H1Mul.Stmt) : Bg.H10Mul.Stmt := by
  intro U hU f g p q M hf hg hb hfq
  have hgm := hg.memLp.aestronglyMeasurable
  have m1 : MemLp (fun x => f x * g x) 2 (volume.restrict U) := by
    refine hf.memLp.of_le_mul (c := M) (hf.memLp.aestronglyMeasurable.mul hgm) ?_
    filter_upwards [hb] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have m2 : MemLp (fun x => g x • p x) 2 (volume.restrict U) := by
    refine hf.gradMemLp.of_le_mul (c := M) (hgm.smul hf.gradMemLp.aestronglyMeasurable) ?_
    filter_upwards [hb] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine Products.isH10_of_abs_le hG hP hS hU hf
    ((hM U hU f g p q hf.toIsH1 hg).2 m1 (hfq.add m2)) M ?_
  filter_upwards [hb] with x hx
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The reciprocal of `g ≥ c > 0` is in `H¹(V)` if `V` has finite measure. -/
theorem Products.isH1_inv (hF : Bg.H1Chain.Stmt) {V : Set Plane} (hV : IsOpen V)
    [IsFiniteMeasure (volume.restrict V)] {g : Plane → ℝ} {q : Plane → Plane} {c : ℝ} (hc : 0 < c)
    (hg : IsH1 V g q) (hcg : ∀ᵐ x ∂volume.restrict V, c ≤ g x) :
    IsH1 V (fun x => (g x)⁻¹) (fun x => (-(g x ^ 2)⁻¹) • q x) := by
  refine (hF V hV g q hg (fun t => t⁻¹) (fun t => -(t ^ 2)⁻¹) (c ^ 2)⁻¹ ?_).2 c ?_ ?_ hcg
  · refine MemLp.of_bound hg.memLp.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
      c⁻¹ ?_
    filter_upwards [hcg] with x hx
    rw [norm_inv, Real.norm_of_nonneg (hc.le.trans hx)]
    exact inv_anti₀ hc hx
  · intro t ht
    have h0 : 0 < t := hc.trans_le ht
    refine ⟨hasDerivAt_inv h0.ne', ?_⟩
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le ht 2)
  · exact ((continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hc.trans_le ht).ne').neg

/-- Quotients `f / g` with `g ≥ c > 0`. -/
theorem Bg.H1Div.proof_of (hG : Bg.WeakGradUnique.Stmt) (hR : Bg.H1Restrict.Stmt)
    (hP : Bg.PositivePart.Stmt) (hS : Bg.H10Sandwich.Stmt) (hF : Bg.H1Chain.Stmt)
    (hM : Bg.H1Mul.Stmt) : Bg.H1Div.Stmt := by
  intro U hU f g p q c hc hg hcg hfq
  have hgm := hg.memLp.aestronglyMeasurable
  have him : AEStronglyMeasurable (fun x => (g x)⁻¹) (volume.restrict U) :=
    hgm.aemeasurable.inv.aestronglyMeasurable
  have hinv : ∀ᵐ x ∂volume.restrict U, ‖(g x)⁻¹‖ ≤ c⁻¹ := by
    filter_upwards [hcg] with x hx
    rw [norm_inv, Real.norm_of_nonneg (hc.le.trans hx)]
    exact inv_anti₀ hc hx
  have main : IsH1 U f p →
      IsH1 U (fun x => f x / g x) (fun x => (g x)⁻¹ • p x - (f x / g x ^ 2) • q x) := by
    intro hf
    have m1 : MemLp (fun x => f x / g x) 2 (volume.restrict U) := by
      refine hf.memLp.of_le_mul (c := c⁻¹) ?_ ?_
      · simpa only [div_eq_mul_inv] using hf.memLp.aestronglyMeasurable.fun_mul him
      · filter_upwards [hinv] with x hx
        rw [div_eq_mul_inv, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have m2 : MemLp (fun x => (g x)⁻¹ • p x) 2 (volume.restrict U) := by
      refine hf.gradMemLp.of_le_mul (c := c⁻¹) (him.smul hf.gradMemLp.aestronglyMeasurable) ?_
      filter_upwards [hinv] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have m3 : MemLp (fun x => (f x / g x ^ 2) • q x) 2 (volume.restrict U) := by
      have e : (fun x => (f x / g x ^ 2) • q x) =
          fun x => ((g x)⁻¹ * (g x)⁻¹) • (f x • q x) := by
        funext x
        rw [smul_smul]
        congr 1
        rw [div_eq_mul_inv, pow_two, mul_inv]
        ring
      rw [e]
      refine hfq.of_le_mul (c := c⁻¹ * c⁻¹) ((him.mul him).smul hfq.aestronglyMeasurable) ?_
      filter_upwards [hinv] with x hx
      rw [norm_smul, norm_mul]
      gcongr
    refine ⟨m1, m2.sub m3, fun φ hφ i => ?_⟩
    obtain ⟨R, hRs⟩ := hφ.compact.isBounded.subset_ball (0 : Plane)
    set V := U ∩ Metric.ball 0 R with hVdef
    have hV : IsOpen V := hU.inter Metric.isOpen_ball
    have hVU : V ⊆ U := inter_subset_left
    have : IsFiniteMeasure (volume.restrict V) :=
      ⟨by simpa using (Metric.isBounded_ball.subset inter_subset_right).measure_lt_top⟩
    have hφV : IsTest V φ := ⟨hφ.contDiff, hφ.compact, subset_inter hφ.support hRs⟩
    have hgV := Products.isH1_inv hF hV hc (hR U V hV hVU g q hg)
      (ae_restrict_of_ae_restrict_of_subset hVU hcg)
    have e := (hM V hV _ _ _ _ (hR U V hV hVU f p hf) hgV).1 φ hφV i
    have key : ∀ k : Plane → ℝ, (∀ x ∉ V, k x = 0) → ∫ x in V, k x = ∫ x in U, k x :=
      fun k hk => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hk,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hk x fun h => hx (hVU h)]
    rw [key _ fun x hx => by rw [hφV.fderiv_eq_zero_of_notMem hx]; simp,
      key _ fun x hx => by rw [hφV.eq_zero_of_notMem hx, mul_zero]] at e
    simp only [div_eq_mul_inv (f _) (g _)]
    rw [e]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨main, fun hf => Products.isH10_of_abs_le hG hP hS hU hf (main hf.toIsH1) c⁻¹ ?_⟩
  filter_upwards [hinv] with x hx
  rw [div_eq_mul_inv, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end PlanarDrift
