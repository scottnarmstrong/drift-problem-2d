module

public import PlanarDrift.Proofs.Bg.Prob.ColoredExp
public import PlanarDrift.Proofs.Bg.Prob.ExpHolder
public import PlanarDrift.Proofs.Density.TileSums.Basic
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Proofs.Density.Suprema.Affine
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Density.Recursion.Stmt` (`u.s910.recursion`, (9.13), §9.2): the
exponential moments of `D_r` of order `2α` from those of `D_{r/300}` of order `α`. The variables
`D_{z,i}` have `144 · 300` classes: the residues modulo 12 of the coordinates of the tile, and the
number `i` of the step. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

namespace DensTiles

/-- The variables `D_{z,i}` of §9.2. -/
private noncomputable def term (η r : ℝ) (y v : Plane) (q : (Fin 2 → Fin 300) × Fin 300)
    (b : Drift) : ℝ :=
  neighborSup η b (r / 300) (subCentre y r 300 q.1 + ((q.2 : ℕ) * (r / 300)) • v) v

/-- The classes of §9.2. -/
private def color (q : (Fin 2 → Fin 300) × Fin 300) : (Fin 2 → Fin 12) × Fin 300 :=
  (fun i => ⟨(q.1 i : ℕ) % 12, Nat.mod_lt _ (by norm_num)⟩, q.2)

private lemma color_sep {r : ℝ} (hr : 300 ≤ r) (y v : Plane)
    {q q' : (Fin 2 → Fin 300) × Fin 300} (hc : color q = color q') (hne : q ≠ q')
    {x x' : Plane}
    (hx : x ∈ ball (subCentre y r 300 q.1 + ((q.2 : ℕ) * (r / 300)) • v) (5 * (r / 300)))
    (hx' : x' ∈ ball (subCentre y r 300 q'.1 + ((q'.2 : ℕ) * (r / 300)) • v) (5 * (r / 300))) :
    1 ≤ dist x x' := by
  obtain ⟨k, i⟩ := q
  obtain ⟨k', i'⟩ := q'
  simp only [color, Prod.mk.injEq] at hc
  obtain ⟨hc, rfl⟩ := hc
  have hk : k ≠ k' := fun h => hne (by rw [h])
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hmod : (k j : ℕ) % 12 = (k' j : ℕ) % 12 := by
    simpa using congrArg Fin.val (congrFun hc j)
  have hjn : (k j : ℕ) ≠ k' j := fun h => hj (Fin.ext h)
  have h12 : (12 : ℝ) ≤ |((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)| := by
    have : (12 : ℤ) ≤ |((k j : ℕ) : ℤ) - ((k' j : ℕ) : ℤ)| := by
      rcases abs_cases (((k j : ℕ) : ℤ) - ((k' j : ℕ) : ℤ)) with h | h <;> omega
    exact_mod_cast this
  set h := r / 300 with hh
  have hh1 : 1 ≤ h := by rw [hh]; linarith
  set z := subCentre y r 300 k + ((i : ℕ) * h) • v
  set z' := subCentre y r 300 k' + ((i : ℕ) * h) • v
  have e : (z - z') j = h * (((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)) := by
    simp only [z, z', add_sub_add_right_eq_sub, PiLp.sub_apply, subCentre, hh]
    push_cast
    ring
  have h1 : 12 * h ≤ dist z z' := by
    rw [dist_eq_norm]
    refine le_trans ?_ (Hoelder.abs_apply_le_norm _ j)
    rw [e, abs_mul, abs_of_pos (by linarith), mul_comm]
    gcongr
  have h2 := dist_triangle4 z x x' z'
  rw [mem_ball] at hx hx'
  rw [dist_comm z x] at h2
  linarith

/-- The bound of `D_r(y, v)` by the average of §9.2. -/
private lemma neighborSup_le (hS : Density.NeighborSup.Stmt) (hR : Density.SolutionRules.Stmt)
    {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (y : Plane) {v : Plane} (hv : ∀ i, |v i| ≤ 1)
    (b : Drift) :
    neighborSup η b r y v ≤ ∑ q, ((300 : ℝ) ^ 2)⁻¹ * term η r y v q b := by
  have hh : 0 < r / 300 := by positivity
  have h0 : ∀ q, 0 ≤ term η r y v q b := fun q =>
    (hS.1 η (r / 300) b _ v hη hh b.measurable_coe b.norm_value_le hv).1
  have hvn : ‖v‖ ≤ 3 / 2 := by simpa using norm_le_of_abs hv
  refine Real.sSup_le ?_ (Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (h0 q))
  rintro _ ⟨w, hw, rfl⟩
  have hw' := hw
  obtain ⟨⟨p, hp⟩, hw0⟩ := hw'
  have hrv : ‖r • v‖ ≤ 3 / 2 * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]; gcongr
  have hi1 : IntegrableOn (fun x => Real.log (w x)) (openSquare y r) :=
    integrableOn_log hp.continuousOn hw0 (closedBall_subset_ball (by linarith))
  have hi2 : IntegrableOn (fun x => Real.log (w x)) (openSquare (y + r • v) r) := by
    refine integrableOn_log hp.continuousOn hw0 fun x hx => ?_
    rw [mem_closedBall] at hx
    rw [mem_ball]
    have h1 := dist_triangle x (y + r • v) y
    have h2 : dist (y + r • v) y = ‖r • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have e300 : ((300 : ℕ) : ℝ) = 300 := by norm_num
  have key : ∀ k : Fin 2 → Fin 300,
      |logMean (r / 300) (subCentre y r 300 k) w -
        logMean (r / 300) (subCentre (y + r • v) r 300 k) w| ≤
      ∑ i : Fin 300, term η r y v (k, i) b := by
    intro k
    have h := abs_logMean_sub_le hS hR (b := b) hη hh isOpen_ball hw hv (subCentre y r 300 k) 300
      fun i hi x hx => ?_
    · rw [e300, mul_div_cancel₀ r (by norm_num : (300 : ℝ) ≠ 0), ← subCentre_add_right] at h
      refine h.trans (le_of_eq ?_)
      rw [Finset.sum_range]
      rfl
    · rw [mem_ball] at hx ⊢
      have h1 := dist_triangle4 x (subCentre y r 300 k + (i * (r / 300)) • v)
        (subCentre y r 300 k) y
      have h2 : dist (subCentre y r 300 k + (i * (r / 300)) • v) (subCentre y r 300 k) ≤
          3 / 2 * r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h3 : (i : ℝ) ≤ 300 := by exact_mod_cast hi.le
        calc (i : ℝ) * (r / 300) * ‖v‖ ≤ 300 * (r / 300) * (3 / 2) := by gcongr
          _ = _ := by ring
      have h4 := dist_subCentre_le y hr k
      linarith
  change |logMean r y w - logMean r (y + r • v) w| ≤ _
  rw [logMean_eq_sum hr (N := 300) (by norm_num) hi1,
    logMean_eq_sum hr (N := 300) (by norm_num) hi2, e300, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by positivity), ← Finset.mul_sum, Fintype.sum_prod_type]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => key k)

end DensTiles

open DensTiles in
/-- `u.s910.recursion`, §9.2. -/
theorem Density.Recursion.proof_of (hS : Density.NeighborSup.Stmt) :
    Density.Recursion.Stmt := by
  have hR := Density.SolutionRules.proof
  intro μ _ Q η α r K hμ hη hα hr hK y v hv
  have hr0 : 0 < r := by linarith
  have hh : 0 < r / 300 := by positivity
  have hm : ∀ q, Measurable[Drift.sigma (ball
      (subCentre y r 300 q.1 + ((q.2 : ℕ) * (r / 300)) • v) (5 * (r / 300)))]
      (term η r y v q) := fun q => (hS.2.2.2 η (r / 300) hη hh).1 _ v hv
  have hm' : ∀ q, Measurable (term η r y v q) := fun q =>
    (hm q).mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  set X : (Fin 2 → Fin 300) × Fin 300 → Drift → ℝ := fun q b =>
    2 * α * (((300 : ℝ) ^ 2)⁻¹ * term η r y v q b) with hX
  have hXm : ∀ q, Measurable (X q) := fun q => ((hm' q).const_mul _).const_mul _
  have h1 := Bg.ColoredExp.proof Drift _ ((Fin 2 → Fin 12) × Fin 300) μ Finset.univ color X
    (fun q => (hXm q).aemeasurable) fun c => by
      refine (iIndepFun_of_sigma hμ (fun q : {q // color q = c} => ball
        (subCentre y r 300 q.1.1 + ((q.1.2 : ℕ) * (r / 300)) • v) (5 * (r / 300)))
        (fun _ => isOpen_ball) (fun q q' hne x hx x' hx' => ?_)
        (F := fun q => term η r y v q.1) fun q => hm q.1).comp
        (fun _ t => 2 * α * (((300 : ℝ) ^ 2)⁻¹ * t)) fun _ => by fun_prop
      exact color_sep hr y v (q.2.trans q'.2.symm) (fun h => hne (Subtype.ext h)) hx hx'
  have hcard : (Fintype.card ((Fin 2 → Fin 12) × Fin 300) : ℝ) = 43200 := by
    simp
  have h2 : ∀ q, ∫⁻ b, ENNReal.ofReal (Real.exp (43200 * X q b)) ∂μ ≤
      ENNReal.ofReal K ^ (24 / 25 : ℝ) := by
    intro q
    have h := Bg.ExpHolder.proof Drift Unit μ Finset.univ (fun _ b => 43200 * X q b)
      (fun _ => 24 / 25) (fun _ _ => ((hXm q).const_mul _).aemeasurable) (fun _ _ => by norm_num)
      (by norm_num)
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton] at h
    refine h.trans (ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_)
      (hK (subCentre y r 300 q.1 + ((q.2 : ℕ) * (r / 300)) • v) v hv)) (by norm_num))
    refine lintegral_congr fun b => ?_
    simp only [hX, term]
    congr 2
    ring
  calc _ ≤ ∫⁻ b, ENNReal.ofReal (Real.exp (∑ q, X q b)) ∂μ := by
        refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        simp only [hX]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (neighborSup_le hS hR hη hr0 y hv b) (by linarith)
    _ ≤ _ := h1
    _ ≤ ∏ _q : (Fin 2 → Fin 300) × Fin 300,
          (ENNReal.ofReal K ^ (24 / 25 : ℝ)) ^ (1 / 43200 : ℝ) := by
        rw [hcard]
        exact Finset.prod_le_prod fun q _ => ENNReal.rpow_le_rpow (h2 q) (by norm_num)
    _ = ENNReal.ofReal K ^ (600 : ℕ) := by
        rw [Finset.prod_const, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_natCast]
        congr 1
        simp
        norm_num
    _ ≤ _ := by
        rcases le_total 0 K with hK0 | hK0
        · rw [ENNReal.ofReal_pow hK0]
        · rw [ENNReal.ofReal_of_nonpos hK0]
          simp

end PlanarDrift
