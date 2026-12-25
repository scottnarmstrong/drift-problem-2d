module

public import PlanarDrift.Proofs.Bg.Kernels.ResolventUnique
public import PlanarDrift.Proofs.Residual.Tests.SliceBound
import PlanarDrift.Proofs.Model.Gauge.Weights

/-! The equation `𝓑𝐮 = H - ∇q` for bounded `𝐮`, `H`, `q` may be tested with smooth fields all of
whose derivatives decay exponentially, §11.1; and the elementary bound of `pairing H q φ` for
such a field `φ`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-! ### The elementary bound -/

theorem integral_exp_norm {c : ℝ} (hc : 0 < c) :
    ∫ z : Plane, Real.exp (-(c * ‖z‖)) = (c ^ 2)⁻¹ * ∫ z : Plane, Real.exp (-(1 * ‖z‖)) := by
  have := Measure.integral_comp_smul (volume : Measure Plane)
    (fun z => Real.exp (-(1 * ‖z‖))) c
  simp only [norm_smul, Real.norm_of_nonneg hc.le, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul, one_mul] at this
  rw [this, abs_of_pos (by positivity)]
  simp only [one_mul]

theorem integrable_pint {H : Plane → Plane} {q : Plane → ℝ} {B : ℝ} (hH : Measurable H)
    (hq : Measurable q) (hB : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B) {φ : Plane → Plane}
    (hφ : ContDiff ℝ 1 φ) {c M : ℝ} (hc : 0 < c) (x : Plane)
    (h : ∀ y, ‖φ y‖ + 2 * ‖fderiv ℝ φ y‖ ≤ M * Real.exp (-(c * ‖y - x‖))) :
    Integrable (pint H q φ) ∧ |pairing H q φ| ≤
      B * M * ((c ^ 2)⁻¹ * ∫ z : Plane, Real.exp (-(1 * ‖z‖))) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).2
  have hi : Integrable fun y : Plane => B * M * Real.exp (-(c * ‖y - x‖)) :=
    ((GaugeLemmas.integrable_exp hc).comp_sub_right x).const_mul _
  have hle : ∀ y, ‖pint H q φ y‖ ≤ B * M * Real.exp (-(c * ‖y - x‖)) := fun y =>
    (abs_pint_le hB φ y).trans (by rw [mul_assoc]; gcongr; exact h y)
  refine ⟨hi.mono' (measurable_pint hH hq hφ).aestronglyMeasurable (.of_forall hle), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : Plane => Real.exp (-(c * ‖z‖))) x,
    integral_exp_norm hc]

/-! ### Components -/

/-- The field with the components `a` and `b`. -/
@[expose] noncomputable def fieldOf (a b : Plane → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![a x, b x]

theorem contDiff_fieldOf {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) : ContDiff ℝ (⊤ : ℕ∞) (fieldOf a b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [fieldOf] using ha
  · simpa [fieldOf] using hb

theorem hasCompactSupport_fieldOf {a b : Plane → ℝ} (ha : HasCompactSupport a)
    (hb : HasCompactSupport b) : HasCompactSupport (fieldOf a b) := by
  refine HasCompactSupport.intro (ha.isCompact.union hb.isCompact) fun x hx => ?_
  have h1 : a x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl h)
  have h2 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)
  ext i
  fin_cases i <;> simp [fieldOf, h1, h2]

/-- The operator of §11.1 in components. -/
theorem inner_operator {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (σ : ℝ) (w x : Plane) :
    ⟪w, fieldOf a b x - Δ (fieldOf a b) x - (σ - 1) • ∇ (divergence (fieldOf a b)) x⟫ =
      w 0 * (a x - lap a x - (σ - 1) * pd 0 (fun y => pd 0 a y + pd 1 b y) x) +
      w 1 * (b x - lap b x - (σ - 1) * pd 1 (fun y => pd 0 a y + pd 1 b y) x) := by
  have hF := contDiff_fieldOf ha hb
  have p (i : Fin 2) : ContDiffAt ℝ 2 (fieldOf a b) x :=
    (hF.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)).contDiffAt
  have c0 : (fun y => fieldOf a b y 0) = a := by funext y; simp [fieldOf]
  have c1 : (fun y => fieldOf a b y 1) = b := by funext y; simp [fieldOf]
  have hL (i : Fin 2) : Δ (fieldOf a b) x i = Δ (fun y => fieldOf a b y i) x :=
    ((p i).laplacian_CLM_comp_left (l := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ))).symm
  have hd (i : Fin 2) (y v : Plane) :
      fderiv ℝ (fieldOf a b) y v i = fderiv ℝ (fun y => fieldOf a b y i) y v := by
    have h := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h).symm
  have hdiv : divergence (fieldOf a b) = fun y => pd 0 a y + pd 1 b y := by
    funext y
    unfold divergence pd
    rw [hd, hd, c0, c1]
  rw [hdiv, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, hL, laplacian_eq_lap ha, laplacian_eq_lap hb,
    Spaces.gradient_apply, smul_eq_mul, congrFun c0, congrFun c1]
  simp [pd, mul_comm]

theorem divergence_fieldOf {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (y : Plane) :
    divergence (fieldOf a b) y = pd 0 a y + pd 1 b y := by
  have hF := contDiff_fieldOf ha hb
  have hd (i : Fin 2) (v : Plane) :
      fderiv ℝ (fieldOf a b) y v i = fderiv ℝ (fun y => fieldOf a b y i) y v := by
    have h := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h).symm
  have c0 : (fun y => fieldOf a b y 0) = a := by funext y; simp [fieldOf]
  have c1 : (fun y => fieldOf a b y 1) = b := by funext y; simp [fieldOf]
  unfold divergence pd
  rw [hd, hd, c0, c1]

theorem pint_fieldOf {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (H : Plane → Plane) (q : Plane → ℝ) (y : Plane) :
    pint H q (fieldOf a b) y = H y 0 * a y + H y 1 * b y + q y * (pd 0 a y + pd 1 b y) := by
  rw [pint, divergence_fieldOf ha hb, PiLp.inner_apply, Fin.sum_univ_two]
  simp [fieldOf, mul_comm]

/-- The first component of the operator `𝓑`, or the second one for `i = 1`. -/
@[expose] noncomputable def opComp (σ : ℝ) (i : Fin 2) (f a b : Plane → ℝ) (x : Plane) : ℝ :=
  f x + -1 * lap f x + -(σ - 1) * pd i (fun y => pd 0 a y + pd 1 b y) x

theorem inner_resolventOp {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (σ : ℝ) (w x : Plane) :
    ⟪w, resolventOp σ (fieldOf a b) x⟫ = w 0 * opComp σ 0 a a b x + w 1 * opComp σ 1 b a b x := by
  rw [resolventOp, inner_operator ha hb, opComp, opComp]
  ring

private theorem tendsto_three {c B : ℝ} (hc : 0 < c) {u : Fin 3 → Plane → ℝ}
    (hm : ∀ i, Measurable (u i)) (hu : ∀ i x, |u i x| ≤ B) {f : Fin 3 → ℕ → Plane → ℝ}
    {g : Fin 3 → Plane → ℝ} (hf : ∀ i, UDecay c (f i)) (hg : ∀ i, EvEq (f i) (g i)) :
    Tendsto (fun k => ∫ x, ∑ i, u i x * f i k x) atTop (𝓝 (∫ x, ∑ i, u i x * g i x)) := by
  choose M hM0 hM using fun i => (hf i).abs_le
  refine tendsto_integral_of_dominated_convergence
    (fun x => ∑ i, B * (M i * Real.exp (-(c * ‖x‖)))) (fun k => ?_)
    (integrable_finsetSum _ fun i _ => ((GaugeLemmas.integrable_exp hc).const_mul _).const_mul _)
    (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · exact (Finset.measurable_fun_sum _ fun i _ =>
      (hm i).mul ((hf i).contDiff k).continuous.measurable).aestronglyMeasurable
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hu i x) (hM i k x) (norm_nonneg _) ((abs_nonneg _).trans (hu i x))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.2 fun i => hg i x] with k hk
    exact Finset.sum_congr rfl fun i _ => by rw [(hk i).eq_of_nhds]

/-- The weak equation for fields which decay exponentially. -/
theorem weak_decay {σ B c : ℝ} (hc : 0 < c) {H u : Plane → Plane} {q : Plane → ℝ}
    (hH : Measurable H) (hq : Measurable q) (hu : Measurable u)
    (hB : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B ∧ ‖u x‖ ≤ B)
    (h : ∀ φ : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ y, ⟪u y, resolventOp σ φ y⟫ = pairing H q φ)
    {a b : Plane → ℝ} (da : UDecay c fun _ : Unit => a) (db : UDecay c fun _ : Unit => b) :
    ∫ y, ⟪u y, resolventOp σ (fieldOf a b) y⟫ = pairing H q (fieldOf a b) := by
  obtain ⟨φ, p1, p2, p3⟩ := exists_approx da
  obtain ⟨ψ, q1, q2, q3⟩ := exists_approx db
  have dv := (p2.pd 0).add (q2.pd 1)
  have ev := (p3.pd 0).add (q3.pd 1)
  have mc {w : Plane → Plane} (hw : Measurable w) (i : Fin 2) : Measurable fun x => w x i :=
    (by fun_prop : Continuous fun y : Plane => y i).measurable.comp hw
  have l1 := tendsto_three (B := B) hc (u := ![fun x => u x 0, fun x => u x 1, fun x => q x])
    (f := ![fun k => opComp σ 0 (φ k) (φ k) (ψ k), fun k => opComp σ 1 (ψ k) (φ k) (ψ k),
      fun k x => 0 * φ k x])
    (g := ![opComp σ 0 a a b, opComp σ 1 b a b, fun x => 0 * a x])
    (Fin.forall_fin_succ.2 ⟨mc hu 0, Fin.forall_fin_two.2 ⟨mc hu 1, hq⟩⟩)
    (Fin.forall_fin_succ.2 ⟨fun x => (PiLp.norm_apply_le (u x) 0).trans (hB x).2.2,
      Fin.forall_fin_two.2 ⟨fun x => (PiLp.norm_apply_le (u x) 1).trans (hB x).2.2,
        fun x => (hB x).2.1⟩⟩)
    (Fin.forall_fin_succ.2
      ⟨(p2.add (p2.lap.const_mul (-1))).add ((dv.pd 0).const_mul (-(σ - 1))),
      Fin.forall_fin_two.2 ⟨(q2.add (q2.lap.const_mul (-1))).add ((dv.pd 1).const_mul (-(σ - 1))),
        p2.const_mul 0⟩⟩)
    (Fin.forall_fin_succ.2
      ⟨(p3.add (p3.lap.const_mul (-1))).add ((ev.pd 0).const_mul (-(σ - 1))),
      Fin.forall_fin_two.2 ⟨(q3.add (q3.lap.const_mul (-1))).add ((ev.pd 1).const_mul (-(σ - 1))),
        p3.const_mul 0⟩⟩)
  have l2 := tendsto_three (B := B) hc (u := ![fun x => H x 0, fun x => H x 1, fun x => q x])
    (f := ![φ, ψ, fun k x => pd 0 (φ k) x + pd 1 (ψ k) x])
    (g := ![a, b, fun x => pd 0 a x + pd 1 b x])
    (Fin.forall_fin_succ.2 ⟨mc hH 0, Fin.forall_fin_two.2 ⟨mc hH 1, hq⟩⟩)
    (Fin.forall_fin_succ.2 ⟨fun x => (PiLp.norm_apply_le (H x) 0).trans (hB x).1,
      Fin.forall_fin_two.2 ⟨fun x => (PiLp.norm_apply_le (H x) 1).trans (hB x).1,
        fun x => (hB x).2.1⟩⟩)
    (Fin.forall_fin_succ.2 ⟨p2, Fin.forall_fin_two.2 ⟨q2, dv⟩⟩)
    (Fin.forall_fin_succ.2 ⟨p3, Fin.forall_fin_two.2 ⟨q3, ev⟩⟩)
  have e1 (a b : Plane → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
      (f : Plane → ℝ) (y : Plane) :
      u y 0 * opComp σ 0 a a b y + u y 1 * opComp σ 1 b a b y + q y * (0 * f y) =
        ⟪u y, resolventOp σ (fieldOf a b) y⟫ := by
    rw [inner_resolventOp ha hb]; ring
  simp only [Fin.sum_univ_three, Matrix.cons_val] at l1 l2
  simp only [e1 _ _ (da.contDiff ()) (db.contDiff ())] at l1
  simp only [← pint_fieldOf (da.contDiff ()) (db.contDiff ())] at l2
  refine tendsto_nhds_unique l1 (l2.congr fun k => ?_)
  simp only [e1 _ _ (p2.contDiff k) (q2.contDiff k),
    ← pint_fieldOf (p2.contDiff k) (q2.contDiff k)]
  exact (h _ (contDiff_fieldOf (p2.contDiff k) (q2.contDiff k))
    (hasCompactSupport_fieldOf (p1 k) (q1 k))).symm

end PlanarDrift.ResidualTests
