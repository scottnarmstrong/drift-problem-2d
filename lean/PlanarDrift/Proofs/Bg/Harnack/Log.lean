module

public import PlanarDrift.Proofs.Bg.Harnack.Levels
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! The logarithm of a nonnegative solution of `∇·(∇w + w β) = 0`, for the target `Bg.Harnack`
(`b.harnack.classical`, §9.2). With `f = log (w + ε)` and `b = w β / (w + ε)` one has
`∇w + w β = (w + ε)(∇f + b)`. The test function `χ² / (w + ε)` bounds the Dirichlet integral of `f`.
The test functions `(e^{-c} - 1/(w + ε))₊` and `(1/(w + ε) - e^{-c})₊`, cut to a set on whose
boundary they vanish, bound the Dirichlet integral of `f` above and below a level by `B²` times the
area. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.HarnackProof

theorem inner_smul_inv_smul {c : ℝ} (hc : c ≠ 0) (a b : Plane) : ⟪c • a, c⁻¹ • b⟫ = ⟪a, b⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Nonnegative solutions in a bounded open set, tested with `H¹₀`: the setting of this
folder. -/
structure Setting (U : Set Plane) (w : Plane → ℝ) (p β : Plane → Plane) (B : ℝ) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  isH1 : IsH1 U w p
  nonneg : ∀ᵐ x ∂volume.restrict U, 0 ≤ w x
  meas : AEStronglyMeasurable β (volume.restrict U)
  bound : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ B
  pos : 0 < B
  eqn : ∀ v s, IsH10 U v s → ∫ x in U, ⟪p x + w x • β x, s x⟫ = 0

variable {U : Set Plane} {w : Plane → ℝ} {p β : Plane → Plane} {B ε : ℝ}

/-- The gradient of `log (w + ε)`. -/
noncomputable def logGrad (w : Plane → ℝ) (p : Plane → Plane) (ε : ℝ) (x : Plane) : Plane :=
  (w x + ε)⁻¹ • p x

/-- The drift in the equation of `log (w + ε)`. -/
noncomputable def logDrift (w : Plane → ℝ) (β : Plane → Plane) (ε : ℝ) (x : Plane) : Plane :=
  ((w x + ε)⁻¹ * w x) • β x

theorem flux_eq {x : Plane} (h : 0 < w x + ε) :
    p x + w x • β x = (w x + ε) • (logGrad w p ε x + logDrift w β ε x) := by
  rw [logGrad, logDrift, smul_add, smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ h.ne',
    one_smul, one_mul]

theorem norm_logDrift_le {x : Plane} (hε : 0 < ε) (hw : 0 ≤ w x) (hβ : ‖β x‖ ≤ B) :
    ‖logDrift w β ε x‖ ≤ B := by
  have h : 0 < w x + ε := by linarith
  have h1 : (w x + ε)⁻¹ * w x ≤ 1 := by
    rw [inv_mul_le_iff₀ h]
    linarith
  have h0 : 0 ≤ (w x + ε)⁻¹ * w x := by positivity
  rw [logDrift, norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hβ

namespace Setting

/-- `log (w + ε)` is in `H¹`. -/
theorem isH1_log (H : Setting U w p β B) (hε : 0 < ε) :
    IsH1 U (fun x => Real.log (w x + ε)) (logGrad w p ε) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  refine (Bg.H1Chain.proof U H.isOpen w p H.isH1 (fun t => Real.log (t + ε))
    (fun t => (t + ε)⁻¹) ε⁻¹ ?_).2 0 (fun t ht => ⟨?_, ?_⟩) ?_ H.nonneg
  · have hm : AEStronglyMeasurable (fun x => Real.log (w x + ε)) (volume.restrict U) :=
      (Real.measurable_log.comp_aemeasurable
        (H.isH1.memLp.aemeasurable.add_const ε)).aestronglyMeasurable
    refine MemLp.mono (g := fun x => ε⁻¹ * w x + (|Real.log ε|))
      ((H.isH1.memLp.const_mul ε⁻¹).add (memLp_const _)) hm (H.nonneg.mono fun x hx => ?_)
    have h0 : 0 < w x + ε := by linarith
    have h1 : Real.log ε ≤ Real.log (w x + ε) := Real.log_le_log hε (by linarith)
    have h2 : Real.log (w x + ε) ≤ Real.log ε + ε⁻¹ * w x := by
      have h3 := Real.log_le_sub_one_of_pos (div_pos h0 hε)
      rw [Real.log_div h0.ne' hε.ne'] at h3
      have h4 : (w x + ε) / ε - 1 = ε⁻¹ * w x := by field_simp; ring
      linarith
    have h5 : 0 ≤ ε⁻¹ * w x := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
    constructor <;> linarith [neg_abs_le (Real.log ε), le_abs_self (Real.log ε)]
  · have h0 : (0 : ℝ) < t + ε := by linarith [mem_Ici.1 ht]
    simpa using ((hasDerivAt_id t).add_const ε).log h0.ne'
  · have h0 : ε ≤ t + ε := by linarith [mem_Ici.1 ht]
    rw [abs_of_nonneg (inv_nonneg.2 (hε.le.trans h0))]
    exact inv_anti₀ hε h0
  · exact (continuousOn_id.add continuousOn_const).inv₀ fun t ht =>
      (show (0 : ℝ) < t + ε by linarith [mem_Ici.1 ht]).ne'

/-- The bound for the Dirichlet integral of `log (w + ε)`. -/
theorem energy_log (H : Setting U w p β B) (hε : 0 < ε) {χ : Plane → ℝ} (hχ : IsTest U χ) :
    ∫ x in U, ‖χ x • logGrad w p ε x‖ ^ 2 ≤
      10 * ∫ x in U, (B ^ 2 * χ x ^ 2 + ‖∇ χ x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hv : IsH1 U (fun x => (w x + ε)⁻¹) (fun x => (-((w x + ε) ^ 2)⁻¹) • p x) := by
    refine (Bg.H1Chain.proof U H.isOpen w p H.isH1 (fun t => (t + ε)⁻¹)
      (fun t => -((t + ε) ^ 2)⁻¹) (ε ^ 2)⁻¹ ?_).2 0 (fun t ht => ⟨?_, ?_⟩) ?_ H.nonneg
    · refine MemLp.mono (g := fun _ => ε⁻¹) (memLp_const _)
        (H.isH1.memLp.aemeasurable.add_const ε).inv.aestronglyMeasurable
        (H.nonneg.mono fun x hx => ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hε (by linarith)
    · have h0 : (0 : ℝ) < t + ε := by linarith [mem_Ici.1 ht]
      refine (((hasDerivAt_id t).add_const ε).inv h0.ne').congr_deriv ?_
      simp [neg_div]
    · have h0 : ε ≤ t + ε := by linarith [mem_Ici.1 ht]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le h0 2)
    · exact (((continuousOn_id.add continuousOn_const).pow 2).inv₀ fun t ht =>
        (pow_pos (show (0 : ℝ) < t + ε by linarith [mem_Ici.1 ht]) 2).ne').neg
  have hχ2 : IsTest U (fun x => χ x * χ x) := hχ.smooth_mul hχ.contDiff
  have hψ := hv.mul_cutoff H.isOpen hχ2
  have heq := H.eqn _ _ hψ
  have hg : ∀ x, ∇ (fun x => χ x * χ x) x = (2 * χ x) • ∇ χ x := fun x => by
    rw [Spaces.gradient_mul (hχ.differentiable x) (hχ.differentiable x), ← add_smul, two_mul]
  -- integrability
  have hq := (H.isH1_log hε).gradMemLp
  have hwβ : MemLp (fun x => w x • β x) 2 (volume.restrict U) :=
    MemLp.of_le_mul (c := B) H.isH1.memLp (H.isH1.memLp.aestronglyMeasurable.smul H.meas)
      (H.bound.mono fun x hx => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hi1 : Integrable (fun x => ⟪p x + w x • β x,
      (χ x * χ x) • ((-((w x + ε) ^ 2)⁻¹) • p x) + (w x + ε)⁻¹ • ∇ (fun x => χ x * χ x) x⟫)
      (volume.restrict U) := DirichletAux.integrable_inner (H.isH1.gradMemLp.add hwβ) hψ.gradMemLp
  have hi2 : Integrable (fun x => B ^ 2 * χ x ^ 2 + ‖∇ χ x‖ ^ 2) (volume.restrict U) :=
    ((hχ.memLp 2 _).integrable_sq.const_mul _).add
      ((memLp_two_iff_integrable_sq_norm (hχ.memLp_gradient 2 _).aestronglyMeasurable).mp
        (hχ.memLp_gradient 2 _))
  have hle : ∀ᵐ x ∂volume.restrict U, ‖χ x • logGrad w p ε x‖ ^ 2 ≤
      -2 * ⟪p x + w x • β x, (χ x * χ x) • ((-((w x + ε) ^ 2)⁻¹) • p x) +
        (w x + ε)⁻¹ • ∇ (fun x => χ x * χ x) x⟫ + 10 * (B ^ 2 * χ x ^ 2 + ‖∇ χ x‖ ^ 2) := by
    filter_upwards [H.nonneg, H.bound] with x hx hβ
    have h0 : 0 < w x + ε := by linarith
    have hb := norm_logDrift_le (β := β) hε hx hβ
    have e1 : (χ x * χ x) • ((-((w x + ε) ^ 2)⁻¹) • p x) + (w x + ε)⁻¹ •
        ∇ (fun x => χ x * χ x) x =
        (w x + ε)⁻¹ • (χ x • ((2 : ℝ) • ∇ χ x - χ x • logGrad w p ε x)) := by
      rw [hg, logGrad]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e1, flux_eq h0, inner_smul_inv_smul h0.ne', real_inner_smul_right,
      ← real_inner_smul_left, smul_add]
    set X := χ x • logGrad w p ε x
    set Y := χ x • logDrift w β ε x with hY
    set Z := ∇ χ x
    have hYB : ‖Y‖ ^ 2 ≤ B ^ 2 * χ x ^ 2 := by
      rw [hY, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
    have e2 : ⟪X + Y, (2 : ℝ) • Z - X⟫ = 2 * ⟪X, Z⟫ - ‖X‖ ^ 2 + 2 * ⟪Y, Z⟫ - ⟪Y, X⟫ := by
      rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [e2]
    have h1 := real_inner_le_norm X Z
    have h2 := real_inner_le_norm Y Z
    have h3 := (abs_le.1 (abs_real_inner_le_norm Y X)).1
    nlinarith [sq_nonneg (‖X‖ - 4 * ‖Z‖), sq_nonneg (‖X‖ - 2 * ‖Y‖), sq_nonneg (‖Y‖ - ‖Z‖),
      sq_nonneg ‖Z‖, sq_nonneg ‖Y‖]
  have hq2 : Integrable (fun x => ‖χ x • logGrad w p ε x‖ ^ 2) (volume.restrict U) := by
    refine Integrable.mono' ((hi1.const_mul (-2)).add (hi2.const_mul 10)) ?_
      (hle.mono fun x hx => ?_)
    · exact ((hχ.continuous.aestronglyMeasurable.smul hq.aestronglyMeasurable).norm.pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx
  refine (integral_mono_ae hq2 ((hi1.const_mul (-2)).add (hi2.const_mul 10)) hle).trans
    (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hi1.const_mul (-2)) (hi2.const_mul 10), integral_const_mul,
    integral_const_mul, heq, mul_zero, zero_add]

/-- The Dirichlet integral of the part of `±log (w + ε)` above a level `K`, cut to a set `D`, over a
superlevel set is at most `B²` times the area of the set. Here `σ = 1` or `σ = -1`. -/
theorem levels_log (H : Setting U w p β B) (hε : 0 < ε) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {D : Set Plane} {K : ℝ} {G : Plane → ℝ} {r : Plane → Plane}
    (hGdef : G = D.indicator fun x => max (σ * Real.log (w x + ε) - K) 0)
    (hrdef : r = D.indicator ({x | K < σ * Real.log (w x + ε)}.indicator
      fun x => σ • logGrad w p ε x))
    (hG : IsH10 U G r) {h : ℝ} (hh : 0 ≤ h) :
    ∫ x in U, ‖{x | h < G x}.indicator r x‖ ^ 2 ≤
      B ^ 2 * (volume.restrict U).real {x | h < G x} := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hGdef]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hGh := isH10_above H.isOpen H.isBounded hG (Eventually.of_forall hG0) hh
  set S : Set Plane := {x | h < G x} with hS
  set M : ℝ := max (-Real.log ε - K) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  -- the exponent is bounded below
  have hlow : ∀ᵐ x ∂volume.restrict U, -M ≤ σ * max (G x - h) 0 := by
    filter_upwards [H.nonneg] with x hx
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact (neg_nonpos.2 hM0).trans (le_max_right _ _)
    · have h1 : Real.log ε ≤ Real.log (w x + ε) := Real.log_le_log hε (by linarith)
      have h2 : G x ≤ M := by
        rw [hGdef]
        by_cases hxD : x ∈ D
        · rw [indicator_of_mem hxD]
          exact max_le_max (by linarith) le_rfl
        · rw [indicator_of_notMem hxD]
          exact hM0
      have h3 : max (G x - h) 0 ≤ M := max_le (by linarith) hM0
      linarith
  have hbd : ∀ᵐ x ∂volume.restrict U, 0 ≤ σ * (1 - Real.exp (-(σ * max (G x - h) 0))) ∧
      σ * (1 - Real.exp (-(σ * max (G x - h) 0))) ≤ Real.exp M * max (G x - h) 0 := by
    filter_upwards [hlow] with x hx
    have hg : 0 ≤ max (G x - h) 0 := le_max_right _ _
    set g := max (G x - h) 0
    have hM1 : 1 ≤ Real.exp M := Real.one_le_exp hM0
    rcases hσ with rfl | rfl
    · have h1 := Real.add_one_le_exp (-(1 * g))
      have h2 : Real.exp (-(1 * g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      constructor <;> nlinarith
    · have e : -(-1 * g) = g := by ring
      rw [e]
      have h1 : 1 ≤ Real.exp g := Real.one_le_exp hg
      have h2 := Real.add_one_le_exp (-g)
      have h3 : Real.exp g * Real.exp (-g) = 1 := by rw [← Real.exp_add]; simp
      have h4 : Real.exp g ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos g).le
      constructor <;> nlinarith
  -- the test function
  have hu : IsH1 U (fun x => σ * max (G x - h) 0) (fun x => σ • S.indicator r x) :=
    hGh.toIsH1.const_smul σ
  have hMG : IsH10 U (fun x => Real.exp M * max (G x - h) 0)
      (fun x => Real.exp M • S.indicator r x) := hGh.const_smul (Real.exp M)
  have hψ1 : IsH1 U (fun x => σ * (1 - Real.exp (-(σ * max (G x - h) 0))))
      (fun x => (σ * Real.exp (-(σ * max (G x - h) 0))) • σ • S.indicator r x) := by
    refine (Bg.H1Chain.proof U H.isOpen _ _ hu (fun t => σ * (1 - Real.exp (-t)))
      (fun t => σ * Real.exp (-t)) (Real.exp M) ?_).2 (-M) (fun t ht => ⟨?_, ?_⟩) ?_ hlow
    · refine hMG.memLp.mono ?_ (hbd.mono fun x hx => ?_)
      · exact (by fun_prop : Continuous fun t : ℝ => σ * (1 - Real.exp (-t)))
          |>.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable
      · rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg (hx.1.trans hx.2)]
        exact hx.2
    · refine (((hasDerivAt_neg t).exp.const_sub 1).const_mul σ).congr_deriv ?_
      ring
    · have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, hσ1, one_mul, Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith [mem_Ici.1 ht])
    · fun_prop
  have hψ := Bg.H10Sandwich.proof U H.isOpen _ _ _ _ hψ1 hMG hbd
  have heq := H.eqn _ _ hψ
  -- the equation on the superlevel set
  set c : ℝ := σ * Real.exp (σ * (K + h)) with hc
  have hc0 : c ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp [hc, (Real.exp_pos _).ne']
  set b : Plane → Plane := fun x => logGrad w p ε x + logDrift w β ε x with hb
  have hkey : ∀ᵐ x ∂volume.restrict U,
      ⟪p x + w x • β x, (σ * Real.exp (-(σ * max (G x - h) 0))) • σ • S.indicator r x⟫ =
        c * S.indicator (fun x => ⟪b x, logGrad w p ε x⟫) x ∧
      ‖S.indicator r x‖ ^ 2 ≤ 2 * S.indicator (fun x => ⟪b x, logGrad w p ε x⟫) x +
        B ^ 2 * S.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [H.nonneg, H.bound] with x hx hβ
    by_cases hxS : x ∈ S
    swap
    · simp [indicator_of_notMem hxS]
    have h0 : 0 < w x + ε := by linarith
    have hxS' : h < G x := hxS
    have hxD : x ∈ D := by
      by_contra hn
      rw [hGdef, indicator_of_notMem hn] at hxS'
      linarith
    rw [hGdef, indicator_of_mem hxD] at hxS'
    have hxK : K < σ * Real.log (w x + ε) := by
      by_contra hn
      rw [max_eq_right (by linarith)] at hxS'
      linarith
    have hGx : G x = σ * Real.log (w x + ε) - K := by
      rw [hGdef, indicator_of_mem hxD, max_eq_left (by linarith)]
    have hrx : r x = σ • logGrad w p ε x := by
      rw [hrdef, indicator_of_mem hxD, indicator_of_mem (by exact hxK)]
    have hmax : max (G x - h) 0 = σ * Real.log (w x + ε) - K - h := by
      rw [← hGx]
      exact max_eq_left (by linarith [show h < G x from hxS])
    simp only [indicator_of_mem hxS]
    constructor
    · have e : -(σ * (σ * Real.log (w x + ε) - K - h)) =
          σ * (K + h) + -Real.log (w x + ε) := by linear_combination -Real.log (w x + ε) * hσ2
      rw [hmax, e, Real.exp_add, Real.exp_neg, Real.exp_log h0, hrx, smul_smul σ σ, hσ2, one_smul,
        flux_eq h0, ← mul_assoc, ← hc, mul_comm c, mul_smul, inner_smul_inv_smul h0.ne',
        real_inner_smul_right]
    · have hd := norm_logDrift_le (β := β) hε hx hβ
      have hσn : ‖r x‖ = ‖logGrad w p ε x‖ := by
        rw [hrx, norm_smul]
        rcases hσ with rfl | rfl <;> simp
      rw [hσn, hb]
      simp only [inner_add_left, real_inner_self_eq_norm_sq]
      have h1 := (abs_le.1 (abs_real_inner_le_norm (logDrift w β ε x) (logGrad w p ε x))).1
      have h2 := mul_le_mul_of_nonneg_right hd (norm_nonneg (logGrad w p ε x))
      nlinarith [sq_nonneg (‖logGrad w p ε x‖ - B)]
  have hSm : NullMeasurableSet S (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hG.memLp.aemeasurable
  have hwβ : MemLp (fun x => w x • β x) 2 (volume.restrict U) :=
    MemLp.of_le_mul (c := B) H.isH1.memLp (H.isH1.memLp.aestronglyMeasurable.smul H.meas)
      (H.bound.mono fun x hx => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hint := DirichletAux.integrable_inner (H.isH1.gradMemLp.add hwβ) hψ.gradMemLp
  have hint' : Integrable (S.indicator fun x => ⟪b x, logGrad w p ε x⟫) (volume.restrict U) := by
    refine (hint.const_mul c⁻¹).congr (hkey.mono fun x hx => ?_)
    have := hx.1
    simp only [Pi.add_apply]
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hzero : ∫ x in U, S.indicator (fun x => ⟪b x, logGrad w p ε x⟫) x = 0 := by
    rw [integral_congr_ae (hkey.mono fun x hx => hx.1), integral_const_mul] at heq
    exact (mul_eq_zero.1 heq).resolve_left hc0
  have hi1 : Integrable (S.indicator fun _ => (1 : ℝ)) (volume.restrict U) :=
    (integrable_const 1).indicator₀ hSm
  refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm
    hGh.gradMemLp.aestronglyMeasurable).mp hGh.gradMemLp)
    ((hint'.const_mul 2).add (hi1.const_mul (B ^ 2))) (hkey.mono fun x hx => hx.2)).trans
    (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hint'.const_mul 2) (hi1.const_mul (B ^ 2)), integral_const_mul,
    integral_const_mul, hzero, integral_indicator₀ hSm, setIntegral_const, smul_eq_mul, mul_one,
    mul_zero, zero_add]

end Setting

end PlanarDrift.HarnackProof
