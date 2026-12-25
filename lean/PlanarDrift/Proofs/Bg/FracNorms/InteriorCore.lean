module

public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.Increment
public import PlanarDrift.Proofs.Bg.Whitney.Translation

/-! For `Bg.InteriorHalf`, §8.2 in the interior: the increments of the gradient of a solution
of `-Δw = g` in the square of side two are of order `|h|^{1/2}` in `L²` of the square of side one.
The function `ψ = χ (w - ⨍ w)`, with a cutoff function `χ`, solves the equation where `χ = 1`; the
translation lemma is applied to its gradient, with a second cutoff function `η`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FracNorms

open Spaces

/-- The two cutoff functions. -/
private lemma exists_cutoffs : ∃ (η χ : Plane → ℝ) (M : ℝ), 0 ≤ M ∧ IsTest (openSquare 0 2) η ∧
    IsTest (openSquare 0 2) χ ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x ∈ openSquare 0 1, η x = 1) ∧
    (∀ x ∈ openSquare 0 (3 / 2), χ x = 1 ∧ ∇ χ x = 0) ∧
    (∀ x ∉ openSquare 0 (3 / 2), η x = 0 ∧ ∇ η x = 0) ∧
    (∀ x, ‖∇ η x‖ ≤ M) ∧ ∀ x, ‖∇ χ x‖ ≤ M := by
  obtain ⟨_, hC⟩ := Bg.Cutoff.proof
  obtain ⟨η, hη, hη01, hη1, -⟩ := hC 0 1 (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨χ, hχ, hχ01, hχ1, -⟩ := hC 0 (3 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨M₁, h1⟩ := hη.continuous_gradient.bounded_above_of_compact_support
    hη.hasCompactSupport_gradient
  obtain ⟨M₂, h2⟩ := hχ.continuous_gradient.bounded_above_of_compact_support
    hχ.hasCompactSupport_gradient
  have hsub : openSquare (0 : Plane) (3 / 2) ⊆ openSquare 0 2 := fun x hx i =>
    (hx i).trans (by norm_num)
  refine ⟨η, χ, max M₁ M₂, ((norm_nonneg _).trans (h1 0)).trans (le_max_left _ _), hη.mono hsub, hχ,
    hη01, hχ01, fun x hx => hη1 x fun i => (hx i).le, fun x hx => ⟨hχ1 x fun i => (hx i).le, ?_⟩,
    fun x hx => ⟨hη.eq_zero_of_notMem hx, hη.gradient_eq_zero_of_notMem hx⟩,
    fun x => (h1 x).trans (le_max_left _ _), fun x => (h2 x).trans (le_max_right _ _)⟩
  have h : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_openSquare 0 (3 / 2)).mem_nhds hx] with y hy
    exact hχ1 y fun i => (hy i).le
  rw [gradient, h.fderiv_eq]
  simp

/-- A test function is Lipschitz continuous with the bound of its gradient. -/
private lemma sub_le_of_gradient {η : Plane → ℝ} {M : ℝ} (hη : Differentiable ℝ η)
    (hM : ∀ x, ‖∇ η x‖ ≤ M) (x h : Plane) : η (x + h) - η x ≤ M * ‖h‖ := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := η) (C := M) (s := univ)
    (x := x) (y := x + h) (fun y _ => hη y) (fun y _ => by
      have := hM y
      rwa [gradient, LinearIsometryEquiv.norm_map] at this) convex_univ (mem_univ _) (mem_univ _)
  rw [add_sub_cancel_left] at h1
  exact (le_abs_self _).trans h1

/-- The equation extends from test functions to `H¹₀`. -/
private lemma eq_of_isH10 {U : Set Plane} {g φ : Plane → ℝ} {r s : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict U)) (hr : MemLp r 2 (volume.restrict U))
    (eqn : ∀ φ, IsTest U φ → ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * φ x)
    (hφ : IsH10 U φ s) : ∫ x in U, ⟪r x, s x⟫ = ∫ x in U, g x * φ x := by
  obtain ⟨φn, hn, h1, h2⟩ := hφ.approx
  have a := tendsto_integral_mul (fun n => (hn n).memLp 2 _) hφ.memLp hg h1
  have b : Tendsto (fun n => ∫ x in U, ⟪r x, ∇ (φn n) x⟫) atTop (𝓝 (∫ x in U, ⟪r x, s x⟫)) := by
    have key : ∀ (v : Plane → Plane) (hv : MemLp v 2 (volume.restrict U)),
        ⟪hr.toLp r, hv.toLp v⟫ = ∫ x in U, ⟪r x, v x⟫ := fun v hv => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hr.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hm := fun n => (hn n).memLp_gradient 2 (volume.restrict U)
    have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm s hφ.gradMemLp).2 h2
    have h4 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hr.toLp r)) h3
    rw [key] at h4
    exact h4.congr fun n => key _ _
  refine tendsto_nhds_unique b ((a.congr fun n => ?_).trans (by simp only [mul_comm]; rfl))
  rw [eqn _ (hn n)]
  simp only [mul_comm]

private lemma integrable_norm_sq {F : Type*} [NormedAddCommGroup F] {μ : Measure Plane}
    {f : Plane → F} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_pow (p := 2) two_ne_zero

private lemma lintegral_le_of_integral_le {f : Plane → Plane} (hf : MemLp f 2 volume)
    {S : Set Plane} {A : ℝ} (h : ∫ x, ‖f x‖ ^ 2 ≤ A) :
    ∫⁻ x in S, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal A := by
  refine (setLIntegral_le_lintegral _ _).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h))
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq hf) (ae_of_all _ fun _ => by
    positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The trivial bound of the increments. -/
private lemma integral_increment_le {q : Plane → Plane} (hq : MemLp q 2 volume) (h : Plane) :
    ∫ x, ‖q x - q (x - h)‖ ^ 2 ≤ 4 * ∫ x, ‖q x‖ ^ 2 := by
  have hqh : MemLp (fun x => q (x - h)) 2 volume :=
    hq.comp_measurePreserving (measurePreserving_sub_right (volume : Measure Plane) h)
  have e : ∫ x, ‖q (x - h)‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 :=
    integral_sub_right_eq_self (fun x => ‖q x‖ ^ 2) h
  have i1 := (integrable_norm_sq hq).const_mul 2
  have i2 := (integrable_norm_sq hqh).const_mul 2
  calc _ ≤ ∫ x, (2 * ‖q x‖ ^ 2 + 2 * ‖q (x - h)‖ ^ 2) := by
        refine integral_mono (integrable_norm_sq (hq.sub hqh)) (i1.add i2) fun x => ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (q x) (q (x - h))) 2
        refine this.trans ?_
        nlinarith [sq_nonneg (‖q x‖ - ‖q (x - h)‖)]
    _ = _ := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e]
        ring

/-- The bound of the right side of the equation, tested with `η δ`. -/
private lemma pairing_lower {U : Set Plane} {g δ η : Plane → ℝ} {t S : ℝ}
    (hg : MemLp g 2 (volume.restrict U)) (hδ : MemLp δ 2 volume) (hη : Continuous η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (ht : 0 < t) (hS : ∫ x, δ x ^ 2 ≤ t ^ 2 * S) :
    -(t * (((∫ x in U, g x ^ 2) + S) / 2)) ≤ ∫ x in U, g x * (η x * δ x) := by
  have ig : Integrable (fun x => g x ^ 2) (volume.restrict U) := by
    simpa using integrable_norm_sq hg
  have iδ : Integrable (fun x => δ x ^ 2) volume := by simpa using integrable_norm_sq hδ
  have i1 := ig.const_mul (t / 2)
  have i2 := (iδ.restrict (s := U)).const_mul (1 / (2 * t))
  have hηδ : MemLp (fun x => η x * δ x) 2 (volume.restrict U) := by
    refine (hδ.restrict U).of_le (hη.aestronglyMeasurable.mul
      (hδ.restrict U).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hη01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  have a2 : ∫ x in U, δ x ^ 2 ≤ t ^ 2 * S :=
    (setIntegral_le_integral iδ (ae_of_all _ fun _ => sq_nonneg _)).trans hS
  have a3 : -∫ x in U, (t / 2 * g x ^ 2 + 1 / (2 * t) * δ x ^ 2) ≤
      ∫ x in U, g x * (η x * δ x) := by
    rw [← integral_neg]
    refine integral_mono (i1.add i2).neg (hg.integrable_mul hηδ) fun x => ?_
    have h1 : |g x * (η x * δ x)| ≤ |g x| * |δ x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hη01 x).1]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (hη01 x).2
    have h2 : |g x| * |δ x| ≤ t / 2 * g x ^ 2 + 1 / (2 * t) * δ x ^ 2 := by
      rw [← sq_abs (g x), ← sq_abs (δ x)]
      have e : t / 2 * |g x| ^ 2 + 1 / (2 * t) * |δ x| ^ 2 - |g x| * |δ x| =
          (t * |g x| - |δ x|) ^ 2 / (2 * t) := by
        field_simp
        ring
      have : 0 ≤ (t * |g x| - |δ x|) ^ 2 / (2 * t) := by positivity
      linarith
    exact (neg_le_neg (h1.trans h2)).trans (neg_abs_le _)
  refine le_trans (neg_le_neg ?_) a3
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  calc t / 2 * (∫ x in U, g x ^ 2) + 1 / (2 * t) * ∫ x in U, δ x ^ 2
      ≤ t / 2 * (∫ x in U, g x ^ 2) + 1 / (2 * t) * (t ^ 2 * S) := by gcongr
    _ = _ := by field_simp

/-- The localized solution `ψ` with its gradient `q`. -/
private lemma exists_localized {χ : Plane → ℝ} {M : ℝ}
    (hχ : IsTest (openSquare 0 2) χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ1 : ∀ x ∈ openSquare 0 (3 / 2), χ x = 1 ∧ ∇ χ x = 0) (hχM : ∀ x, ‖∇ χ x‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Plane → ℝ) (r : Plane → Plane), IsH1 (openSquare 0 2) w r →
      ∃ (ψ : Plane → ℝ) (q : Plane → Plane), IsH10 univ ψ q ∧
        (∀ x ∈ openSquare 0 (3 / 2), q x = r x) ∧
        ∫ x, ‖q x‖ ^ 2 ≤ C * ∫ x in openSquare 0 2, ‖r x‖ ^ 2 := by
  obtain ⟨Cp, hCp, hP⟩ := Bg.Poincare.proof
  refine ⟨2 + 2 * M ^ 2 * (Cp * 2 ^ 2), by positivity, fun w r hw => ?_⟩
  have hU := isOpen_openSquare 0 2
  have := isFiniteMeasure_openSquare 0 2
  set c := ⨍ y in openSquare 0 2, w y with hc
  have hv : IsH1 (openSquare 0 2) (fun x => w x - c) r := by
    have h := hw.sub (IsH1.const c)
    rwa [sub_zero] at h
  have h1 := hv.mul_cutoff hU hχ
  have h2 := h1.extend hU isOpen_univ (subset_univ _)
  have e1 : (openSquare 0 2).indicator (fun x => χ x * (w x - c)) =
      fun x => χ x * (w x - c) := indicator_eq_self.2 fun x hx => by
    by_contra h
    exact hx (by simp only [hχ.eq_zero_of_notMem h, zero_mul])
  have h0 : ∀ x ∉ openSquare 0 2, χ x • r x + (w x - c) • ∇ χ x = 0 := fun x h => by
    rw [hχ.eq_zero_of_notMem h, hχ.gradient_eq_zero_of_notMem h, zero_smul, smul_zero, add_zero]
  have e2 : (openSquare 0 2).indicator (fun x => χ x • r x + (w x - c) • ∇ χ x) =
      fun x => χ x • r x + (w x - c) • ∇ χ x := indicator_eq_self.2 fun x hx => by
    by_contra h
    exact hx (h0 x h)
  rw [e1, e2] at h2
  refine ⟨_, _, h2, fun x hx => by simp [hχ1 x hx], ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare 0 2) fun x hx => by
    rw [h0 x hx]; simp]
  have i1 := integrable_norm_sq hv.gradMemLp
  have i2 := integrable_norm_sq hv.memLp
  calc ∫ x in openSquare 0 2, ‖χ x • r x + (w x - c) • ∇ χ x‖ ^ 2
      ≤ ∫ x in openSquare 0 2, (2 * ‖r x‖ ^ 2 + 2 * M ^ 2 * ‖w x - c‖ ^ 2) := by
        refine integral_mono (integrable_norm_sq h1.gradMemLp)
          ((i1.const_mul 2).add (i2.const_mul _)) fun x => ?_
        have a1 : ‖χ x • r x‖ ≤ ‖r x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hχ01 x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
        have a2 : ‖(w x - c) • ∇ χ x‖ ≤ ‖w x - c‖ * M := by
          rw [norm_smul]; gcongr; exact hχM x
        have a3 := (norm_add_le (χ x • r x) ((w x - c) • ∇ χ x)).trans (add_le_add a1 a2)
        have a4 := pow_le_pow_left₀ (norm_nonneg _) a3 2
        refine a4.trans ?_
        nlinarith [sq_nonneg (‖r x‖ - ‖w x - c‖ * M)]
    _ = 2 * (∫ x in openSquare 0 2, ‖r x‖ ^ 2) +
          2 * M ^ 2 * ∫ x in openSquare 0 2, ‖w x - c‖ ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ x in openSquare 0 2, ‖r x‖ ^ 2) +
          2 * M ^ 2 * (Cp * 2 ^ 2 * ∫ x in openSquare 0 2, ‖r x‖ ^ 2) := by
        gcongr
        simp only [Real.norm_eq_abs, sq_abs]
        exact (hP 0 2 two_pos w r).2 hw
    _ = _ := by ring

/-- The increments of `ψ`. -/
private lemma isH1_increment {ψ : Plane → ℝ} {q : Plane → Plane} (hψ : IsH10 univ ψ q)
    (h : Plane) : IsH1 univ (fun x => ψ (x - h) - ψ x) (fun x => q (x - h) - q x) := by
  have hψh : IsH1 univ (fun x => ψ (x - h)) (fun x => q (x - h)) := by
    have a := hψ.toIsH1.comp_affine (-h) one_ne_zero
    simpa only [one_smul, neg_add_eq_sub, preimage_univ] using a
  exact hψh.sub hψ.toIsH1

/-- The translation lemma for the localized solution. -/
private lemma localized_increment_le {η ψ g : Plane → ℝ} {q r : Plane → Plane} {M : ℝ} {h : Plane}
    (hη : IsTest (openSquare 0 2) η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη0 : ∀ x ∉ openSquare 0 (3 / 2), η x = 0 ∧ ∇ η x = 0) (hηM : ∀ x, ‖∇ η x‖ ≤ M) (hM : 0 ≤ M)
    (hψ : IsH10 univ ψ q) (hqr : ∀ x ∈ openSquare 0 (3 / 2), q x = r x)
    (hg : MemLp g 2 (volume.restrict (openSquare 0 2)))
    (hr : MemLp r 2 (volume.restrict (openSquare 0 2)))
    (eqn : ∀ φ, IsTest (openSquare 0 2) φ →
      ∫ x in openSquare 0 2, ⟪r x, ∇ φ x⟫ = ∫ x in openSquare 0 2, g x * φ x)
    (ht0 : 0 < ‖h‖) (ht1 : ‖h‖ ≤ 1) :
    ∫ x, ‖η x • (q (x - h) - q x)‖ ^ 2 ≤ ‖h‖ * ((2 + 4 * M + 6 * M ^ 2) * (∫ x, ‖q x‖ ^ 2) +
      4 * (((∫ x in openSquare 0 2, g x ^ 2) + ∫ x, ‖q x‖ ^ 2) / 2)) := by
  have hU := isOpen_openSquare 0 2
  have hq : MemLp q 2 volume := by simpa using hψ.gradMemLp
  set S := ∫ x, ‖q x‖ ^ 2 with hSdef
  set G := ∫ x in openSquare 0 2, g x ^ 2 with hG
  -- the direction `η (ψ(· - h) - ψ)`
  have hδ := isH1_increment hψ h
  have hδ2 : MemLp (fun x => ψ (x - h) - ψ x) 2 volume := by simpa using hδ.memLp
  have hφ := (hδ.mono hU (subset_univ _)).mul_cutoff hU hη
  have hinc : ∫ x, (ψ (x - h) - ψ x) ^ 2 ≤ ‖h‖ ^ 2 * S := by
    have a := Bg.H10Increment.proof univ isOpen_univ ψ q hψ h
    simpa only [indicator_univ, Measure.restrict_univ] using a
  have iδ : Integrable (fun x => (ψ (x - h) - ψ x) ^ 2) volume := by
    simpa using integrable_norm_sq hδ2
  set B : Plane → Plane := fun x => (ψ (x - h) - ψ x) • ∇ η x with hBdef
  have hBle : ∀ x, ‖B x‖ ≤ M * ‖ψ (x - h) - ψ x‖ := fun x => by
    rw [hBdef, norm_smul, mul_comm]
    gcongr
    exact hηM x
  have hB : MemLp B 2 volume := hδ2.of_le_mul
    (hδ2.aestronglyMeasurable.smul hη.continuous_gradient.aestronglyMeasurable) (ae_of_all _ hBle)
  have hB2 : ∫ x, ‖B x‖ ^ 2 ≤ (M * ‖h‖) ^ 2 * S := by
    calc ∫ x, ‖B x‖ ^ 2 ≤ ∫ x, M ^ 2 * (ψ (x - h) - ψ x) ^ 2 := by
          refine integral_mono (integrable_norm_sq hB) (iδ.const_mul _) fun x => ?_
          have := pow_le_pow_left₀ (norm_nonneg _) (hBle x) 2
          rwa [mul_pow, Real.norm_eq_abs, sq_abs] at this
      _ = M ^ 2 * ∫ x, (ψ (x - h) - ψ x) ^ 2 := integral_const_mul _ _
      _ ≤ M ^ 2 * (‖h‖ ^ 2 * S) := by gcongr
      _ = _ := by ring
  have hs0 : ∀ x ∉ openSquare 0 (3 / 2), η x • (q (x - h) - q x) + B x = 0 := fun x hx => by
    simp [hBdef, hη0 x hx]
  have hsub2 : openSquare (0 : Plane) (3 / 2) ⊆ openSquare 0 2 := fun x hx i =>
    (hx i).trans (by norm_num)
  have hlow : -(‖h‖ * ((G + S) / 2)) ≤ ∫ x, ⟪q x, η x • (q (x - h) - q x) + B x⟫ := by
    have a1 : ∫ x, ⟪q x, η x • (q (x - h) - q x) + B x⟫ =
        ∫ x in openSquare 0 2, g x * (η x * (ψ (x - h) - ψ x)) := by
      rw [← eq_of_isH10 hg hr eqn hφ, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := openSquare 0 2) fun x hx => by
          rw [hs0 x fun h' => hx (hsub2 h'), inner_zero_right]]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ openSquare 0 (3 / 2)
      · simp only [hqr x hx, hBdef]
      · have a := hs0 x hx
        simp only [hBdef] at a ⊢
        rw [a, inner_zero_right, inner_zero_right]
    rw [a1]
    exact pairing_lower hg hδ2 hη.continuous hη01 ht0 hinc
  exact Bg.TranslationCore.proof q B η M ‖h‖ ((G + S) / 2) h hq hB hη.continuous hη01 hM ht0
    ht1 (fun x => sub_le_of_gradient hη.differentiable hηM x h) hB2 hlow

private lemma arith_large {M C G R S : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hS : S ≤ C * R) : (4 + 4 * M + 6 * M ^ 2) * S + 2 * G ≤
      ((4 + 4 * M + 6 * M ^ 2) * C + 2) * (R + G) := by
  have a1 : (4 + 4 * M + 6 * M ^ 2) * S ≤ (4 + 4 * M + 6 * M ^ 2) * (C * R) := by gcongr
  have a2 : 0 ≤ (4 + 4 * M + 6 * M ^ 2) * C * G := by positivity
  linarith

private lemma arith_small {M G S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (hG : 0 ≤ G) :
    4 * S ≤ (4 + 4 * M + 6 * M ^ 2) * S + 2 * G := by
  have : 0 ≤ (4 * M + 6 * M ^ 2) * S := by positivity
  linarith

/-- The increments of the gradient. -/
theorem exists_increment_bound : ∃ C : ℝ, 0 < C ∧ ∀ (g w : Plane → ℝ) (r : Plane → Plane),
    MemLp g 2 (volume.restrict (openSquare 0 2)) → IsH1 (openSquare 0 2) w r →
    (∀ φ, IsTest (openSquare 0 2) φ →
      ∫ x in openSquare 0 2, ⟪r x, ∇ φ x⟫ = ∫ x in openSquare 0 2, g x * φ x) →
    ∃ q : Plane → Plane, MemLp q 2 volume ∧ (∀ x ∈ openSquare 0 1, q x = r x) ∧ ∀ h : Plane,
      ∫⁻ x in openSquare 0 1, ‖q x - q (x - h)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖h‖ *
        (C * ((∫ x in openSquare 0 2, ‖r x‖ ^ 2) + ∫ x in openSquare 0 2, g x ^ 2))) := by
  obtain ⟨η, χ, M, hM, hη, hχ, hη01, hχ01, hη1, hχ1, hη0, hηM, hχM⟩ := exists_cutoffs
  obtain ⟨C₁, hC₁, H⟩ := exists_localized hχ hχ01 hχ1 hχM
  refine ⟨(4 + 4 * M + 6 * M ^ 2) * C₁ + 2, by positivity, fun g w r hg hw eqn => ?_⟩
  obtain ⟨ψ, q, hψ, hqr, hS⟩ := H w r hw
  have hU := isOpen_openSquare 0 2
  have hq : MemLp q 2 volume := by simpa using hψ.gradMemLp
  have hsub : openSquare (0 : Plane) 1 ⊆ openSquare 0 (3 / 2) := fun x hx i =>
    (hx i).trans (by norm_num)
  refine ⟨q, hq, fun x hx => hqr x (hsub hx), fun h => ?_⟩
  set S := ∫ x, ‖q x‖ ^ 2 with hSdef
  set R := ∫ x in openSquare 0 2, ‖r x‖ ^ 2 with hR
  set G := ∫ x in openSquare 0 2, g x ^ 2 with hG
  have hR0 : 0 ≤ R := integral_nonneg fun _ => by positivity
  have hG0 : 0 ≤ G := integral_nonneg fun _ => by positivity
  have hS0 : 0 ≤ S := integral_nonneg fun _ => by positivity
  have mp := measurePreserving_sub_right (volume : Measure Plane) h
  have hqh : MemLp (fun x => q (x - h)) 2 volume := hq.comp_measurePreserving mp
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have ht0 : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hbig := arith_large hM hC₁.le hG0 hR0 hS
  rcases le_or_gt ‖h‖ 1 with ht1 | ht1
  swap
  · have b1 : ∫ x, ‖q x - q (x - h)‖ ^ 2 ≤ 4 * S := integral_increment_le hq h
    have hd : MemLp (fun x => q x - q (x - h)) 2 volume := hq.sub hqh
    refine lintegral_le_of_integral_le hd (b1.trans ?_)
    have b2 := (arith_small hM hS0 hG0).trans hbig
    have b3 : 0 ≤ ((4 + 4 * M + 6 * M ^ 2) * C₁ + 2) * (R + G) :=
      mul_nonneg (by positivity) (add_nonneg hR0 hG0)
    exact b2.trans (le_mul_of_one_le_left b3 ht1.le)
  have key := localized_increment_le hη hη01 hη0 hηM hM hψ hqr hg hw.gradMemLp eqn ht0 ht1
  have hF : MemLp (fun x => η x • (q (x - h) - q x)) 2 volume := by
    refine (hqh.sub hq).of_le (hη.continuous.aestronglyMeasurable.smul
      (hqh.sub hq).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hη01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  refine le_trans (le_of_eq ?_) (lintegral_le_of_integral_le (S := openSquare 0 1) hF
    (key.trans ?_))
  · refine setLIntegral_congr_fun (isOpen_openSquare 0 1).measurableSet fun x hx => ?_
    simp only [hη1 x hx, one_smul]
    rw [← enorm_neg, neg_sub]
  · gcongr
    refine le_trans (le_of_eq ?_) hbig
    ring

end PlanarDrift.FracNorms
