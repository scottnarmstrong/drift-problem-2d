module

public import PlanarDrift.Proofs.Bg.Harnack.Log
public import PlanarDrift.Proofs.Bg.Harnack.CircleOsc
public import PlanarDrift.Proofs.Bg.SpacesNew.Local
public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import Mathlib.Analysis.Real.Pi.Bounds
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! The target `Bg.Harnack` (`b.harnack.classical`, §9.2, §10.1, §10.2): Harnack's inequality
for nonnegative solutions of `∇·(∇w + w β) = 0` in a disk. The proof is not the one in the docstring
of the statement: the drift is not removed by a quotient `w/φ`, and there is no chain of disks. The
logarithm of `w + ε` satisfies the maximum and the minimum principle up to an error bounded by a
multiple of `B R` (`Harnack/Levels.lean`, `Harnack/Log.lean`), and there is a circle on which its
oscillation is bounded (`Harnack/CircleOsc.lean`). The hypothesis is Sobolev's inequality of
`W^{1,1}` in `L²`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace Real

namespace PlanarDrift

namespace HarnackProof

/-- The oscillation of `log (w + ε)` in a disk. -/
theorem Setting.exists_osc {U : Set Plane} {w : Plane → ℝ} {p β : Plane → Plane} {B ε C : ℝ}
    (H : Setting U w p β B) (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hC : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C * eLpNorm p 1 (volume.restrict U))
    {x : Plane} {a s T E L : ℝ} (hxa : Metric.closedBall x a ⊆ U) (hs : 0 < s) (hsa : s < a)
    (hT : 0 < T) (hBT : 16 * (C * B) ^ 2 * volume.real U ≤ T ^ 2)
    (hE : ∫ y in Metric.ball x a, ‖logGrad w p ε y‖ ^ 2 ≤ E) (hL : 0 ≤ L)
    (hLE : a * (2 * π * E) < L ^ 2 * (a - s)) :
    ∃ m M : ℝ, M - m ≤ L + 2 * T ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x s), Real.log (w y + ε) ∈ Icc m M := by
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ ρ, ρ < a → ∀ K, ∀ (G : Plane → ℝ) (r : Plane → Plane),
      G = (Metric.ball x ρ).indicator (fun y => max (σ * Real.log (w y + ε) - K) 0) →
      r = (Metric.ball x ρ).indicator ({y | K < σ * Real.log (w y + ε)}.indicator
        fun y => σ • logGrad w p ε y) → IsH10 U G r →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), σ * Real.log (w y + ε) ≤ K + T := by
    intro σ hσ ρ hρ K G r hG hr h
    have hsub : Metric.ball x ρ ⊆ U := (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hρ.le)).trans hxa
    have h1 := ae_le_of_levels hC0 hC H.isOpen H.isBounded h (Eventually.of_forall fun y => by
      rw [hG]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) y) H.pos hT hBT
      fun t ht => H.levels_log hε hσ hG hr h ht
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
      ae_restrict_mem measurableSet_ball] with y hy hyB
    rw [hG, indicator_of_mem hyB] at hy
    linarith [le_max_left (σ * Real.log (w y + ε) - K) 0]
  refine exists_osc_of_circles H.isOpen H.isBounded (H.isH1_log hε) hxa hs hsa
    (fun ρ _ hρ K h => ?_) (fun ρ _ hρ K h => ?_) hE hL hLE
  · have h1 := key 1 (Or.inl rfl) ρ hρ K _ _ rfl rfl (by
      simp only [one_mul, one_smul]
      exact h)
    simpa only [one_mul] using h1
  · have h1 := key (-1) (Or.inr rfl) ρ hρ K _ _ rfl rfl (by
      simp only [neg_one_mul, neg_one_smul]
      exact h)
    exact h1.mono fun y hy => by simpa only [neg_one_mul, Pi.neg_apply] using hy

/-- `H¹_loc` of an open set is contained in `H¹` of the open sets whose closure is a compact
subset. -/
theorem isH1_of_isH1Loc {Ω U : Set Plane} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hUΩ : closure U ⊆ Ω) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1Loc Ω u p) : IsH1 U u p := by
  have hsq : ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧ IsH1 V u p := by
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
    refine ⟨openSquare x δ, Spaces.isOpen_openSquare x δ, fun i => by simpa using hδ,
      h x δ ((closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans hsub)⟩
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left hδ.le]
    have h0 := hy 0
    have h1 := hy 1
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [abs_lt] at h0 h1
    linarith only [sq_lt_sq' h0.1 h0.2, sq_lt_sq' h1.1 h1.2, sq_nonneg δ]
  have hmem : ∀ {E : Type} [NormedAddCommGroup E] (f : Plane → E),
      (∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧ MemLp f 2 (volume.restrict V)) →
      MemLp f 2 (volume.restrict U) := by
    intro E _ f hf
    refine MemLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
      (hb.isCompact_closure.induction_on (p := fun V => MemLp f 2 (volume.restrict V))
        (by simp) (fun s t hst ht => ht.mono_measure (Measure.restrict_mono hst le_rfl))
        (fun s t hs ht => ?_) fun x hx => ?_)
    · have h1 := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
      have h2 := (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht
      exact (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_union_iff.2
        ⟨hs.aestronglyMeasurable, ht.aestronglyMeasurable⟩)).mpr (IntegrableOn.union h1 h2)
    · obtain ⟨V, hV, hxV, hfV⟩ := hf x (hUΩ hx)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), hfV⟩
  refine Bg.H1Local.proof U hU u p (hmem u fun x hx => ?_) (hmem p fun x hx => ?_)
    fun x hx => hsq x (hUΩ (subset_closure hx))
  · obtain ⟨V, h1, h2, h3⟩ := hsq x hx
    exact ⟨V, h1, h2, h3.memLp⟩
  · obtain ⟨V, h1, h2, h3⟩ := hsq x hx
    exact ⟨V, h1, h2, h3.gradMemLp⟩

/-- An equation for a field in `L²` holds for `H¹₀` if it holds for test functions. -/
theorem integral_inner_eq_zero {U : Set Plane} {F : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ → ∫ x in U, ⟪F x, ∇ φ x⟫ = 0) {v : Plane → ℝ} {s : Plane → Plane}
    (hv : IsH10 U v s) : ∫ x in U, ⟪F x, s x⟫ = 0 := by
  obtain ⟨φ, hφ, -, h2⟩ := hv.approx
  have hφm : ∀ n, MemLp (∇ (φ n)) 2 (volume.restrict U) := fun n => (hφ n).memLp_gradient 2 _
  have hlim : Tendsto (fun n => ∫ x in U, ‖∇ (φ n) x - s x‖ * ‖F x‖) atTop (𝓝 0) := by
    have h3 := Spaces.tendsto_integral_mul (μ := volume.restrict U)
      (f := fun n x => ‖∇ (φ n) x - s x‖) (f₀ := fun _ => 0) (g := fun x => ‖F x‖)
      (fun n => ((hφm n).sub hv.gradMemLp).norm) MemLp.zero' hF.norm
      (h2.congr fun n => by
        simp only [sub_zero]
        exact (eLpNorm_norm _ ((hφm n).sub hv.gradMemLp).aestronglyMeasurable).symm)
    simpa using h3
  have hle : ∀ n, |∫ x in U, ⟪F x, s x⟫| ≤ ∫ x in U, ‖∇ (φ n) x - s x‖ * ‖F x‖ := by
    intro n
    have e : ∫ x in U, ⟪F x, s x⟫ = -∫ x in U, ⟪F x, ∇ (φ n) x - s x⟫ := by
      simp only [inner_sub_right]
      rw [integral_sub (DirichletAux.integrable_inner hF (hφm n))
        (DirichletAux.integrable_inner hF hv.gradMemLp),
        h _ (hφ n), zero_sub, neg_neg]
    rw [e, abs_neg]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (DirichletAux.integrable_inner hF ((hφm n).sub hv.gradMemLp)).abs
      (((hφm n).sub hv.gradMemLp).norm.integrable_mul (q := 2) hF.norm) fun x => ?_)
    exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
  exact abs_nonpos_iff.1 (ge_of_tendsto' hlim hle)

end HarnackProof

open HarnackProof

/-- `b.harnack.classical`, (9.9), from Sobolev's inequality `Bg.SobolevW11`. -/
theorem Bg.Harnack.proof_of (hSob : Bg.SobolevW11.Stmt) : Bg.Harnack.Stmt := by
  intro A
  obtain ⟨C', hC'⟩ := hSob
  obtain ⟨Cθ, hθ⟩ := Bg.Cutoff.proof
  set C := |C'| with hCdef
  have hC : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C * eLpNorm p 1 (volume.restrict U) :=
    fun U u p hU h => (hC' U u p hU h).trans (by gcongr; exact le_abs_self _)
  set A₁ := |A| + 1 with hA₁
  set E := 100 * (A₁ ^ 2 + 25 * Cθ 1 ^ 2) with hE
  set L := √(70 * E) + 1 with hL
  set T := √(160 * (C * A₁) ^ 2) + 1 with hT
  refine ⟨Real.exp (L + 2 * T), fun z R B β p w hR hBR hβ hbd hw heq => ?_⟩
  have hE0 : 0 ≤ E := by positivity
  have hsqrt : ∀ y : ℝ, 0 ≤ y → y + 1 ≤ (√y + 1) ^ 2 := fun y hy => by
    rw [add_sq, Real.sq_sqrt hy]
    linarith only [Real.sqrt_nonneg y]
  have hL2 : 70 * E + 1 ≤ L ^ 2 := hsqrt _ (mul_nonneg (by norm_num) hE0)
  have hT2 : 160 * (C * A₁) ^ 2 ≤ T ^ 2 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (hsqrt _ (mul_nonneg (by norm_num) (sq_nonneg _)))
  set Ω := Metric.ball z (2 * R) with hΩ
  set U := Metric.ball z (7 / 4 * R) with hU
  have hUΩ' : closure U ⊆ Ω := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith))
  have hUΩ : U ⊆ Ω := subset_closure.trans hUΩ'
  have hμ : volume.restrict U ≤ volume.restrict Ω := Measure.restrict_mono hUΩ le_rfl
  -- a positive bound for the drift
  have hB0 : 0 ≤ B := by
    have : (ae (volume.restrict Ω)).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume z (by linarith)).ne'
    obtain ⟨x, hx⟩ := hbd.exists
    exact (norm_nonneg _).trans hx.1
  set B₁ := B + R⁻¹ with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  have hB₁R : B₁ * R ≤ A₁ := by
    rw [hB₁, add_mul, inv_mul_cancel₀ hR.ne']
    linarith [le_abs_self A]
  have hB₁R2 : (B₁ * R) ^ 2 ≤ A₁ ^ 2 := pow_le_pow_left₀ (by positivity) hB₁R 2
  have hw1 : IsH1 U w p := isH1_of_isH1Loc Metric.isOpen_ball Metric.isOpen_ball
    Metric.isBounded_ball hUΩ' hw
  have hbdU : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ B ∧ 0 ≤ w x := ae_mono hμ hbd
  have hwβ : MemLp (fun x => w x • β x) 2 (volume.restrict U) :=
    MemLp.of_le_mul (c := B) hw1.memLp
      (hw1.memLp.aestronglyMeasurable.smul (hβ.mono_measure hμ)) (hbdU.mono fun x hx => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))
  have H : Setting U w p β B₁ :=
    { isOpen := Metric.isOpen_ball
      isBounded := Metric.isBounded_ball
      isH1 := hw1
      nonneg := hbdU.mono fun x hx => hx.2
      meas := hβ.mono_measure hμ
      bound := hbdU.mono fun x hx => hx.1.trans (by rw [hB₁]; linarith [inv_pos.2 hR])
      pos := hB₁0
      eqn := fun v s hv => integral_inner_eq_zero (hw1.gradMemLp.add hwβ) (fun φ hφ => by
        rw [← heq φ (hφ.mono hUΩ)]
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hUΩ
          (fun x hx => by rw [hφ.gradient_eq_zero_of_notMem hx.2, inner_zero_right]) |>.symm) hv }
  -- the area
  have hvol : volume.real U ≤ 10 * R ^ 2 := by
    rw [hU, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    refine (mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (sq_nonneg _)).trans ?_
    linarith only [sq_nonneg R]
  have hvol0 : 0 ≤ volume.real U := measureReal_nonneg
  -- the cutoff function
  obtain ⟨θ, hθt, hθ01, hθ1, hθd⟩ := hθ z (11 / 5 * R) (12 / 5 * R) (by positivity) (by linarith)
  have hθU : IsTest U θ := hθt.mono fun x hx => by
    rw [hU, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_lt' (by positivity)]
    have h0 := hx 0
    have h1 := hx 1
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [abs_lt] at h0 h1
    linarith only [sq_lt_sq' h0.1 h0.2, sq_lt_sq' h1.1 h1.2, sq_nonneg R]
  have hθg : ∀ x, ‖∇ θ x‖ ^ 2 ≤ 25 * Cθ 1 ^ 2 / R ^ 2 := by
    intro x
    have h1 := hθd 1 x
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    have h2 : ‖∇ θ x‖ = ‖fderiv ℝ θ x‖ :=
      (InnerProductSpace.toDual ℝ Plane).symm.norm_map _
    rw [h2]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
    field_simp
    ring
  have hsub : Metric.closedBall z (11 / 10 * R) ⊆ U :=
    Metric.closedBall_subset_ball (by linarith)
  -- the logarithm
  have hosc : ∀ ε : ℝ, 0 < ε → ∃ m M : ℝ, M - m ≤ L + 2 * T ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball z R), Real.log (w y + ε) ∈ Icc m M := by
    intro ε hε
    refine H.exists_osc hε (abs_nonneg _) hC hsub hR (by linarith) (by positivity) ?_ (E := E) ?_
      (by positivity) ?_
    · calc 16 * (C * B₁) ^ 2 * volume.real U ≤ 16 * (C * B₁) ^ 2 * (10 * R ^ 2) := by gcongr
        _ = 160 * C ^ 2 * (B₁ * R) ^ 2 := by ring
        _ ≤ 160 * C ^ 2 * A₁ ^ 2 := by gcongr
        _ = 160 * (C * A₁) ^ 2 := by ring
        _ ≤ T ^ 2 := hT2
    · have hen := H.energy_log hε hθU
      have hqi : Integrable (fun x => ‖θ x • logGrad w p ε x‖ ^ 2) (volume.restrict U) := by
        have hq := (H.isH1_log hε).gradMemLp
        have hm : MemLp (fun x => θ x • logGrad w p ε x) 2 (volume.restrict U) :=
          hq.of_le (hθU.continuous.aestronglyMeasurable.smul hq.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [norm_smul, Real.norm_of_nonneg (hθ01 x).1]
              exact mul_le_of_le_one_left (norm_nonneg _) (hθ01 x).2)
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have h1 : ∫ y in Metric.ball z (11 / 10 * R), ‖logGrad w p ε y‖ ^ 2 ≤
          ∫ x in U, ‖θ x • logGrad w p ε x‖ ^ 2 := by
        rw [setIntegral_congr_fun measurableSet_ball
          (g := fun x => ‖θ x • logGrad w p ε x‖ ^ 2) fun x hx => ?_]
        · exact setIntegral_mono_set hqi (Eventually.of_forall fun x => sq_nonneg _)
            (Metric.ball_subset_closedBall.trans hsub).eventuallyLE
        · have : θ x = 1 := hθ1 x fun i => by
            have h2 := PiLp.norm_apply_le (x - z) i
            rw [Metric.mem_ball, dist_eq_norm] at hx
            rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
            linarith
          simp only [this, one_smul]
      have : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
      have h2 : ∫ x in U, (B₁ ^ 2 * θ x ^ 2 + ‖∇ θ x‖ ^ 2) ≤
          (B₁ ^ 2 + 25 * Cθ 1 ^ 2 / R ^ 2) * volume.real U := by
        refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          (integrable_const (B₁ ^ 2 + 25 * Cθ 1 ^ 2 / R ^ 2)) (Eventually.of_forall fun x =>
            ?_)).trans (le_of_eq ?_)
        · exact add_le_add (mul_le_of_le_one_right (sq_nonneg _)
            (pow_le_one₀ (hθ01 x).1 (hθ01 x).2)) (hθg x)
        · rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h3 : (B₁ ^ 2 + 25 * Cθ 1 ^ 2 / R ^ 2) * (10 * R ^ 2) =
          10 * ((B₁ * R) ^ 2 + 25 * Cθ 1 ^ 2) := by field_simp
      have h4 : (B₁ ^ 2 + 25 * Cθ 1 ^ 2 / R ^ 2) * volume.real U ≤
          (B₁ ^ 2 + 25 * Cθ 1 ^ 2 / R ^ 2) * (10 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hvol (add_nonneg (sq_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
      rw [hE]
      linarith only [hen, h1, h2, h3, h4, hB₁R2, sq_nonneg A₁, sq_nonneg (Cθ 1)]
    · have h5 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (mul_nonneg hE0 hR.le)
      have h6 := mul_le_mul_of_nonneg_right hL2 hR.le
      linarith only [h5, h6, mul_nonneg hE0 hR.le, hR]
  -- the limit `ε → 0`
  choose! m M hmM hmem using hosc
  have hall : ∀ᵐ y ∂volume.restrict (Metric.ball z R), 0 ≤ w y ∧ ∀ n : ℕ,
      Real.log (w y + 1 / ((n : ℝ) + 1)) ∈
        Icc (m (1 / ((n : ℝ) + 1))) (M (1 / ((n : ℝ) + 1))) :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by linarith))
      H.nonneg).and (ae_all_iff.2 fun n => hmem _ (by positivity))
  filter_upwards [hall] with x hx
  filter_upwards [hall] with y hy
  have hn : ∀ n : ℕ, w x + 1 / ((n : ℝ) + 1) ≤
      Real.exp (L + 2 * T) * (w y + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 0 < w x + 1 / ((n : ℝ) + 1) := by linarith [hx.1]
    have h2 : 0 < w y + 1 / ((n : ℝ) + 1) := by linarith [hy.1]
    rw [← Real.log_le_log_iff h1 (mul_pos (Real.exp_pos _) h2),
      Real.log_mul (Real.exp_pos _).ne' h2.ne', Real.log_exp]
    linarith [(hx.2 n).2, (hy.2 n).1, hmM _ hn0]
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ => w x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (w x)) := by
    simpa using hlim.const_add (w x)
  have h2 : Tendsto (fun n : ℕ => Real.exp (L + 2 * T) * (w y + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.exp (L + 2 * T) * w y)) := by
    simpa using (hlim.const_add (w y)).const_mul (Real.exp (L + 2 * T))
  exact le_of_tendsto_of_tendsto' h1 h2 hn

end PlanarDrift
