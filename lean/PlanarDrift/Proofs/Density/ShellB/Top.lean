module

public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Density.ShellB.Tiles
public import PlanarDrift.Statements.Good.Harnack
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The last octave in Step 4 of Proposition 9.7, §9.3: in a good square of side `16 s` at the
length `s` the averages of a positive solution with the weight `ψ_s(· - a)` are almost constant for
`|a|` much smaller than `s`. Inputs: Theorem 8.9, (9.2). -/

public section

open MeasureTheory Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.DensShellB

/-- `ψ_s` is Lipschitz with a constant `L s⁻³`. -/
lemma ring_lipschitz (hR : Density.Ring.Stmt) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, 0 < s → ∀ x y : Plane,
    |ringDensity s x - ringDensity s y| ≤ L * (s ^ 3)⁻¹ * ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := hR
  obtain ⟨L, hL⟩ := h2 1
  refine ⟨max L 0, le_max_right _ _, fun s hs x y => ?_⟩
  have hd : Differentiable ℝ (ringDensity s) := (h1 s hs).1.differentiable (by simp)
  refine (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  rw [← norm_iteratedFDeriv_one]
  exact ((hL s hs z).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The integral of the density over a disk of radius `2s`, with a smooth weight, §9.1. -/
lemma exists_cutoff_integral (hD : Gauge.Density.Stmt) (hS : Density.SmallAverage.Stmt) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (η σ s δ : ℝ) (b : Drift), IsGoodSquare η σ s δ b 0 (16 * s) →
      ∃ θ : Plane → ℝ, (∀ x, 0 ≤ θ x) ∧ (∀ x, ‖x‖ ≤ 2 * s → θ x = 1) ∧
        Integrable (fun x => density η b s x * θ x) ∧
        ∫ x, density η b s x * θ x ≤ A * s ^ 2 := by
  obtain ⟨B, hB⟩ := Bg.Cutoff.proof
  refine ⟨36 + 2 * max (B 1) 0, by positivity, fun η σ s δ b hG => ?_⟩
  have hs := hG.length_pos
  obtain ⟨θ, h1, h2, h3, h4⟩ := hB 0 (4 * s) (6 * s) (by linarith) (by linarith)
  have hsub : openSquare 0 (6 * s) ⊆ openSquare 0 (16 * s) := fun x hx i =>
    (hx i).trans (by linarith)
  have hT : IsTest (openSquare 0 (16 * s)) θ := ⟨h1.contDiff, h1.compact, h1.support.trans hsub⟩
  obtain ⟨d1, -⟩ := density_facts hD hG.eta_pos.le hs b
  have iθ : Integrable θ := h1.contDiff.continuous.integrable_of_hasCompactSupport h1.compact
  have iρ : Integrable fun x => density η b s x * θ x :=
    (d1.mul h1.contDiff.continuous).integrable_of_hasCompactSupport h1.compact.mul_left
  refine ⟨θ, fun x => (h2 x).1, fun x hx => h3 x fun i => ?_, iρ, ?_⟩
  · have := EuclideanSpace.norm_eq x ▸ hx
    have h5 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  have hvol : volume.real (openSquare (0 : Plane) (6 * s)) = 36 * s ^ 2 := by
    rw [Hoelder.volume_real_openSquare 0 (by linarith)]; ring
  have hfin : volume (openSquare (0 : Plane) (6 * s)) < ⊤ :=
    (square_volume_ne_top 0 (by linarith)).lt_top
  have hout : ∀ x, x ∉ openSquare (0 : Plane) (6 * s) → x ∉ tsupport θ := fun x hx h =>
    hx (h1.support h)
  have e1 : ∫ x, θ x ≤ 36 * s ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare (0 : Plane) (6 * s))
      fun x hx => image_eq_zero_of_notMem_tsupport (hout x hx)]
    have := norm_setIntegral_le_of_norm_le_const (C := 1) hfin (f := θ) fun x _ => by
      rw [Real.norm_of_nonneg (h2 x).1]; exact (h2 x).2
    rw [hvol, one_mul] at this
    exact (le_abs_self _).trans this
  have e2 : ∫ x, ‖∇ θ x‖ ≤ max (B 1) 0 / (2 * s) * (36 * s ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare (0 : Plane) (6 * s))
      fun x hx => ?_]
    · have := norm_setIntegral_le_of_norm_le_const (C := max (B 1) 0 / (2 * s)) hfin
        (f := fun x => ‖∇ θ x‖) fun x _ => by
          rw [norm_norm, Basic.norm_gradient_eq_iteratedFDeriv]
          refine (h4 1 x).trans ?_
          rw [pow_one, show 6 * s - 4 * s = 2 * s by ring]
          gcongr
          exact le_max_left _ _
      rw [hvol] at this
      exact (le_abs_self _).trans this
    · rw [norm_eq_zero, gradient, fderiv_of_notMem_tsupport ℝ (hout x hx), map_zero]
  have e3 := (abs_le.1 (hS.1 η σ s δ b 0 (16 * s) hG θ hT)).2
  have e4 : ∫ x, (density η b s x - 1) * θ x = (∫ x, density η b s x * θ x) - ∫ x, θ x := by
    rw [← integral_sub iρ iθ]; congr 1; funext x; ring
  have e5 : δ * (s ^ 2 / (16 * s)) * ∫ x, ‖∇ θ x‖ ≤ 2 * max (B 1) 0 * s ^ 2 := by
    have h5 : δ * (s ^ 2 / (16 * s)) ≤ 1 * (s ^ 2 / (16 * s)) :=
      mul_le_mul_of_nonneg_right hG.delta_mem.2 (by positivity)
    have h0 : 0 ≤ max (B 1) 0 := le_max_right _ _
    calc _ ≤ 1 * (s ^ 2 / (16 * s)) * (max (B 1) 0 / (2 * s) * (36 * s ^ 2)) := by
          refine mul_le_mul h5 e2 (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = 9 / 8 * max (B 1) 0 * s ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  rw [e4] at e3
  linarith

/-- The averages of a positive solution at the length `s` of a good square of side `16 s`, for two
centres with distance much smaller than `s`, §9.3. -/
lemma exists_top (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt)
    (hV : Density.GoodScale.Stmt) (hS : Density.SmallAverage.Stmt) (hH : Good.Harnack.Stmt) :
    ∃ δ₀ ∈ Ioc (0 : ℝ) 1, ∃ A : ℝ, 0 ≤ A ∧ ∀ (η σ s : ℝ) (b : Drift) (w : Plane → ℝ),
      IsGoodSquare η σ s δ₀ b 0 (16 * s) → w ∈ posSols η b (ball 0 (4 * s)) →
      ∀ a : Plane, ‖a‖ ≤ s →
        |(∫ x, ringDensity s (x - a) * w x) - ∫ x, ringDensity s (x - 0) * w x| ≤
          A * (‖a‖ / s) * ∫ x, ringDensity s (x - 0) * w x := by
  obtain ⟨L, hL, hlip⟩ := ring_lipschitz hR
  obtain ⟨B, hB, hcut⟩ := exists_cutoff_integral hD hS
  obtain ⟨δ₁, hδ₁, hav⟩ := hS.2
  have hcoord : ∀ (x : Plane) (i : Fin 2), |x i| ≤ ‖x‖ := fun x i => by
    simpa using PiLp.norm_apply_le x i
  obtain ⟨δ₂, H, hδ₂, hH0, hH⟩ := hH (ball 0 (1 / 4)) (closedBall 0 (1 / 8)) isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun x hx i => by
      rw [mem_ball, dist_zero_right] at hx
      simp only [PiLp.zero_apply, sub_zero]
      linarith [hcoord x i])
    (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num))
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂, (min_le_left _ _).trans hδ₁.2⟩, 2 * L * H ^ 2 * B,
    by positivity, fun η σ s b w hG hw a ha => ?_⟩
  have hs := hG.length_pos
  obtain ⟨d1, d2⟩ := density_facts hD hG.eta_pos.le hs b
  obtain ⟨p, hp⟩ := hw.1
  have hc := hp.continuousOn
  have hmem : ∀ x : Plane, ‖x‖ ≤ 2 * s → x ∈ ball (0 : Plane) (4 * s) := fun x hx => by
    rw [mem_ball, dist_zero_right]; linarith
  -- Harnack's inequality
  have himg : (fun y : Plane => 0 + (16 * s) • y) '' ball 0 (1 / 4) ⊆ ball 0 (4 * s) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_zero_right] at hy ⊢
    simp only [zero_add]
    rw [ norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have himg' : (fun y : Plane => 0 + (16 * s) • y) '' ball 0 (1 / 4) = ball 0 (4 * s) := by
    refine himg.antisymm fun x hx => ⟨(16 * s)⁻¹ • x, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith : 0 ≤ 16 * s),
        inv_mul_lt_iff₀ (by linarith)]
      linarith
    · simp only [zero_add]
      rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have hhar : ∀ x x' : Plane, ‖x‖ ≤ 2 * s → ‖x'‖ ≤ 2 * s →
      w x / density η b s x ≤ H * (w x' / density η b s x') := by
    intro x x' hx hx'
    have hK : ∀ x : Plane, ‖x‖ ≤ 2 * s → (16 * s)⁻¹ • x ∈ closedBall (0 : Plane) (1 / 8) := by
      intro x hx
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg (by linarith : 0 ≤ 16 * s), inv_mul_le_iff₀ (by linarith)]
      linarith
    have := hH η σ s _ b 0 (16 * s) hG (min_le_right _ _) w (by rw [himg']; exact hw) _ (hK x hx) _
      (hK x' hx')
    simpa only [zero_add, smul_smul, mul_inv_cancel₀ (by linarith : (16 : ℝ) * s ≠ 0), one_smul]
      using this
  obtain ⟨q, hq⟩ : ∃ q, q = w 0 / density η b s 0 := ⟨_, rfl⟩
  have h00 : ‖(0 : Plane)‖ ≤ 2 * s := by rw [norm_zero]; linarith
  have hq0 : 0 < q := by rw [hq]; exact div_pos (hw.2 0 (hmem 0 h00)) (d2 0)
  have up : ∀ x : Plane, ‖x‖ ≤ 2 * s → w x ≤ H * q * density η b s x := fun x hx => by
    have := hhar x 0 hx h00
    rwa [← hq, div_le_iff₀ (d2 x)] at this
  have low : ∀ x : Plane, ‖x‖ ≤ 2 * s → q / H * density η b s x ≤ w x := fun x hx => by
    have h1 := hhar 0 x h00 hx
    rw [← hq] at h1
    rw [← le_div_iff₀ (d2 x), div_le_iff₀ hH0]
    linarith
  -- the lower bound
  have hcb : closedBall (0 : Plane) s ⊆ ball 0 (4 * s) := closedBall_subset_ball (by linarith)
  have hJ : q / (2 * H) ≤ ∫ x, ringDensity s (x - 0) * w x := by
    have h1 := (isAvg_ring hR hs 0).mono (u := fun x => q / H * density η b s x)
      (d1.const_mul _).continuousOn (hc.mono hcb) fun x hx => low x (by
        rw [mem_closedBall, dist_zero_right] at hx; linarith)
    have h2 := (hav η σ s b 0 0 (16 * s) s (hV.2 η σ s _ _ b 0 _ (min_le_left _ _) hδ₁.2 hG)
      (by linarith) fun x hx i => by
        rw [mem_ball, dist_zero_right] at hx
        simp only [PiLp.zero_apply, sub_zero]
        linarith [hcoord x i]).1
    have e : ∫ x, ringDensity s (x - 0) * (q / H * density η b s x) =
        q / H * ∫ x, density η b s x * ringDensity s (x - 0) := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [e] at h1
    refine le_trans ?_ h1
    have h3 : q / (2 * H) = q / H * (1 / 2) := by field_simp
    rw [h3]
    gcongr
  -- the difference
  obtain ⟨θ, t1, t2, t3, t4⟩ := hcut η σ s _ b hG
  have hsupp : ∀ c : Plane, ‖c‖ ≤ s → ∀ x : Plane, 2 * s < ‖x‖ → ringDensity s (x - c) = 0 := by
    intro c hc' x hx
    refine (isAvg_ring hR hs c).support x fun h => ?_
    rw [mem_closedBall, dist_eq_norm] at h
    linarith [norm_sub_norm_le x c]
  have hsub : ∀ c : Plane, ‖c‖ ≤ s → closedBall c s ⊆ ball (0 : Plane) (4 * s) := fun c hc' =>
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hs0 : ‖(0 : Plane)‖ ≤ s := by rw [norm_zero]; exact hs.le
  have i1 := (isAvg_ring hR hs a).integrable (hc.mono (hsub a ha))
  have i0 := (isAvg_ring hR hs 0).integrable (hc.mono (hsub 0 hs0))
  have hdiff : |(∫ x, ringDensity s (x - a) * w x) - ∫ x, ringDensity s (x - 0) * w x| ≤
      L * (s ^ 3)⁻¹ * ‖a‖ * (H * q) * ∫ x, density η b s x * θ x := by
    rw [← integral_sub i1 i0, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (t3.const_mul _) (.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ (2 * s) with hx | hx
    · have h1 := hlip s hs (x - a) (x - 0)
      have e : ‖x - a - (x - 0)‖ = ‖a‖ := by
        rw [show x - a - (x - 0) = -a by abel, norm_neg]
      rw [e] at h1
      rw [← sub_mul, norm_mul, t2 x hx, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hw.2 x (hmem x hx)), mul_assoc _ (H * q)]
      exact mul_le_mul h1 (up x hx) (hw.2 x (hmem x hx)).le (by positivity)
    · rw [hsupp a ha x hx, hsupp 0 hs0 x hx, zero_mul, sub_zero, norm_zero]
      have := mul_nonneg (d2 x).le (t1 x)
      positivity
  refine hdiff.trans ?_
  calc _ ≤ L * (s ^ 3)⁻¹ * ‖a‖ * (H * q) * (B * s ^ 2) := by gcongr
    _ = 2 * L * H ^ 2 * B * (‖a‖ / s) * (q / (2 * H)) := by field_simp
    _ ≤ _ := by gcongr

/-- `|log x - log y| ≤ 2 ε`, if `|x - y| ≤ ε y` and `ε ≤ 1/2`. -/
lemma abs_log_sub_log_le {x y ε : ℝ} (hy : 0 < y) (h : |x - y| ≤ ε * y) (hε : ε ≤ 1 / 2) :
    |Real.log x - Real.log y| ≤ 2 * ε := by
  rw [abs_le] at h
  have hx : y / 2 ≤ x := by nlinarith [h.1]
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx0)
  rw [Real.log_div hx0.ne' hy.ne'] at h1
  rw [Real.log_div hy.ne' hx0.ne'] at h2
  have hε0 : 0 ≤ ε := by
    by_contra h0
    nlinarith [h.1, h.2, not_le.1 h0]
  have h3 : x / y - 1 ≤ ε := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy]; linarith [h.2]
  have h4 : y / x - 1 ≤ 2 * ε := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx0]; nlinarith [h.1]
  rw [abs_le]
  constructor <;> linarith

end PlanarDrift.DensShellB
