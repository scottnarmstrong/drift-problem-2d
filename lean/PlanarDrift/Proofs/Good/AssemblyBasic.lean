module

public import PlanarDrift.Proofs.Elliptic.CoeffMono
public import PlanarDrift.Proofs.Bg.Spaces.Affine
public import PlanarDrift.Proofs.Bg.Spaces.Local
public import PlanarDrift.Proofs.Bg.SpacesNew.Potential
public import PlanarDrift.Statements.Good.Dirichlet
public import PlanarDrift.Statements.Good.Harnack
public import PlanarDrift.Statements.Good.Ratios
public import PlanarDrift.Statements.Good.Squares
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Section 8, assembly, first part: gauged squares and their subsquares (`Good.Smaller`), and the
propositions for good squares from those for gauged squares: Proposition 4.6, Theorem 8.9,
Proposition 4.7,
p.EX.averages. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

/-! ### Squares -/

theorem mem_openSquare_affine {z x y : Plane} {S l : ℝ} (hS : 0 < S) :
    x + S • y ∈ openSquare (x + S • z) (S * l) ↔ y ∈ openSquare z l := by
  simp only [openSquare, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [show x i + S * y i - (x i + S * z i) = S * (y i - z i) by ring, abs_mul, abs_of_pos hS,
    mul_div_assoc]
  exact mul_lt_mul_iff_right₀ hS

theorem image_openSquare_unit (x : Plane) {S : ℝ} (hS : 0 < S) (l : ℝ) :
    (fun y => x + S • y) '' openSquare 0 l = openSquare x (S * l) := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using (mem_openSquare_affine (x := x) hS).2 hy
  · intro hw
    refine ⟨S⁻¹ • (w - x), ?_, by simp [smul_smul, hS.ne']⟩
    rw [← mem_openSquare_affine (x := x) hS]
    simpa [smul_smul, hS.ne'] using hw

theorem openSquare_mono (z : Plane) {l l' : ℝ} (h : l ≤ l') : openSquare z l ⊆ openSquare z l' :=
  fun _ hx i => (hx i).trans_le (by linarith)

/-- The closure of a square is contained in a larger concentric one. -/
theorem closure_openSquare_subset (z : Plane) {l l' : ℝ} (h : l < l') :
    closure (openSquare z l) ⊆ openSquare z l' := by
  have hc : IsClosed {x : Plane | ∀ i, |x i - z i| ≤ l / 2} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    fun_prop
  refine (closure_minimal (t := {x : Plane | ∀ i, |x i - z i| ≤ l / 2})
    (fun x hx i => (hx i).le) hc).trans
    fun x hx i => ?_
  exact (hx i).trans_lt (by linarith)

/-! ### Subsquares of a gauged square -/

theorem IsLocalGauge.mono {U V : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsLocalGauge U r β ρ k e) (hVo : IsOpen V) (hV : V ⊆ U) : IsLocalGauge V r β ρ k e where
  isCoeff := h.isCoeff.mono hV
  contDiffOn := h.contDiffOn.mono hV
  divergence_eq x hx := h.divergence_eq x (hV hx)
  curl_eq x hx := h.curl_eq x (hV hx)
  current := by
    obtain ⟨p, q, hp, hq, he⟩ := h.current
    exact ⟨p, q, IsH1.mono hVo hV hp, IsH1.mono hVo hV hq,
      ae_restrict_of_ae_restrict_of_subset hV he⟩

/-- The normalized Hölder norm does not increase when the square becomes smaller. -/
theorem holderNorm_mono {α : ℝ} (hα : 0 ≤ α) {z z' : Plane} {l l' : ℝ} (hl' : 0 ≤ l') (hl : l' ≤ l)
    (h : openSquare z' l' ⊆ openSquare z l) (f : Plane → Plane) :
    holderNorm α z' l' f ≤ holderNorm α z l f := by
  unfold holderNorm
  refine add_le_add (biSup_mono fun x hx => h hx) (mul_le_mul' ?_ ?_)
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hl' hl hα)
  · exact (iSup₂_mono fun x _ => biSup_mono fun y hy => h hy).trans (biSup_mono fun x hx => h hx)

/-- Lemma 8.1, §8.1. -/
theorem Good.Smaller.proof : Good.Smaller.Stmt := by
  intro η b ρ k e σ r δ z z' l t h ht hsub
  have hl := h.side_pos
  have ht0 := ht.1
  refine ⟨h.eta_pos, h.measurable, h.norm_le, h.length_pos, by positivity, h.sigma_mem,
    div_pos h.delta_pos ht0, h.gauge.mono (Spaces.isOpen_openSquare _ _) hsub, ?_,
    fun y s hs hy => ?_⟩
  · have h1 : (1 + (r / (t * l)) ^ 2) * (t * l) ≤ t⁻¹ * ((1 + (r / l) ^ 2) * l) := by
      have : (1 + (r / (t * l)) ^ 2) * (t * l) = t⁻¹ * ((t ^ 2 + (r / l) ^ 2) * l) := by
        field_simp
      rw [this]
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht.2
      gcongr
    calc _ ≤ ENNReal.ofReal (t⁻¹ * ((1 + (r / l) ^ 2) * l)) * holderNorm (1 / 8) z l e :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h1) (holderNorm_mono (by norm_num) (by positivity)
            (mul_le_of_le_one_left hl.le ht.2) hsub e)
      _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal ((1 + (r / l) ^ 2) * l) *
            holderNorm (1 / 8) z l e) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal δ := by gcongr; exact h.residual
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  · refine (h.excess y s hs (hy.trans hsub)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (l / s) ^ (1 / 96 : ℝ) = t⁻¹ ^ (1 / 96 : ℝ) * (t * l / s) ^ (1 / 96 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    have h3 : t⁻¹ ^ (1 / 96 : ℝ) ≤ t⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_inv_iff₀.2 ht)
        (show (1 / 96 : ℝ) ≤ 1 by norm_num)
    have := h.delta_pos
    rw [h2, div_eq_mul_inv δ, mul_assoc]
    gcongr

/-! ### From gauged squares to good squares -/

theorem IsGoodAt.isGoodSquare {μ : Measure Drift} {η r δ S : ℝ} {x : Plane} {b : Drift}
    (h : IsGoodAt μ η r δ x S b) (hη : 0 < η) (hr : 0 < r) (hS : r ≤ S)
    (hσ : runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    IsGoodSquare η (runningDiffusivity μ η r) r δ b x S :=
  ⟨hη, hr, hS, hσ, hδ, h⟩

/-- Theorem 8.9 from its form for gauged squares. -/
theorem Good.Harnack.proof_of (hG : Good.OfGood.Stmt) (hH : Good.HarnackGauged.Stmt) :
    Good.Harnack.Stmt := by
  intro D K hD hDc hD1 hK hKD
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨δ₀, C, hδ₀, hC, hH⟩ := hH D K hD hDc hD1 hK hKD
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨δ₀ / C₁, C, by positivity, hC, fun η σ r δ b x S hg hδ => ?_⟩
  exact hH η b _ _ _ σ r (C₁ * δ) x S (hG η σ r δ b x S hg)
    (by rw [le_div_iff₀ hC₁'] at hδ; linarith)

/-- Proposition 4.7 from Theorem 8.9, §8.4. -/
theorem Good.HarnackSquare.proof_of (hH : Good.Harnack.Stmt) : Good.HarnackSquare.Stmt := by
  obtain ⟨δ₀, C, hδ₀, hC, hH⟩ := hH (openSquare 0 1) (closure (openSquare 0 (1 / 4)))
    (Spaces.isOpen_openSquare _ _) (Basic.convex_openSquare _ _).isPreconnected subset_rfl
    (Spaces.isBounded_openSquare _ _).isCompact_closure (closure_openSquare_subset _ (by norm_num))
  refine ⟨min δ₀ 1, C, by positivity, hC, fun μ η r x b hη hr hσ hg w hw y hy y' hy' => ?_⟩
  have hr0 : 0 < r := by linarith
  have key := hH η _ r (min δ₀ 1) b x r
    (IsGoodAt.isGoodSquare hg hη hr0 le_rfl hσ ⟨by positivity, min_le_right _ _⟩) (min_le_left _ _)
    w (by rwa [image_openSquare_unit x hr0, mul_one])
  have hu : ∀ v ∈ openSquare x (1 / 4 * r),
      ∃ u ∈ closure (openSquare 0 (1 / 4)), x + r • u = v := by
    intro v hv
    rw [mul_comm, ← image_openSquare_unit x hr0] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, subset_closure hu, rfl⟩
  obtain ⟨u, hu1, rfl⟩ := hu y hy
  obtain ⟨u', hu1', rfl⟩ := hu y' hy'
  exact key u hu1 u' hu1'

/-- Proposition 8.12 from its form for gauged squares. -/
theorem Good.Averages.proof_of (hG : Good.OfGood.Stmt) (hA : Good.AveragesGauged.Stmt) :
    Good.Averages.Stmt := by
  intro N hN
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨δ₀, C, hδ₀, hC, hA⟩ := hA N hN
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨δ₀ / C₁, C * C₁, by positivity, by positivity, fun η σ r δ b a S s hg hδ hs hS w hw => ?_⟩
  have := hA η b _ _ _ σ r (C₁ * δ) a S s (hG η σ r δ b a S hg)
    (by rw [le_div_iff₀ hC₁'] at hδ; linarith) hs hS w hw
  rwa [← mul_assoc] at this

/-- Proposition 4.6 from its form for gauged squares. -/
theorem Good.Dirichlet.proof_of (hG : Good.OfGood.Stmt) (hD : Good.DirichletGauged.Stmt) :
    Good.Dirichlet.Stmt := by
  intro U hU hU1
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨δ₀, C, hδ₀, hC, hD⟩ := hD U hU hU1
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨min (δ₀ / C₁) 1, C * C₁, by positivity, by positivity,
    fun μ η r δ b hη hr hσ hδ hδ' hg f h u v p ph H hf hh hu hv => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 : δ * C₁ ≤ δ₀ := (le_div_iff₀ hC₁').1 (hδ'.trans (min_le_left _ _))
  have := hD η b _ _ _ _ r (C₁ * δ) 0 r (hG η _ r δ b 0 r
    (IsGoodAt.isGoodSquare hg hη hr0 le_rfl hσ ⟨hδ, hδ'.trans (min_le_right _ _)⟩))
    (by linarith) f h u v p ph H hf hh (by simpa only [zero_add] using hu) hv
  rwa [← mul_assoc] at this

end PlanarDrift
