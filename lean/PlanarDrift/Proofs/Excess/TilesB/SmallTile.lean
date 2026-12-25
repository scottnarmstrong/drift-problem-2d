module

public import PlanarDrift.Proofs.Excess.TilesB.Tools
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Elliptic.Small

/-! `Excess.SmallTile`, Step 3 of Lemma 12.5 (§§12.5–12.6): in a square of side `s ≤ 1` the gauge at
the length `s` is a small perturbation of the identity (Lemma 5.1), and Lemma 12.3 passes to
the gauge at the length `r` of the same drift. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.DualAux (defect_le_excess)

namespace PlanarDrift

namespace TilesB

/-- The bounds of Lemma 5.1 for the gauge at the length `s`, with a number `δ`. -/
structure SeriesBounds (η s δ : ℝ) (b : Drift) : Prop where
  density_le : ∀ x, |density η b s x - 1| ≤ δ
  stream_le : ∀ x, |stream η b s x| ≤ δ
  residual_le : ∀ x, ‖s • residual η b s x‖ ≤ δ
  deriv_le : ∀ x, ‖s ^ 2 • fderiv ℝ (residual η b s) x‖ ≤ δ

variable {η s δ : ℝ} {b : Drift}

/-- The excess of any square for the gauge at the length `s`. -/
theorem SeriesBounds.excess_le (h : SeriesBounds η s δ b) (hB : BC.ExcessBound.Stmt)
    (hgauge : Excess.LocalGauge.Stmt) (hη : 0 < η) (hs : 0 < s) {σ τ : ℝ} (hσ : 3 / 4 ≤ σ)
    (hτ : 0 ≤ τ) (hστ : |σ - 1| ≤ τ) (hδ : δ ≤ 1 / 4) (z : Plane) {l : ℝ} (hl : 0 < l) :
    excess z l (density η b s) (stream η b s) σ ≤
      ENNReal.ofReal (2 * (2 * δ + τ)) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h.density_le 0)
  refine hB z l σ (2 * δ + τ) _ _ hl (hgauge η s b hη hs z l hl).isCoeff hσ (by positivity)
    (ae_of_all _ fun x => ?_)
  have h1 := abs_le.1 (h.density_le x)
  have h2 := abs_le.1 hστ
  have h3 : |density η b s x - σ| ≤ δ + τ := by
    rw [abs_le]; constructor <;> linarith
  refine ⟨by linarith, ?_⟩
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) (h.stream_le x) 2
  rw [sq_abs] at h4 h5
  nlinarith [mul_nonneg hδ0 (add_nonneg hδ0 hτ)]

/-- The norm of the residual in `C^{9/10}(3I)`. -/
theorem SeriesBounds.holderNorm_le (h : SeriesBounds η s δ b) (hgauge : Excess.LocalGauge.Stmt)
    (hη : 0 < η) (hs : 0 < s) (y : Plane) :
    holderNorm (9 / 10) y (3 * s) (fun x => s • residual η b s x) ≤
      ENNReal.ofReal (7 * δ) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h.density_le 0)
  have hd : Differentiable ℝ (residual η b s) := fun x =>
    ((hgauge η s b hη hs x 1 one_pos).contDiffOn.contDiffAt
      ((Norms.isOpen_openSquare x 1).mem_nhds fun i => by simp)).differentiableAt (by norm_num)
  have h1 : ∀ x, ‖fderiv ℝ (residual η b s) x‖ ≤ δ / s ^ 2 := fun x => by
    have := h.deriv_le x
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this
    rwa [le_div_iff₀ (by positivity), mul_comm]
  have h2 : ∀ x x', ‖residual η b s x - residual η b s x'‖ ≤
      δ / s ^ 2 * ‖x - x'‖ := fun x x' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hd x)
      (fun x _ => h1 x) (mem_univ x') (mem_univ x)
  refine (holderNorm_le_of_points (A := δ) (B := 6 * δ) (by norm_num) (by positivity)
    (by positivity) (fun x _ => h.residual_le x) fun x hx x' hx' => ?_).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have h4 := NormsGrid.norm_sub_le_of_mem_openSquare hx hx'
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  set t := ‖x - x'‖ / (3 * s) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 2 := by rw [ht, div_le_iff₀ (by positivity)]; linarith
  have e1 : ‖x - x'‖ = 3 * s * t := by rw [ht]; field_simp
  have h5 : t ≤ 2 * t ^ (9 / 10 : ℝ) := by
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · calc t = t ^ (1 / 10 : ℝ) * t ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_add h0]; norm_num
        _ ≤ 2 ^ (1 : ℝ) * t ^ (9 / 10 : ℝ) := by
            gcongr
            exact (Real.rpow_le_rpow ht0 ht2 (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        _ = _ := by rw [Real.rpow_one]
  calc s * _ ≤ s * (δ / s ^ 2 * ‖x - x'‖) := by gcongr; exact h2 x x'
    _ = 3 * δ * t := by rw [e1]; field_simp
    _ ≤ 3 * δ * (2 * t ^ (9 / 10 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The average of a bounded function. -/
theorem abs_average_le {z : Plane} {l M : ℝ} (hl : 0 < l) {f : Plane → ℝ} (h : ∀ x, |f x| ≤ M) :
    |⨍ x in openSquare z l, f x| ≤ M := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  rw [Norms.setAverage_eq_integral]
  simpa using norm_integral_le_of_norm_le_const (μ := squareMeasure z l)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x))

/-- The corrected flux defect at the length `s`. -/
theorem SeriesBounds.corrected_le (h : SeriesBounds η s δ b) (hB : BC.ExcessBound.Stmt)
    (hgauge : Excess.LocalGauge.Stmt) (hη : 0 < η) (hs : 0 < s) {σ τ : ℝ}
    (hσ : σ ∈ Icc (3 / 4 : ℝ) (4 / 3)) (hτ : 0 ≤ τ) (hστ : |σ - 1| ≤ τ) (hδ : δ ≤ 1 / 4)
    (hs1 : 2 * (2 * δ + τ) ≤ 1) (y : Plane) :
    OpNormLE (correctedFluxDefect (openSquare y s) (density η b s)
      (stream η b s) σ) (80 * δ + 32 * τ) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h.density_le 0)
  have h1 := (defect_le_excess y s _ _ _).trans
    (h.excess_le hB hgauge hη hs hσ.1 hτ hστ hδ y hs)
  have h2 := abs_corrected_le hs (hgauge η s b hη hs y s hs).isCoeff
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (by positivity) hs1 h1
    (add_le_add (abs_average_le hs h.density_le) (abs_average_le hs h.stream_le))
  exact (opNormLE_of_entries h2).mono (le_of_eq (by ring))

/-- "`η` is small" in Step 3. -/
structure TileSmall (P D A ε₁ g : ℝ) (K : ℕ) : Prop where
  pos : 0 < g
  le : g ≤ 1
  eps : A * g ^ (499 / 1000 : ℝ) ≤ ε₁
  delta : (4 * D + 2) * g ^ (1 / 2 : ℝ) ≤ 1 / 4
  power : 2 * A ^ K * g ^ (499 / 1000 * K : ℝ) ≤ g ^ (P / 768 + P / tileOrder)

theorem eventually_tileSmall {P D A ε₁ : ℝ} {K : ℕ} (hP : 0 < P) (hK : P ≤ K) (hε₁ : 0 < ε₁) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), TileSmall P D A ε₁ g K := by
  filter_upwards [eventually_pos, eventually_le one_pos,
    eventually_const_mul_rpow_le A (by norm_num : (0 : ℝ) < 499 / 1000) hε₁,
    eventually_const_mul_rpow_le (4 * D + 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_const_mul_rpow_le_rpow (2 * A ^ K)
      (by norm_num [tileOrder]; linarith : P / 768 + P / tileOrder < (499 / 1000 * K : ℝ))]
    with g h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The quotient of the densities, from the crude bound (i). -/
theorem ratio_le (hgauge : Excess.LocalGauge.Stmt) {g P r A ε₁ D : ℝ} {K : ℕ} {x y : Plane}
    (hsm : TileSmall P D A ε₁ g K) (hη : 0 < η) (hs : 0 < s) (hr : 0 < r) (hA : 0 < A)
    (hcrude : TileCrude g P η r x b) (hsr : g ^ (P / 8) * r ≤ s)
    (hsub : openSquare y (3 * s) ⊆ openSquare x (3 * r)) (hρ : ∀ z, 1 / 2 ≤ density η b s z) :
    avgNorm 2 y (3 * s) (fun z => density η b r z / density η b s z) ≤
      ENNReal.ofReal (((A * tileEps g) ^ K)⁻¹) := by
  have hg := hsm.pos
  have h3s : 0 < 3 * s := by positivity
  have hh : 3 * s / r * r = 3 * s := by field_simp
  have h1 := (hcrude y (3 * s / r) (by positivity) (by rwa [hh])).2
  rw [hh] at h1
  have hprob := Norms.isProbabilityMeasure_squareMeasure (z := y) h3s
  have hm : AEStronglyMeasurable (density η b r) (squareMeasure y (3 * s)) :=
    (hgauge η r b hη hr y (3 * s) h3s).isCoeff.aestronglyMeasurable_rho.smul_measure _
  have hm' : AEStronglyMeasurable (density η b s) (squareMeasure y (3 * s)) :=
    (hgauge η s b hη hs y (3 * s) h3s).isCoeff.aestronglyMeasurable_rho.smul_measure _
  have h2 : avgNorm 2 y (3 * s) (fun z => density η b r z / density η b s z) ≤
      ‖(2 : ℝ)‖ₑ * avgNorm 4 y (3 * s) (density η b r) := by
    calc _ ≤ avgNorm 2 y (3 * s) (fun z => (2 : ℝ) • density η b r z) := by
          refine eLpNorm_mono
            (hm.aemeasurable.div hm'.aemeasurable).aestronglyMeasurable fun z => ?_
          have := hρ z
          rw [norm_div, norm_smul, div_le_iff₀ (norm_pos_iff.2 (by linarith)),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.norm_of_nonneg (by linarith : 0 ≤ density η b s z)]
          nlinarith [norm_nonneg (density η b r z)]
      _ = ‖(2 : ℝ)‖ₑ * avgNorm 2 y (3 * s) (density η b r) := Norms.avgNorm_const_smul 2 2 _
      _ ≤ _ := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
  rw [Real.enorm_eq_ofReal (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (3 * s / r) ^ (-(1 / 96) : ℝ) ≤ g ^ (-(P / 768)) := by
    have : g ^ (P / 8) ≤ 3 * s / r := by
      rw [le_div_iff₀ hr]; linarith
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hg _) this (by norm_num)).trans
      (le_of_eq ?_)
    rw [← Real.rpow_mul hg.le]; congr 1; ring
  have h5 : (A * tileEps g) ^ K = A ^ K * g ^ (499 / 1000 * K : ℝ) := by
    rw [mul_pow, tileEps, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg.le]
  have h6 : 0 < A ^ K * g ^ (499 / 1000 * K : ℝ) := by positivity
  have h7 := hsm.power
  rw [h5, le_inv_comm₀ (by positivity) h6]
  calc A ^ K * g ^ (499 / 1000 * K : ℝ) ≤ g ^ (P / 768 + P / tileOrder) / 2 := by linarith
    _ = (2 * (g ^ (-(P / 768)) * g ^ (-(P / tileOrder))))⁻¹ := by
        rw [← Real.rpow_add hg, ← neg_add, Real.rpow_neg hg.le]; field_simp
    _ ≤ _ := by gcongr

end TilesB

open TilesB

/-- **`Excess.SmallTile`**. -/
theorem Excess.SmallTile.proof_of (hflow : Excess.TileFlow.Stmt) (hT : Excess.Transfer.Stmt)
    (hser : BC.Series.Stmt) (hB : BC.ExcessBound.Stmt) (hgauge : Excess.LocalGauge.Stmt) :
    Excess.SmallTile.Stmt := by
  obtain ⟨CT, hCT, hT⟩ := hT
  obtain ⟨Cs, c, hCs, hc, hser⟩ := hser
  intro μ _ Q hQ C₁ hC₁
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cf, P₀, hCf, hP₀, hflow⟩ := hflow μ Q hQ
  set D := Cs * Cf with hD
  have hD0 : 0 < D := by positivity
  set A := C₁ + 11 * D + 3 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨CT * A + CT * A ^ 2 + (80 * D + 32), P₀, by positivity, hP₀, fun Cst P hCst hP => ?_⟩
  have hP0 : 0 < P := by linarith
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst hP
  obtain ⟨ε₁, hε₁, hT⟩ := hT ⌈P⌉₊
  obtain ⟨η₂, hη₂, hsm⟩ := exists_eta_of_eventually
    (eventually_tileSmall (D := D) (A := A) hP0 (Nat.le_ceil P) hε₁) hQ0
  refine ⟨min 1 (min c (min η₁ η₂)), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x b hcrude hres y s hs0 hs1 hsr hsub
  simp only [le_min_iff] at hη
  obtain ⟨hη1', k1, k2, k3⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith
  have hsm := hsm η ⟨hη0, k3⟩ r
  obtain ⟨hdiff, -, hfl⟩ := hflow η ⟨hη0, k2⟩ R hR hS r hr
  obtain ⟨f1, f2⟩ := hfl (hsr.trans hs1)
  have hσ := hdiff r ⟨hr1, hr.2⟩
  set g := coupling η Q r with hgd
  set σ := runningDiffusivity μ η r with hσd
  have hg := hsm.pos
  have hq : 0 < √g := Real.sqrt_pos.2 hg
  have hqε : √g ≤ tileEps g := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hg hsm.le (by norm_num)
  have hε0 : 0 < tileEps g := Real.rpow_pos_of_pos hg _
  have hε2 : tileEps g ^ 2 ≤ √g := by
    rw [tileEps, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hg hsm.le (by norm_num)
  have hdel := hsm.delta
  rw [← Real.sqrt_eq_rpow] at hdel
  have hDq : 0 < D * √g := by positivity
  -- the gauge at the length `s`
  have hηs : η * s ≤ η := mul_le_of_le_one_right hη0.le hs1
  have hbd : Cs * (η * s) ≤ D * √g := by
    calc Cs * (η * s) ≤ Cs * (Cf * √g) :=
          mul_le_mul_of_nonneg_left (hηs.trans f1) hCs.le
      _ = _ := by rw [hD]; ring
  have hS' := (hser η s b hη0 hs0 (hηs.trans k1) b.measurable_coe b.norm_value_le).1
  have hSB : SeriesBounds η s (D * √g) b :=
    ⟨fun x => (hS' x).1.trans hbd, fun x => (hS' x).2.1.trans hbd,
      fun x => (hS' x).2.2.1.trans hbd, fun x => (hS' x).2.2.2.trans hbd⟩
  have hδ : D * √g ≤ 1 / 4 := by linarith
  have hyx : y ∈ openSquare x (3 * r) := hsub fun i => by simpa using hs0
  have hsr' : s ≤ r := hs1.trans hr1
  have hDε : D * √g ≤ D * tileEps g := by gcongr
  have hC₁ε : 0 < C₁ * tileEps g := by positivity
  have hDε0 : 0 < D * tileEps g := by positivity
  have hAε : A * tileEps g = C₁ * tileEps g + 11 * (D * tileEps g) + 3 * tileEps g := by
    rw [hA]; ring
  have hpair : IsGaugePair (A * tileEps g) σ s r y (fun z => η • b z) (density η b r)
      (stream η b r) (residual η b r) (density η b s) (stream η b s) (residual η b s) := by
    refine ⟨hgauge η r b hη0 hr0 y _ (by positivity), hgauge η s b hη0 hs0 y _ (by positivity),
      ?_, ?_, ?_, ?_⟩
    · refine (hSB.excess_le hB hgauge hη0 hs0 hσ.1 hq.le f2 hδ y (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      linarith
    · exact (hSB.holderNorm_le hgauge hη0 hs0 y).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have h1 := hres.small y hyx
      have h2 := mul_le_mul_of_nonneg_right hsr' (norm_nonneg (residual η b r y))
      linarith
    · exact (hres.increment y s hs0 hsr hsr' hsub).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hρ : ∀ z, 1 / 2 ≤ density η b s z := fun z => by
    have := (abs_le.1 (hSB.density_le z)).1
    linarith
  obtain ⟨t1, -, t3⟩ := hT (A * tileEps g) σ s r y _ _ _ _ _ _ _ ⟨by positivity, hsm.eps⟩
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hs0 hsr' hpair
    (ratio_le hgauge hsm hη0 hs0 hr0 hA0 hcrude hsr hsub hρ)
  have h80 : 0 ≤ 80 * D + 32 := by positivity
  refine ⟨t1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have h1 : 0 ≤ (CT * A ^ 2 + (80 * D + 32)) * tileEps g := by positivity
    linarith
  · have h2 := t3.add (hSB.corrected_le hB hgauge hη0 hs0 hσ hq.le f2 hδ (by linarith) y)
    rw [sub_add_cancel] at h2
    refine h2.mono ?_
    have h3 : CT * (A * tileEps g) ^ 2 ≤ CT * A ^ 2 * √g := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h4 : 0 ≤ CT * A * √g := by positivity
    linarith

end PlanarDrift
