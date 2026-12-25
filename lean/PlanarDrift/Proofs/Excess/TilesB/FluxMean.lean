module

public import PlanarDrift.Proofs.Excess.TilesB.FluxBound
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Residual.LocallyGood

/-! `Excess.LocalFluxMean` (§12.6): the expectation of `𝖥_I°` is that of `1_𝒢 𝖥̃(I; 𝐚_s, ā_s)`,
and Lemma 12.4 applies with `𝒢 = 𝒢(I)`; the moments of order eight are those of p.moments. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace TilesB

/-- On `𝒢(I)` the residual in `I` is small in the norm of `C^{9/10}`. -/
theorem holderNorm_residual_le {μ : Measure Drift} {Q η P ε s : ℝ} {y : Plane} (hs : 0 < s)
    (hε : 0 < ε) {d : Drift} (hd : IsGoodHalo μ Q η P 3 ε s y d) :
    holderNorm (9 / 10) y s (fun x => s • residual η d s x) ≤ ENNReal.ofReal ε := by
  have hs3 : 0 < ((3 : ℕ) : ℝ) * s := by positivity
  have h1 : holderNorm (99 / 100) y ((3 : ℕ) * s) (residual η d s) ≤
      ENNReal.ofReal (ε / ((3 : ℕ) * s)) := by
    rw [ENNReal.ofReal_div_of_pos hs3, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hs))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hd.residual
  obtain ⟨h2, h3⟩ := Norms.holderNorm_bounds hs3 (by positivity) h1
  push_cast at h2 h3
  have hsub : openSquare y s ⊆ openSquare y (3 * s) := fun x hx i => by
    have := hx i; linarith only [this, hs]
  have e : s * (ε / (3 * s)) = ε / 3 := by field_simp
  refine (holderNorm_le_of_points (A := ε / 3) (B := ε / 3) (by norm_num) hs (by positivity)
    (fun x hx => ?_) fun x hx x' hx' => ?_).trans (ENNReal.ofReal_le_ofReal (by linarith only [hε]))
  · rw [norm_smul, Real.norm_of_nonneg hs.le, ← e]
    exact mul_le_mul_of_nonneg_left (h2 x (hsub hx)) hs.le
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, ← e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h3 x (hsub hx) x' (hsub hx')).trans ?_) hs.le
    have h4 := NormsGrid.norm_sub_le_of_mem_openSquare hx hx'
    have h5 : ‖x - x'‖ / (3 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [h4, hs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (‖x - x'‖ / (3 * s)) ^ (99 / 100 : ℝ) ≤ (‖x - x'‖ / (3 * s)) ^ (9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (by positivity) h5 (by norm_num) (by norm_num)
      _ ≤ _ := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          gcongr; linarith only [hs]

/-- The moments (12.22) from Proposition 4.9 of the order eight. -/
theorem gaugeMomentsLE {μ : Measure Drift} [IsProbabilityMeasure μ] {η s A : ℝ} (hs : 0 < s)
    (hA : 0 ≤ A)
    (h : ∀ x z : Plane, ∫⁻ b : Drift, (ENNReal.ofReal (density η b s x ^ (8 : ℝ)) +
      ENNReal.ofReal (density η b s x ^ (-8 : ℝ)) + ENNReal.ofReal (|stream η b s x| ^ (8 : ℝ)) +
      residualNorm η s z b ^ (8 : ℝ)) ∂μ ≤ ENNReal.ofReal A) : GaugeMomentsLE μ η s (1 + A) := by
  intro x
  have h1 : ∀ b : Drift, ENNReal.ofReal (1 + density η b s x ^ 8 + (density η b s x)⁻¹ ^ 8 +
      |stream η b s x| ^ 8 + ‖s • residual η b s x‖ ^ 8) ≤
      1 + (ENNReal.ofReal (density η b s x ^ (8 : ℝ)) +
        ENNReal.ofReal (density η b s x ^ (-8 : ℝ)) + ENNReal.ofReal (|stream η b s x| ^ (8 : ℝ)) +
        residualNorm η s x b ^ (8 : ℝ)) := by
    intro b
    have hρ : 0 ≤ density η b s x := ENNReal.toReal_nonneg
    have e1 : density η b s x ^ (8 : ℝ) = density η b s x ^ 8 := by
      exact_mod_cast Real.rpow_natCast _ 8
    have e2 : density η b s x ^ (-8 : ℝ) = (density η b s x)⁻¹ ^ 8 := by
      rw [Real.rpow_neg hρ, e1, inv_pow]
    have e3 : |stream η b s x| ^ (8 : ℝ) = |stream η b s x| ^ 8 := by
      exact_mod_cast Real.rpow_natCast _ 8
    have e4 : ENNReal.ofReal (‖s • residual η b s x‖ ^ 8) ≤ residualNorm η s x b ^ (8 : ℝ) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have : residualNorm η s x b ^ (8 : ℝ) = residualNorm η s x b ^ 8 := by
        exact_mod_cast ENNReal.rpow_natCast _ 8
      rw [this]
      gcongr
      refine le_trans ?_ (le_self_add (a := ⨆ y ∈ openSquare x s, ‖s • residual η b s y‖ₑ))
      exact le_iSup₂ (f := fun y (_ : y ∈ openSquare x s) => ‖s • residual η b s y‖ₑ) x
        fun i => by simpa using hs
    rw [e1, e2, e3, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
    simp only [← add_assoc]
    gcongr
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
  exact add_le_add le_rfl (h x x)

/-- "`η` is small" in the proof. -/
structure MeanSmall (P B K₁ K₂ ε₀ g : ℝ) : Prop where
  pos : 0 < g
  le : g ≤ 1 / 6
  eps : g ^ (499 / 1000 : ℝ) ≤ ε₀
  threshold : K₁ * Real.log g⁻¹ ^ 1 * g ^ (1 / 2 : ℝ) ≤ g ^ (499 / 1000 : ℝ)
  power : K₂ * g ^ (P / 40 - B) ≤ g ^ (1 / 2 : ℝ)

theorem eventually_meanSmall {P B K₁ K₂ ε₀ : ℝ} (hP : 40 * B + 40 ≤ P) (hε₀ : 0 < ε₀) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), MeanSmall P B K₁ K₂ ε₀ g := by
  filter_upwards [eventually_pos, eventually_le (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_const_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 499 / 1000) hε₀,
    eventually_log_pow_mul_rpow_le K₁ 1 (by norm_num : (499 / 1000 : ℝ) < 1 / 2),
    eventually_const_mul_rpow_le_rpow K₂ (by linarith : (1 / 2 : ℝ) < P / 40 - B)]
    with g h1 h2 h3 h4 h5
  exact ⟨h1, h2, by simpa using h3, h4, h5⟩

/-- The error term of l.MX.mean. -/
theorem error_le {P B g gs m s : ℝ} (hP : 0 < P) (hB : 0 < B) (hg : 0 < g) (hg1 : g ≤ 1 / 6)
    (h1 : g ≤ gs) (h2 : gs ≤ 2 * g) (hs : g ^ (-(P / 40)) ≤ s) (hm0 : 0 ≤ m)
    (hm : m ≤ gs ^ (9 * P / 10)) :
    (1 / s + m ^ (1 / 4 : ℝ)) * (1 + gs ^ (-B)) ≤ 4 * g ^ (P / 40 - B) := by
  have hgs : 0 < gs := hg.trans_le h1
  have hg1' : g ≤ 1 := by linarith only [hg1]
  have a1 : 1 / s ≤ g ^ (P / 40) := by
    rw [one_div]
    refine (inv_anti₀ (Real.rpow_pos_of_pos hg _) hs).trans (le_of_eq ?_)
    rw [Real.rpow_neg hg.le, inv_inv]
  have a2 : gs ≤ g ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine h2.trans (Real.le_sqrt_of_sq_le ?_)
    linarith only [mul_le_mul_of_nonneg_left hg1 hg.le, hg]
  have a3 : m ^ (1 / 4 : ℝ) ≤ g ^ (P / 40) := by
    calc m ^ (1 / 4 : ℝ) ≤ ((g ^ (1 / 2 : ℝ)) ^ (9 * P / 10)) ^ (1 / 4 : ℝ) := by
          gcongr
          exact hm.trans (Real.rpow_le_rpow hgs.le a2 (by positivity))
      _ = g ^ (9 * P / 80) := by
          rw [← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg hg1' (by linarith only [hP])
  have a4 : gs ^ (-B) ≤ g ^ (-B) := Real.rpow_le_rpow_of_nonpos hg h1 (neg_nonpos.2 hB.le)
  have a5 : 1 ≤ g ^ (-B) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1' (neg_nonpos.2 hB.le)
  calc _ ≤ (g ^ (P / 40) + g ^ (P / 40)) * (g ^ (-B) + g ^ (-B)) := by gcongr
    _ = 4 * (g ^ (P / 40) * g ^ (-B)) := by ring
    _ = _ := by rw [← Real.rpow_add hg]; rfl

end TilesB

open TilesB

/-- **`Excess.LocalFluxMean`**. -/
theorem Excess.LocalFluxMean.proof_of (hflow : Excess.TileFlow.Stmt)
    (hmean : Excess.Mean.Stmt) (hprob : Residual.GoodProb.Stmt) (hmom : Density.Moments.Stmt)
    (hgauge : Excess.LocalGauge.Stmt) (hloc : Residual.LocalMean.Stmt)
    (hgood : Residual.GoodMeasurable.Stmt) (hM : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) : Excess.LocalFluxMean.Stmt := by
  obtain ⟨Cm, ε₀, hCm, hε₀, hmean⟩ := hmean
  obtain ⟨Cg, hCg, hprob⟩ := hprob
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨_, P₁, -, hP₁, hflow⟩ := hflow μ Q hQ
  obtain ⟨P₂, hprob⟩ := hprob μ Q hQ
  obtain ⟨B, P₃, hB, hmom⟩ := hmom μ Q hQ 8 (by norm_num)
  refine ⟨Cm + 1, max P₁ (max P₂ (max P₃ (40 * B + 40))), by positivity, le_max_of_le_left hP₁,
    fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst p1
  obtain ⟨η₂, hη₂, hprob⟩ := hprob Cst P hCst p2
  obtain ⟨η₃, hη₃, hmom⟩ := hmom Cst P hCst p3
  obtain ⟨η₄, hη₄, hsm⟩ := exists_eta_of_eventually
    (eventually_meanSmall (K₁ := Cg * Cst * 9 * √(2 * P)) (K₂ := Cm * 4) p4 hε₀) hQ0
  refine ⟨min 1 (min η₁ (min η₂ (min η₃ η₄))), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr y s hs1 hs2 hsR i j
  simp only [le_min_iff] at hη
  obtain ⟨hη1', k1, k2, k3, k4⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)).trans hR
  obtain ⟨hg, hg6, g1, g2, g3⟩ := hsm η ⟨hη0, k4⟩ r
  obtain ⟨hdiff, hfl, -⟩ := hflow η ⟨hη0, k1⟩ R hR hS r hr
  have hP0 : 0 < P := by linarith only [p4, hB]
  set g := coupling η Q r with hgd
  have hs : 1 < s := lt_of_lt_of_le
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hg (by linarith only [hg6])
      (by linarith only [hP0])) hs1
  have hs0 : 0 < s := by linarith
  obtain ⟨f1, f2, -⟩ := hfl s ⟨hs.le, hsR.trans hr.1⟩ hs2
  have hσ' := hdiff s ⟨hs.le, by linarith only [hsR, hR1]⟩
  have hσ : runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith only [hσ'.1], by linarith only [hσ'.2]⟩
  have hgs : 0 < coupling η Q s := hg.trans_le f1
  set gs := coupling η Q s with hgsd
  have hεd : tileEps g = g ^ (499 / 1000 : ℝ) := rfl
  have hε0 : 0 < tileEps g := Real.rpow_pos_of_pos hg _
  have hε1 : tileEps g ≤ 1 := Real.rpow_le_one hg.le (by linarith only [hg6]) (by norm_num)
  set ε := tileEps g
  set G := goodHalo μ Q η P 3 ε s y with hGd
  have hGm : MeasurableSet G := (hgood μ Q η P ε s 3 y hη0 hs0).1
  have hthr : Cg * Cst * ((3 : ℕ) : ℝ) ^ 2 * √(P * gs) * Real.log gs⁻¹ ≤ ε := by
    rw [hεd]
    refine le_trans ?_ g2
    have hl : 0 ≤ Real.log g⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ hg).2 (by linarith only [hg6]))
    have hl3 : 0 ≤ Real.log gs⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ hgs).2 (by linarith only [f2, hg6]))
    have hl2 : Real.log gs⁻¹ ≤ Real.log g⁻¹ :=
      Real.log_le_log (inv_pos.2 hgs) (inv_anti₀ hg f1)
    have hsq : √(P * gs) ≤ √(2 * P) * g ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt
        ((mul_le_mul_of_nonneg_left f2 hP0.le).trans_eq (by ring))
    calc _ ≤ Cg * Cst * ((3 : ℕ) : ℝ) ^ 2 * (√(2 * P) * g ^ (1 / 2 : ℝ)) * Real.log g⁻¹ := by
          gcongr
      _ = _ := by push_cast; ring
  have hN : ((3 : ℕ) : ℝ) ≤ gs⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hgs]; push_cast; linarith only [f2, hg6]
  have hGc := (hprob η ⟨hη0, k2⟩ R hR1 hS s ⟨hs.le, hsR⟩ 3 ε (by decide) le_rfl hN hthr y).1
  have hGc' : μ.real Gᶜ ≤ gs ^ (9 * P / 10) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hGc
  have hmo := gaugeMomentsLE (μ := μ) (η := η) hs0 (by positivity : 0 ≤ gs ^ (-B))
    (hmom η ⟨hη0, k3⟩ R hR1 hS s ⟨hs.le, by linarith only [hsR, hR1]⟩)
  have key := (hmean μ Q hQ η s ε hη0 hs.le ⟨hε0, by rw [hεd]; exact g1⟩ hσ y G _ hGm hmo
    fun b hb => ⟨by
      have h1 := hb.excess fun _ => 1
      rwa [subCentre_three] at h1, holderNorm_residual_le hs0 hε0 hb⟩).entry i j
  have hme := measurable_correctedFluxDefect hM hC hη0.le hs0 y (runningDiffusivity μ η s) i j
  have hint : IntegrableOn (fun d : Drift => correctedFluxDefect (openSquare y s) (density η d s)
      (stream η d s) (runningDiffusivity μ η s) i j) G μ :=
    Integrable.of_bound hme.aestronglyMeasurable (20 * ε) (ae_restrict_of_forall_mem hGm
      fun d hd => abs_corrected_le_of_good hgauge hη0 hs0 hσ ⟨hε0, hε1⟩ hd i j)
  have hl : (fun b => localFluxDefect μ Q η P ε s y b i j) = Drift.localMean μ (halo 3 s y) G
      (fun d => correctedFluxDefect (openSquare y s) (density η d s) (stream η d s)
        (runningDiffusivity μ η s) i j) := funext fun b => ite_eq_right (not_le.2 hs)
  have h4 := ((hloc ℝ μ (halo 3 s y) G (Norms.isOpen_openSquare _ _).measurableSet hGm).2.2.2.1 _
    hme hint).2.2
  rw [← hl] at h4
  rw [h4]
  refine key.trans ?_
  have h5 := mul_le_mul_of_nonneg_left (error_le hP0 hB hg hg6 f1 f2 hs1 measureReal_nonneg hGc')
    hCm.le
  have h6 : ε ^ 2 ≤ √g := by
    rw [hεd, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith only [hg6]) (by norm_num)
  have h7 := mul_le_mul_of_nonneg_left h6 hCm.le
  rw [← Real.sqrt_eq_rpow] at g3
  linarith only [h5, h7, g3]

end PlanarDrift
