module

public import PlanarDrift.Proofs.Excess.TilesA.Halo
public import PlanarDrift.Proofs.Closing.Excess1
import PlanarDrift.Proofs.Bg.Basic.Square

/-! `Excess.TileCompletion`, Step 2 of Lemma 12.5, §12.5: Lemma 12.3 for the gauges of `b`
at the length `r` and of a completion `d` at the length `s`, and the change from `ā_r` to `ā_s`. -/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace TilesA

lemma opNormLE_smul_one (c : ℝ) : OpNormLE (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) |c| := fun p => by
  rw [FluxDefect.matVec_smul, FluxDefect.matVec_one, norm_smul, Real.norm_eq_abs]

/-- The corrected flux defect for two values of `σ`, §12.5. -/
lemma corrected_change (hS : Excess.ChangeSigma.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ σ' E t : ℝ), 0 < l →
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → σ' ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E →
      defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E →
      |⨍ y in openSquare z l, (ρ y - 1)| ≤ 2 → |σ - σ'| ≤ t →
      OpNormLE (correctedFluxDefect (openSquare z l) ρ k σ' -
        correctedFluxDefect (openSquare z l) ρ k σ) (C * (E + t) ^ 2 + 3 * t) := by
  obtain ⟨C, hC, hS⟩ := hS
  refine ⟨C, hC, fun z l ρ k σ σ' E t hl hc hσ hσ' hE hd hm ht => ?_⟩
  have h1 := (hS z l hl ρ k σ σ' E hc hσ hσ' hE hd).2
  set m := ⨍ y in openSquare z l, (ρ y - 1) with hmd
  have e : correctedFluxDefect (openSquare z l) ρ k σ' -
      correctedFluxDefect (openSquare z l) ρ k σ =
      (fluxDefect (openSquare z l) ρ k σ' - fluxDefect (openSquare z l) ρ k σ -
        (σ - σ') • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      ((σ - σ') * (1 + m)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold correctedFluxDefect
    rw [← hmd]
    module
  have ht0 : 0 ≤ t := (abs_nonneg _).trans ht
  rw [e]
  refine (h1.mono ?_).add ((opNormLE_smul_one _).mono ?_)
  · gcongr
  · have : |1 + m| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    rw [abs_mul]
    calc _ ≤ t * 3 := by gcongr
      _ = _ := mul_comm _ _

/-- The conditions on `g` in Step 2. -/
private structure Small (g P A ε₀ : ℝ) : Prop where
  le_one : g ≤ 1
  le_eps : A * g ^ (499 / 1000 : ℝ) ≤ ε₀
  le_power : A * g ^ (499 / 1000 : ℝ) ≤ g ^ (2 / 5 : ℝ)

private lemma eventually_small (P A : ℝ) {ε₀ : ℝ} (h : 0 < ε₀) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), Small g P A ε₀ := by
  filter_upwards [eventually_le one_pos,
    eventually_const_mul_rpow_le A (by norm_num : (0 : ℝ) < 499 / 1000) h,
    eventually_const_mul_rpow_le_rpow A (by norm_num : (2 / 5 : ℝ) < 499 / 1000)] with g h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `g^{-2P} ≤ (A ε)^{-K}` for `K = ⌈5P⌉`, §12.5. -/
private lemma power_le {g P A : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hA : 0 < A)
    (h : A * g ^ (499 / 1000 : ℝ) ≤ g ^ (2 / 5 : ℝ)) :
    g ^ (-(2 * P)) ≤ ((A * g ^ (499 / 1000 : ℝ)) ^ ⌈5 * P⌉₊)⁻¹ := by
  rw [Real.rpow_neg hg.le]
  refine inv_anti₀ (by positivity) ?_
  calc _ ≤ (g ^ (2 / 5 : ℝ)) ^ ⌈5 * P⌉₊ := by gcongr
    _ = g ^ (2 / 5 * (⌈5 * P⌉₊ : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [Nat.le_ceil (5 * P)])

end TilesA

open TilesA

theorem Excess.TileCompletion.proof_of (hF : Excess.TileFlow.Stmt) (hT : Excess.Transfer.Stmt) :
    Excess.TileCompletion.Stmt := by
  have hL := Excess.LocalGauge.proof
  intro C₁ hC₁
  obtain ⟨CT, hCT, hT⟩ := hT
  obtain ⟨Ce, hCe, hex⟩ := excess_change Excess.ChangeSigma.proof
  obtain ⟨Ch, hCh, hhalo⟩ := excess_halo TK.SquaresCover.proof
  obtain ⟨Cs, hCs, hcor⟩ := corrected_change Excess.ChangeSigma.proof
  set A : ℝ := C₁ + Ce * (Ch + 1) with hA
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
  have hA1 : 1 ≤ A := by
    have : 1 ≤ Ce * (Ch + 1) := one_le_mul_of_one_le_of_one_le hCe (by linarith only [hCh])
    linarith only [this, hC₁, hA]
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨CT * (2 * A + A ^ 2) + 4 * Cs + 3, by positivity, fun μ _ Q hQ => ?_⟩
  have hQ0 := hQ.nondegenerate
  obtain ⟨_, P₀, -, hP₀, hF⟩ := hF μ Q hQ
  refine ⟨P₀, hP₀, fun Cst P hCst hP => ?_⟩
  have hP0 : 0 ≤ P := zero_le_one.trans (hP₀.trans hP)
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst hP
  obtain ⟨ε₀, hε₀, hT⟩ := hT ⌈5 * P⌉₊
  obtain ⟨η₂, hη₂, hst⟩ := exists_eta_of_eventually
    (eventually_small P A (lt_min one_pos hε₀)) hQ0
  refine ⟨min 1 (min η₁ η₂), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x b hcr hres y s hs1 hgs hsr hsub d hd
  simp only [le_min_iff] at hη
  obtain ⟨hη1, k1, k2⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hs3 : 0 < 3 * s := by positivity
  have hg := coupling_pos hη0 hQ0 r
  obtain ⟨g1, g2, g3⟩ := hst η ⟨hη0, k2⟩ r
  obtain ⟨f1, f2, -⟩ := hF η ⟨hη0, k1⟩ R hR hS r hr
  obtain ⟨f3, -, f4⟩ := f2 s ⟨hs1.le, hsr⟩ hgs
  have a1 := f1 r ⟨hr1, hr.2⟩
  have a2 := f1 s ⟨hs1.le, hsr.trans hr.2⟩
  set g := coupling η Q r with hgd
  set σ := runningDiffusivity μ η r with hσd
  set σ' := runningDiffusivity μ η s with hσd'
  have hσ : σ ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith only [a1.1], by linarith only [a1.2]⟩
  have hσ' : σ' ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith only [a2.1], by linarith only [a2.2]⟩
  set ε := tileEps g with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hg _
  have g2 : A * ε ≤ min 1 ε₀ := g2
  have hsq : √g ≤ ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hg g1 (by norm_num)
  have hε2 : ε ^ 2 ≤ √g := by
    rw [Real.sqrt_eq_rpow, hε, tileEps, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg g1 (by norm_num)
  have hAε : A * ε ≤ 1 := g2.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (le_mul_of_one_le_left hε0.le hA1).trans hAε
  have hb := hL η r b hη0 hr0 y (3 * s) hs3
  have hd1 := hL η s d hη0 hs0 y (3 * s) hs3
  have hG := hd.good
  have hagree : ∀ᵐ z ∂volume.restrict (openSquare y (3 * s)), η • b z = η • d z := by
    have h := hd.agree
    unfold Drift.AgreeOn halo at h
    push_cast at h
    exact h.mono fun z hz => by rw [hz]
  -- the assumptions of Lemma 12.3
  have hpair : IsGaugePair (A * ε) σ s r y (fun z => η • b z) (density η b r) (stream η b r)
      (residual η b r) (density η d s) (stream η d s) (residual η d s) := by
    have hy : y ∈ openSquare y (3 * s) := fun i => by simpa using hs0
    have hle1 : ε ≤ A * ε := le_mul_of_one_le_left hε0.le hA1
    refine ⟨hb, localGauge_congr hd1 hagree, ?_, ?_, ?_, ?_⟩
    · refine (hex y (3 * s) _ _ σ' σ (Ch * ε) hs3 hd1.isCoeff hσ' hσ (by positivity)
        (hhalo μ Q η P ε s y d hG hs0 hε0.le (by linarith only [hσ'.1]) hd1.isCoeff)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc Ce * (Ch * ε + |σ' - σ|) ≤ Ce * (Ch * ε + ε) := by gcongr; exact f4.trans hsq
        _ = Ce * (Ch + 1) * ε := by ring
        _ ≤ A * ε := mul_le_mul_of_nonneg_right (by linarith only [hA, hC₁]) hε0.le
    · exact (residual_halo hG hs0 hε0.le).2.trans (ENNReal.ofReal_le_ofReal hle1)
    · calc s * ‖residual η b r y‖ ≤ r * ‖residual η b r y‖ := by gcongr
        _ ≤ ε := hres.small y (hsub hy)
        _ ≤ _ := hle1
    · refine (hres.increment y s hs0 hgs hsr hsub).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 < Ce * (Ch + 1) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith only [this, hA]) hε0.le
  have hratio := (ratio_halo hG hcr hg g1 hP0 hr0 hs0 hgs f3 hsub hb.isCoeff hd1.isCoeff).trans
    (ENNReal.ofReal_le_ofReal (power_le hg g1 hA0 g3))
  obtain ⟨t1, t2, t3⟩ := hT (A * ε) σ s r y _ _ _ _ _ _ _
    ⟨by positivity, g2.trans (min_le_right _ _)⟩ hσ hs0 hsr hpair hratio
  have hsg : 0 ≤ √g := Real.sqrt_nonneg _
  have hAA : (A * ε) ^ 2 ≤ A * ε := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) hAε
  refine ⟨t1.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · have : 0 ≤ (CT * (A + A ^ 2) + 4 * Cs + 3) * ε := by positivity
    linarith only [this]
  · have h := t3.add t2
    rw [sub_add_cancel] at h
    refine h.mono ?_
    have h1 : CT * (A * ε) ^ 2 ≤ CT * (A * ε) := mul_le_mul_of_nonneg_left hAA hCT.le
    have : 0 ≤ (CT * A ^ 2 + 4 * Cs + 3) * ε := by positivity
    linarith only [h1, this]
  · have hm := (average_centre hL Bg.DivergenceMean.proof hG hη0 hs0 hε0.le).trans
      (by linarith only [hε1] : 2 * ε ≤ 2)
    have h := hcor y s _ _ σ' σ ε (√g) hs0
      (FluxDefect.isCoeff_mono (subset_closure.trans (Basic.closure_subset_triple _ hs0))
          hd1.isCoeff)
      hσ' hσ hε0.le (defect_centre hG) hm f4
    have h2 := t3.add h
    rw [sub_add_sub_cancel] at h2
    refine h2.mono ?_
    have h3 : (ε + √g) ^ 2 ≤ 4 * √g := by
      calc (ε + √g) ^ 2 ≤ (ε + ε) ^ 2 := by gcongr
        _ = 4 * ε ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h4 : CT * (A * ε) ^ 2 ≤ CT * A ^ 2 * √g := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h5 : Cs * (ε + √g) ^ 2 ≤ Cs * (4 * √g) := by gcongr
    have h6 : 0 ≤ CT * (2 * A) * √g := by positivity
    linarith only [h4, h5, h6]

end PlanarDrift
