module

public import PlanarDrift.Proofs.Bg.Triadic.Averages
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic
public import PlanarDrift.Proofs.Excess.TilesA.Local
public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Excess.FluxDefect
import PlanarDrift.Proofs.Bg.Basic.Square

/-! What the event `𝒢(I)` gives in the halo `3I`, §12.5: the excess of `3I`, also with another
diffusivity, the norm of the residual, and the quotient of the densities. -/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift.TilesA

/-- Lemma 12.1 (iii) for the excess: it is applied to each cell. -/
lemma excess_change (hS : Excess.ChangeSigma.Stmt) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ σ' δ : ℝ), 0 < l → IsCoeff (openSquare z l) ρ k →
      σ ∈ Icc (1 / 2 : ℝ) 2 → σ' ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ δ →
      excess z l ρ k σ ≤ ENNReal.ofReal δ →
      excess z l ρ k σ' ≤ ENNReal.ofReal (C * (δ + |σ - σ'|)) := by
  obtain ⟨C, hC, hS⟩ := hS
  refine ⟨max 1 C, le_max_left _ _, fun z l ρ k σ σ' δ hl hc hσ hσ' hδ h => ?_⟩
  refine iSup₂_le fun i K => ?_
  set q : ℝ := (3 : ℝ) ^ (-(i : ℝ) / 96) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg i)) (by norm_num))
  have h1 : ENNReal.ofReal q * defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal δ :=
    (le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
      ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ) i K).trans h
  have h2 : defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal (δ / q) := by
    rw [ENNReal.ofReal_div_of_pos hq0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hq0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have h3 := (hS (subCentre z l (3 ^ i) K) (l / 3 ^ i) (by positivity) ρ k σ σ' (δ / q)
    (FluxDefect.isCoeff_mono (Triadic.cell_subset hl.le K) hc) hσ hσ' (by positivity) h2).1
  calc _ ≤ ENNReal.ofReal q * ENNReal.ofReal (C * (δ / q + |σ - σ'|)) := by
        gcongr; exact h3
    _ = ENNReal.ofReal (C * (δ + q * |σ - σ'|)) := by
        rw [← ENNReal.ofReal_mul hq0.le]; congr 1; field_simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        · exact le_max_right _ _
        · exact mul_le_of_le_one_left (abs_nonneg _) hq1

variable {μ : Measure Drift} {Q η P δ s : ℝ} {y : Plane} {d : Drift}

/-- The excess of the halo, by Lemma 6.2 (iii). -/
lemma excess_halo (hT : TK.SquaresCover.Stmt) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (μ : Measure Drift) (Q η P δ s : ℝ) (y : Plane) (d : Drift), IsGoodHalo μ Q η P 3 δ s y d →
      0 < s → 0 ≤ δ → 0 < runningDiffusivity μ η s →
      IsCoeff (openSquare y (3 * s)) (density η d s) (stream η d s) →
      excess y (3 * s) (density η d s) (stream η d s) (runningDiffusivity μ η s) ≤
        ENNReal.ofReal (C * δ) := by
  obtain ⟨C, -, h⟩ := hT
  refine ⟨max 1 C, le_max_left _ _, fun μ Q η P δ s y d hG hs hδ hσ hc => ?_⟩
  have e1 : 3 * s / ((3 : ℕ) : ℝ) = s := by push_cast; field_simp
  have hd := Triadic.pairwise_disjoint_subSquare y (by positivity : 0 ≤ 3 * s) 3
  have hv := Triadic.volume_subSquares_compl y (by positivity : 0 < 3 * s) (N := 3) (by norm_num)
  rw [e1] at hd hv
  refine (h y (3 * s) s (runningDiffusivity μ η s) δ _ _
    (Finset.univ.image fun K => subCentre y (3 * s) 3 K) (by positivity) hs hσ hc ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro a ha a' ha' hne
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨K', -, rfl⟩ := Finset.mem_image.1 ha'
    exact hd fun e => hne (by rw [e])
  · refine measure_mono_null (sdiff_subset_sdiff subset_rfl ?_) hv
    refine iUnion_subset fun K => ?_
    exact subset_biUnion_of_mem (u := fun y => openSquare y s)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ K)))
  · intro a ha
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    exact hG.excess K
  · have : s / (3 * s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [max_eq_left this, Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- The defect of the square `I` itself, which is the central one of the nine. -/
lemma defect_centre (hG : IsGoodHalo μ Q η P 3 δ s y d) :
    defect (openSquare y s) (density η d s) (stream η d s) (runningDiffusivity μ η s) ≤
      ENNReal.ofReal δ := by
  have h := hG.excess fun _ => 1
  have e : subCentre y (((3 : ℕ) : ℝ) * s) 3 (fun _ => 1) = y := by
    ext i; simp [subCentre]; ring
  rw [e] at h
  refine le_trans ?_ ((le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell y s i K) (density η d s)
      (stream η d s) (runningDiffusivity μ η s)) 0 (fun _ => 0)).trans h)
  rw [NormsGrid.cell_zero]
  simp

/-- The residual of a drift in `𝒢(I)`. -/
lemma residual_halo (hG : IsGoodHalo μ Q η P 3 δ s y d) (hs : 0 < s) (hδ : 0 ≤ δ) :
    (∀ z ∈ openSquare y (3 * s), ‖residual η d s z‖ ≤ δ / (3 * s)) ∧
      holderNorm (9 / 10) y (3 * s) (fun z => s • residual η d s z) ≤ ENNReal.ofReal δ := by
  have hs3 : 0 < 3 * s := by positivity
  have h1 : holderNorm (99 / 100) y (3 * s) (residual η d s) ≤ ENNReal.ofReal (δ / (3 * s)) := by
    rw [ENNReal.ofReal_div_of_pos hs3, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hs3).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have := hG.residual
    push_cast at this
    exact this
  obtain ⟨h2, h3⟩ := Norms.holderNorm_bounds hs3 (by positivity) h1
  refine ⟨h2, ?_⟩
  have e1 : s * (δ / (3 * s)) = δ / 3 := by field_simp
  have hp : 0 < (3 * s) ^ (9 / 10 : ℝ) := by positivity
  refine (holderNorm_le_of_points (A := δ / 3) (B := 2 * δ / 3 / (3 * s) ^ (9 / 10 : ℝ))
    (by norm_num) hs3 (by positivity) (fun z hz => ?_) fun z hz z' hz' => ?_).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · rw [norm_smul, Real.norm_of_nonneg hs.le, ← e1]
    exact mul_le_mul_of_nonneg_left (h2 z hz) hs.le
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    have k0 : ‖z - z'‖ / (3 * s) ≤ 2 := (div_le_iff₀ hs3).2
      (Basic.norm_sub_le_two_mul_side hz hz')
    have k1 : (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ) ≤ 2 := by
      calc _ ≤ (2 : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) k0 (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    have k2 : (‖z - z'‖ / (3 * s)) ^ (99 / 100 : ℝ) =
        (‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) * (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]; norm_num
    calc s * ‖residual η d s z - residual η d s z'‖
        ≤ s * (δ / (3 * s) * (‖z - z'‖ / (3 * s)) ^ (99 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3 z hz z' hz') hs.le
      _ = δ / 3 * ((‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) *
            (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ)) := by rw [← mul_assoc, e1, k2]
      _ ≤ δ / 3 * ((‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) * 2) := by gcongr
      _ = _ := by rw [Real.div_rpow (norm_nonneg _) hs3.le]; ring
  · field_simp; ring

/-- The average of `ρ_s - 1` over `I` for a drift in `𝒢(I)`. -/
lemma average_centre (hL : Excess.LocalGauge.Stmt) (hD : Bg.DivergenceMean.Stmt)
    (hG : IsGoodHalo μ Q η P 3 δ s y d) (hη : 0 < η) (hs : 0 < s) (hδ : 0 ≤ δ) :
    |⨍ z in openSquare y s, (density η d s z - 1)| ≤ 2 * δ := by
  have h1 := (residual_halo hG hs hδ).1
  have h2 := (hD (residual η d s) y 0 s (δ / (3 * s)) (contDiff_residual hL hη hs d) hs
    fun z hz => by
      rw [sub_zero]; exact h1 z (Basic.closure_subset_triple _ hs hz.1)).1
  refine (abs_average_le (Norms.isOpen_openSquare y s).measurableSet h2
    (hL η s d hη hs y s hs).divergence_eq).trans ?_
  have : s ^ 2 * (4 * (δ / (3 * s)) / s) = 4 / 3 * δ := by field_simp
  rw [this]
  linarith

/-- The quotient of the densities in the halo, §12.5. -/
lemma ratio_halo {g r : ℝ} {x : Plane} {b : Drift} (hG : IsGoodHalo μ Q η P 3 δ s y d)
    (hcr : TileCrude g P η r x b) (hg : 0 < g) (hg1 : g ≤ 1) (hP : 0 ≤ P) (hr : 0 < r)
    (hs : 0 < s) (hgs : g ^ (P / 8) * r ≤ s) (hle : g ≤ coupling η Q s)
    (hsub : openSquare y (3 * s) ⊆ openSquare x (3 * r))
    (hc : IsCoeff (openSquare y (3 * s)) (density η b r) (stream η b r))
    (hc' : IsCoeff (openSquare y (3 * s)) (density η d s) (stream η d s)) :
    avgNorm 2 y (3 * s) (fun z => density η b r z / density η d s z) ≤
      ENNReal.ofReal (g ^ (-(2 * P))) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have e1 : 3 * s / r * r = 3 * s := by field_simp
  have h1 := (hcr y (3 * s / r) (by positivity) (by rwa [e1])).2
  rw [e1] at h1
  have h2 : avgNorm 4 y (3 * s) (fun z => (density η d s z)⁻¹) ≤ ENNReal.ofReal (g ^ (-P)) := by
    have := le_add_self.trans hG.moments
    push_cast at this
    exact this.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hg hle (by linarith)))
  have h3 : (3 * s / r) ^ (-(1 / 96) : ℝ) ≤ g ^ (-(P / 768)) := by
    have : g ^ (P / 8) ≤ 3 * s / r := by
      rw [le_div_iff₀ hr]; linarith
    calc _ ≤ (g ^ (P / 8)) ^ (-(1 / 96) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hg.le]; congr 1; ring
  have e2 : (fun z => density η b r z / density η d s z) =
      density η b r • fun z => (density η d s z)⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  have m1 : AEStronglyMeasurable (density η b r) (squareMeasure y (3 * s)) :=
    hc.aestronglyMeasurable_rho.smul_measure _
  have m2 : AEStronglyMeasurable (fun z => (density η d s z)⁻¹) (squareMeasure y (3 * s)) :=
    (hc'.aestronglyMeasurable_rho.aemeasurable.inv.aestronglyMeasurable).smul_measure _
  rw [e2]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) m1 m2).trans
    ((mul_le_mul' h1 h2).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e3 : ((tileOrder : ℕ) : ℝ) = 1600 := by norm_num [tileOrder]
  rw [e3]
  calc _ ≤ g ^ (-(P / 768)) * g ^ (-(P / 1600)) * g ^ (-P) := by gcongr
    _ = g ^ (-(P / 768) + -(P / 1600) + -P) := by
        rw [← Real.rpow_add hg, ← Real.rpow_add hg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)

/-- Two drifts which are equal in the halo have there the same local gauges. -/
lemma localGauge_congr {U : Set Plane} {r : ℝ} {β β' : Plane → Plane} {ρ k : Plane → ℝ}
    {e : Plane → Plane} (h : IsLocalGauge U r β ρ k e)
    (hβ : ∀ᵐ z ∂volume.restrict U, β' z = β z) : IsLocalGauge U r β' ρ k e where
  isCoeff := h.isCoeff
  contDiffOn := h.contDiffOn
  divergence_eq := h.divergence_eq
  curl_eq := h.curl_eq
  current := by
    obtain ⟨p, q, h1, h2, h3⟩ := h.current
    refine ⟨p, q, h1, h2, ?_⟩
    filter_upwards [h3, hβ] with z hz hz'
    rw [hz', hz]

end PlanarDrift.TilesA
