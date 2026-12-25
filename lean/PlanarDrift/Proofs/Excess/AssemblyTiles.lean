module

public import PlanarDrift.Proofs.Excess.AssemblyMean
public import PlanarDrift.Proofs.Excess.AssemblyTransfer
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Residual.Completion

/-! Assembly of Lemma 12.5 (§§12.5–12.6): the three exceptional events, one null set for the
completions, and the average over the completions (§12.6). -/

public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

lemma OpNormLE.entry {A : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} (h : OpNormLE A δ) (i j : Fin 2) :
    |A i j| ≤ δ := by
  have h1 := h (EuclideanSpace.single j 1)
  rw [← matVec_single A i j]
  have h2 : |matVec A (EuclideanSpace.single j 1) i| ≤ ‖matVec A (EuclideanSpace.single j 1)‖ := by
    simpa using PiLp.norm_apply_le (matVec A (EuclideanSpace.single j 1)) i
  simpa using h2.trans h1

/-- The entries of the corrected flux defect are measurable functions of the drift. -/
lemma measurable_correctedFluxDefect (hM : Gauge.NormsMeasurable.Stmt) (hC : Model.Continuous.Stmt)
    {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (y : Plane) (σ : ℝ) (i j : Fin 2) :
    Measurable fun d : Drift => correctedFluxDefect (openSquare y s) (density η d s)
      (stream η d s) σ i j := by
  obtain ⟨-, -, hf, -⟩ := hM η s hη hs y s hs
  obtain ⟨h1, -, h2, -⟩ := hC η s hη hs
  have m1 : Measurable fun d : Drift => ⨍ x in openSquare y s, (density η d s x - 1) := by
    simp only [setAverage_eq]
    exact ((((h1.measurable.sub_const 1).stronglyMeasurable).integral_prod_right'
      (ν := volume.restrict (openSquare y s))).measurable).const_smul
        ((volume.real (openSquare y s))⁻¹)
  have m2 : Measurable fun d : Drift => ⨍ x in openSquare y s, stream η d s x := by
    simp only [setAverage_eq]
    exact (((h2.measurable.stronglyMeasurable).integral_prod_right'
      (ν := volume.restrict (openSquare y s))).measurable).const_smul
        ((volume.real (openSquare y s))⁻¹)
  simp only [correctedFluxDefect_apply, matVec_single, fluxDefect]
  exact ((((hf _ _).sub (hf _ _)).div_const 8).sub (m1.const_mul _)).add (m2.const_mul _)

/-- The halo `3I` of a cell `I` of `□` is a subset of `3□`. -/
lemma halo_cell_subset {x : Plane} {r : ℝ} (hr : 0 < r) (j : ℕ) (K : Fin 2 → Fin (3 ^ j)) :
    openSquare (subCentre x r (3 ^ j) K) (3 * (r / 3 ^ j)) ⊆ openSquare x (3 * r) := by
  intro w hw i
  have h1 := hw i
  have hN : (0 : ℝ) < 3 ^ j := by positivity
  have hk1 : ((K i : ℕ) : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast (K i).2
  have hk0 : (0 : ℝ) ≤ (K i : ℕ) := by positivity
  set t := r / 3 ^ j with ht
  have ht0 : 0 < t := by positivity
  have hrt : r = 3 ^ j * t := by rw [ht]; field_simp
  have a1 := mul_le_mul_of_nonneg_left hk1 ht0.le
  have a2 := mul_nonneg ht0.le hk0
  have a3 : 1 * t ≤ 3 ^ j * t :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) ht0.le
  have e : subCentre x r (3 ^ j) K i = x i - r / 2 + t * ((K i : ℕ) + 1 / 2) := by
    simp [subCentre, ht]
  rw [e, abs_lt] at h1
  rw [abs_lt]
  constructor <;> linarith only [h1.1, h1.2, a1, a2, a3, hrt]

/-- **Lemma 12.5** from its steps. -/
theorem Excess.Tiles.proof_of (hflow : Excess.TileFlow.Stmt) (hcrude : Excess.TileCrudeProb.Stmt)
    (hresid : Excess.TileResidualProb.Stmt) (hfew : Excess.FewTiles.Stmt)
    (hcomp : Excess.TileCompletion.Stmt) (hsmall : Excess.SmallTile.Stmt)
    (hex : Residual.CompletionExists.Stmt) (hav : Residual.CompletionAverage.Stmt)
    (hgood : Residual.GoodMeasurable.Stmt) (hM : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) : Excess.Tiles.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cr, hCr, hresid⟩ := hresid
  obtain ⟨Cf, hCf, hfew⟩ := hfew
  obtain ⟨_, P₁, -, hP₁, hflow⟩ := hflow μ Q hQ
  obtain ⟨P₂, -, hcrude⟩ := hcrude μ Q hQ
  obtain ⟨P₃, -, hresid⟩ := hresid μ Q hQ
  obtain ⟨P₄, -, hfew⟩ := hfew μ Q hQ
  obtain ⟨Cc, hCc, hcomp⟩ := hcomp Cr hCr
  obtain ⟨P₅, -, hcomp⟩ := hcomp μ Q hQ
  obtain ⟨Cs, P₆, hCs, -, hsmall⟩ := hsmall μ Q hQ Cr hCr
  refine ⟨Cf + Cr + Cs + 8 * Cc, max P₁ (max P₂ (max P₃ (max P₄ (max P₅ P₆)))), by positivity,
    le_max_of_le_left hP₁, fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst h1
  obtain ⟨η₂, hη₂, hcrude⟩ := hcrude Cst P hCst h2
  obtain ⟨η₃, hη₃, hresid⟩ := hresid Cst P hCst h3
  obtain ⟨η₄, hη₄, hfew⟩ := hfew Cst P hCst h4
  obtain ⟨η₅, hη₅, hcomp⟩ := hcomp Cst P hCst h5
  obtain ⟨η₆, hη₆, hsmall⟩ := hsmall Cst P hCst h6
  obtain ⟨η₇, hη₇, hst⟩ := exists_eta_of_eventually
    ((eventually_le (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((eventually_const_mul_rpow_le_rpow 4 (by norm_num : (1 / 2 : ℝ) < 2 + 499 / 1000)).and
    (eventually_const_mul_rpow_le_rpow 3
      (add_lt_add_of_le_of_lt le_rfl (by norm_num) : P + 2 < P + 3)))) hQ0
  refine ⟨min 1 (min η₁ (min η₂ (min η₃ (min η₄ (min η₅ (min η₆ η₇)))))), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1', k1, k2, k3, k4, k5, k6, k7⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith only [hr1]
  obtain ⟨g1, g2, g3⟩ := hst η ⟨hη0, k7⟩ r
  obtain ⟨-, hfl, -⟩ := hflow η ⟨hη0, k1⟩ R hR hS r hr
  have e2 := hcrude η ⟨hη0, k2⟩ R hR hS r hr x
  have e3 := hresid η ⟨hη0, k3⟩ R hR hS r hr x
  have e4 := hfew η ⟨hη0, k4⟩ R hR hS r hr x
  have hcomp := hcomp η ⟨hη0, k5⟩ R hR hS r hr x
  have hsmall := hsmall η ⟨hη0, k6⟩ R hR hS r hr x
  set g := coupling η Q r with hgd
  have hg : 0 < g := coupling_pos hη0 hQ0 r
  set ε := tileEps g with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hg _
  -- the null set of the completions
  have hnull : ∀ᵐ b ∂μ, ∀ (j : ℕ) (K : Fin 2 → Fin (3 ^ j)),
      (∀ᵐ d ∂Drift.condLaw μ (halo 3 (r / 3 ^ j) (subCentre x r (3 ^ j) K))
        (Drift.cut (halo 3 (r / 3 ^ j) (subCentre x r (3 ^ j) K)) b),
          Drift.AgreeOn (halo 3 (r / 3 ^ j) (subCentre x r (3 ^ j) K)) b d) ∧
      (coupling η Q (r / 3 ^ j) ^ 2 < 1 →
        IsLocallyGood μ Q η P 3 ε (r / 3 ^ j) (subCentre x r (3 ^ j) K) b →
        ∃ d, IsCompletion μ Q η P 3 ε (r / 3 ^ j) (subCentre x r (3 ^ j) K) b d) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro K
    refine ((hex μ).1 _ (Spaces.isOpen_openSquare _ _).measurableSet).and ?_
    by_cases hs : coupling η Q (r / 3 ^ j) ^ 2 < 1
    · filter_upwards [(hex μ).2 Q η P ε (r / 3 ^ j) 3 (subCentre x r (3 ^ j) K) hs] with b hb _
      exact hb
    · exact ae_of_all _ fun b h => absurd h hs
  refine (measure_mono
    (t := ({b | ¬TileCrude g P η r x b} ∪ {b | ¬TileResidual Cr g P η r x b} ∪ _) ∪
    {b | ¬_}) fun b hb => ?_).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add e2 e3)) e4))
      (ae_iff.1 hnull).le).trans ?_))
  swap
  · rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [g3])
  by_contra hneg
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hneg
  obtain ⟨⟨⟨bc, br⟩, bf⟩, bn⟩ := hneg
  have hsr : ∀ j : ℕ, r / 3 ^ j ≤ r := fun j => div_le_self hr0.le (one_le_pow₀ (by norm_num))
  -- a tile of side larger than one
  have big : ∀ j : ℕ, IsTileGen g P r j → ∀ K, 1 < r / 3 ^ j →
      IsLocallyGood μ Q η P 3 ε (r / 3 ^ j) (subCentre x r (3 ^ j) K) b →
      defect (cell x r j K) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
          ENNReal.ofReal (Cc * ε) ∧
        OpNormLE (correctedFluxDefect (cell x r j K) (density η b r) (stream η b r)
          (runningDiffusivity μ η r) -
            localFluxDefect μ Q η P ε (r / 3 ^ j) (subCentre x r (3 ^ j) K) b) (8 * Cc * √g) := by
    intro j hj K hs hloc
    set s := r / 3 ^ j with hsd
    set y := subCentre x r (3 ^ j) K with hyd
    obtain ⟨-, hgs, -⟩ := hfl s ⟨hs.le, hsr j⟩ hj.1
    have hgs0 := coupling_pos hη0 hQ0 s
    have hgs1 : coupling η Q s ^ 2 < 1 :=
      pow_lt_one₀ hgs0.le (by linarith only [hgs, g1]) two_ne_zero
    obtain ⟨n1, n2⟩ := bn j K
    obtain ⟨d₀, hd₀⟩ := n2 hgs1 hloc
    have key := hcomp b bc br y s hs hj.1 (hsr j) (halo_cell_subset hr0 j K)
    obtain ⟨c1, c2, -⟩ := key d₀ hd₀
    refine ⟨c1, ?_⟩
    have e8 : 8 * Cc * √g = 4 * (2 * Cc * √g) := by ring
    rw [e8]
    refine opNormLE_of_entries fun a a' => ?_
    set Φ := correctedFluxDefect (openSquare y s) (density η b r) (stream η b r)
      (runningDiffusivity μ η r) a a' with hΦ
    set κ := Drift.condLaw μ (halo 3 s y) (Drift.cut (halo 3 s y) b) with hκ
    set G := goodHalo μ Q η P 3 ε s y with hG
    have hGm : MeasurableSet G := (hgood μ Q η P ε s 3 y hη0 (by linarith only [hs])).1
    have q1 := hav μ (halo 3 s y) b n1 G (fun d => correctedFluxDefect (openSquare y s)
      (density η d s) (stream η d s) (runningDiffusivity μ η s) a a') Φ (Cc * √g) hGm
      (measurable_correctedFluxDefect hM hC hη0.le (by linarith only [hs]) y _ a a')
      (fun d hd hag => (key d ⟨hag, hd⟩).2.2.entry a a')
    have hκp : IsProbabilityMeasure κ := by
      rw [hκ]; unfold Drift.condLaw; infer_instance
    have q2 : κ.real G ≤ 1 := measureReal_le_one
    have q3 : 1 - coupling η Q s ^ 2 ≤ κ.real G := by
      have : ENNReal.ofReal (1 - coupling η Q s ^ 2) ≤ κ G := hloc
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this
    have q4 : |Φ| ≤ Cc * ε := c2.entry a a'
    have hl : localFluxDefect μ Q η P ε s y b a a' = Drift.localMean μ (halo 3 s y) G
        (fun d => correctedFluxDefect (openSquare y s) (density η d s) (stream η d s)
          (runningDiffusivity μ η s) a a') b := ite_eq_right (not_le.2 hs)
    rw [Matrix.sub_apply, hl]
    change |Φ - _| ≤ _
    have hsq : 0 < √g := Real.sqrt_pos.2 hg
    have q5 : (1 - κ.real G) * |Φ| ≤ Cc * √g := by
      have p1 : (1 - κ.real G) ≤ 4 * g ^ (2 : ℝ) := by
        have := pow_le_pow_left₀ hgs0.le hgs 2
        rw [mul_pow] at this
        rw [Real.rpow_two]
        linarith only [q3, this]
      calc (1 - κ.real G) * |Φ| ≤ 4 * g ^ (2 : ℝ) * (Cc * ε) :=
            mul_le_mul p1 q4 (abs_nonneg _) (by positivity)
        _ = Cc * (4 * g ^ (2 + 499 / 1000 : ℝ)) := by
            rw [Real.rpow_add hg, hε]; unfold tileEps; ring
        _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_left g2 hCc.le
    have q6 : Cc * √g * κ.real G ≤ Cc * √g := mul_le_of_le_one_right (by positivity) q2
    have q7 := q1.trans q6
    have q8 : |(1 - κ.real G) * Φ| ≤ Cc * √g := by
      rw [abs_mul, abs_of_nonneg (by linarith only [q2])]; exact q5
    have a7 := abs_le.1 q7
    have a8 := abs_le.1 q8
    rw [abs_le]
    constructor <;> linarith only [a7.1, a7.2, a8.1, a8.2]
  have small : ∀ j : ℕ, IsTileGen g P r j → ∀ K, r / 3 ^ j ≤ 1 →
      defect (cell x r j K) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
          ENNReal.ofReal (Cs * ε) ∧
        OpNormLE (correctedFluxDefect (cell x r j K) (density η b r) (stream η b r)
          (runningDiffusivity μ η r)) (Cs * √g) := fun j hj K hs =>
    hsmall b bc br _ _ (by positivity) hs hj.1 (halo_cell_subset hr0 j K)
  have hsg : 0 ≤ √g := Real.sqrt_nonneg _
  refine hb ⟨bc, fun j hj hs => ?_, fun j hj K => ?_, fun j hj K hor => ?_, fun j hj K hor => ?_⟩
  · by_contra hlt
    exact bf ⟨j, hj, hs, lt_of_le_of_lt (by linarith only [hCf, hCr, hCs, hCc]) (not_le.1 hlt)⟩
  · refine (br.average _ _ (by positivity) hj.1 (hsr j) (halo_cell_subset hr0 j K)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hCf, hCs, hCc]) hε0.le
  · rcases le_or_gt (r / 3 ^ j) 1 with hs | hs
    · refine (small j hj K hs).1.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hCf, hCr, hCc]) hε0.le
    · refine (big j hj K hs (hor.resolve_left (not_le.2 hs))).1.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hCf, hCr, hCs, hCc]) hε0.le
  · rcases le_or_gt (r / 3 ^ j) 1 with hs | hs
    · have : localFluxDefect μ Q η P ε (r / 3 ^ j) (subCentre x r (3 ^ j) K) b = 0 := by
        ext a a'; simp [localFluxDefect, hs]
      rw [this, sub_zero]
      refine (small j hj K hs).2.mono ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hCf, hCr, hCc]) hsg
    · refine (big j hj K hs (hor.resolve_left (not_le.2 hs))).2.mono ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hCf, hCr, hCs]) hsg

end PlanarDrift
