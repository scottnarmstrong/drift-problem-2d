module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Excess.TilesA.Halo
import PlanarDrift.Proofs.Bg.Basic.Square

/-! What the event `𝒢(□)` gives in the square `3□` of the halo `N□`, for an odd `N ≥ 3`: the
excess, the norms of the residual, and the quotient of the densities. For
`Sharp.Test.FluxCompletion`, §13.1; the lemmas for `N = 3` are in `Proofs/Excess/TilesA`. -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift.FluxCompletion

variable {μ : Measure Drift} {Q η P δ s : ℝ} {N : ℕ} {x : Plane} {b d : Drift}

lemma triple_subset (hs : 0 < s) (hN : 3 ≤ N) :
    openSquare x (3 * s) ⊆ openSquare x (N * s) := fun z hz i => by
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact (hz i).trans_le (by gcongr)

/-- The nine central squares of the partition of `N□` are the partition of `3□`. -/
lemma excess_central (hodd : Odd N) (hN : 3 ≤ N) (hG : IsGoodHalo μ Q η P N δ s x b)
    (K : Fin 2 → Fin 3) :
    gaugeExcess μ η s (subCentre x (3 * s) 3 K) s b ≤ ENNReal.ofReal δ := by
  obtain ⟨m, hm⟩ := hodd
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hm' : (N : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have h := hG.excess fun i => ⟨m - 1 + (K i : ℕ), by have := (K i).isLt; omega⟩
  have e : subCentre x (N * s) N (fun i => ⟨m - 1 + (K i : ℕ), by
      have := (K i).isLt; omega⟩) = subCentre x (3 * s) 3 K := by
    ext i
    simp only [subCentre]
    rw [mul_div_cancel_left₀ _ hN0, hm', Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  rwa [e] at h

/-- The excess of `3□`, by Lemma 6.2 (iii). -/
lemma excess_triple (hT : TK.SquaresCover.Stmt) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (μ : Measure Drift) (Q η P δ s : ℝ) (N : ℕ) (x : Plane) (b : Drift), Odd N → 3 ≤ N →
      IsGoodHalo μ Q η P N δ s x b → 0 < s → 0 ≤ δ → 0 < runningDiffusivity μ η s →
      IsCoeff (openSquare x (3 * s)) (density η b s) (stream η b s) →
      excess x (3 * s) (density η b s) (stream η b s) (runningDiffusivity μ η s) ≤
        ENNReal.ofReal (C * δ) := by
  obtain ⟨C, -, h⟩ := hT
  refine ⟨max 1 C, le_max_left _ _, fun μ Q η P δ s N x b hodd hN hG hs hδ hσ hc => ?_⟩
  have e1 : 3 * s / ((3 : ℕ) : ℝ) = s := by push_cast; field_simp
  have hd := Triadic.pairwise_disjoint_subSquare x (by positivity : 0 ≤ 3 * s) 3
  have hv := Triadic.volume_subSquares_compl x (by positivity : 0 < 3 * s) (N := 3) (by norm_num)
  rw [e1] at hd hv
  refine (h x (3 * s) s (runningDiffusivity μ η s) δ _ _
    (Finset.univ.image fun K => subCentre x (3 * s) 3 K) (by positivity) hs hσ hc ?_ ?_ ?_).trans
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
    exact excess_central hodd hN hG K
  · have : s / (3 * s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [max_eq_left this, Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- The residual in `3□`: its size, and the norm of order `9/10` of the residual minus a vector. -/
lemma residual_triple (hN : 3 ≤ N) (hG : IsGoodHalo μ Q η P N δ s x b) (hs : 0 < s) (hδ : 0 ≤ δ) :
    (∀ z ∈ openSquare x (3 * s), s * ‖residual η b s z‖ ≤ δ / 3) ∧
      ∀ c : Plane, s * ‖c‖ ≤ δ / 3 →
        holderNorm (9 / 10) x (3 * s) (fun z => s • (residual η b s z - c)) ≤
          ENNReal.ofReal (2 * δ) := by
  have hs3 : 0 < 3 * s := by positivity
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub := triple_subset (x := x) hs hN
  have h1 : holderNorm (99 / 100) x (3 * s) (residual η b s) ≤ ENNReal.ofReal (δ / (3 * s)) := by
    rw [ENNReal.ofReal_div_of_pos hs3, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hs3).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans ?_ hG.residual
    unfold holderNorm
    gcongr ENNReal.ofReal ?_ * (?_ + ENNReal.ofReal ?_ * ?_)
    · gcongr
    · exact biSup_mono fun z hz => hsub hz
    · gcongr
    · exact (biSup_mono fun z hz => hsub hz).trans
        (iSup₂_mono fun z _ => biSup_mono fun z hz => hsub hz)
  obtain ⟨h2, h3⟩ := Norms.holderNorm_bounds hs3 (by positivity) h1
  have e1 : s * (δ / (3 * s)) = δ / 3 := by field_simp
  have h4 : ∀ z ∈ openSquare x (3 * s), s * ‖residual η b s z‖ ≤ δ / 3 := fun z hz => by
    rw [← e1]; exact mul_le_mul_of_nonneg_left (h2 z hz) hs.le
  refine ⟨h4, fun c hc => ?_⟩
  have hp : 0 < (3 * s) ^ (9 / 10 : ℝ) := by positivity
  refine (TilesA.holderNorm_le_of_points (A := 2 * δ / 3)
    (B := 2 * δ / 3 / (3 * s) ^ (9 / 10 : ℝ))
    (by norm_num) hs3 (by positivity) (fun z hz => ?_) fun z hz z' hz' => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc _ ≤ s * (‖residual η b s z‖ + ‖c‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [h4 z hz]
  · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le]
    have k0 : ‖z - z'‖ / (3 * s) ≤ 2 := (div_le_iff₀ hs3).2
      (Basic.norm_sub_le_two_mul_side hz hz')
    have k1 : (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ) ≤ 2 := by
      calc _ ≤ (2 : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) k0 (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    have k2 : (‖z - z'‖ / (3 * s)) ^ (99 / 100 : ℝ) =
        (‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) * (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]; norm_num
    calc s * ‖residual η b s z - residual η b s z'‖
        ≤ s * (δ / (3 * s) * (‖z - z'‖ / (3 * s)) ^ (99 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3 z hz z' hz') hs.le
      _ = δ / 3 * ((‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) *
            (‖z - z'‖ / (3 * s)) ^ (9 / 100 : ℝ)) := by rw [← mul_assoc, e1, k2]
      _ ≤ δ / 3 * ((‖z - z'‖ / (3 * s)) ^ (9 / 10 : ℝ) * 2) := by gcongr
      _ = _ := by rw [Real.div_rpow (norm_nonneg _) hs3.le]; ring
  · rw [mul_div_cancel₀ _ hp.ne']; linarith

/-- The quotient of the densities of two drifts in `3□`, by the Hölder inequality in `N□`. -/
lemma ratio_triple {g : ℝ} (hN : 3 ≤ N) (hG : IsGoodHalo μ Q η P N δ s x b)
    (hG' : IsGoodHalo μ Q η P N δ s x d) (hgd : coupling η Q s = g) (hg : 0 < g) (hs : 0 < s)
    (hc : IsCoeff (openSquare x (N * s)) (density η b s) (stream η b s))
    (hc' : IsCoeff (openSquare x (N * s)) (density η d s) (stream η d s)) :
    avgNorm 2 x (3 * s) (fun z => density η b s z / density η d s z) ≤
      ENNReal.ofReal (N * g ^ (-(2 * P))) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := le_self_add.trans hG.moments
  have h2 := le_add_self.trans hG'.moments
  rw [hgd] at h1 h2
  have e2 : (fun z => density η b s z / density η d s z) =
      density η b s • fun z => (density η d s z)⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  have m1 : AEStronglyMeasurable (density η b s) (squareMeasure x (N * s)) :=
    hc.aestronglyMeasurable_rho.smul_measure _
  have m2 : AEStronglyMeasurable (fun z => (density η d s z)⁻¹) (squareMeasure x (N * s)) :=
    (hc'.aestronglyMeasurable_rho.aemeasurable.inv.aestronglyMeasurable).smul_measure _
  refine (Norms.avgNorm_restrict (by positivity) (by positivity) (triple_subset hs hN) _).trans ?_
  rw [e2]
  refine (mul_le_mul_right ((eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) m1 m2).trans
    (mul_le_mul' h1 h2)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hg]
  refine ENNReal.ofReal_le_ofReal ?_
  have e3 : -P + -P = -(2 * P) := by ring
  rw [e3]
  gcongr
  exact div_le_of_le_mul₀ (by positivity) hN0.le (by nlinarith)

end PlanarDrift.FluxCompletion
