module

public import PlanarDrift.Proofs.Elliptic.Coarse.Sum
public import PlanarDrift.Proofs.Excess.AssemblyFluxes
public import PlanarDrift.Proofs.Excess.FluxDefect.Sum

/-! Target `Excess.Preliminary`, (12.31), Step 1 of the proof of Proposition 4.11, §12.6:
the defects of all cells from the bounds of the tiles. For large cells it is enough to cut into the
smallest tiles: those which are not locally good are at most `C₁`, and their area is so small that
the crude bound suffices. Taken as a hypothesis: `Excess.LocalGauge`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

namespace Proposition

/-- "`η` is small" in Step 1. -/
structure PreSmall (C₁ P g : ℝ) : Prop where
  pos : 0 < g
  le_one : g ≤ 1
  tile : 3 * g ^ (P / 8) ≤ g
  descend : 3 * g ^ (P / 8) ≤ g ^ (P / 16)
  crude : 4 * g ^ (P / 1536 - P / 1600) ≤ g ^ (2 : ℝ)
  area : 36 * C₁ * g ^ (P / 8 - P / 768 - P / 1600) ≤ g ^ (499 / 500 : ℝ)

theorem eventually_preSmall (C₁ : ℝ) {P : ℝ} (hP : 100000 ≤ P) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), PreSmall C₁ P g := by
  filter_upwards [eventually_pos, eventually_le one_pos,
    eventually_const_mul_rpow_le_rpow 3 (by linarith : (1 : ℝ) < P / 8),
    eventually_const_mul_rpow_le_rpow 3 (by linarith : P / 16 < P / 8),
    eventually_const_mul_rpow_le_rpow 4 (by linarith : (2 : ℝ) < P / 1536 - P / 1600),
    eventually_const_mul_rpow_le_rpow (36 * C₁)
      (by linarith : (499 / 500 : ℝ) < P / 8 - P / 768 - P / 1600)] with g h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, by simpa using h3, h4, h5, h6⟩

/-- The defect of a cell from the crude bound: `ℰ₀(U)² ≤ 4 |𝐀(U)|`. -/
theorem defect_le_of_crude {g P η r σ : ℝ} {x : Plane} {b : Drift} (hr : 0 < r) (hg : 0 < g)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (h : TileCrude g P η r x b) (j : ℕ) (K : Fin 2 → Fin (3 ^ j)) :
    defect (cell x r j K) (density η b r) (stream η b r) σ ≤
      ENNReal.ofReal √(4 * ((((3 : ℝ) ^ j)⁻¹) ^ (-(1 / 96) : ℝ) * g ^ (-(P / 1600)))) := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hsub : openSquare (subCentre x r (3 ^ j) K) (((3 : ℝ) ^ j)⁻¹ * r) ⊆
      openSquare x (3 * r) := by
    rw [← div_eq_inv_mul]
    exact (FluxDefect.cell_subset_square hr K).trans fun y hy i => (hy i).trans (by linarith)
  have h1 := (h _ _ (by positivity) hsub).1
  rw [← div_eq_inv_mul] at h1
  refine iSup₂_le fun e he => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have h2 := h1 ((√σ)⁻¹ • e) ((t * √σ) • e)
  have ht2 : ‖t‖ = 1 := by rcases ht with rfl | rfl <;> simp
  have h3 : ‖(√σ)⁻¹ • e‖ ^ 2 + ‖(t * √σ) • e‖ ^ 2 = σ⁻¹ + σ := by
    rw [norm_smul, norm_smul, norm_mul, he, ht2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_one, mul_one, one_mul, inv_pow, Real.sq_sqrt hσ0.le]
  have h4 : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ0 (by norm_num)]; linarith [hσ.1]
  have e : ((tileOrder : ℕ) : ℝ) = 1600 := by norm_num [tileOrder]
  rw [h3, e] at h2
  have h5 : 0 ≤ ((3 : ℝ) ^ j)⁻¹ ^ (-(1 / 96) : ℝ) * g ^ (-(P / 1600)) := by positivity
  have h6 := mul_le_mul_of_nonneg_left (by linarith [hσ.2] : σ⁻¹ + σ ≤ 4) h5
  change coarseForm (openSquare _ _) _ _ _ _ - 2 ≤ _
  linarith

/-- The smallest tiles. -/
theorem exists_smallest_tile {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ J : ℕ, a ≤ ((3 : ℝ) ^ J)⁻¹ ∧ ((3 : ℝ) ^ J)⁻¹ < 3 * a := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one ha ha1 (by norm_num : (0 : ℝ) < 3⁻¹)
    (by norm_num)
  rw [inv_pow] at h1 h2
  refine ⟨n, h2, ?_⟩
  rw [pow_succ, mul_inv] at h1
  linarith

/-- The defect of a cell from the defects `d` of its cells of generation `i`, if `d² ≤ a` outside
`N` exceptions, and `d² ≤ D` for all. -/
theorem defect_le_of_cells {z : Plane} {l σ : ℝ} {ρ k : Plane → ℝ} (hl : 0 < l) (hσ : 0 < σ)
    (hc : IsCoeff (openSquare z l) ρ k) (i : ℕ) {a D N : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (bad : Set (Fin 2 → Fin (3 ^ i)))
    (h1 : ∀ K, K ∉ bad → defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal √a)
    (h2 : ∀ K, defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal √D) (hbad : (bad.ncard : ℝ) ≤ N) :
    defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal √(a + N * D / 9 ^ i) := by
  set F : (Fin 2 → Fin (3 ^ i)) → ℝ := fun K => (defect (cell z l i K) ρ k σ).toReal ^ 2
  have hFle : ∀ K (c : ℝ), 0 ≤ c → defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal √c →
      |F K - 0| ≤ c := fun K c hc' h => by
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), ← Real.sq_sqrt hc']
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h) 2
  have h3 := abs_average_sub_le (card_cells i) (by positivity) (F := F) (L := fun _ => 0) ha hD bad
    (fun K hK => hFle K a ha (h1 K hK)) (fun K => hFle K D hD (h2 K)) hbad
  rw [Finset.sum_const_zero, mul_zero, sub_zero] at h3
  have h4 := TK.SquaresSum.proof z l σ ρ k hl hσ hc _ (subCentre z l (3 ^ i)) (fun _ => l / 3 ^ i)
    (fun _ => by positivity) (fun K => FluxDefect.cell_subset_square hl K)
    (fun K K' h => FluxDefect.disjoint_cells hl h) (NormsGrid.volume_diff_cells hl i)
  have e : (l / 3 ^ i / l) ^ 2 = (9 ^ i : ℝ)⁻¹ := by
    have : (9 : ℝ) ^ i = (3 ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; field_simp
  have h5 : ∑' K, ENNReal.ofReal ((l / 3 ^ i / l) ^ 2) *
      defect (openSquare (subCentre z l (3 ^ i) K) (l / 3 ^ i)) ρ k σ ^ 2 =
        ENNReal.ofReal ((9 ^ i : ℝ)⁻¹ * ∑ K, F K) := by
    rw [tsum_fintype, ← Finset.mul_sum, e, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine congrArg _ (Finset.sum_congr rfl fun K _ => ?_)
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h2 K))]
    rfl
  rw [h5] at h4
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h4.trans ?_)
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h3)

/-- The area of the smallest tiles against the crude bound, §12.6; `h` and `t` are the relative
sides of the cell and of the tiles. -/
theorem area_mul_crude_le {C₁ P g h t : ℝ} (hC₁ : 0 < C₁) (hs : PreSmall C₁ P g) (ht : 0 < t)
    (h1 : g ^ (P / 8) ≤ t) (h2 : t ≤ 3 * g ^ (P / 8)) (h3 : g ^ (P / 16) ≤ h) :
    C₁ * (4 * (t ^ (-(1 / 96) : ℝ) * g ^ (-(P / 1600)))) * (t / h) ^ 2 ≤ g ^ (499 / 500 : ℝ) := by
  have hg := hs.pos
  have a1 : t ^ (-(1 / 96) : ℝ) ≤ g ^ (-(P / 768)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hg.le]; congr 1; ring
  have a2 : (t / h) ^ 2 ≤ 9 * g ^ (P / 8) := by
    have h0 : 0 < h := lt_of_lt_of_le (by positivity) h3
    calc (t / h) ^ 2 ≤ (3 * g ^ (P / 8) / g ^ (P / 16)) ^ 2 := by gcongr
      _ = (3 * g ^ (P / 16)) ^ 2 := by
          rw [mul_div_assoc, ← Real.rpow_sub hg]; congr 3; ring
      _ = 9 * g ^ (P / 8) := by
          rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg.le]
          norm_num
          congr 1; ring
  calc _ ≤ C₁ * (4 * (g ^ (-(P / 768)) * g ^ (-(P / 1600)))) * (9 * g ^ (P / 8)) := by gcongr
    _ = 36 * C₁ * (g ^ (P / 8) * g ^ (-(P / 768)) * g ^ (-(P / 1600))) := by ring
    _ = 36 * C₁ * g ^ (P / 8 - P / 768 - P / 1600) := by
        rw [← Real.rpow_add hg, ← Real.rpow_add hg]; congr 2
    _ ≤ _ := hs.area

end Proposition

open Proposition

/-- (12.31), §12.6. -/
theorem Excess.Preliminary.proof_of (hgauge : Excess.LocalGauge.Stmt) :
    Excess.Preliminary.Stmt := by
  intro C₁ hC₁
  refine ⟨C₁ + 1, by positivity, fun Q hQ => ⟨100000, by norm_num, fun P hP => ?_⟩⟩
  obtain ⟨η₀, hη₀, hst⟩ := exists_eta_of_eventually (eventually_preSmall C₁ hP) hQ
  refine ⟨η₀, hη₀, fun η hη μ _ r hr1 hσ x b hb j K => ?_⟩
  have hs := hst η hη r
  have hr : 0 < r := by linarith
  have hg := hs.pos
  have hg1 := hs.le_one
  have hcr := defect_le_of_crude hr hg hσ hb.crude
  set g := coupling η Q r with hgd
  set σ := runningDiffusivity μ η r with hσd
  have hσ0 : 0 < σ := by linarith [hσ.1]
  constructor
  · intro hj
    obtain ⟨J, hJ1, hJ2⟩ := exists_smallest_tile (Real.rpow_pos_of_pos hg (P / 8))
      (Real.rpow_le_one hg.le hg1 (by linarith))
    have hjJ : j ≤ J := by
      have h1 := ((hJ2.trans_le hs.descend).trans_le hj)
      rw [inv_lt_inv₀ (by positivity) (by positivity)] at h1
      exact ((pow_lt_pow_iff_right₀ (by norm_num)).1 h1).le
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjJ
    have hgen : IsTileGen g P r (j + i) := by
      rw [IsTileGen, div_eq_inv_mul r]
      exact ⟨by gcongr, le_max_of_le_right (by gcongr; exact hJ2.le.trans hs.tile)⟩
    obtain ⟨f, hfi, hf⟩ := exists_index x r j i K
    have hcell : ∀ K', cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K' =
        cell x r (j + i) (f K') := fun K' => by
      simp only [cell]; rw [hf, div_div, ← pow_add]
    have hl : 0 < r / 3 ^ j := by positivity
    have hε : 0 < tileEps g := Real.rpow_pos_of_pos hg _
    set bad : Set (Fin 2 → Fin (3 ^ i)) := {K' | 1 < r / 3 ^ (j + i) ∧
      ¬IsLocallyGood μ Q η P 3 (tileEps g) (r / 3 ^ (j + i)) (subCentre x r (3 ^ (j + i)) (f K')) b}
      with hbad
    have hcount : (bad.ncard : ℝ) ≤ C₁ := by
      by_cases h1 : 1 < r / 3 ^ (j + i)
      · refine le_trans ?_ (hb.few (j + i) hgen h1)
        rw [← ncard_image_of_injective bad hfi]
        refine Nat.cast_le.2 (ncard_le_ncard ?_ (toFinite _))
        rintro _ ⟨K', hK', rfl⟩
        exact hK'.2
      · have : bad = ∅ := by ext K'; simp [hbad, h1]
        rw [this, ncard_empty]; simpa using hC₁.le
    have key := defect_le_of_cells hl hσ0 (hgauge η r b hη.1 hr _ _ hl).isCoeff i
      (a := (C₁ * tileEps g) ^ 2)
      (D := 4 * ((((3 : ℝ) ^ (j + i))⁻¹) ^ (-(1 / 96) : ℝ) * g ^ (-(P / 1600))))
      (sq_nonneg _) (by positivity) hC₁.le bad (fun K' hK' => ?_)
      (fun K' => by rw [hcell]; exact hcr (j + i) (f K')) hcount
    · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sqrt_le_left (by positivity)]
      have h1 := area_mul_crude_le hC₁ hs (by positivity) hJ1 hJ2.le hj
      have e1 : (((3 : ℝ) ^ (j + i))⁻¹ / ((3 : ℝ) ^ j)⁻¹) ^ 2 = (9 ^ i : ℝ)⁻¹ := by
        have : (9 : ℝ) ^ i = (3 ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this, pow_add]; field_simp
      have e2 : tileEps g ^ 2 = g ^ (499 / 500 : ℝ) := by
        rw [tileEps, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
      rw [e1, ← div_eq_mul_inv, ← e2] at h1
      nlinarith [mul_pos hC₁ (pow_pos hε 2)]
    · rw [Real.sqrt_sq (by positivity), hcell]
      refine hb.defect_le (j + i) hgen (f K') ?_
      by_contra hcon
      rw [not_or, not_le] at hcon
      exact hK' hcon
  · intro hj
    set h : ℝ := ((3 : ℝ) ^ j)⁻¹ with hh
    have h0 : 0 < h := by positivity
    have e1 : (3 : ℝ) ^ (-(j : ℝ) / 96) = h ^ (1 / 96 : ℝ) := by
      rw [← three_rpow_neg]; congr 1; ring
    refine (mul_le_mul' le_rfl (hcr j K)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), e1]
    refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) hg.le).1 ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (h ^ (1 / 96 : ℝ)) ^ 2 * (4 * (h ^ (-(1 / 96) : ℝ) * g ^ (-(P / 1600))))
        = 4 * (h ^ (1 / 96 : ℝ) * (h ^ (1 / 96 : ℝ) * h ^ (-(1 / 96) : ℝ)) *
            g ^ (-(P / 1600))) := by ring
      _ = 4 * (h ^ (1 / 96 : ℝ) * g ^ (-(P / 1600))) := by
          rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ 4 * ((g ^ (P / 16)) ^ (1 / 96 : ℝ) * g ^ (-(P / 1600))) := by gcongr
      _ = 4 * g ^ (P / 1536 - P / 1600) := by
          rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]; congr 2; ring
      _ ≤ g ^ 2 := by simpa using hs.crude

end PlanarDrift
