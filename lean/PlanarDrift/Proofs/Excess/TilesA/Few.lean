module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Residual.LocallyGood

/-! `Excess.FewTiles`, Lemma 12.5 (ii), §12.5, proof §12.5: Lemma 11.4 (ii) with `m = 1`, `N =
3`, `δ = ε` for each generation of tiles, and the sum over the generations. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift.TilesA

/-- The centres of the cells of a square are in a translate of `(s/4) ℤ²`, `s` the side. -/
lemma subCentre_eq (x : Plane) (r : ℝ) (N : ℕ) (K : Fin 2 → Fin N) :
    subCentre x r N K = WithLp.toLp 2 (fun i => x i - r / 2 + r / N / 2) +
      (r / N / 4) • latticePoint (fun i => 4 * ((K i : ℕ) : ℤ)) := by
  ext i
  simp [subCentre, latticePoint]
  ring

lemma one_le_log_three : 1 ≤ log 3 := by
  rw [le_log_iff_exp_le (by norm_num)]
  linarith [exp_one_lt_d9]

/-- The number of cells of a generation of tiles, §12.5, and the number of the generation. -/
lemma gen_bounds {g P r : ℝ} {j : ℕ} (hg : 0 < g) (hr : 0 < r)
    (h : g ^ (P / 8) * r ≤ r / 3 ^ j) :
    (3 : ℝ) ^ j ≤ g ^ (-(P / 8)) ∧ (j : ℝ) ≤ P / 8 * log g⁻¹ := by
  have h1 : (3 : ℝ) ^ j ≤ g ^ (-(P / 8)) := by
    rw [le_div_iff₀ (by positivity)] at h
    have h2 : g ^ (P / 8) * 3 ^ j ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hr
      linarith
    rw [rpow_neg hg.le, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨h1, ?_⟩
  have h3 := log_le_log (by positivity) h1
  rw [log_pow, log_rpow hg] at h3
  rw [log_inv]
  have h4 : (j : ℝ) * 1 ≤ j * log 3 := by gcongr; exact one_le_log_three
  linarith

/-- The inequality between powers of `g` in one generation. -/
lemma gen_power {g a P n : ℝ} (hg : 0 < g) (ha : 0 < a) (hP : 0 ≤ P) (ha2 : a ≤ 2 * g)
    (hn0 : 0 ≤ n) (hn : n ≤ g ^ (-(P / 8))) :
    (n ^ 2 * a ^ (9 * P / 10)) ^ 2 ≤ (2 ^ (9 * P / 10)) ^ 2 * g ^ (13 * P / 10) := by
  have h1 : n ^ 2 * a ^ (9 * P / 10) ≤ 2 ^ (9 * P / 10) * g ^ (13 * P / 20) := by
    calc n ^ 2 * a ^ (9 * P / 10) ≤ (g ^ (-(P / 8))) ^ 2 * (2 * g) ^ (9 * P / 10) := by gcongr
      _ = 2 ^ (9 * P / 10) * (g ^ (-(P / 8)) * g ^ (-(P / 8)) * g ^ (9 * P / 10)) := by
          rw [mul_rpow (by norm_num) hg.le]; ring
      _ = _ := by rw [← rpow_add hg, ← rpow_add hg]; congr 2; ring
  calc _ ≤ (2 ^ (9 * P / 10) * g ^ (13 * P / 20)) ^ 2 := by gcongr
    _ = (2 ^ (9 * P / 10)) ^ 2 * (g ^ (13 * P / 20) * g ^ (13 * P / 20)) := by ring
    _ = _ := by rw [← rpow_add hg]; congr 2; ring

end TilesA

open TilesA

theorem Excess.FewTiles.proof_of (hF : Excess.TileFlow.Stmt) (hG : Residual.GoodCount.Stmt) :
    Excess.FewTiles.Stmt := by
  obtain ⟨C, hC, hG⟩ := hG
  refine ⟨C * 9, by positivity, fun μ _ Q hQ => ?_⟩
  have hQ0 := hQ.nondegenerate
  obtain ⟨_, P₁, -, hP₁, hF⟩ := hF μ Q hQ
  obtain ⟨P₂, hG⟩ := hG μ Q hQ
  refine ⟨max (max P₁ P₂) 11, le_max_of_le_right (by norm_num), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨⟨hP1, hP2⟩, hP3⟩ := hP
  have hP0 : 0 < P := by linarith
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst hP1
  obtain ⟨η₂, hη₂, hG⟩ := hG Cst P hCst hP2
  set D : ℝ := (2 ^ (9 * P / 10)) ^ 2 with hD
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually
    ((eventually_le (by norm_num : (0 : ℝ) < 1 / 6)).and
    ((eventually_log_pow_mul_rpow_le (C * Cst * 9 * √(2 * P)) 1
      (by norm_num : (499 / 1000 : ℝ) < 1 / 2)).and
    ((eventually_log_pow_mul_rpow_le (P * D) 1 (by linarith : P + 3 < 13 * P / 10)).and
    (eventually_le_log_inv 1)))) hQ0
  refine ⟨min 1 (min η₁ (min η₂ η₃)), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1, k1, k2, k3⟩ := hη
  have hR1 : 1 ≤ R := (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr0 : 0 < r := by linarith [hr.1]
  have hg := coupling_pos hη0 hQ0 r
  obtain ⟨g1, g2, g3, g4⟩ := hst η ⟨hη0, k3⟩ r
  obtain ⟨-, hfl, -⟩ := hF η ⟨hη0, k1⟩ R hR hS r hr
  have hG := hG η ⟨hη0, k2⟩ R hR1 hS
  set g := coupling η Q r with hgd
  rw [pow_one] at g2 g3
  set X : ℝ := D * g ^ (13 * P / 10) with hX
  have hX0 : 0 ≤ X := by positivity
  set E : ℕ → Set Drift := fun j => {b | IsTileGen g P r j ∧ 1 < r / 3 ^ j ∧
    C * 9 < ({K : Fin 2 → Fin (3 ^ j) | ¬IsLocallyGood μ Q η P 3 (tileEps g)
      (r / 3 ^ j) (subCentre x r (3 ^ j) K) b}.ncard : ℝ)} with hE
  -- one generation
  have hone : ∀ j, μ (E j) ≤ ENNReal.ofReal X := fun j => by
    by_cases hj : IsTileGen g P r j ∧ 1 < r / 3 ^ j
    swap
    · have : E j = ∅ := eq_empty_of_forall_notMem fun b hb => hj ⟨hb.1, hb.2.1⟩
      rw [this, measure_empty]; exact zero_le
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
    set s := r / 3 ^ j with hs
    have hsr : s ≤ r := div_le_self hr0.le (one_le_pow₀ (by norm_num))
    have hsR : s ≤ R := by
      rcases le_max_iff.1 hj2 with h | h
      · linarith
      · calc s ≤ g * r := h
          _ ≤ 1 / 6 * (2 * R) := by gcongr; exact hr.2
          _ ≤ R := by linarith
    obtain ⟨f1, f2, -⟩ := hfl s ⟨hj3.le, hsr⟩ hj1
    have hgs := coupling_pos hη0 hQ0 s
    have hlog : log (coupling η Q s)⁻¹ ≤ log g⁻¹ :=
      log_le_log (by positivity) (inv_anti₀ hg f1)
    have hN : ((3 : ℕ) : ℝ) ≤ (coupling η Q s)⁻¹ := by
      rw [← one_div, le_div_iff₀ hgs]; push_cast; linarith
    have hthr : C * Cst * ((3 : ℕ) : ℝ) ^ 2 * √(P * coupling η Q s) * log (coupling η Q s)⁻¹ ≤
        tileEps g := by
      have hl0 : 0 ≤ log g⁻¹ := by linarith
      have hls : 0 ≤ log (coupling η Q s)⁻¹ := log_nonneg (by push_cast at hN; linarith)
      calc C * Cst * ((3 : ℕ) : ℝ) ^ 2 * √(P * coupling η Q s) * log (coupling η Q s)⁻¹
          ≤ C * Cst * ((3 : ℕ) : ℝ) ^ 2 * √(P * (2 * g)) * log g⁻¹ := by gcongr
        _ = C * Cst * 9 * √(2 * P) * log g⁻¹ * g ^ (1 / 2 : ℝ) := by
            rw [show P * (2 * g) = 2 * P * g by ring, sqrt_mul (by positivity), sqrt_eq_rpow g]
            push_cast; ring
        _ ≤ _ := g2
    set F : (Fin 2 → Fin (3 ^ j)) → (Fin 2 → ℤ) := fun K i => 4 * ((K i : ℕ) : ℤ) with hFd
    have hinj : Function.Injective F := fun K K' h => by
      funext i
      have := congrFun h i
      simp only [hFd] at this
      exact Fin.ext (by omega)
    have hcen : ∀ K, subCentre x r (3 ^ j) K =
        WithLp.toLp 2 (fun i => x i - r / 2 + s / 2) + (s / 4) • latticePoint (F K) := fun K => by
      have := subCentre_eq x r (3 ^ j) K
      push_cast at this
      exact this
    have key := hG s ⟨hj3.le, hsR⟩ 3 (tileEps g) (by decide) le_rfl hN hthr
      (WithLp.toLp 2 (fun i => x i - r / 2 + s / 2)) 1 (Finset.univ.image F)
    refine (measure_mono fun b hb => ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hb := hb.2.2
      rw [mem_ofPred_eq]
      calc C * ((1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = C * 9 := by push_cast; ring
        _ < _ := hb
        _ ≤ _ := by
          refine Nat.cast_le.2 (ncard_le_ncard_of_injOn F (fun K hK => ?_) hinj.injOn
            ((Finset.finite_toSet (Finset.univ.image F)).subset fun k hk => hk.1))
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ K), ?_⟩
          rw [← hcen]
          exact hK
    · have hcard : ((Finset.univ.image F).card : ℝ) = ((3 : ℝ) ^ j) ^ 2 := by
        rw [Finset.card_image_of_injective _ hinj]
        simp
      rw [hcard]
      exact gen_power hg hgs hP0.le f2 (by positivity) (gen_bounds hg hr0 hj1).1
  -- all generations
  set n := ⌊P / 8 * log g⁻¹⌋₊ with hn
  have hsub : {b | ∃ j : ℕ, IsTileGen g P r j ∧ 1 < r / 3 ^ j ∧
      C * 9 < ({K : Fin 2 → Fin (3 ^ j) | ¬IsLocallyGood μ Q η P 3 (tileEps g)
        (r / 3 ^ j) (subCentre x r (3 ^ j) K) b}.ncard : ℝ)} ⊆
      ⋃ j ∈ Finset.range (n + 1), E j := by
    rintro b ⟨j, hj⟩
    simp only [mem_iUnion]
    exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_floor (gen_bounds hg hr0 hj.1.1).2)), hj⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hone j).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnle : (n : ℝ) ≤ P / 8 * log g⁻¹ := Nat.floor_le (by positivity)
  have h5 : ((n + 1 : ℕ) : ℝ) ≤ P * log g⁻¹ := by
    push_cast
    nlinarith
  calc ((n + 1 : ℕ) : ℝ) * X ≤ P * log g⁻¹ * X := by gcongr
    _ = P * D * log g⁻¹ * g ^ (13 * P / 10) := by rw [hX]; ring
    _ ≤ _ := g3

end PlanarDrift
