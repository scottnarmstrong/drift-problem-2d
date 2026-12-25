module

public import PlanarDrift.Proofs.Excess.AssemblyGoal
public import PlanarDrift.Proofs.Excess.AssemblyTiles
public import PlanarDrift.Statements.Excess.FluxDefect

/-! Assembly of (12.32), Step 2 of the proof of Proposition 4.11 (§12.6), from the split of the
flux defect into tiles and the bounds of the local flux defects. The two cases are `r ≤ g^{-P/20}`,
with tiles of side at most one, and `r > g^{-P/20}`, with tiles of side at most `g r`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

lemma OpNormLE.add {A B : Matrix (Fin 2) (Fin 2) ℝ} {δ δ' : ℝ} (h : OpNormLE A δ)
    (h' : OpNormLE B δ') : OpNormLE (A + B) (δ + δ') := fun p => by
  have e : matVec (A + B) p = matVec A p + matVec B p := by
    ext i
    simp only [matVec, PiLp.add_apply]
    simp [Matrix.add_mulVec]
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h p) (h' p))

/-- The cells of a cell, with their centres. -/
lemma exists_index (x : Plane) (r : ℝ) (j i : ℕ) (K : Fin 2 → Fin (3 ^ j)) :
    ∃ f : (Fin 2 → Fin (3 ^ i)) → (Fin 2 → Fin (3 ^ (j + i))), Function.Injective f ∧
      ∀ K', subCentre (subCentre x r (3 ^ j) K) (r / 3 ^ j) (3 ^ i) K' =
        subCentre x r (3 ^ (j + i)) (f K') := by
  have hlt : ∀ (K' : Fin 2 → Fin (3 ^ i)) (a : Fin 2),
      3 ^ i * (K a : ℕ) + (K' a : ℕ) < 3 ^ (j + i) := fun K' a => by
    calc 3 ^ i * (K a : ℕ) + (K' a : ℕ) < 3 ^ i * (K a : ℕ) + 3 ^ i := by have := (K' a).2; omega
      _ = 3 ^ i * ((K a : ℕ) + 1) := by ring
      _ ≤ 3 ^ i * 3 ^ j := Nat.mul_le_mul_left _ (K a).2
      _ = 3 ^ (j + i) := by rw [pow_add, mul_comm]
  refine ⟨fun K' a => ⟨_, hlt K' a⟩, fun K' K'' h => ?_, fun K' => ?_⟩
  · funext a
    have := congrArg Fin.val (congrFun h a)
    exact Fin.ext (by simpa using this)
  · ext a
    simp only [subCentre]
    push_cast
    rw [pow_add]
    field_simp
    ring

/-- The average of `F - L` over a finite set, if it is at most `a` outside `N` exceptions. -/
lemma abs_average_sub_le {ι : Type*} [Fintype ι] {n a D N : ℝ} (hn : (Fintype.card ι : ℝ) = n)
    (hn0 : 0 < n) {F L : ι → ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (bad : Set ι)
    (h1 : ∀ i, i ∉ bad → |F i - L i| ≤ a) (h2 : ∀ i, |F i - L i| ≤ D)
    (hbad : (bad.ncard : ℝ) ≤ N) :
    |n⁻¹ * ∑ i, F i - n⁻¹ * ∑ i, L i| ≤ a + N * D / n := by
  classical
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn0)]
  have h3 : |∑ i, (F i - L i)| ≤ n * a + N * D := by
    calc |∑ i, (F i - L i)| ≤ ∑ i, |F i - L i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (a + if i ∈ bad then D else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · exact le_add_of_nonneg_of_le ha (h2 i)
          · linarith only [h1 i hi]
      _ = n * a + (bad.ncard : ℝ) * D := by
          have hc : (Finset.univ.filter (· ∈ bad)).card = bad.ncard := by
            rw [ncard_eq_toFinset_card']; congr 1; ext i; simp
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hn, hc]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad hD)
  calc n⁻¹ * |∑ i, (F i - L i)| ≤ n⁻¹ * (n * a + N * D) :=
        mul_le_mul_of_nonneg_left h3 (inv_pos.2 hn0).le
    _ = _ := by rw [mul_add, inv_mul_cancel_left₀ hn0.ne', inv_mul_eq_div]

lemma abs_correctedFluxDefect_le {V : Set Plane} {ρ k : Plane → ℝ} {σ A B : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hA : OpNormLE (fluxDefect V ρ k σ) A)
    (hB : |⨍ z in V, (ρ z - 1)| + |⨍ z in V, k z| ≤ B) (i j : Fin 2) :
    |correctedFluxDefect V ρ k σ i j| ≤ A + 2 * B := by
  have h1 := hA.entry i j
  set u := ⨍ z in V, (ρ z - 1)
  set v := ⨍ z in V, k z
  have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h3 : |rotMatrix i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [rotMatrix]
  have e : correctedFluxDefect V ρ k σ i j = fluxDefect V ρ k σ i j -
      σ * u * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + v * rotMatrix i j := by
    simp [correctedFluxDefect, u, v]
  have h4 : |σ * u * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 2 * |u| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hσ.1] : 0 ≤ σ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hσ.2 (abs_nonneg u)) h2 (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have h5 : |v * rotMatrix i j| ≤ |v| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h3
  rw [e]
  have := abs_nonneg v
  calc _ ≤ |fluxDefect V ρ k σ i j| + |σ * u * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| +
        |v * rotMatrix i j| := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith only [h1, h4, h5, hB, this]

/-- "`η` is small" in Step 2. -/
structure FluxSmall (Cp P g : ℝ) : Prop where
  pos : 0 < g
  le_eighth : g ≤ 1 / 8
  square : Cp ^ 2 * g ^ (499 / 500 : ℝ) ≤ g ^ (1 / 2 : ℝ)
  defect : Cp * g ^ (499 / 1000 : ℝ) ≤ 1
  power : g ^ (P / 80) ≤ 1 / 3

lemma eventually_fluxSmall (Cp : ℝ) {P : ℝ} (hP : 0 < P) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), FluxSmall Cp P g := by
  filter_upwards [eventually_pos, eventually_le (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_const_mul_rpow_le_rpow (Cp ^ 2) (by norm_num : (1 / 2 : ℝ) < 499 / 500),
    eventually_const_mul_rpow_le Cp (by norm_num : (0 : ℝ) < 499 / 1000) one_pos,
    eventually_const_mul_rpow_le 1 (by positivity : 0 < P / 80)
      (by norm_num : (0 : ℝ) < 1 / 3)] with g h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, by simpa using h5⟩

/-- `∑_{j ≤ n} 9^j ≤ 2 · 9^n`. -/
lemma sum_nine_pow_le (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (9 : ℝ) ^ j ≤ 2 * 9 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) < 9 ^ n := by positivity
    linarith only [ih, this]

lemma card_cells (i : ℕ) : (Fintype.card (Fin 2 → Fin (3 ^ i)) : ℝ) = 9 ^ i := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The flux defect of a cell `U` from its cells of generation `i`, one realization. -/
lemma fluxDefect_cell_le {Cs : ℝ} {η r σ E X Y : ℝ} {b : Drift} {x : Plane} {j i : ℕ}
    {K : Fin 2 → Fin (3 ^ j)}
    (hsplit : OpNormLE (fluxDefect (cell x r j K) (density η b r) (stream η b r) σ -
        (9 ^ i : ℝ)⁻¹ • ∑ K', correctedFluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ)
      (Cs * (E ^ 2 + Y * (3 : ℝ) ^ ((j : ℝ) / 100))))
    (hX : ∀ a a' : Fin 2, |(9 ^ i : ℝ)⁻¹ * ∑ K', correctedFluxDefect
      (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ a a'| ≤
        X) :
    OpNormLE (fluxDefect (cell x r j K) (density η b r) (stream η b r) σ)
      (Cs * (E ^ 2 + Y * (3 : ℝ) ^ ((j : ℝ) / 100)) + 4 * X) := by
  have h : OpNormLE ((9 ^ i : ℝ)⁻¹ • ∑ K', correctedFluxDefect
      (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ)
      (4 * X) := by
    refine opNormLE_of_entries fun a a' => ?_
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact hX a a'
  have := hsplit.add h
  rwa [sub_add_cancel] at this

/-- The union of the exceptional events for the cells `U` and the entries. -/
lemma measure_cells_le {μ : Measure Drift} {g P : ℝ} (hg : 0 < g) (hg8 : g ≤ 1 / 8) {J : ℕ}
    (hJ : (9 : ℝ) ^ J ≤ g⁻¹) (S : ℕ → Prop) [DecidablePred S]
    (ev : (j : ℕ) → (Fin 2 → Fin (3 ^ j)) → Fin 2 → Fin 2 → Set Drift)
    (h : ∀ j, S j → ∀ K a a', μ (ev j K a a') ≤ ENNReal.ofReal (g ^ (P + 4))) :
    μ (⋃ j ∈ (Finset.range (J + 1)).filter S, ⋃ K, ⋃ a, ⋃ a', ev j K a a') ≤
      ENNReal.ofReal (g ^ (P + 2)) := by
  have b1 : ∀ j ∈ (Finset.range (J + 1)).filter S,
      μ (⋃ K, ⋃ a, ⋃ a', ev j K a a') ≤ ENNReal.ofReal (9 ^ j * (4 * g ^ (P + 4))) := by
    intro j hj
    calc μ (⋃ K, ⋃ a, ⋃ a', ev j K a a') ≤ ∑ K, ∑ a, ∑ a', μ (ev j K a a') :=
          (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ =>
              measure_iUnion_fintype_le _ _))
      _ ≤ ∑ _K : Fin 2 → Fin (3 ^ j), ∑ _a : Fin 2, ∑ _a' : Fin 2,
          ENNReal.ofReal (g ^ (P + 4)) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            h j (Finset.mem_filter.1 hj).2 _ _ _
      _ = ENNReal.ofReal (9 ^ j * (4 * g ^ (P + 4))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ← card_cells j, ENNReal.ofReal_natCast]
          norm_num
          ring
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum b1).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have b3 : g ^ (P + 4) = g * g * g ^ (P + 2) := by
    rw [show P + 4 = 1 + 1 + (P + 2) by ring, Real.rpow_add hg, Real.rpow_add hg, Real.rpow_one]
  calc _ ≤ ∑ j ∈ Finset.range (J + 1), (9 : ℝ) ^ j * (4 * g ^ (P + 4)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ j ∈ Finset.range (J + 1), (9 : ℝ) ^ j) * (4 * g ^ (P + 4)) := by rw [Finset.sum_mul]
    _ ≤ (2 * g⁻¹) * (4 * g ^ (P + 4)) :=
        mul_le_mul_of_nonneg_right
          ((sum_nine_pow_le J).trans (mul_le_mul_of_nonneg_left hJ zero_le_two)) (by positivity)
    _ = 8 * g * g ^ (P + 2) := by rw [b3]; field_simp; ring
    _ ≤ 1 * g ^ (P + 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hg8]) (by positivity)
    _ = _ := one_mul _

/-- Tiles of side at most one in a cell, for `r ≤ g^{-P/20}`. -/
lemma exists_small_tile {Cp P g r : ℝ} (hP : 8 ≤ P) (hs : FluxSmall Cp P g) (hr : 0 < r)
    (hcase : r ≤ g ^ (-(P / 20))) {j : ℕ} (hj : √g ≤ ((3 : ℝ) ^ j)⁻¹) :
    ∃ i : ℕ, r / 3 ^ (j + i) ≤ 1 ∧ g ^ (P / 16) ≤ ((3 : ℝ) ^ (j + i))⁻¹ := by
  obtain ⟨hg, hg8, -, -, s3⟩ := hs
  rcases le_or_gt (r / 3 ^ j) 1 with h | h
  · have h1 : g ^ (P / 16) ≤ √g := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith only [hg8]) (by linarith only [hP])
    exact ⟨0, by simpa using h, by simpa using h1.trans hj⟩
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h.le (by norm_num : (1 : ℝ) < 3)
    refine ⟨n + 1, ?_, ?_⟩
    · rw [pow_add, ← div_div, div_le_one (by positivity)]; exact hn2.le
    · have a1 : (3 : ℝ) ^ (j + (n + 1)) ≤ 3 * r := by
        rw [le_div_iff₀ (by positivity)] at hn1
        calc (3 : ℝ) ^ (j + (n + 1)) = 3 * (3 ^ n * 3 ^ j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (by norm_num)
      have a2 : g ^ (P / 16) = g ^ (P / 20) * g ^ (P / 80) := by
        rw [← Real.rpow_add hg]; congr 1; ring
      have a3 : g ^ (P / 20) ≤ r⁻¹ := by
        rw [← inv_inv (g ^ (P / 20)), ← Real.rpow_neg hg.le]
        exact inv_anti₀ hr hcase
      calc g ^ (P / 16) ≤ r⁻¹ * (1 / 3) := by
            rw [a2]; exact mul_le_mul a3 s3 (by positivity) (by positivity)
        _ = (3 * r)⁻¹ := by rw [mul_inv]; ring
        _ ≤ _ := inv_anti₀ (by positivity) a1

/-- The generation `m` of the tiles with `g r / 3 ≤ 3^{-m} r ≤ g r`, for `r > g^{-P/20}`. -/
lemma exists_large_tile {Cp P g r : ℝ} (hP : 80 ≤ P) (hs : FluxSmall Cp P g) (hr : 0 < r)
    (hcase : g ^ (-(P / 20)) < r) :
    ∃ m : ℕ, r / 3 ^ m ≤ g * r ∧ g ^ (P / 16) ≤ ((3 : ℝ) ^ m)⁻¹ ∧ g ^ (-(P / 40)) ≤ r / 3 ^ m ∧
      1 < r / 3 ^ m ∧
      ∀ j : ℕ, √g ≤ ((3 : ℝ) ^ j)⁻¹ → j ≤ m ∧ 1 ≤ 9 ^ (m - j) * g := by
  obtain ⟨hg, hg8, -, -, -⟩ := hs
  have hg1 : g ≤ 1 := by linarith only [hg8]
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hgs : g ≤ √g := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hgP : g ^ (P / 16) ≤ g / 3 := by
    calc g ^ (P / 16) ≤ g ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
      _ = g * g := by rw [Real.rpow_two, sq]
      _ ≤ g * (1 / 3) := mul_le_mul_of_nonneg_left (by linarith only [hg8]) hg.le
      _ = _ := by ring
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_inv₀ hg).2 hg1) (by norm_num : (1 : ℝ) < 3)
  have hm1 : ((3 : ℝ) ^ (n + 1))⁻¹ ≤ g := by
    rw [inv_le_comm₀ (by positivity) hg]; exact hn2.le
  have hm2 : g / 3 ≤ ((3 : ℝ) ^ (n + 1))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, pow_succ, div_eq_mul_inv, mul_comm]
    gcongr
  have hs1 : g ^ (-(P / 40)) ≤ r / 3 ^ (n + 1) := by
    have a1 : g ^ (-(P / 20)) * (g / 3) ≤ r / 3 ^ (n + 1) :=
      (mul_le_mul hcase.le hm2 (by positivity) hr.le).trans_eq (div_eq_mul_inv _ _).symm
    refine le_trans ?_ a1
    have a2 : g ^ (-(P / 20)) = g ^ (-(P / 40)) * g ^ (-(P / 40)) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    have a3 : g ^ (-2 : ℝ) ≤ g ^ (-(P / 40)) :=
      Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
    have a4 : g ^ (-2 : ℝ) * (g / 3) = (3 * g)⁻¹ := by
      rw [Real.rpow_neg hg.le, Real.rpow_two]; field_simp
    have a5 : 1 ≤ (3 * g)⁻¹ := (one_le_inv₀ (by positivity)).2 (by linarith only [hg8])
    rw [a2, mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (a5.trans (a4 ▸ mul_le_mul_of_nonneg_right a3 (by positivity)))
  refine ⟨n + 1, (div_eq_inv_mul _ _).trans_le (mul_le_mul_of_nonneg_right hm1 hr.le),
    hgP.trans hm2, hs1, lt_of_lt_of_le ?_ hs1, fun j hj => ?_⟩
  · exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hg (by linarith only [hg8])
      (by linarith only [hP])
  set m := n + 1
  have a1 : (3 : ℝ) ^ j ≤ (√g)⁻¹ := (le_inv_comm₀ hsg (by positivity)).1 hj
  have a3 : (3 : ℝ) ^ j ≤ 3 ^ m := (a1.trans (inv_anti₀ hg hgs)).trans hn2.le
  have a4 : j ≤ m := (pow_le_pow_iff_right₀ (by norm_num)).1 a3
  refine ⟨a4, ?_⟩
  have a5 : (3 : ℝ) ^ (m - j) * 3 ^ j = 3 ^ m := by rw [← pow_add]; congr 1; omega
  have a6 : 1 ≤ (3 : ℝ) ^ (m - j) * √g := by
    have b1 : 1 ≤ (3 : ℝ) ^ m * g := by
      rwa [inv_le_iff_one_le_mul₀' (by positivity)] at hm1
    have b2 : (3 : ℝ) ^ j * √g ≤ 1 := by
      rwa [← le_div_iff₀ hsg, one_div]
    have b3 : √g * √g = g := Real.mul_self_sqrt hg.le
    calc (1 : ℝ) ≤ 3 ^ (m - j) * 3 ^ j * (√g * √g) := by rw [a5, b3]; exact b1
      _ = (3 ^ (m - j) * √g) * (3 ^ j * √g) := by ring
      _ ≤ (3 ^ (m - j) * √g) * 1 := by gcongr
      _ = _ := mul_one _
  calc (1 : ℝ) ≤ (3 ^ (m - j) * √g) ^ 2 := one_le_pow₀ a6
    _ = _ := by rw [mul_pow, Real.sq_sqrt hg.le, ← pow_mul, mul_comm (m - j) 2, pow_mul]; norm_num

/-- Tiles of side larger than one, one realization outside the exceptional events: `𝖥̃` is replaced
by `𝖥_I°`, which is replaced by its expectation. -/
lemma average_corrected_le {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η P r C₁ B₁ B₂ Cm : ℝ}
    {x : Plane} {b : Drift} {j i : ℕ} {K : Fin 2 → Fin (3 ^ j)} (hC₁ : 0 < C₁) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hg : 0 < coupling η Q r) (hg1 : coupling η Q r ≤ 1)
    (ht : TileBounds μ C₁ Q η P r x b) (htile : IsTileGen (coupling η Q r) P r (j + i))
    (hs0 : 1 < r / 3 ^ (j + i)) (h9 : 1 ≤ 9 ^ i * coupling η Q r) (a a' : Fin 2)
    (hL : ∀ K, |localFluxDefect μ Q η P (tileEps (coupling η Q r)) (r / 3 ^ (j + i))
      (subCentre x r (3 ^ (j + i)) K) b a a'| ≤ B₂)
    (hF : ∀ K, |correctedFluxDefect (cell x r (j + i) K) (density η b r) (stream η b r)
      (runningDiffusivity μ η r) a a'| ≤ B₁)
    (hE : ∀ K, |∫ d, localFluxDefect μ Q η P (tileEps (coupling η Q r)) (r / 3 ^ (j + i))
      (subCentre x r (3 ^ (j + i)) K) d a a' ∂μ| ≤ Cm * √(coupling η Q r))
    (hc : |(9 ^ i : ℝ)⁻¹ * ∑ K' : Fin 2 → Fin (3 ^ i),
        (localFluxDefect μ Q η P (tileEps (coupling η Q r)) (r / 3 ^ j / 3 ^ i)
            (subCentre (subCentre x r (3 ^ j) K) (r / 3 ^ j) (3 ^ i) K') b a a' -
          ∫ d, localFluxDefect μ Q η P (tileEps (coupling η Q r)) (r / 3 ^ j / 3 ^ i)
            (subCentre (subCentre x r (3 ^ j) K) (r / 3 ^ j) (3 ^ i) K') d a a' ∂μ)| ≤
      √(coupling η Q r)) :
    |(9 ^ i : ℝ)⁻¹ * ∑ K', correctedFluxDefect
      (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r)
        (runningDiffusivity μ η r) a a'| ≤
      (C₁ + C₁ * (B₁ + B₂) + 1 + Cm) * √(coupling η Q r) := by
  obtain ⟨f, hfi, hf⟩ := exists_index x r j i K
  have e1 : r / 3 ^ j / 3 ^ i = r / 3 ^ (j + i) := by rw [div_div, ← pow_add]
  have hcell : ∀ K', cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K' = cell x r (j + i) (f K') :=
    fun K' => by simp only [cell]; rw [hf, e1]
  simp only [hcell]
  simp only [hf, e1] at hc
  have hclose := ht.close _ htile
  have hfew := ht.few _ htile hs0
  clear ht
  set g := coupling η Q r
  set ε := tileEps g
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hgs : g ≤ √g := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hn : (0 : ℝ) < 9 ^ i := by positivity
  have h7 := abs_average_sub_le (card_cells i) hn (a := C₁ * √g) (D := B₁ + B₂) (N := C₁)
    (F := fun K' => correctedFluxDefect (cell x r (j + i) (f K')) (density η b r) (stream η b r)
      (runningDiffusivity μ η r) a a')
    (L := fun K' => localFluxDefect μ Q η P ε (r / 3 ^ (j + i))
      (subCentre x r (3 ^ (j + i)) (f K')) b a a') (by positivity) (by positivity)
    {K' | ¬IsLocallyGood μ Q η P 3 ε (r / 3 ^ (j + i)) (subCentre x r (3 ^ (j + i)) (f K')) b}
    (fun K' hK' => by
      have := (hclose (f K') (.inr (not_not.1 hK'))).entry a a'
      rwa [Matrix.sub_apply] at this)
    (fun K' => (abs_sub _ _).trans (add_le_add (hF _) (hL _)))
    (by
      refine le_trans ?_ hfew
      have : (f '' {K' | ¬IsLocallyGood μ Q η P 3 ε (r / 3 ^ (j + i))
          (subCentre x r (3 ^ (j + i)) (f K')) b}).ncard ≤
          {K | ¬IsLocallyGood μ Q η P 3 ε (r / 3 ^ (j + i))
            (subCentre x r (3 ^ (j + i)) K) b}.ncard :=
        ncard_le_ncard (by rintro _ ⟨K', hK', rfl⟩; exact hK') (toFinite _)
      rw [ncard_image_of_injective _ hfi] at this
      exact_mod_cast this)
  have h9' : |(9 ^ i : ℝ)⁻¹ * ∑ K', ∫ d, localFluxDefect μ Q η P ε (r / 3 ^ (j + i))
      (subCentre x r (3 ^ (j + i)) (f K')) d a a' ∂μ| ≤ Cm * √g := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _K' : Fin 2 → Fin (3 ^ i), Cm * √g := Finset.sum_le_sum fun K' _ => hE (f K')
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells]
  have h10 : C₁ * (B₁ + B₂) / 9 ^ i ≤ C₁ * (B₁ + B₂) * √g := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hgs) (by positivity)
    rwa [inv_le_iff_one_le_mul₀' (by positivity)]
  rw [Finset.sum_sub_distrib, mul_sub] at hc
  have e1 := abs_le.1 (h7.trans (add_le_add le_rfl h10))
  have e2 := abs_le.1 hc
  have e3 := abs_le.1 h9'
  have e4 : (C₁ + C₁ * (B₁ + B₂) + 1 + Cm) * √g =
      C₁ * √g + C₁ * (B₁ + B₂) * √g + √g + Cm * √g := by ring
  rw [abs_le, e4]
  constructor
  · linarith only [e1.1, e2.1, e3.1]
  · linarith only [e1.2, e2.2, e3.2]

/-- Tiles of side at most one: `𝖥_I° = 0`. -/
lemma average_corrected_le_small {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η P r C₁ : ℝ}
    {x : Plane} {b : Drift} {j i : ℕ} {K : Fin 2 → Fin (3 ^ j)} (hC₁ : 0 < C₁)
    (ht : TileBounds μ C₁ Q η P r x b) (htile : IsTileGen (coupling η Q r) P r (j + i))
    (hs1 : r / 3 ^ (j + i) ≤ 1) (a a' : Fin 2) :
    |(9 ^ i : ℝ)⁻¹ * ∑ K', correctedFluxDefect
      (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r)
        (runningDiffusivity μ η r) a a'| ≤ C₁ * √(coupling η Q r) := by
  obtain ⟨f, -, hf⟩ := exists_index x r j i K
  have h5 : ∀ K', |correctedFluxDefect (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K')
      (density η b r) (stream η b r) (runningDiffusivity μ η r) a a' - 0| ≤
        C₁ * √(coupling η Q r) := fun K' => by
    have e : cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K' = cell x r (j + i) (f K') := by
      simp only [cell]; rw [hf, div_div, ← pow_add]
    have h6 := (ht.close _ htile (f K') (.inl hs1)).entry a a'
    rw [Matrix.sub_apply, localFluxDefect, ite_eq_left hs1] at h6
    rw [e]; exact h6
  have h7 := abs_average_sub_le (card_cells i) (by positivity) (N := 0)
    (D := C₁ * √(coupling η Q r)) (by positivity) (by positivity) ∅ (fun K' _ => h5 K') h5 (by simp)
  simpa only [Finset.sum_const_zero, mul_zero, sub_zero, zero_mul, zero_div, add_zero] using h7

/-- **(12.32)** from its steps. -/
theorem Excess.Fluxes.proof_of (hflow : Excess.TileFlow.Stmt) (hpre : Excess.Preliminary.Stmt)
    (hsplit : Excess.FluxSplit.Stmt) (hpair : Excess.FluxDefectPair.Stmt)
    (hgauge : Excess.LocalGauge.Stmt) (hbound : Excess.LocalFluxBound.Stmt)
    (hmean : Excess.LocalFluxMean.Stmt) (hconc : Excess.Concentration.Stmt) :
    Excess.Fluxes.Stmt := by
  intro μ _ Q hQ C₁ hC₁
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cs, hCs, hsplit⟩ := hsplit
  obtain ⟨Cl, hCl, hbound⟩ := hbound
  obtain ⟨Cp, hCp, hpre⟩ := hpre C₁ hC₁
  obtain ⟨_, P₁, -, -, hflow⟩ := hflow μ Q hQ
  obtain ⟨P₂, -, hpre⟩ := hpre Q hQ0
  obtain ⟨Cm, P₃, hCm, -, hmean⟩ := hmean μ Q hQ
  obtain ⟨P₄, -, hconc⟩ := hconc μ Q hQ
  set A : ℝ := C₁ + C₁ * (4 * Cp + 2 * C₁ + Cl) + 1 + Cm with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Cs + 4 * A, max 80 (max P₁ (max P₂ (max P₃ P₄))), by positivity,
    le_max_of_le_left (by norm_num), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP80, h1, h2, h3, h4⟩ := hP
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst h1
  obtain ⟨η₂, hη₂, hpre⟩ := hpre P h2
  obtain ⟨η₃, hη₃, hmean⟩ := hmean Cst P hCst h3
  obtain ⟨η₄, hη₄, hconc⟩ := hconc Cst P hCst h4
  obtain ⟨η₅, hη₅, hst⟩ := exists_eta_of_eventually
    (eventually_fluxSmall Cp (by linarith only [hP80] : 0 < P)) hQ0
  refine ⟨min 1 (min η₁ (min η₂ (min η₃ (min η₄ η₅)))), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1', k1, k2, k3, k4, k5⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith only [hr1]
  have hsm := hst η ⟨hη0, k5⟩ r
  have hsig := (hflow η ⟨hη0, k1⟩ R hR hS r hr).1
  have widen : Icc (3 / 4 : ℝ) (4 / 3) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hσ := widen (hsig r ⟨hr1, hr.2⟩)
  have hpre := hpre η ⟨hη0, k2⟩ μ r hr1 hσ x
  have hmean := hmean η ⟨hη0, k3⟩ R hR hS r hr
  have hconc := hconc η ⟨hη0, k4⟩ R hR hS r hr
  clear hflow hst k1 k2 k3 k4 k5
  have hsm' := hsm
  obtain ⟨hg, hg8, s1, s2, -⟩ := hsm'
  have hg1 : coupling η Q r ≤ 1 := by linarith only [hg8]
  have hε0 : 0 < tileEps (coupling η Q r) := Real.rpow_pos_of_pos hg _
  have hε1 : tileEps (coupling η Q r) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have hE1 : Cp * tileEps (coupling η Q r) ≤ 1 := s2
  have hE2 : (Cp * tileEps (coupling η Q r)) ^ 2 ≤ √(coupling η Q r) := by
    calc (Cp * tileEps (coupling η Q r)) ^ 2 = Cp ^ 2 * coupling η Q r ^ (499 / 500 : ℝ) := by
          rw [mul_pow, tileEps, ← Real.rpow_natCast (coupling η Q r ^ _), ← Real.rpow_mul hg.le]
          norm_num
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact s1
  -- the last step for one cell
  have last : ∀ (b : Drift), TileBounds μ C₁ Q η P r x b → ∀ (j i : ℕ) (K : Fin 2 → Fin (3 ^ j)),
      coupling η Q r ^ (P / 16) ≤ ((3 : ℝ) ^ (j + i))⁻¹ → ∀ Y : ℝ, 0 ≤ Y →
      residualNorm η r x b ≤ ENNReal.ofReal Y →
      (∀ a a' : Fin 2, |(9 ^ i : ℝ)⁻¹ * ∑ K', correctedFluxDefect
        (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r)
          (runningDiffusivity μ η r) a a'| ≤ A * √(coupling η Q r)) →
      OpNormLE (fluxDefect (cell x r j K) (density η b r) (stream η b r)
        (runningDiffusivity μ η r)) ((Cs + 4 * A) *
          (√(coupling η Q r) + Y * (3 : ℝ) ^ ((j : ℝ) / 100))) := by
    intro b ht j i K hji Y hY hYr hX
    obtain ⟨f, -, hf⟩ := exists_index x r j i K
    have hs := hsplit η r (runningDiffusivity μ η r) (Cp * tileEps (coupling η Q r)) Y b x j i K
      hη0 hr1 hσ (by positivity) hY hYr fun K' => by
        have e : cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K' = cell x r (j + i) (f K') := by
          simp only [cell]; rw [hf, div_div, ← pow_add]
        rw [e]; exact (hpre b ht (j + i) (f K')).1 hji
    refine (fluxDefect_cell_le hs hX).mono ?_
    have h3 : 0 ≤ Y * (3 : ℝ) ^ ((j : ℝ) / 100) := by positivity
    calc _ ≤ Cs * (√(coupling η Q r) + Y * (3 : ℝ) ^ ((j : ℝ) / 100)) +
          4 * (A * √(coupling η Q r)) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hE2 le_rfl) hCs.le) le_rfl
      _ ≤ _ := by linarith only [mul_nonneg hA0.le h3]
  have hP8 : coupling η Q r ^ (P / 8) ≤ coupling η Q r ^ (P / 16) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP80])
  have tile : ∀ n : ℕ, coupling η Q r ^ (P / 16) ≤ ((3 : ℝ) ^ n)⁻¹ →
      r / 3 ^ n ≤ max 1 (coupling η Q r * r) → IsTileGen (coupling η Q r) P r n :=
    fun n hn hn' => ⟨by
      rw [div_eq_inv_mul r]
      exact mul_le_mul_of_nonneg_right (hP8.trans hn) hr0.le, hn'⟩
  rcases le_or_gt r (coupling η Q r ^ (-(P / 20))) with hcase | hcase
  · -- tiles of side at most one, no exceptional event
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans zero_le
    rintro b ⟨ht, hneg⟩
    refine hneg fun j K hj Y hY hYr => ?_
    obtain ⟨i, hi1, hi2⟩ := exists_small_tile (by linarith only [hP80]) hsm hr0 hcase hj
    refine last b ht j i K hi2 Y hY hYr fun a a' =>
      (average_corrected_le_small hC₁ ht (tile _ hi2 (hi1.trans (le_max_left _ _)))
        hi1 a a').trans ?_
    have : 0 < C₁ * (4 * Cp + 2 * C₁ + Cl) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [this, hCm, hA]) (Real.sqrt_nonneg _)
  -- tiles of side at most `g r`
  obtain ⟨m, hm3, hm2, hs1, hs0, hjm⟩ := exists_large_tile hP80 hsm hr0 hcase
  have hs2 : r / 3 ^ m ≤ R :=
    hm3.trans ((mul_le_mul hg8 hr.2 hr0.le (by norm_num)).trans (by linarith only [hR1]))
  have hσs : runningDiffusivity μ η (r / 3 ^ m) ∈ Icc (1 / 2 : ℝ) 2 :=
    widen (hsig _ ⟨hs0.le, by linarith only [hs2, hR1]⟩)
  have hsg : 0 < √(coupling η Q r) := Real.sqrt_pos.2 hg
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near ((one_le_inv₀ hsg).2 (Real.sqrt_le_one.2 hg1))
    (by norm_num : (1 : ℝ) < 3)
  have hJ : (9 : ℝ) ^ J ≤ (coupling η Q r)⁻¹ := by
    calc (9 : ℝ) ^ J = (3 ^ J) ^ 2 := by rw [← pow_mul, mul_comm J 2, pow_mul]; norm_num
      _ ≤ ((√(coupling η Q r))⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hJ1 2
      _ = _ := by rw [inv_pow, Real.sq_sqrt hg.le]
  have hside : ∀ j ≤ m, r / 3 ^ j / 3 ^ (m - j) = r / 3 ^ m := fun j hj => by
    rw [div_div, ← pow_add]; congr 2; omega
  classical
  refine (measure_mono ?_).trans (measure_cells_le hg hg8 hJ
    (fun j => √(coupling η Q r) ≤ ((3 : ℝ) ^ j)⁻¹) _ fun j hj K a a' =>
      hconc (subCentre x r (3 ^ j) K) (r / 3 ^ j) (m - j) (by rw [hside j (hjm j hj).1]; exact hs0)
        (by rw [hside j (hjm j hj).1]; exact hs2) (hjm j hj).2 a a')
  rintro b ⟨ht, hneg⟩
  by_contra hb
  simp only [mem_iUnion, not_exists, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq,
    not_lt] at hb
  refine hneg fun j K hj Y hY hYr => ?_
  obtain ⟨c2, c3⟩ := hjm j hj
  have c1 : j < J + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num)).1 (((le_inv_comm₀ hsg (by positivity)).1 hj).trans_lt hJ2)
  have hjm' : j + (m - j) = m := by omega
  have hside' : r / 3 ^ (j + (m - j)) = r / 3 ^ m := by rw [hjm']
  have hgen : coupling η Q r ^ (P / 16) ≤ ((3 : ℝ) ^ (j + (m - j)))⁻¹ := by rw [hjm']; exact hm2
  have htile := tile (j + (m - j)) hgen (by rw [hside']; exact hm3.trans (le_max_right _ _))
  refine last b ht j (m - j) K hgen Y hY hYr fun a a' => ?_
  have key := average_corrected_le (B₁ := 4 * Cp + 2 * C₁) (B₂ := Cl) (Cm := Cm) (K := K) hC₁
    (by positivity) hCl hg hg1 ht htile (by rw [hside']; exact hs0) c3 a a'
    (fun K' => (hbound μ Q η P _ _ _ hη0 (by rw [hside']; exact hs0.le)
      (by rw [hside']; exact hσs) ⟨hε0, hε1⟩ b a a').trans (mul_le_of_le_one_right hCl.le hε1))
    (fun K' => by
      have d1 := (hpre b ht (j + (m - j)) K').1 hgen
      have d2 := (hpair _ (r / 3 ^ (j + (m - j))) (by positivity) _ _ _
        (Cp * tileEps (coupling η Q r)) (hgauge η r b hη0 hr0 _ _ (by positivity)).isCoeff hσ
        (by positivity) d1).1
      refine (abs_correctedFluxDefect_le hσ d2 (ht.average _ htile K') a a').trans ?_
      have h5 : 0 < Cp * tileEps (coupling η Q r) := by positivity
      have h6 : Cp * tileEps (coupling η Q r) ≤ Cp := mul_le_of_le_one_right hCp.le hε1
      have h7 : C₁ * tileEps (coupling η Q r) ≤ C₁ := mul_le_of_le_one_right hC₁.le hε1
      have h8 : 2 * (1 + Cp * tileEps (coupling η Q r)) ≤ 4 := by linarith only [hE1]
      exact add_le_add (mul_le_mul h8 h6 h5.le (by norm_num))
        (mul_le_mul_of_nonneg_left h7 zero_le_two))
    (fun K' => hmean _ _ (by rw [hside']; exact hs1) htile.1 (by rw [hside']; exact hs2) a a')
    (hb j ⟨c1, hj⟩ K a a')
  exact key

end PlanarDrift
