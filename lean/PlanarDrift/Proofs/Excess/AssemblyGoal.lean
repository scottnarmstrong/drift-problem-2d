module

public import PlanarDrift.Proofs.Excess.AssemblyContraction
public import PlanarDrift.Proofs.Excess.AssemblyTransfer
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Excess.Main
public import PlanarDrift.Statements.Excess.Proposition
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Residual.Main

/-! Step 3 of the proof of Proposition 4.11 (§12.6): (12.1) from Lemma 12.2 and the bounds
of Steps 1 and 2, and Proposition 4.11 from (12.1) and p.residual. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

lemma three_rpow_neg (j : ℕ) (a : ℝ) : (3 : ℝ) ^ (-(j : ℝ) * a) = (((3 : ℝ) ^ j)⁻¹) ^ a := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma three_rpow (j : ℕ) (a : ℝ) : (3 : ℝ) ^ ((j : ℝ) * a) = ((3 : ℝ) ^ j) ^ a := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- "`η` is small" in Step 3. -/
structure GoalSmall (Cp δ : ℝ) (m : ℕ) (P g : ℝ) : Prop where
  pos : 0 < g
  le_one : g ≤ 1
  small_cells : Cp * g ^ (499 / 1000 + 1 / 384 : ℝ) ≤ g ^ (1 / 2 : ℝ)
  crude_cells : g ^ (1 - 1 / 384 : ℝ) ≤ g ^ (499 / 1000 : ℝ)
  excess : (Cp + 1) * g ^ (499 / 1000 - 1 / 192 : ℝ) ≤ δ
  gain : (3 : ℝ) ^ ((m : ℝ) / 30) * Cp * g ^ (499 / 1000 + 1 / 120 : ℝ) ≤ g ^ (1 / 2 : ℝ)

lemma eventually_goalSmall {Cp δ : ℝ} (hδ : 0 < δ) (m : ℕ) (P : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), GoalSmall Cp δ m P g := by
  filter_upwards [eventually_pos, eventually_le one_pos,
    eventually_const_mul_rpow_le_rpow Cp (by norm_num : (1 / 2 : ℝ) < 499 / 1000 + 1 / 384),
    eventually_const_mul_rpow_le_rpow 1 (by norm_num : (499 / 1000 : ℝ) < 1 - 1 / 384),
    eventually_const_mul_rpow_le (Cp + 1) (by norm_num : (0 : ℝ) < 499 / 1000 - 1 / 192) hδ,
    eventually_const_mul_rpow_le_rpow ((3 : ℝ) ^ ((m : ℝ) / 30) * Cp)
      (by norm_num : (1 / 2 : ℝ) < 499 / 1000 + 1 / 120)] with g h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, by simpa using h4, h5, h6⟩

/-- Step 3 for one realization: `D j K` are the defects of the cells, `Cp` and `Cf` the constants of
(12.31) and (12.32), `m`, `δ`, `Cc` those of l.MX.contraction. -/
lemma excess_le_of_bounds (hB : Bg.Cells.Stmt) {m : ℕ} (hm : 0 < m) {δ Cc Cp Cf P g Y : ℝ}
    (hCc : 0 < Cc) (hCp : 0 < Cp) (hCf : 0 < Cf) (hP : 8 ≤ P) (hY : 0 ≤ Y)
    (hs : GoalSmall Cp δ m P g) {x : Plane} {r : ℝ} (hr : 0 < r) {ρ k : Plane → ℝ} {σ : ℝ}
    (hco : IsCoeff (openSquare x r) ρ k) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hcon : ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ),
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → ∀ (n : ℕ) (E M : ℝ), m ∣ n →
      0 ≤ E → 0 ≤ M → ENNReal.ofReal ((3 : ℝ) ^ ((n : ℝ) / 96)) * excess z l ρ k σ ≤
        ENNReal.ofReal δ →
      (∀ j ≤ n, ∀ K, OpNormLE (fluxDefect (cell z l j K) ρ k σ) ((3 : ℝ) ^ ((j : ℝ) / 96) * M)) →
      (∀ K, defect (cell z l n K) ρ k σ ≤ ENNReal.ofReal E) →
      defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 30) * E + Cc * M))
    (hpre : ∀ (j : ℕ) (K : Fin 2 → Fin (3 ^ j)),
      (g ^ (P / 16) ≤ ((3 : ℝ) ^ j)⁻¹ →
        defect (cell x r j K) ρ k σ ≤ ENNReal.ofReal (Cp * tileEps g)) ∧
      (((3 : ℝ) ^ j)⁻¹ < g ^ (P / 16) → ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 96)) *
        defect (cell x r j K) ρ k σ ≤ ENNReal.ofReal g))
    (hflux : ∀ (j : ℕ) (K : Fin 2 → Fin (3 ^ j)), √g ≤ ((3 : ℝ) ^ j)⁻¹ →
      OpNormLE (fluxDefect (cell x r j K) ρ k σ) (Cf * (√g + Y * (3 : ℝ) ^ ((j : ℝ) / 100)))) :
    excess x r ρ k σ ≤ ENNReal.ofReal ((1 + Cc * Cf) * (√g + Y)) := by
  obtain ⟨hg, hg1, s1, s2, s3, s4⟩ := hs
  have hsq : √g = g ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow g
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hgs : g ≤ √g := by
    rw [hsq]; simpa using Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hbase : √g + Y ≤ (1 + Cc * Cf) * (√g + Y) := le_mul_of_one_le_left (by positivity) (by
    have : 0 < Cc * Cf := by positivity
    linarith only [this])
  have pre2 : ∀ j : ℕ, (3 : ℝ) ^ (-(j : ℝ) / 96) = (((3 : ℝ) ^ j)⁻¹) ^ (1 / 96 : ℝ) := fun j => by
    rw [← three_rpow_neg]; congr 1; ring
  refine iSup₂_le fun j K => ?_
  set h : ℝ := ((3 : ℝ) ^ j)⁻¹ with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rcases lt_or_ge h (g ^ (P / 16)) with hc | hc
  · refine ((hpre j K).2 hc).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hgs.trans ((le_add_of_nonneg_right hY).trans hbase)
  rcases lt_or_ge h (g ^ (1 / 4 : ℝ)) with hc2 | hc2
  · -- small cells: the weight is a small power of `g`
    refine (mul_le_mul_right ((hpre j K).1 hc) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hbase)
    have e1 : (3 : ℝ) ^ (-(j : ℝ) / 96) ≤ g ^ (1 / 384 : ℝ) := by
      rw [pre2]
      calc h ^ (1 / 96 : ℝ) ≤ (g ^ (1 / 4 : ℝ)) ^ (1 / 96 : ℝ) :=
          Real.rpow_le_rpow h0.le hc2.le (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hg.le]; norm_num
    calc (3 : ℝ) ^ (-(j : ℝ) / 96) * (Cp * tileEps g) ≤
          g ^ (1 / 384 : ℝ) * (Cp * g ^ (499 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg hCp.le (Real.rpow_nonneg hg.le _))
      _ = Cp * g ^ (499 / 1000 + 1 / 384 : ℝ) := by rw [Real.rpow_add hg]; ring
      _ ≤ √g := by rw [hsq]; exact s1
      _ ≤ _ := le_add_of_nonneg_right hY
  -- large cells: contraction
  have hx1 : 1 ≤ h / √g := by
    rw [one_le_div hsg, hsq]
    exact (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)).trans hc2
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hx1
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) hm.ne')
  rw [← pow_mul, le_div_iff₀ hsg] at hN1
  rw [← pow_mul, div_lt_iff₀ hsg] at hN2
  set n := m * N with hn
  have hgen : ∀ i ≤ n, √g ≤ ((3 : ℝ) ^ (j + i))⁻¹ := by
    intro i hi
    have : (3 : ℝ) ^ i * √g ≤ h := le_trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hsg.le) hN1
    rw [pow_add, mul_inv, ← hh, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith only [this]
  have hsP : g ^ (P / 16) ≤ √g := by
    rw [hsq]; exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
  set z := subCentre x r (3 ^ j) K with hz
  set l := r / 3 ^ j with hl
  have hl0 : 0 < l := by positivity
  have hcell : ∀ (i : ℕ) (K' : Fin 2 → Fin (3 ^ i)), ∃ K'', cell z l i K' = cell x r (j + i) K'' :=
    fun i K' => ((hB x r hr).2 j i).1 K K'
  have h3n : (3 : ℝ) ^ n ≤ g ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hg.le, ← hsq, ← one_div, le_div_iff₀ hsg]
    exact hN1.trans h1
  have eps0 : 0 < tileEps g := Real.rpow_pos_of_pos hg _
  -- the excess of the cell
  have hex : excess z l ρ k σ ≤ ENNReal.ofReal ((Cp + 1) * tileEps g) := by
    refine iSup₂_le fun i K' => ?_
    obtain ⟨K'', hK⟩ := hcell i K'
    rw [hK]
    rcases le_or_gt (g ^ (P / 16)) (((3 : ℝ) ^ (j + i))⁻¹) with hd | hd
    · refine (mul_le_mul_right ((hpre _ K'').1 hd) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (3 : ℝ) ^ (-(i : ℝ) / 96) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : (0 : ℝ) ≤ i := by positivity
        linarith only [this])
      calc _ ≤ 1 * (Cp * tileEps g) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg hCp.le (Real.rpow_nonneg hg.le _))
        _ ≤ _ := by linarith only [eps0]
    · have e : ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) =
          ENNReal.ofReal ((3 : ℝ) ^ ((j : ℝ) / 96)) *
          ENNReal.ofReal ((3 : ℝ) ^ (-((j + i : ℕ) : ℝ) / 96)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; ring
      rw [e, mul_assoc]
      refine (mul_le_mul_right ((hpre _ K'').2 hd) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : (3 : ℝ) ^ ((j : ℝ) / 96) ≤ g ^ (-(1 / 384) : ℝ) := by
        have : (3 : ℝ) ^ ((j : ℝ) / 96) = h ^ (-(1 / 96) : ℝ) := by
          rw [hh, ← three_rpow_neg]; congr 1; ring
        rw [this]
        calc h ^ (-(1 / 96) : ℝ) ≤ (g ^ (1 / 4 : ℝ)) ^ (-(1 / 96) : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hc2 (by norm_num)
          _ = _ := by rw [← Real.rpow_mul hg.le]; norm_num
      calc (3 : ℝ) ^ ((j : ℝ) / 96) * g ≤ g ^ (-(1 / 384) : ℝ) * g :=
            mul_le_mul_of_nonneg_right e2 hg.le
        _ = g ^ (1 - 1 / 384 : ℝ) := by
          rw [sub_eq_neg_add, Real.rpow_add hg, Real.rpow_one]
        _ ≤ tileEps g := s2
        _ ≤ _ := le_mul_of_one_le_left eps0.le (by linarith only [hCp])
  have hE : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 30) *
      (Cp * tileEps g) + Cc * (Cf * (√g + Y * (3 : ℝ) ^ ((j : ℝ) / 100)))) := by
    refine hcon z l hl0 ρ k σ (hco.mono (cell_subset hB hr j K)) hσ n _ _ (Dvd.intro N rfl)
      (by positivity) (by positivity) ?_ ?_ ?_
    · refine (mul_le_mul_right hex _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ s3)
      have e : (3 : ℝ) ^ ((n : ℝ) / 96) ≤ g ^ (-(1 / 192) : ℝ) := by
        calc (3 : ℝ) ^ ((n : ℝ) / 96) = ((3 : ℝ) ^ n) ^ (1 / 96 : ℝ) := by
              rw [← three_rpow]; congr 1; ring
          _ ≤ (g ^ (-(1 / 2) : ℝ)) ^ (1 / 96 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h3n (by norm_num)
          _ = _ := by rw [← Real.rpow_mul hg.le]; norm_num
      calc _ ≤ g ^ (-(1 / 192) : ℝ) * ((Cp + 1) * g ^ (499 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right e
              (mul_nonneg (add_nonneg hCp.le zero_le_one) (Real.rpow_nonneg hg.le _))
        _ = _ := by rw [sub_eq_neg_add, Real.rpow_add hg]; ring
    · intro i hi K'
      obtain ⟨K'', hK⟩ := hcell i K'
      rw [hK]
      refine (hflux _ K'' (hgen i hi)).mono ?_
      have e1 : (3 : ℝ) ^ (((j + i : ℕ) : ℝ) / 100) = (3 : ℝ) ^ ((j : ℝ) / 100) *
          (3 : ℝ) ^ ((i : ℝ) / 100) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      have e2 : (3 : ℝ) ^ ((i : ℝ) / 100) ≤ (3 : ℝ) ^ ((i : ℝ) / 96) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (0 : ℝ) ≤ i := by positivity
        linarith only [this]
      have e3 : 1 ≤ (3 : ℝ) ^ ((i : ℝ) / 96) := Real.one_le_rpow (by norm_num) (by positivity)
      rw [e1]
      calc Cf * (√g + Y * ((3 : ℝ) ^ ((j : ℝ) / 100) * (3 : ℝ) ^ ((i : ℝ) / 100))) ≤
            Cf * ((3 : ℝ) ^ ((i : ℝ) / 96) * √g +
              Y * ((3 : ℝ) ^ ((j : ℝ) / 100) * (3 : ℝ) ^ ((i : ℝ) / 96))) := by
            exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hsg.le e3)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hY)) hCf.le
        _ = _ := by ring
    · intro K'
      obtain ⟨K'', hK⟩ := hcell n K'
      rw [hK]
      exact (hpre _ K'').1 (hsP.trans (hgen n le_rfl))
  change ENNReal.ofReal _ * defect (openSquare z l) ρ k σ ≤ _
  refine (mul_le_mul_right hE _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have w1 : (3 : ℝ) ^ (-(j : ℝ) / 96) ≤ 1 := by
    rw [pre2]; exact Real.rpow_le_one h0.le h1 (by norm_num)
  have w2 : (3 : ℝ) ^ (-(j : ℝ) / 96) * (3 : ℝ) ^ ((j : ℝ) / 100) ≤ 1 := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have : (0 : ℝ) ≤ j := by positivity
    linarith only [this]
  have w3 : (3 : ℝ) ^ (-(n : ℝ) / 30) * (Cp * tileEps g) ≤ √g := by
    have e : (3 : ℝ) ^ (-(n : ℝ) / 30) ≤ (3 : ℝ) ^ ((m : ℝ) / 30) * g ^ (1 / 120 : ℝ) := by
      have a1 : ((3 : ℝ) ^ n)⁻¹ ≤ (3 : ℝ) ^ m * g ^ (1 / 4 : ℝ) := by
        have a2 : g ^ (1 / 4 : ℝ) < (3 : ℝ) ^ (m * (N + 1)) * √g := hc2.trans_lt hN2
        have a3 : √g = g ^ (1 / 4 : ℝ) * g ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hg, hsq]; norm_num
        have a4 : 0 < g ^ (1 / 4 : ℝ) := by positivity
        have a5 : (3 : ℝ) ^ (m * (N + 1)) = (3 : ℝ) ^ n * (3 : ℝ) ^ m := by
          rw [hn, ← pow_add]; congr 1
        rw [a3, a5] at a2
        rw [inv_le_iff_one_le_mul₀' (by positivity)]
        by_contra hneg
        have := mul_lt_mul_of_pos_right (not_le.1 hneg) a4
        linarith only [this, a2]
      calc (3 : ℝ) ^ (-(n : ℝ) / 30) = (((3 : ℝ) ^ n)⁻¹) ^ (1 / 30 : ℝ) := by
            rw [← three_rpow_neg]; congr 1; ring
        _ ≤ ((3 : ℝ) ^ m * g ^ (1 / 4 : ℝ)) ^ (1 / 30 : ℝ) :=
            Real.rpow_le_rpow (by positivity) a1 (by norm_num)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← three_rpow, ← Real.rpow_mul hg.le]
            congr 2 <;> ring
    calc _ ≤ (3 : ℝ) ^ ((m : ℝ) / 30) * g ^ (1 / 120 : ℝ) * (Cp * g ^ (499 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right e (mul_nonneg hCp.le (Real.rpow_nonneg hg.le _))
      _ = (3 : ℝ) ^ ((m : ℝ) / 30) * Cp * g ^ (499 / 1000 + 1 / 120 : ℝ) := by
          rw [Real.rpow_add hg]; ring
      _ ≤ _ := by rw [hsq]; exact s4
  have w4 : (3 : ℝ) ^ (-(j : ℝ) / 96) * √g ≤ √g := mul_le_of_le_one_left hsg.le w1
  have w5 := mul_le_mul_of_nonneg_left w2 hY
  have w0 : 0 < (3 : ℝ) ^ (-(j : ℝ) / 96) := by positivity
  calc _ = (3 : ℝ) ^ (-(j : ℝ) / 96) * ((3 : ℝ) ^ (-(n : ℝ) / 30) * (Cp * tileEps g)) +
        Cc * Cf * ((3 : ℝ) ^ (-(j : ℝ) / 96) * √g +
          Y * ((3 : ℝ) ^ (-(j : ℝ) / 96) * (3 : ℝ) ^ ((j : ℝ) / 100))) := by ring
    _ ≤ 1 * √g + Cc * Cf * (√g + Y * 1) :=
        add_le_add (mul_le_mul w1 w3 (mul_nonneg (by positivity) (mul_nonneg hCp.le eps0.le))
          zero_le_one) (mul_le_mul_of_nonneg_left (add_le_add w4 w5) (by positivity))
    _ ≤ _ := by linarith only [hY]

/-- **(12.1)** from Lemma 12.5, Steps 1 and 2, and l.MX.contraction. -/
theorem Excess.Goal.proof_of (hB : Bg.Cells.Stmt) (hgauge : Excess.LocalGauge.Stmt)
    (hflow : Excess.TileFlow.Stmt) (htiles : Excess.Tiles.Stmt) (hpre : Excess.Preliminary.Stmt)
    (hflux : Excess.Fluxes.Stmt) (hcon : Excess.Contraction.Stmt) : Excess.Goal.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨m, hm, δ, Cc, hδ, hCc, hcon⟩ := hcon
  obtain ⟨_, P₁, -, -, hflow⟩ := hflow μ Q hQ
  obtain ⟨C₁, P₂, hC₁, -, htiles⟩ := htiles μ Q hQ
  obtain ⟨Cp, hCp, hpre⟩ := hpre C₁ hC₁
  obtain ⟨P₃, -, hpre⟩ := hpre Q hQ0
  obtain ⟨Cf, P₄, hCf, -, hflux⟩ := hflux μ Q hQ C₁ hC₁
  refine ⟨1 + Cc * Cf, max 8 (max P₁ (max P₂ (max P₃ P₄))), by positivity,
    le_max_of_le_left (by norm_num), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP8, h1, h2, h3, h4⟩ := hP
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst h1
  obtain ⟨η₂, hη₂, htiles⟩ := htiles Cst P hCst h2
  obtain ⟨η₃, hη₃, hpre⟩ := hpre P h3
  obtain ⟨η₄, hη₄, hflux⟩ := hflux Cst P hCst h4
  obtain ⟨η₅, hη₅, hst⟩ := exists_eta_of_eventually ((eventually_goalSmall (Cp := Cp) hδ m P).and
    (eventually_const_mul_rpow_le_rpow 2
      (add_lt_add_of_le_of_lt le_rfl one_lt_two : P + 1 < P + 2))) hQ0
  refine ⟨min 1 (min η₁ (min η₂ (min η₃ (min η₄ η₅)))), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1', hη1, hη2, hη3, hη4, hη5⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith only [hr1]
  obtain ⟨hs, hs2⟩ := hst η ⟨hη0, hη5⟩ r
  have hσ := (hflow η ⟨hη0, hη1⟩ R hR hS r hr).1 r ⟨hr1, hr.2⟩
  have hσ' : runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have e1 := htiles η ⟨hη0, hη2⟩ R hR hS r hr x
  have e2 := hflux η ⟨hη0, hη4⟩ R hR hS r hr x
  refine (measure_mono (t := {b | ¬TileBounds μ C₁ Q η P r x b} ∪ _) fun b hb => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add e1 e2).trans ?_))
  · by_contra hneg
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_and] at hneg
    obtain ⟨ht, hf⟩ := hneg
    have hf := hf ht
    rw [mem_ofPred_eq] at hb
    refine absurd hb (not_lt.2 ?_)
    rcases eq_or_ne (residualNorm η r x b) ∞ with hY | hY
    · rw [hY, ENNReal.mul_top (by simp; positivity)]; simp
    set Y := (residualNorm η r x b).toReal with hYd
    have hY0 : 0 ≤ Y := ENNReal.toReal_nonneg
    have hYe : residualNorm η r x b = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hY).symm
    have := excess_le_of_bounds hB hm hCc hCp hCf hP8 hY0 hs hr0
      (hgauge η r b hη0 hr0 x r hr0).isCoeff hσ' hcon
      (hpre η ⟨hη0, hη3⟩ μ r hr1 hσ' x b ht) (fun j K hj => hf j K hj Y hY0 hYe.le)
    refine this.trans (le_of_eq ?_)
    rw [hYe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), mul_add]
  · have hg := coupling_pos hη0 hQ0 r
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hs2])

/-- **Proposition 4.11** from (12.1) and Proposition 4.10, §12.6. -/
theorem Excess.NextScale.proof_of (hgoal : Excess.Goal.Stmt) (hres : Residual.NextScale.Stmt) :
    Excess.NextScale.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨C₁, P₁, hC₁, hP₁, hgoal⟩ := hgoal μ Q hQ
  obtain ⟨C₂, c, P₂, hC₂, hc, -, hres⟩ := hres μ Q hQ
  refine ⟨max C₁ C₂, c, max P₁ P₂, lt_max_of_lt_left hC₁, hc, le_max_of_le_left hP₁,
    fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hgoal⟩ := hgoal Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hres⟩ := hres Cst P hCst ((le_max_right _ _).trans hP)
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually (eventually_le one_pos) hQ0
  have hP1 : 1 ≤ P := hP₁.trans ((le_max_left _ _).trans hP)
  refine ⟨min η₁ (min η₂ η₃), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x T hT
  simp only [le_min_iff] at hη
  have hg := coupling_pos hη0 hQ0 r
  have e1 := hgoal η ⟨hη0, hη.1⟩ R hR hS r hr x
  have e2 := hres η ⟨hη0, hη.2.1⟩ R hR hS r hr x T hT
  set g := coupling η Q r
  refine (measure_mono fun b hb => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add e1 e2).trans ?_))
  · by_contra hneg
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hneg
    rw [mem_ofPred_eq] at hb
    refine absurd hb (not_lt.2 (hneg.1.trans ?_))
    refine (add_le_add le_rfl (mul_le_mul_right hneg.2 _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₁ * √g + C₁ * (T * √g) = C₁ * (1 + T) * √g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by linarith only [hT])) (Real.sqrt_nonneg _)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : g ^ (3 * P) ≤ g ^ (P + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hg (hst η ⟨hη0, hη.2.2⟩ r) (by linarith only [hP1])
    have h4 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos (-(c * T ^ 2))).le
    linarith only [this, h4]

end PlanarDrift
