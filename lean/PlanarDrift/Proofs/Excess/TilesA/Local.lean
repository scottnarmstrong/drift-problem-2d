module

public import PlanarDrift.Proofs.Excess.TilesA.Glue
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Excess.Transfer
import PlanarDrift.Proofs.Bg.Basic.Square

/-! The deterministic part of `Excess.TileResidualProb`, §12.5: the bounds of `TileResidual`
for one drift, from the bounds of the residual and of its increments in the nine squares of side `r`
of `3□`. -/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift.TilesA

/-- From bounds at the points to the Hölder norm. -/
lemma holderNorm_le_of_points {α A B l : ℝ} (hα : 0 < α) (hl : 0 < l) (hB : 0 ≤ B) {z : Plane}
    {f : Plane → Plane} (h1 : ∀ x ∈ openSquare z l, ‖f x‖ ≤ A)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖f x - f y‖ ≤ B * ‖x - y‖ ^ α) :
    holderNorm α z l f ≤ ENNReal.ofReal (A + l ^ α * B) := by
  have hz : z ∈ openSquare z l := fun i => by simpa using hl
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 z hz)
  rw [ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul (by positivity)]
  unfold holderNorm
  gcongr
  · exact iSup₂_le fun x hx => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le,
      ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (h2 x hx y hy)

/-- The residual is of class `C¹`. -/
lemma contDiff_residual (hL : Excess.LocalGauge.Stmt) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (b : Drift) : ContDiff ℝ 1 (residual η b r) :=
  contDiff_iff_contDiffAt.2 fun p =>
    (hL η r b hη hr p 1 one_pos).contDiffOn.contDiffAt
      ((Norms.isOpen_openSquare p 1).mem_nhds fun i => by simp)

/-- An average of `r² ∇·e` over a square, from the increments of `e` between the centre and the
boundary, §12.5. -/
lemma abs_average_le {f F : Plane → ℝ} {V : Set Plane} (hV : MeasurableSet V) {r K : ℝ}
    (hf : |⨍ x in V, f x| ≤ K) (h : ∀ x ∈ V, r ^ 2 * f x = F x) :
    |⨍ x in V, F x| ≤ r ^ 2 * K := by
  have e : ⨍ x in V, F x = r ^ 2 * ⨍ x in V, f x := by
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun hV fun x hx => (h x hx).symm,
      integral_const_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  gcongr

/-- `d^{49/50} max(d, h)^{1/50}`, in units of `r`. -/
private noncomputable def wt (r h t : ℝ) : ℝ :=
  (max t 0 / r) ^ (49 / 50 : ℝ) * max (max t 0 / r) h ^ (1 / 50 : ℝ)

private lemma wt_props {r h : ℝ} (hr : 0 < r) :
    Monotone (wt r h) ∧ Continuous (wt r h) ∧ ∀ t, 0 ≤ wt r h t := by
  refine ⟨fun t t' ht => ?_, ?_, fun t => ?_⟩
  · unfold wt; gcongr
  · unfold wt
    exact ((by fun_prop : Continuous fun t : ℝ => max t 0 / r).rpow_const
      fun _ => Or.inr (by norm_num)).mul
      ((by fun_prop : Continuous fun t : ℝ => max (max t 0 / r) h).rpow_const
        fun _ => Or.inr (by norm_num))
  · unfold wt; positivity

/-- (12.30): the change of the unit from `r` to `s`. -/
private lemma wt_le {r h s d : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ d) (hds : d ≤ 6 * s)
    (hh : h * r ≤ s) : r / s * wt r h d ≤ 6 * (d / s) ^ (49 / 50 : ℝ) := by
  have h1 : max (d / r) h ≤ 6 * (s / r) := by
    refine max_le ?_ ?_
    · rw [← mul_div_assoc]; gcongr
    · have : h ≤ s / r := (le_div_iff₀ hr).2 hh
      have : 0 < s / r := by positivity
      linarith
  have h2 : (d / r) ^ (49 / 50 : ℝ) = (d / s) ^ (49 / 50 : ℝ) * (s / r) ^ (49 / 50 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  have h3 : (6 : ℝ) ^ (1 / 50 : ℝ) ≤ 6 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
      (by norm_num : (1 / 50 : ℝ) ≤ 1)
  have h4 : (s / r) ^ (49 / 50 : ℝ) * (s / r) ^ (1 / 50 : ℝ) = s / r := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  unfold wt
  rw [max_eq_left hd, h2]
  calc r / s * ((d / s) ^ (49 / 50 : ℝ) * (s / r) ^ (49 / 50 : ℝ) *
        max (d / r) h ^ (1 / 50 : ℝ))
      ≤ r / s * ((d / s) ^ (49 / 50 : ℝ) * (s / r) ^ (49 / 50 : ℝ) *
        (6 * (s / r)) ^ (1 / 50 : ℝ)) := by gcongr
    _ = r / s * ((s / r) ^ (49 / 50 : ℝ) * (s / r) ^ (1 / 50 : ℝ)) *
        (6 ^ (1 / 50 : ℝ) * (d / s) ^ (49 / 50 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ = 6 ^ (1 / 50 : ℝ) * (d / s) ^ (49 / 50 : ℝ) := by rw [h4]; field_simp
    _ ≤ _ := by gcongr

private lemma exists_third {t r : ℝ} (h : |t| < 3 * r / 2) :
    ∃ k : Fin 3, |t - ((k : ℕ) - 1) * r| ≤ r / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases le_total t (-(r / 2)) with h3 | h3
  · refine ⟨0, ?_⟩
    norm_num [abs_le]
    constructor <;> linarith
  rcases le_total t (r / 2) with h4 | h4
  · refine ⟨1, ?_⟩
    norm_num [abs_le]
    constructor <;> linarith
  · refine ⟨2, ?_⟩
    norm_num [abs_le]
    constructor <;> linarith

/-- The bounds of `TileResidual` for one drift. -/
theorem tileResidual_of (hL : Excess.LocalGauge.Stmt) (hD : Bg.DivergenceMean.Stmt)
    {η r g P : ℝ} {x : Plane} {b : Drift} (hη : 0 < η) (hr : 0 < r) (hg : 0 < g)
    (h1 : ∀ K : Fin 2 → Fin 3, ∀ y ∈ openSquare (subCentre x (3 * r) 3 K) r,
      r * ‖residual η b r y‖ ≤ tileEps g)
    (h2 : ∀ K : Fin 2 → Fin 3, ∀ y ∈ openSquare (subCentre x (3 * r) 3 K) r,
      ∀ y' ∈ openSquare (subCentre x (3 * r) 3 K) r,
      r * ‖residual η b r y - residual η b r y'‖ ≤ tileEps g * ((‖y - y'‖ / r) ^ (49 / 50 : ℝ) *
        max (‖y - y'‖ / r) (g ^ (P / 8)) ^ (1 / 50 : ℝ))) :
    TileResidual 5000 g P η r x b := by
  have hC1 := contDiff_residual hL hη hr b
  have hc := hC1.continuous
  set e := residual η b r with he
  set ε := tileEps g with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hg _
  obtain ⟨w1, w2, w3⟩ := wt_props (h := g ^ (P / 8)) hr
  have hinc := incr_of_nine (x := x) hr w1 w2 w3 (by positivity : 0 ≤ ε / r) hc
    fun K y hy z hz => by
      have := h2 K y hy z hz
      unfold wt
      rw [max_eq_left (norm_nonneg _), div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
      exact this
  -- (12.30)
  have key : ∀ (y : Plane) (s : ℝ), 0 < s → g ^ (P / 8) * r ≤ s →
      openSquare y (3 * s) ⊆ openSquare x (3 * r) → ∀ z ∈ openSquare y (3 * s),
      ∀ z' ∈ openSquare y (3 * s), r ^ 2 / s * ‖e z - e z'‖ ≤
        96 * ε * (‖z - z'‖ / s) ^ (49 / 50 : ℝ) := by
    intro y s hs hgs hsub z hz z' hz'
    have k1 := hinc z (hsub hz) z' (hsub hz')
    have k2 := wt_le hr hs (norm_nonneg (z - z'))
      (by linarith [Basic.norm_sub_le_two_mul_side hz hz']) hgs
    calc r ^ 2 / s * ‖e z - e z'‖
        ≤ r ^ 2 / s * (16 * (ε / r) * wt r (g ^ (P / 8)) ‖z - z'‖) := by gcongr
      _ = 16 * ε * (r / s * wt r (g ^ (P / 8)) ‖z - z'‖) := by field_simp
      _ ≤ 16 * ε * (6 * (‖z - z'‖ / s) ^ (49 / 50 : ℝ)) := by gcongr
      _ = _ := by ring
  have six : ∀ {d s : ℝ}, 0 < s → 0 ≤ d → d ≤ 2 * (3 * s) → ∀ a ∈ Icc (0 : ℝ) 1,
      (d / s) ^ a ≤ 6 := fun {d s} hs hd hds a ha => by
    have : d / s ≤ 6 := (div_le_iff₀ hs).2 (by linarith)
    calc (d / s) ^ a ≤ 6 ^ a := Real.rpow_le_rpow (by positivity) this ha.1
      _ ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.2
      _ = 6 := Real.rpow_one _
  have key2 : ∀ (y : Plane) (s : ℝ), 0 < s → g ^ (P / 8) * r ≤ s →
      openSquare y (3 * s) ⊆ openSquare x (3 * r) → ∀ z ∈ openSquare y (3 * s),
      ∀ z' ∈ openSquare y (3 * s), r ^ 2 / s * ‖e z - e z'‖ ≤ 576 * ε := by
    intro y s hs hgs hsub z hz z' hz'
    have := six hs (norm_nonneg _) (Basic.norm_sub_le_two_mul_side hz hz')
      (49 / 50) ⟨by norm_num, by norm_num⟩
    calc _ ≤ _ := key y s hs hgs hsub z hz z' hz'
      _ ≤ 96 * ε * 6 := by gcongr
      _ = _ := by ring
  refine ⟨fun y hy => ?_, fun y s hs hgs hsr hsub => ?_, fun y s hs hgs hsr hsub => ?_⟩
  · choose k hk using fun i => exists_third (t := y i - x i) (r := r) (by have := hy i; linarith)
    have hcl : IsClosed {y | r * ‖e y‖ ≤ ε} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (h1 k) hcl (FracNorms.mem_closure_openSquare hr fun i => ?_)
    have e1 : y i - subCentre x (3 * r) 3 k i = y i - x i - (((k i : ℕ) : ℝ) - 1) * r := by
      simp only [subCentre]; push_cast; ring
    rw [e1]
    exact hk i
  · have hy : y ∈ openSquare y (3 * s) := fun i => by simpa using hs
    have hn : ∀ v : Plane, ‖(r ^ 2 / s) • v‖ = r ^ 2 / s * ‖v‖ := fun v => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (holderNorm_le_of_points (A := 576 * ε) (B := 576 * ε / s ^ (9 / 10 : ℝ))
      (by norm_num) (by positivity) (by positivity) (fun z hz => ?_) fun z hz z' hz' => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [hn]
      exact key2 y s hs hgs hsub z hz y hy
    · rw [← smul_sub, hn, sub_sub_sub_cancel_right]
      refine (key y s hs hgs hsub z hz z' hz').trans ?_
      have k1 := six hs (norm_nonneg _) (Basic.norm_sub_le_two_mul_side hz hz') (2 / 25)
        ⟨by norm_num, by norm_num⟩
      have k2 : (‖z - z'‖ / s) ^ (49 / 50 : ℝ) =
          (‖z - z'‖ / s) ^ (9 / 10 : ℝ) * (‖z - z'‖ / s) ^ (2 / 25 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]; norm_num
      rw [k2]
      calc _ ≤ 96 * ε * ((‖z - z'‖ / s) ^ (9 / 10 : ℝ) * 6) := by gcongr
        _ = _ := by rw [Real.div_rpow (norm_nonneg _) hs.le]; ring
    · have k3 : (3 : ℝ) ^ (9 / 10 : ℝ) ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by norm_num : (9 / 10 : ℝ) ≤ 1)
      have hs9 : 0 < s ^ (9 / 10 : ℝ) := by positivity
      have k4 : (3 * s) ^ (9 / 10 : ℝ) * (576 * ε / s ^ (9 / 10 : ℝ)) =
          3 ^ (9 / 10 : ℝ) * (576 * ε) := by
        rw [Real.mul_rpow (by norm_num) hs.le]; field_simp
      rw [k4]
      nlinarith
  · have hy : y ∈ openSquare y (3 * s) := fun i => by simpa using hs
    have hG := hL η r b hη hr y s hs
    have hV := (Norms.isOpen_openSquare y s).measurableSet
    obtain ⟨d1, d2⟩ := hD e y (e y) s (576 * ε * s / r ^ 2) hC1 hs fun z hz => by
      have := key2 y s hs hgs hsub z (Basic.closure_subset_triple _ hs hz.1) y hy
      rw [le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hs] at this
      linarith
    have b1 := abs_average_le hV d1 hG.divergence_eq
    have b2 := abs_average_le hV d2 hG.curl_eq
    have e1 : r ^ 2 * (4 * (576 * ε * s / r ^ 2) / s) = 2304 * ε := by field_simp; ring
    rw [e1] at b1 b2
    linarith

end PlanarDrift.TilesA
