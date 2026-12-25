module

public import PlanarDrift.Proofs.Residual.Tests.GoodMeasurable
public import PlanarDrift.Proofs.Residual.Tests.HaloNorm
public import PlanarDrift.Proofs.Closing.Model1

/-! `Residual.GoodProb`, Lemma 11.4 (i), §11.2: union bound over the `N²` squares with clause
(R) for `q = 2P log g_s⁻¹` and clause (E), Proposition 4.9 for the order 4 with Markov's inequality,
and
Markov's inequality again for the conditional probability. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace ResidualTests

/-- The smallness of `g` which the proof uses; `B` is the exponent of p.moments. -/
def SmallG (P B g : ℝ) : Prop :=
  g ≤ Real.exp (-1) ∧ 4 * g ^ (P - 2) ≤ g ^ (19 * P / 20) ∧ 64 * g ^ (4 * P - B) ≤ g ^ (19 * P / 20)

theorem eventually_smallG {P B : ℝ} (hP : 40 < P) (hB : B < P) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), SmallG P B g :=
  (eventually_le (Real.exp_pos _)).and
    ((eventually_const_mul_rpow_le_rpow 4 (by linarith)).and
      (eventually_const_mul_rpow_le_rpow 64 (by linarith)))

/-- Markov's inequality for the fourth power. -/
theorem measure_half_lt_le {μ : Measure Drift} {A : Drift → ℝ≥0∞} (hA : Measurable A) {g P B : ℝ}
    (hg : 0 < g) (h : ∫⁻ b, A b ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (g ^ (-B))) :
    μ {b | ENNReal.ofReal (g ^ (-P) / 2) < A b} ≤ ENNReal.ofReal (16 * g ^ (4 * P - B)) := by
  have hT : 0 < g ^ (-P) / 2 := by positivity
  have h4 : 0 < (g ^ (-P) / 2) ^ (4 : ℝ) := by positivity
  have hsub : {b | ENNReal.ofReal (g ^ (-P) / 2) < A b} ⊆
      {b | ENNReal.ofReal ((g ^ (-P) / 2) ^ (4 : ℝ)) ≤ A b ^ (4 : ℝ)} := fun b hb => by
    rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos hT]
    exact ENNReal.rpow_le_rpow (le_of_lt hb) (by norm_num)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (hA.pow_const _).aemeasurable
    (by simpa using h4) ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos h4]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : (g ^ (-P)) ^ (4 : ℝ) = g ^ (-(4 * P)) := by
    rw [← Real.rpow_mul hg.le]; congr 1; ring
  have e2 : g ^ (4 * P - B) = g ^ (-B) * (g ^ (-(4 * P)))⁻¹ := by
    rw [← Real.rpow_neg hg.le, ← Real.rpow_add hg]; congr 1; ring
  rw [Real.div_rpow (by positivity) (by norm_num), e1, e2]
  have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  rw [this]
  field_simp

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η Cst P B s δ CH : ℝ} {N : ℕ}

omit [IsProbabilityMeasure μ] in
/-- The two conditions of `𝒢(□)` on the residual and the excess, for one realization. -/
theorem halo_conditions (hη : 0 < η) (hs : 0 < s) (hN : 1 ≤ N) (hg : 0 < coupling η Q s)
    (hL : 1 ≤ Real.log (coupling η Q s)⁻¹) (hCst : 1 ≤ Cst) (hP : 1 ≤ P) (hCH : 0 < CH)
    (hR : Gauge.Residual.Stmt) (hH : ∀ (N : ℕ) (s : ℝ) (x : Plane) (e : Plane → Plane), 1 ≤ N →
      0 < s → ContinuousOn e (halo N s x) →
      ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) e ≤ ENNReal.ofReal (CH * N ^ 2) *
        ⨆ K : Fin 2 → Fin N, holderNorm (99 / 100) (subCentre x (N * s) N K) s fun y => s • e y)
    (hδ : (2 * CH + 1) * Cst * N ^ 2 * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹ ≤ δ)
    (x : Plane) (b : Drift)
    (h1 : ∀ K : Fin 2 → Fin N, residualNorm η s (subCentre x (N * s) N K) b ≤
      ENNReal.ofReal (Cst * √(2 * P * Real.log (coupling η Q s)⁻¹ * coupling η Q s)))
    (h2 : ∀ K : Fin 2 → Fin N, gaugeExcess μ η s (subCentre x (N * s) N K) s b ≤
      ENNReal.ofReal (Cst * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹)) :
    ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) (residual η b s) ≤
        ENNReal.ofReal δ ∧
      ∀ K : Fin 2 → Fin N, gaugeExcess μ η s (subCentre x (N * s) N K) s b ≤
        ENNReal.ofReal δ := by
  set g := coupling η Q s
  set L := Real.log g⁻¹
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have hW : 0 ≤ Cst * √(P * g) * L := by positivity
  constructor
  · obtain ⟨C', h'⟩ := hR (η * s)
    have hcont := (h' η s b hη.le hs le_rfl b.measurable_coe b.norm_value_le).1.continuous
    refine (hH N s x _ hN hs hcont.continuousOn).trans ((mul_le_mul_right (iSup_le h1) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδ)
    have e1 : √(2 * P * L * g) ≤ 2 * √(P * g) * L := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (2 * √(P * g) * L) ^ 2 = 4 * (P * g) * L ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [this]
      have h3 : L ≤ L ^ 2 := by nlinarith
      have h4 : 0 ≤ P * g := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h4, mul_nonneg h4 (sq_nonneg L)]
    calc _ ≤ CH * N ^ 2 * (Cst * (2 * √(P * g) * L)) := by gcongr
      _ = 2 * CH * N ^ 2 * (Cst * √(P * g) * L) := by ring
      _ ≤ (2 * CH + 1) * N ^ 2 * (Cst * √(P * g) * L) := by gcongr; linarith
      _ = _ := by ring
  · refine fun K => (h2 K).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hδ))
    calc _ = 1 * (Cst * √(P * g) * L) := (one_mul _).symm
      _ ≤ ((2 * CH + 1) * N ^ 2) * (Cst * √(P * g) * L) := by
        gcongr; nlinarith
      _ = _ := by ring

/-- `𝒢(□)` fails with probability at most `g_s^{19P/20}`, §11.2. -/
theorem measure_compl_goodHalo_le (hη : 0 < η) (hs : 0 < s) (hN : 1 ≤ N)
    (hg : 0 < coupling η Q s) (hsm : SmallG P B (coupling η Q s)) (hCst : 1 ≤ Cst) (hP : 1 ≤ P)
    (hCH : 0 < CH) (hC : Model.Continuous.Stmt) (hD : Gauge.Density.Stmt)
    (hR : Gauge.Residual.Stmt) (hH : ∀ (N : ℕ) (s : ℝ) (x : Plane) (e : Plane → Plane), 1 ≤ N →
      0 < s → ContinuousOn e (halo N s x) →
      ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) e ≤ ENNReal.ofReal (CH * N ^ 2) *
        ⨆ K : Fin 2 → Fin N, holderNorm (99 / 100) (subCentre x (N * s) N K) s fun y => s • e y)
    (hI : InductionAt μ Q η Cst P s) (hNg : N ≤ (coupling η Q s)⁻¹)
    (hδ : (2 * CH + 1) * Cst * N ^ 2 * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹ ≤ δ)
    (hM : ∀ y : Plane, ∫⁻ b : Drift, (ENNReal.ofReal (density η b s y ^ (4 : ℝ)) +
      ENNReal.ofReal (density η b s y ^ (-4 : ℝ))) ∂μ ≤ ENNReal.ofReal (coupling η Q s ^ (-B)))
    (x : Plane) :
    μ (goodHalo μ Q η P N δ s x)ᶜ ≤ ENNReal.ofReal (coupling η Q s ^ (19 * P / 20)) := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = coupling η Q s := ⟨_, rfl⟩
  have hL : 1 ≤ Real.log (coupling η Q s)⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_log hg hsm.1
    rw [Real.log_exp] at this
    linarith
  have hl : 0 < N * s := by positivity
  have c := (hC η s hη.le hs).1
  have hpos : ∀ q : Drift × Plane, 0 < density η q.1 s q.2 := fun q => by
    obtain ⟨C', hC', h'⟩ := hD (η * s)
    exact (inv_pos.2 (by linarith)).trans_le ((h' η s q.1 hη.le hs le_rfl q.1.measurable_coe
      q.1.norm_value_le).2.1 q.2).1
  have c' : Continuous fun q : Drift × Plane => (density η q.1 s q.2)⁻¹ :=
    c.inv₀ fun q => (hpos q).ne'
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have m1 : ∫⁻ b : Drift, avgNorm 4 x (N * s) (density η b s) ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (coupling η Q s ^ (-B)) := by
    rw [h4]
    refine lintegral_avgNorm_rpow_le (f := fun (b : Drift) y => density η b s y) (by norm_num) hl
      x c fun y => (lintegral_mono fun b => ?_).trans (hM y)
    rw [Real.enorm_of_nonneg (hpos (b, y)).le, ENNReal.ofReal_rpow_of_pos (hpos (b, y))]
    exact le_self_add
  have m2 : ∫⁻ b : Drift, avgNorm 4 x (N * s) (fun y => (density η b s y)⁻¹) ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (coupling η Q s ^ (-B)) := by
    rw [h4]
    refine lintegral_avgNorm_rpow_le (f := fun (b : Drift) y => (density η b s y)⁻¹) (by norm_num)
      hl x c' fun y => (lintegral_mono fun b => ?_).trans (hM y)
    have h0 := hpos (b, y)
    rw [Real.enorm_of_nonneg (inv_pos.2 h0).le, ENNReal.ofReal_rpow_of_pos (inv_pos.2 h0),
      Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    exact le_add_self
  have p1 := measure_half_lt_le (P := P) (measurable_avgNorm_four hl x c.measurable) hg m1
  have p2 := measure_half_lt_le (P := P) (measurable_avgNorm_four hl x c'.measurable) hg m2
  have r1 := fun K : Fin 2 → Fin N => hI.residual_tail (subCentre x (N * s) N K)
    (2 * P * Real.log (coupling η Q s)⁻¹) (by nlinarith) le_rfl
  have r2 := fun K : Fin 2 → Fin N => hI.excess_tail (subCentre x (N * s) N K)
  have hsub : (goodHalo μ Q η P N δ s x)ᶜ ⊆
      ((⋃ K : Fin 2 → Fin N, {b | ENNReal.ofReal (Cst * √(2 * P * Real.log (coupling η Q s)⁻¹ *
          coupling η Q s)) < residualNorm η s (subCentre x (N * s) N K) b}) ∪
        ⋃ K : Fin 2 → Fin N, {b | ENNReal.ofReal (Cst * √(P * coupling η Q s) *
          Real.log (coupling η Q s)⁻¹) < gaugeExcess μ η s (subCentre x (N * s) N K) s b}) ∪
      ({b : Drift | ENNReal.ofReal (coupling η Q s ^ (-P) / 2) <
          avgNorm 4 x (N * s) (density η b s)} ∪
        {b : Drift | ENNReal.ofReal (coupling η Q s ^ (-P) / 2) <
          avgNorm 4 x (N * s) (fun y => (density η b s y)⁻¹)}) := by
    intro b hb
    by_contra hc
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hc
    obtain ⟨e1, e2⟩ := halo_conditions hη hs hN hg hL hCst hP hCH hR hH hδ x b a1 a2
    refine hb ⟨e1, e2, (add_le_add a3 a4).trans ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hcard : (Fintype.card (Fin 2 → Fin N) : ℝ≥0∞) = ENNReal.ofReal (N ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    norm_cast
  have s1 : μ (⋃ K : Fin 2 → Fin N, {b | ENNReal.ofReal (Cst * √(2 * P *
      Real.log (coupling η Q s)⁻¹ * coupling η Q s)) <
        residualNorm η s (subCentre x (N * s) N K) b}) ≤ ENNReal.ofReal (g ^ (P - 2)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun K _ => r1 K).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(2 * P * Real.log (coupling η Q s)⁻¹)) = g ^ (2 * P) := by
      rw [Real.rpow_def_of_pos (hgdef ▸ hg), Real.log_inv, hgdef]; congr 1; ring
    have hg1 : g ≤ 1 := by rw [hgdef]; exact hsm.1.trans (by simp)
    rw [← hgdef] at hNg hg
    calc _ ≤ g⁻¹ ^ 2 * g ^ P := by
          rw [e1]
          gcongr ?_ ^ 2 * ?_
          exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
      _ = g ^ (P - 2) := by
          rw [Real.rpow_sub hg, Real.rpow_two]; field_simp
  have s2 : μ (⋃ K : Fin 2 → Fin N, {b | ENNReal.ofReal (Cst * √(P * coupling η Q s) *
      Real.log (coupling η Q s)⁻¹) < gaugeExcess μ η s (subCentre x (N * s) N K) s b}) ≤
        ENNReal.ofReal (g ^ (P - 2)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun K _ => r2 K).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hgdef] at hNg hg ⊢
    calc _ ≤ g⁻¹ ^ 2 * g ^ P := by gcongr
      _ = g ^ (P - 2) := by
          rw [Real.rpow_sub hg, Real.rpow_two]; field_simp
  rw [← hgdef] at p1 p2 s1 s2 hsub hsm hg ⊢
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (measure_union_le _ _) (measure_union_le _ _)).trans ?_))
  refine (add_le_add (add_le_add s1 s2) (add_le_add p1 p2)).trans ?_
  have q1 : 0 ≤ g ^ (P - 2) := by positivity
  have q2 : 0 ≤ g ^ (4 * P - B) := by positivity
  rw [← ENNReal.ofReal_add q1 q1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [hsm.2.1, hsm.2.2]

/-- Markov's inequality for the conditional probability, §11.2. -/
theorem measure_not_locallyGood_le {x : Plane} (hm : MeasurableSet (goodHalo μ Q η P N δ s x))
    {p : ℝ} (hg : 0 < coupling η Q s)
    (h : μ (goodHalo μ Q η P N δ s x)ᶜ ≤ ENNReal.ofReal p) :
    μ {b | ¬IsLocallyGood μ Q η P N δ s x b} ≤ ENNReal.ofReal (p / coupling η Q s ^ 2) := by
  have hU := (isOpen_halo N s x).measurableSet
  have hg2 : 0 < coupling η Q s ^ 2 := by positivity
  have h1 := (Residual.LocalMean.proof ℝ μ (halo N s x) _ hU hm.compl).2.2.2.2
  have hκ : Measurable fun b => Drift.condLaw μ (halo N s x) (Drift.cut (halo N s x) b)
      (goodHalo μ Q η P N δ s x)ᶜ :=
    (Kernel.measurable_coe _ hm.compl).comp (Drift.continuous_cut hU).measurable
  have hsub : {b | ¬IsLocallyGood μ Q η P N δ s x b} ⊆
      {b | ENNReal.ofReal (coupling η Q s ^ 2) ≤ Drift.condLaw μ (halo N s x)
        (Drift.cut (halo N s x) b) (goodHalo μ Q η P N δ s x)ᶜ} := by
    intro b hb
    by_contra hc
    refine hb ?_
    rw [mem_ofPred_eq, not_le] at hc
    have hc' := hc.le
    have e := prob_add_prob_compl (μ := Drift.condLaw μ (halo N s x)
      (Drift.cut (halo N s x) b)) hm
    unfold IsLocallyGood
    rw [ENNReal.ofReal_sub _ hg2.le, ENNReal.ofReal_one, ← e]
    exact tsub_le_iff_right.2 (by gcongr)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hκ.aemeasurable
    (by simpa using hg.ne') ENNReal.ofReal_ne_top).trans ?_)
  rw [h1, ENNReal.ofReal_div_of_pos hg2]
  exact ENNReal.div_le_div_right h _

end ResidualTests

open ResidualTests

theorem Residual.GoodProb.proof_of (hN : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) (hM : Density.Moments.Stmt) : Residual.GoodProb.Stmt := by
  obtain ⟨CH, hCH, hH⟩ := Residual.HaloNorm.proof
  refine ⟨2 * CH + 1, by positivity, fun μ _ Q hμ => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨B, P₁, hB, hM⟩ := hM μ Q hμ 4 (by norm_num)
  refine ⟨max P₁ (max 41 (B + 1)), fun Cst P hCst hP => ?_⟩
  have hP41 : 41 ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hP
  have hPB : B + 1 ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hP
  obtain ⟨η₁, hη₁, hM⟩ := hM Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hs⟩ := exists_eta_of_eventually
    (eventually_smallG (P := P) (B := B) (by linarith) (by linarith)) hQ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη R hR1 hI s hsR N δ _ hN3 hNg hδ x => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hsR.1
  have hg := coupling_pos hη.1 hQ s
  have hsm := hs η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ s
  have hg1 : coupling η Q s ≤ 1 := hsm.1.trans (by simp)
  have key := measure_compl_goodHalo_le (δ := δ) hη.1 hs0 (by omega) hg hsm hCst (by linarith) hCH
    hC Gauge.Density.proof Gauge.Residual.proof hH (hI s hsR) hNg hδ
    (fun y => (lintegral_mono fun b => by
      exact (le_self_add.trans le_self_add)).trans (hM η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR1
        hI s ⟨hsR.1, by linarith [hsR.2]⟩ y x)) x
  refine ⟨key.trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith))), ?_⟩
  refine (measure_not_locallyGood_le (measurableSet_goodHalo hN hC μ Q P δ N x hη.1 hs0) hg
    key).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.rpow_two, ← Real.rpow_sub hg]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)

end PlanarDrift
