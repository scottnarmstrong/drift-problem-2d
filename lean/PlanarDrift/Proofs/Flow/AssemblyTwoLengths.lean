module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Statements.Flow.Coupling
public import PlanarDrift.Statements.Flow.Diffusivity
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The first half of the proof of Proposition 4.3 (§7.8): the propositions "Comparison", "Coupling"
and "Diffusivity" give the differences of `a² Q_K` and `ā_K` between two lengths, in units of the
shorter length `s`; and the arithmetic which turns them into the difference of `1/ĝ`. -/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PlanarDrift

/-! ### The class `Λ` -/

lemma logs_nonneg {C : ℕ} {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 0 ≤ logs C g := by
  have : 0 ≤ log g⁻¹ := log_nonneg ((one_le_inv₀ hg).2 hg1)
  unfold logs
  positivity

/-- `Λ g^p ≤ g^q` for `q < p`, if `g` is small. -/
lemma eventually_logs_mul_rpow_le (C : ℕ) {p q : ℝ} (h : q < p) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), logs C g * g ^ p ≤ g ^ q := by
  filter_upwards [eventually_log_pow_mul_rpow_le (C * 2 ^ C) C h, eventually_le_log_inv 1,
    eventually_pos] with g h1 h2 h3
  refine le_trans ?_ h1
  gcongr
  unfold logs
  rw [mul_assoc, ← mul_pow]
  gcongr
  linarith

/-- The same with a constant. -/
lemma eventually_const_logs_mul_rpow_le (B : ℝ) (C : ℕ) {p q : ℝ} (h : q < p) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), B * (logs C g * g ^ p) ≤ g ^ q := by
  have h1 : q < (p + q) / 2 := by linarith
  have h2 : (p + q) / 2 < p := by linarith
  filter_upwards [eventually_logs_mul_rpow_le C h2, eventually_const_mul_rpow_le_rpow |B| h1,
    eventually_pos, eventually_le one_pos] with g e1 e2 e3 e4
  have h0 := logs_nonneg (C := C) e3 e4
  calc B * (logs C g * g ^ p) ≤ |B| * (logs C g * g ^ p) := by gcongr; exact le_abs_self B
    _ ≤ |B| * g ^ ((p + q) / 2) := by gcongr
    _ ≤ _ := e2

/-! ### Two lengths, in units of `s` -/

/-- The values and differences of `q K = a² Q_K` and `d K = ā_K` in the range
`1 ≤ K ≤ 3 g^{-1/3}`. -/
@[expose] def TwoLengths (C : ℕ) (g σ : ℝ) (q d : ℝ → ℝ) (Z : ℝ) : Prop :=
  |Z| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 ∧
  ∀ K K' : ℝ, 1 ≤ K → K ≤ K' → K' ≤ 2 * K → K' ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    |q K - Z| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) + 2 * g ^ 3 ∧
    |q K' - q K +
        Z ^ 2 / (4 * π * σ ^ 2) * log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K) + 3 * g ^ 3 ∧
    |d K - σ| ≤
      logs C g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 2 * g ^ 2 ∧
    |d K' - d K| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 3 * g ^ 2

/-- The passage from the differences of `m` to those of `q`, if `q` is within `e` of `m`. -/
private lemma abs_sub_transfer {q q' m m' t e b c : ℝ} (h : |q - m| ≤ e) (h' : |q' - m'| ≤ e)
    (hm : |m' - m + t| ≤ b) (hc : b + 2 * e ≤ c) : |q' - q + t| ≤ c := by
  rw [abs_le] at *
  constructor <;> linarith only [h.1, h.2, h'.1, h'.2, hm.1, hm.2, hc]

theorem twoLengths_of (h1 : Flow.Comparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt) :
    ∃ (C : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∀ (ν : Measure Drift) [IsProbabilityMeasure ν]
      (Q a σ : ℝ), IsDriftLaw ν Q → 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 →
      IsAnchored ν a σ (g ^ (49 / 100 : ℝ)) (g ^ N) →
      ∃ Z, TwoLengths C g σ (fun K => a ^ 2 * runningStrength ν a K)
        (runningDiffusivity ν a) Z := by
  obtain ⟨L, N, g₁, hg₁, h1⟩ := h1
  obtain ⟨C₀, h2⟩ := h2
  obtain ⟨C₁, g₂, hg₂, h3⟩ := h3 L
  obtain ⟨C₂, g₃, hg₃, h4⟩ := h4 L
  refine ⟨max C₁ C₂, N, min 1 (min g₁ (min g₂ g₃)), by positivity,
    fun g hg ν _ Q a σ hν ha hσ hA => ?_⟩
  have hg0 : 0 < g := hg.1
  have g1 : g ≤ 1 := hg.2.trans (min_le_left _ _)
  have ga : g ≤ g₁ := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have gb : g ≤ g₂ := hg.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have gc : g ≤ g₃ := hg.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hl : 0 ≤ log g⁻¹ := log_nonneg ((one_le_inv₀ hg0).2 g1)
  have mono : ∀ C C' : ℕ, C ≤ C' → logs C g ≤ logs C' g := fun C C' h => by
    unfold logs
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    gcongr
    linarith
  have m1 := mono _ _ (le_max_left C₁ C₂)
  have m2 := mono _ _ (le_max_right C₁ C₂)
  obtain ⟨ℓ, A, hrange, h1⟩ := h1 g ⟨hg0, ga⟩
  obtain ⟨D, hD, h1⟩ := h1 ν Q a σ hν ha hσ hA
  have three := (hrange σ hσ 1 ⟨le_rfl, by
    have : 1 ≤ g ^ (-(1 / 3) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 g1 (by norm_num)
    linarith only [this]⟩).three_le
  have key : ∀ K K' : ℝ, 1 ≤ K → K ≤ K' → K' ≤ 2 * K → K' ≤ 3 * g ^ (-(1 / 3) : ℝ) →
      ∃ R R', IsTwoLengths L g σ K K' ℓ A R R' := fun K K' a1 a2 a3 a4 => by
    obtain ⟨R, hR⟩ := (h2 σ K ℓ hσ a1 three).1
    obtain ⟨R', hR'⟩ := (h2 σ K' ℓ hσ (a1.trans a2) three).1
    exact ⟨R, R', hrange σ hσ K ⟨a1, a2.trans a4⟩, hrange σ hσ K' ⟨a1.trans a2, a4⟩, a2, a3, hR,
      hR'⟩
  refine ⟨leadingStrength ν D, ?_, fun K K' a1 a2 a3 a4 => ?_⟩
  · obtain ⟨R, R', hRR⟩ := key 1 1 le_rfl le_rfl (by norm_num) (by
      have : 1 ≤ g ^ (-(1 / 3) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 g1 (by norm_num)
      linarith only [this])
    refine (h3 g σ 1 1 A ℓ R R' D ν Q gb hRR hν hD).1.trans ?_
    gcongr
  · obtain ⟨R, R', hRR⟩ := key K K' a1 a2 a3 a4
    obtain ⟨_, c1, c2⟩ := h3 g σ K K' A ℓ R R' D ν Q gb hRR hν hD
    obtain ⟨d1, d2⟩ := h4 g σ K K' A ℓ R R' D ν Q gc hRR hν hD
    obtain ⟨e1, e2⟩ := h1 K ⟨a1, a2.trans a4⟩ R hRR.free
    obtain ⟨f1, f2⟩ := h1 K' ⟨a1.trans a2, a4⟩ R' hRR.free'
    have g3 : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg0.le g1 (by norm_num)
    have n1 : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K := by positivity
    have n2 : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ +
      (g ^ (49 / 100 : ℝ)) ^ 5 * K := by positivity
    have n3 : 0 ≤ g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2 := by positivity
    have n4 : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 +
      (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2 := by positivity
    have c1' := c1.trans (add_le_add_left (mul_le_mul_of_nonneg_right m1 n1) _)
    have c2' := c2.trans (add_le_add_left (mul_le_mul_of_nonneg_right m1 n2) _)
    have d1' := d1.trans (add_le_add_left (mul_le_mul_of_nonneg_right m2 n3) _)
    have d2' := d2.trans (add_le_add_left (mul_le_mul_of_nonneg_right m2 n4) _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (abs_sub_le _ (modifiedStrength ν K R D) _).trans ((add_le_add e1 c1').trans_eq ?_)
      ring
    · exact abs_sub_transfer e1 f1 c2' (le_of_eq (by ring))
    · refine (abs_sub_le _ (modifiedDiffusivity ν σ K R D) _).trans
        ((add_le_add e2 d1').trans ?_)
      linarith only [g3]
    · rw [← add_zero (runningDiffusivity ν a K' - runningDiffusivity ν a K)]
      exact abs_sub_transfer e2 f2 ((congrArg abs (add_zero _)).trans_le d2')
        (by linarith only [g3])

/-! ### The difference of `1/ĝ` -/

/-- The error in the replacement of `Z₀²/σ²` by `(a² Q_K)²/ā_K²`, §7.8, in rescaled variables:
`δ` is `κ τ`. -/
lemma replace_leading {G δ a σ p p' z m l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000000)
    (hGδ : G ≤ δ) (hG : 0 < G) (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (p1 : 3 / 2 ≤ p) (p2 : p ≤ 101) (f1 : |p - z| ≤ δ)
    (hm : m = z ^ 2 / (4 * π * σ ^ 2)) (f2 : |p' - p + G * m * l| ≤ G * δ) (e3 : |a - σ| ≤ δ) :
    1 ≤ p' ∧ |a ^ 2 * z ^ 2 / σ ^ 2 - p * p'| ≤ 600000 * δ := by
  have hπ := Real.pi_gt_three
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨s1, s2⟩ := hσ
  have hσ0 : 0 < σ := by linarith only [s1]
  have hp0 : 0 < p := by linarith only [p1]
  have f1' := abs_le.1 f1
  have z1 : z ≤ 102 := by linarith only [f1'.1, p2, hδ1]
  have z0 : 0 ≤ z := by linarith only [f1'.2, p1, hδ1]
  have z2 : z ^ 2 ≤ 10404 := (pow_le_pow_left₀ z0 z1 2).trans_eq (by norm_num)
  have s3 : 1 / 4 ≤ σ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) s1 2)
  have hσ2 : 0 < σ ^ 2 := by positivity
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 3500 := by
    rw [hm, div_le_iff₀ (by positivity)]
    have : 3 * (1 / 4) ≤ π * σ ^ 2 := mul_le_mul hπ.le s3 (by norm_num) (by positivity)
    linarith only [this, z2]
  have h5 : G * m * l ≤ G * 3500 * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left m1 hG.le) hl1 hl (mul_nonneg hG.le (by norm_num))
  have h6 : 0 ≤ G * m * l := by positivity
  have h7 : G * δ ≤ G * 1 := mul_le_mul_of_nonneg_left (by linarith only [hδ1]) hG.le
  have f2' := abs_le.1 f2
  have g1 : |p' - p| ≤ 3501 * G :=
    abs_le.2 ⟨by linarith only [f2'.1, h5, h7], by linarith only [f2'.2, h6, h7, hG]⟩
  have p3 : 1 ≤ p' := by linarith only [(abs_le.1 g1).1, p1, hGδ, hδ1]
  refine ⟨p3, ?_⟩
  have c1 : |a ^ 2 / σ ^ 2 - 1| ≤ 16 * δ := by
    have e : a ^ 2 / σ ^ 2 - 1 = (a + σ) / σ ^ 2 * (a - σ) := by field_simp; ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ e3 (abs_nonneg _) (by norm_num)
    rw [abs_of_pos (by positivity), div_le_iff₀ hσ2]
    linarith only [a2, s2, s3]
  have c2 : |z ^ 2 - p ^ 2| ≤ 203 * δ := by
    have e : z ^ 2 - p ^ 2 = -(z + p) * (p - z) := by ring
    have hzp : 0 < z + p := add_pos_of_nonneg_of_pos z0 hp0
    rw [e, abs_mul, abs_neg, abs_of_pos hzp]
    exact mul_le_mul (by linarith only [z1, p2]) f1 (abs_nonneg _) (by norm_num)
  have c3 : |p ^ 2 - p * p'| ≤ 101 * (3501 * δ) := by
    have e : p ^ 2 - p * p' = p * -(p' - p) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos hp0]
    exact mul_le_mul p2 (g1.trans (mul_le_mul_of_nonneg_left hGδ (by norm_num)))
      (abs_nonneg _) (by norm_num)
  have c4 : |(a ^ 2 / σ ^ 2 - 1) * z ^ 2| ≤ 16 * δ * 10404 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul c1 z2 (sq_nonneg z) (by positivity)
  have e : a ^ 2 * z ^ 2 / σ ^ 2 - p * p' =
      (a ^ 2 / σ ^ 2 - 1) * z ^ 2 + (z ^ 2 - p ^ 2) + (p ^ 2 - p * p') := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add c4 c2) c3).trans ?_)
  linarith only [hδ]

/-- §7.8: `u = 4πa²/q` is `1/ĝ`. All errors are relative to the powers of `G`, which is of
the order of `ĝ`, and `τ` stands for `G^{1/10}`; `δ = κ τ` with a small number `κ`. -/
lemma inv_coupling_step {G τ δ a a' σ q q' Z l : ℝ} (hG : 0 < G) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : δ = τ / 1000000) (hGδ : G ≤ δ) (ha : a ∈ Icc (1 / 2 : ℝ) 2)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hq : q / (4 * π * a ^ 2) ∈ Icc (G / 2) (2 * G)) (e1 : |q - Z| ≤ G * δ)
    (e2 : |q' - q + Z ^ 2 / (4 * π * σ ^ 2) * l| ≤ G ^ 2 * δ) (e3 : |a - σ| ≤ δ)
    (e4 : |a' - a| ≤ G * δ) :
    |(q' / (4 * π * a' ^ 2))⁻¹ - (q / (4 * π * a ^ 2))⁻¹ - l| ≤ τ := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 1000000 := by rw [hδ]; linarith only [hτ1]
  obtain ⟨p, rfl⟩ : ∃ p, q = G * p := ⟨q / G, by field_simp⟩
  obtain ⟨p', rfl⟩ : ∃ p', q' = G * p' := ⟨q' / G, by field_simp⟩
  obtain ⟨z, rfl⟩ : ∃ z, Z = G * z := ⟨Z / G, by field_simp⟩
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have h4 : 0 < 4 * π * a ^ 2 := by positivity
  have a3 : 1 / 4 ≤ a ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ha.1 2)
  have a4 : a ^ 2 ≤ 4 := (pow_le_pow_left₀ a0.le ha.2 2).trans_eq (by norm_num)
  have hp1 : 1 / 2 * (4 * π * a ^ 2) ≤ p := by
    have := (le_div_iff₀ h4).1 hq.1
    exact le_of_mul_le_mul_left (le_of_eq_of_le (by ring) this) hG
  have hp2 : p ≤ 2 * (4 * π * a ^ 2) := by
    have := (div_le_iff₀ h4).1 hq.2
    exact le_of_mul_le_mul_left (this.trans_eq (by ring)) hG
  have h5 : 3 * (1 / 4) ≤ π * a ^ 2 := mul_le_mul hπ.le a3 (by norm_num) (by positivity)
  have h6 : π * a ^ 2 ≤ 3.15 * 4 := mul_le_mul hπ'.le a4 (by positivity) (by norm_num)
  have p1 : 3 / 2 ≤ p := by linarith only [h5, hp1]
  have p2 : p ≤ 101 := by linarith only [h6, hp2]
  have hp0 : 0 < p := by linarith only [p1]
  have f1 : |p - z| ≤ δ := by
    rw [← mul_sub, abs_mul, abs_of_pos hG] at e1
    exact le_of_mul_le_mul_left e1 hG
  obtain ⟨m, hm⟩ : ∃ m, m = z ^ 2 / (4 * π * σ ^ 2) := ⟨_, rfl⟩
  have f2 : |p' - p + G * m * l| ≤ G * δ := by
    have e : G * p' - G * p + (G * z) ^ 2 / (4 * π * σ ^ 2) * l = G * (p' - p + G * m * l) := by
      rw [hm]; ring
    rw [e, abs_mul, abs_of_pos hG] at e2
    exact le_of_mul_le_mul_left (e2.trans_eq (by ring)) hG
  obtain ⟨p3, b2⟩ := replace_leading hδ0 hδ1 hGδ hG ha hσ hl hl1 p1 p2 f1 hm f2 e3
  have hGδ1 : G * δ ≤ 1 / 4 := by
    exact (mul_le_mul (hGδ.trans hδ1) hδ1 hδ0.le (by norm_num)).trans (by norm_num)
  have e4' := abs_le.1 (e4.trans hGδ1)
  have a5 : 0 < a' := by linarith only [ha.1, e4'.1]
  have b1 : |a' ^ 2 - a ^ 2| ≤ 5 * (G * δ) := by
    have e : a' ^ 2 - a ^ 2 = (a' + a) * (a' - a) := by ring
    have haa : 0 < a' + a := add_pos a5 a0
    have haa' : a' + a ≤ 5 := by linarith only [ha.2, e4'.2]
    rw [e, abs_mul, abs_of_pos haa]
    exact mul_le_mul haa' e4 (abs_nonneg _) (by norm_num)
  have key : (G * p' / (4 * π * a' ^ 2))⁻¹ - (G * p / (4 * π * a ^ 2))⁻¹ - l =
      (4 * π * (a' ^ 2 - a ^ 2) * p - 4 * π * a ^ 2 * (p' - p + G * m * l) +
        l * G * (a ^ 2 * z ^ 2 / σ ^ 2 - p * p')) / (G * p * p') := by
    have : p ≠ 0 := hp0.ne'
    have : p' ≠ 0 := (zero_lt_one.trans_le p3).ne'
    have : σ ≠ 0 := (lt_of_lt_of_le (by norm_num) hσ.1).ne'
    have : a ≠ 0 := a0.ne'
    rw [hm]
    field_simp
    ring
  have hp3 : 0 < p' := zero_lt_one.trans_le p3
  have hden : 0 < G * p * p' := by positivity
  rw [key, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have t1 : |4 * π * (a' ^ 2 - a ^ 2) * p| ≤ 4 * 3.15 * (5 * (G * δ)) * 101 := by
    rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (mul_pos four_pos pi_pos)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hπ'.le (by norm_num)) b1
      (abs_nonneg _) (by norm_num)) p2 hp0.le
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_pos hG hδ0).le))
  have t2 : |4 * π * a ^ 2 * (p' - p + G * m * l)| ≤ 4 * (3.15 * 4) * (G * δ) := by
    rw [abs_mul, abs_of_pos h4]
    exact mul_le_mul (by linarith only [h6]) f2 (abs_nonneg _) (by norm_num)
  have t3 : |l * G * (a ^ 2 * z ^ 2 / σ ^ 2 - p * p')| ≤ 1 * G * (600000 * δ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hl hG.le)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hl1 hG.le) b2 (abs_nonneg _)
      (by rw [one_mul]; exact hG.le)
  have t4 := abs_add_le (4 * π * (a' ^ 2 - a ^ 2) * p - 4 * π * a ^ 2 * (p' - p + G * m * l))
    (l * G * (a ^ 2 * z ^ 2 / σ ^ 2 - p * p'))
  have t6 := abs_sub (4 * π * (a' ^ 2 - a ^ 2) * p) (4 * π * a ^ 2 * (p' - p + G * m * l))
  have t5 : τ * (G * (3 / 2 * 1)) ≤ τ * (G * p * p') := by
    rw [mul_assoc G p p']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul p1 p3 zero_le_one hp0.le) hG.le) hτ.le
  have t7 : G * δ = G * τ / 1000000 := by rw [hδ]; ring
  have t8 : 0 < G * τ := by positivity
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8]

end PlanarDrift
