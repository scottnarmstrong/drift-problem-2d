module

public import PlanarDrift.Proofs.Sharp.Iterated.OmittedCount
public import PlanarDrift.Proofs.Sharp.Iterated.OmittedVariance
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Sharp.Hoeffding
public import PlanarDrift.Statements.Sharp.Iterated
import PlanarDrift.Proofs.Residual.LeadingA.Cells

/-! `Sharp.Omitted`, §13.2: the points near the boundaries of the blocks. There are at most `C
h⁻² N / n` omitted points `z` with terms of size at most `C h δ`, so that `N² ∑ b_z² ≤ C N³ δ² / n ≤
C g^{1+1/200}`. This number bounds the variance, and `Sharp.LocalSums` gives the almost sure
assertion. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace PlanarDrift

namespace Omitted

open LeadingLocal

/-- What is used of the parameters for one large length. -/
structure Facts (S : Scales) : Prop where
  g_pos : 0 < S.g
  h_pos : 0 < S.h
  n_pos : 0 < S.n
  hn_le : S.h * S.n ≤ 1
  r₀_ge : 1 ≤ S.r₀
  N_ge : 4 ≤ S.N
  δ_nonneg : 0 ≤ S.δ
  σ_mem : S.σ ∈ Icc (1 / 2 : ℝ) 2
  N_le : (S.N : ℝ) ≤ S.g ^ (-(1 / 1000) : ℝ)
  δ_le : S.δ ≤ S.g ^ (1 / 2 - 1 / 1000 : ℝ)
  le_n : S.g ^ (-(1 / 100) : ℝ) ≤ S.n

/-- `N² ∑ b_z² ≤ C g^{1+1/200}`, §13.2. -/
lemma sum_bounds_le {S : Scales} (F : Facts S) {ρ D : ℝ} :
    (2 * S.N + 1 : ℝ) ^ 2 * ((omitted S ρ).card * (S.h * D * S.δ) ^ 2) ≤
      36 * (2 * |ρ| + 5) ^ 2 * D ^ 2 * S.g ^ (1 + 1 / 200 : ℝ) := by
  have hg := F.g_pos
  have hh := F.h_pos
  have hδ := F.δ_nonneg
  have hn : (0 : ℝ) < S.n := by exact_mod_cast F.n_pos
  have hN : (4 : ℝ) ≤ S.N := by exact_mod_cast F.N_ge
  have h1 := card_omitted (S := S) (ρ := ρ) hh F.n_pos F.hn_le
  have h2 : (2 * S.N + 1 : ℝ) ^ 2 ≤ 9 * S.N ^ 2 := by nlinarith
  have h3 : (S.n : ℝ)⁻¹ ≤ S.g ^ (1 / 100 : ℝ) := by
    rw [inv_le_comm₀ hn (by positivity), ← Real.rpow_neg hg.le]
    exact F.le_n
  have h4 : (S.N : ℝ) ^ 3 * S.δ ^ 2 * (S.n : ℝ)⁻¹ ≤ S.g ^ (1 + 1 / 200 : ℝ) := by
    calc _ ≤ (S.g ^ (-(1 / 1000) : ℝ)) ^ 3 * (S.g ^ (1 / 2 - 1 / 1000 : ℝ)) ^ 2 *
          S.g ^ (1 / 100 : ℝ) := by
          have := F.N_le
          have := F.δ_le
          gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg.le,
            ← Real.rpow_mul hg.le, ← Real.rpow_add hg, ← Real.rpow_add hg]
          norm_num
  calc _ ≤ 9 * (S.N : ℝ) ^ 2 * ((2 * |ρ| + 5) ^ 2 * 4 * S.N / (S.h ^ 2 * S.n) *
        (S.h * D * S.δ) ^ 2) := by gcongr
    _ = 36 * (2 * |ρ| + 5) ^ 2 * D ^ 2 * ((S.N : ℝ) ^ 3 * S.δ ^ 2 * (S.n : ℝ)⁻¹) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- The parameters for large lengths. -/
lemma eventually_facts {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A Cst P η C : ℝ}
    (hA : 100 ≤ A) (hP : 0 < P)
    (h : ∀ ε K a : ℝ, 0 < ε → 0 < a → ∀ᶠ n : ℕ in atTop,
      Residual.IsRegular (Scales.family μ Q A Cst P η (2 ^ n)) C ε ∧
        K ≤ (Scales.family μ Q A Cst P η (2 ^ n)).g ^ (-a) ∧
        K * (Scales.family μ Q A Cst P η (2 ^ n)).N ≤
          (Scales.family μ Q A Cst P η (2 ^ n)).g ^ (-a) ∧
        K * (Scales.family μ Q A Cst P η (2 ^ n)).δ ≤
          (Scales.family μ Q A Cst P η (2 ^ n)).g ^ (1 / 2 - a)) :
    ∀ᶠ n : ℕ in atTop, Facts (Scales.family μ Q A Cst P η (2 ^ n)) := by
  have hg0 : Tendsto (fun n : ℕ => (Scales.family μ Q A Cst P η (2 ^ n)).g) atTop (𝓝 0) :=
    SharpIterated.tendsto_coupling η Q
  have hpow : Tendsto (fun n : ℕ => (Scales.family μ Q A Cst P η (2 ^ n)).g ^ (9 / 100 : ℝ))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow] using hg0.rpow_const (p := (9 / 100 : ℝ)) (Or.inr (by norm_num))
  have hε : 0 < min 1 (A * P / 4) := by positivity
  filter_upwards [h (min 1 (A * P / 4)) 1 (1 / 1000) hε (by norm_num),
    hpow.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n h h2
  obtain ⟨hr, -, hN, hδ⟩ := h
  set S := Scales.family μ Q A Cst P η (2 ^ n)
  have hg := hr.g_pos
  have hg1 : S.g ≤ 1 := hr.g_le.trans (min_le_left _ _)
  have hh : 0 < S.h := lt_of_lt_of_le (by positivity) hr.le_h
  have hn : S.g ^ (-(1 / 100) : ℝ) ≤ S.n := Nat.le_ceil _
  have hn' : (S.n : ℝ) ≤ S.g ^ (-(1 / 100) : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hε1 : 1 ≤ (min 1 (A * P / 4))⁻¹ := (one_le_inv₀ hε).2 (min_le_left _ _)
  have hN4 : (4 : ℝ) ≤ S.N := by
    have h3 : (A * P / 4)⁻¹ ≤ Real.log S.g⁻¹ :=
      (inv_anti₀ hε (min_le_right _ _)).trans hr.le_log
    have hAP : 0 < A * P := by positivity
    refine le_trans ?_ hr.le_N
    calc (4 : ℝ) = A * P * (A * P / 4)⁻¹ := by field_simp
      _ ≤ _ := by
        change _ ≤ A * P * Real.log S.g⁻¹
        gcongr
  refine ⟨hg, hh, ?_, ?_, hε1.trans hr.le_r₀, by exact_mod_cast hN4,
    hr.δ_pos.le, hr.σ_mem, by simpa using hN, by simpa using hδ, hn⟩
  · exact Nat.cast_pos.1 (lt_of_lt_of_le (by positivity : 0 < S.g ^ (-(1 / 100) : ℝ)) hn)
  · have h3 : S.g ^ (1 / 10 : ℝ) ≤ S.g ^ (9 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    have h4 : S.g ^ (1 / 10 : ℝ) * S.g ^ (-(1 / 100) : ℝ) = S.g ^ (9 / 100 : ℝ) := by
      rw [← Real.rpow_add hg]
      norm_num
    calc S.h * S.n ≤ S.g ^ (1 / 10 : ℝ) * (S.g ^ (-(1 / 100) : ℝ) + 1) := by
          have := hr.h_le
          gcongr
      _ ≤ 1 := by linarith

end Omitted

open SharpFrame SharpIterated LeadingLocal Omitted in
/-- §13.2. -/
theorem Sharp.Omitted.proof_of (hN : Sharp.Numbers.Stmt) (hF : Residual.LocalField.Stmt)
    (hL : Sharp.LocalSums.Stmt) : Sharp.Omitted.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, -, hN⟩ := hN μ Q hμ
  obtain ⟨C₁, hC₁, hF⟩ := hF
  obtain ⟨B, hB, hψ⟩ := exists_isCkTest_cell hω
  refine ⟨100, fun A hA => ?_⟩
  have hPpos : AtAllLengths μ Q A fun S => 0 < (S 1).P :=
    ⟨1, fun Cst P _ hP => ⟨1, one_pos, fun η _ _ => lt_of_lt_of_le one_pos hP⟩⟩
  refine atAll_mono (atAll_and (hN A hA) hPpos) ?_
  rintro Cst P η - hη - ⟨hN, hP⟩ φ ρ hφ hρ
  have hfacts := eventually_facts (μ := μ) (Cst := Cst) hA hP hN
  change (∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(Scales.family μ Q A Cst P η (2 ^ n)).testSum ω φ b -
        (Scales.family μ Q A Cst P η (2 ^ n)).mainSum ω φ ρ b| ≤
          ε * √(Scales.family μ Q A Cst P η (2 ^ n)).g) ∧
    (∀ᶠ n : ℕ in atTop, MemLp ((Scales.family μ Q A Cst P η (2 ^ n)).testSum ω φ) 2 μ ∧
      MemLp ((Scales.family μ Q A Cst P η (2 ^ n)).mainSum ω φ ρ) 2 μ) ∧
    Tendsto (fun n : ℕ => Var[fun b => (Scales.family μ Q A Cst P η (2 ^ n)).testSum ω φ b -
      (Scales.family μ Q A Cst P η (2 ^ n)).mainSum ω φ ρ b; μ] /
        (Scales.family μ Q A Cst P η (2 ^ n)).g) atTop (𝓝 0)
  set S := Scales.family μ Q A Cst P η with hS
  obtain ⟨m, hm⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.compact
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  set D := m * (C₁ * B)
  have hD : 0 ≤ D := by positivity
  -- the terms
  have hterm : ∀ n, Facts (S (2 ^ n)) → ∀ z,
      Measurable[Drift.sigma ((S (2 ^ n)).haloAt z)] (term (S (2 ^ n)) ω φ z) ∧
        ∀ b, |term (S (2 ^ n)) ω φ z b| ≤ (S (2 ^ n)).h * D * (S (2 ^ n)).δ := by
    intro n F z
    have h1 := (hF (S (2 ^ n)) z hη (by linarith [F.r₀_ge]) F.N_ge F.δ_nonneg F.σ_mem).2.2 _ B
      (hψ (EuclideanSpace.single 0 1) (by simp) z)
    refine ⟨h1.1.const_mul _, fun b => ?_⟩
    have h2 := h1.2.2 b
    have h3 := hm ((S (2 ^ n)).h • latticePoint z)
    have hh := F.h_pos
    rw [term, abs_mul, abs_mul, abs_of_pos hh]
    calc _ ≤ (S (2 ^ n)).h * m * (C₁ * (S (2 ^ n)).δ * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hh.le) h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hLp : ∀ n, Facts (S (2 ^ n)) → ∀ z, MemLp (fun b => term (S (2 ^ n)) ω φ z b -
      ∫ d, term (S (2 ^ n)) ω φ z d ∂μ) 2 μ := by
    intro n F z
    obtain ⟨h1, h2⟩ := hterm n F z
    exact (memLp_two (h1.mono (Drift.sigma_le (measurableSet_haloAt _ z)) le_rfl) h2).sub
      (memLp_const _)
  refine ⟨?_, ?_, ?_⟩
  · have h := hL μ Q A Cst P η hμ hη (fun n => omitted (S (2 ^ n)) ρ)
      (fun n => term (S (2 ^ n)) ω φ) (fun n _ => (S (2 ^ n)).h * D * (S (2 ^ n)).δ)
      (36 * (2 * |ρ| + 5) ^ 2 * D ^ 2) (1 / 200) (by norm_num)
      (hfacts.mono fun n F z _ => ⟨(hterm n F z).1, .of_forall (hterm n F z).2⟩)
      (hfacts.mono fun n F => by
        refine le_trans ?_ (sum_bounds_le F)
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have : (0 : ℝ) ≤ (S (2 ^ n)).N := by positivity
        linarith)
    filter_upwards [h] with b h ε hε
    filter_upwards [h ε hε, hfacts] with n h F
    rw [testSum_sub_mainSum F.h_pos F.n_pos hρ]
    exact h
  · filter_upwards [hfacts] with n F
    constructor
    · rw [funext (testSum_eq F.h_pos F.n_pos hρ)]
      exact memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun z _ => hLp n F z
    · rw [funext mainSum_eq]
      exact memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun z _ => hLp n F z
  · have hg0 : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝 0) := tendsto_coupling η Q
    have h1 : Tendsto (fun n : ℕ => 36 * (2 * |ρ| + 5) ^ 2 * D ^ 2 *
        (S (2 ^ n)).g ^ (1 / 200 : ℝ)) atTop (𝓝 0) := by
      have := (hg0.rpow_const (p := (1 / 200 : ℝ)) (Or.inr (by norm_num))).const_mul
        (36 * (2 * |ρ| + 5) ^ 2 * D ^ 2)
      simpa [Real.zero_rpow] using this
    refine squeeze_zero' ?_ ?_ h1
    · exact hfacts.mono fun n F => div_nonneg (variance_nonneg _ _) F.g_pos.le
    · filter_upwards [hfacts] with n F
      have hg := F.g_pos
      have hh := F.h_pos
      have hδ := F.δ_nonneg
      rw [div_le_iff₀ hg, funext (testSum_sub_mainSum F.h_pos F.n_pos hρ)]
      refine (variance_sum_le (S := S (2 ^ n)) hμ F.r₀_ge _ (by positivity)
        (fun z => (hterm n F z).1) fun z => (hterm n F z).2).trans
          ((sum_bounds_le F).trans_eq ?_)
      rw [mul_assoc _ (_ ^ (1 / 200 : ℝ)), ← Real.rpow_add_one hg.ne', add_comm (1 : ℝ)]

end PlanarDrift
