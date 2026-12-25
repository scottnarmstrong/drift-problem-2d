module

public import PlanarDrift.Statements.Sharp.Test
public import PlanarDrift.Statements.Sharp.Hoeffding
public import PlanarDrift.Statements.Residual.LocallyGood
import PlanarDrift.Proofs.Sharp.Basic
import PlanarDrift.Proofs.Sharp.Iterated.Power

/-! Target `Sharp.Test.GoodTiles`, §13.1: almost surely, for all large powers of two, the squares
`□_z` with `|z|_∞ ≤ m` are good and locally good. It uses `Residual.GoodProb` at the length
`s = r₀`, the count of the tiles, `Sharp.PowerSum` and the lemma of Borel and Cantelli. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PlanarDrift

namespace GoodTiles

open SharpBasic SharpIterated

/-- The number of tiles is at most `(4 L₀ + 3)² g^{-1/5}`. -/
private lemma card_tileBox_le {S : Scales} {L₀ : ℝ} (hL : 0 < L₀) (hlarge :
    Sharp.IsLarge S (1 / 100)) :
    ((tileBox (S.halfTiles L₀)).card : ℝ) ≤ (4 * L₀ + 3) ^ 2 * S.g ^ (-(1 / 5) : ℝ) := by
  have hg := hlarge.g_pos
  have hg1 : S.g ≤ 1 := hlarge.g_le.trans (by norm_num)
  have ha : 0 < S.g ^ (1 / 10 : ℝ) := by positivity
  have hh0 : 0 < S.h := (by positivity : 0 < S.g ^ (1 / 10 : ℝ) / 2).trans_le hlarge.le_h
  have hinv : 1 ≤ S.g ^ (-(1 / 10) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hdiv : L₀ / S.h ≤ 2 * L₀ * S.g ^ (-(1 / 10) : ℝ) := by
    rw [div_le_iff₀ hh0, Real.rpow_neg hg.le]
    calc L₀ = 2 * L₀ * (S.g ^ (1 / 10 : ℝ))⁻¹ * (S.g ^ (1 / 10 : ℝ) / 2) := by
          field_simp
      _ ≤ _ := by gcongr; exact hlarge.le_h
  have hm : (S.halfTiles L₀ : ℝ) ≤ L₀ / S.h + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hside : ((2 * S.halfTiles L₀ + 1 : ℕ) : ℝ) ≤ (4 * L₀ + 3) * S.g ^ (-(1 / 10) : ℝ) := by
    push_cast
    nlinarith [hm, hdiv, hinv]
  have hsq : S.g ^ (-(1 / 5) : ℝ) = (S.g ^ (-(1 / 10) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  rw [card_tileBox, hsq, ← mul_pow, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hside 2

/-- The bound `C C_* N² (P g_{r₀})^{1/2} log g_{r₀}⁻¹ ≤ δ`, for `A ≥ 2 C`. -/
private lemma threshold {S : Scales} {C : ℝ} (hC : 0 < C) (hA : 2 * C ≤ S.A) (hCst : 1 ≤ S.Cst)
    (hP : 0 ≤ S.P) (hlarge : Sharp.IsLarge S (1 / 100)) :
    C * S.Cst * S.N ^ 2 * √(S.P * coupling S.η S.Q S.r₀) *
      Real.log (coupling S.η S.Q S.r₀)⁻¹ ≤ S.δ := by
  have hg := hlarge.g_pos
  have hgle : S.g ≤ coupling S.η S.Q S.r₀ := hlarge.le_coupling
  have hcg : coupling S.η S.Q S.r₀ ≤ 2 * S.g := hlarge.coupling_le
  have hg100 : S.g ≤ 1 / 100 := hlarge.g_le
  have hgs : 0 < coupling S.η S.Q S.r₀ := hg.trans_le hgle
  have hsqrt : √(S.P * coupling S.η S.Q S.r₀) ≤ 2 * √(S.P * S.g) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← h4, ← Real.sqrt_mul (by norm_num)]
    have h5 := mul_le_mul_of_nonneg_left hcg hP
    have h6 := mul_nonneg hP hg.le
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog0 : 0 ≤ Real.log (coupling S.η S.Q S.r₀)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.2 ⟨hgs, by linarith⟩)
  have hlog : Real.log (coupling S.η S.Q S.r₀)⁻¹ ≤ Real.log S.g⁻¹ :=
    Real.log_le_log (inv_pos.2 hgs) (inv_anti₀ hg hgle)
  have hlogg : 0 ≤ Real.log S.g⁻¹ := hlog0.trans hlog
  have hCst0 : 0 ≤ S.Cst := zero_le_one.trans hCst
  calc _ ≤ C * S.Cst * S.N ^ 2 * (2 * √(S.P * S.g)) * Real.log S.g⁻¹ := by gcongr
    _ = (2 * C) * S.Cst * S.N ^ 2 * √(S.P * S.g) * Real.log S.g⁻¹ := by ring
    _ ≤ S.δ := by
      unfold Scales.δ
      gcongr

/-- The parameters of one length, for which `Residual.GoodProb` may be applied at `s = r₀`. -/
private lemma side_conditions {S : Scales} (hlarge : Sharp.IsLarge S (1 / 100)) :
    3 ≤ S.N ∧ (S.N : ℝ) ≤ (coupling S.η S.Q S.r₀)⁻¹ := by
  have hg := hlarge.g_pos
  have hg100 : S.g ≤ 1 / 100 := hlarge.g_le
  have hgs : 0 < coupling S.η S.Q S.r₀ := hg.trans_le hlarge.le_coupling
  refine ⟨le_trans (by norm_num) hlarge.le_N, ?_⟩
  have h1 : (S.N : ℝ) ≤ S.g ^ (-(1 / 100) : ℝ) := by linarith [hlarge.N_le]
  have h2 : S.g ^ (-(1 / 100) : ℝ) ≤ S.g ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by norm_num)
  have h3 : S.g ^ (-(1 / 2) : ℝ) ≤ (2 * S.g)⁻¹ := by
    rw [Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (by positivity) ?_
    rw [Real.le_sqrt (by positivity) hg.le]
    nlinarith
  exact (h1.trans (h2.trans h3)).trans (inv_anti₀ hgs hlarge.coupling_le)

end GoodTiles

open GoodTiles SharpBasic SharpIterated in
/-- §13.1, from `Sharp.Test.Numbers`, `Residual.GoodProb` and `Sharp.PowerSum`. -/
theorem Sharp.Test.GoodTiles.proof_of (hNum : Sharp.Test.Numbers.Stmt)
    (hGP : Residual.GoodProb.Stmt) (hPS : Sharp.PowerSum.Stmt) : Sharp.Test.GoodTiles.Stmt := by
  intro μ _ Q hμ
  obtain ⟨C, hC, hGP⟩ := hGP
  refine ⟨max 100 (2 * C), fun A hA => ?_⟩
  have hA100 : 100 ≤ A := (le_max_left _ _).trans hA
  have hAC : 2 * C ≤ A := (le_max_right _ _).trans hA
  obtain ⟨P₁, hNum⟩ := hNum μ Q hμ A hA100
  obtain ⟨P₂, hGP⟩ := hGP μ Q hμ
  refine ⟨max 2 (max P₁ P₂), fun Cst P hCst hP => ?_⟩
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hP₁ : P₁ ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hP
  have hP₂ : P₂ ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hP
  obtain ⟨η₁, hη₁, hNum⟩ := hNum Cst P hCst hP₁
  obtain ⟨η₂, hη₂, hGP⟩ := hGP Cst P hCst hP₂
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hI L₀ hL => ?_⟩
  have hη0 : 0 < η := hη.1
  have hlarge := hNum η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hI (1 / 100) (by norm_num)
  set S : ℝ → Scales := fun r => ⟨μ, ‹IsProbabilityMeasure μ›, Q, η, A, Cst, P, r⟩ with hS
  -- the exceptional set at the length `2^n`
  set E : ℕ → Set Drift := fun n => ⋃ z ∈ tileBox ((S (2 ^ n)).halfTiles L₀),
    ((S (2 ^ n)).good z)ᶜ ∪ {b | ¬IsLocallyGood μ Q η P (S (2 ^ n)).N (S (2 ^ n)).δ
      (S (2 ^ n)).r₀ ((S (2 ^ n)).r₀ • latticePoint z) b} with hE
  set a : ℝ := 9 * P / 10 - 1 / 5 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  set K : ℝ := (4 * L₀ + 3) ^ 2 * (2 * (2 : ℝ) ^ (9 * P / 10)) with hK
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hlarge
  have hbound : ∀ n, n₀ ≤ n → μ (E n) ≤ ENNReal.ofReal (K * coupling η Q (2 ^ n) ^ a) := by
    intro n hn
    have h := hn₀ n hn
    have hg : 0 < (S (2 ^ n)).g := h.g_pos
    have hr₀ : 1 ≤ (S (2 ^ n)).r₀ := h.one_le_r₀
    obtain ⟨hN3, hNg⟩ := side_conditions h
    have hthr := threshold (S := S (2 ^ n)) hC hAC hCst (by change 0 ≤ P; linarith) h
    have hgs : 0 < coupling η Q (S (2 ^ n)).r₀ := hg.trans_le h.le_coupling
    have hbad := hGP η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ (S (2 ^ n)).r₀ hr₀
      (hI _ hr₀) (S (2 ^ n)).r₀ ⟨hr₀, le_rfl⟩ (S (2 ^ n)).N (S (2 ^ n)).δ h.odd_N hN3 hNg hthr
    have hone : ∀ z : Fin 2 → ℤ, μ (((S (2 ^ n)).good z)ᶜ ∪ {b | ¬IsLocallyGood μ Q η P
        (S (2 ^ n)).N (S (2 ^ n)).δ (S (2 ^ n)).r₀ ((S (2 ^ n)).r₀ • latticePoint z) b}) ≤
        ENNReal.ofReal (2 * (2 * (S (2 ^ n)).g) ^ (9 * P / 10)) := by
      intro z
      obtain ⟨h1, h2⟩ := hbad ((S (2 ^ n)).r₀ • latticePoint z)
      have hmono : coupling η Q (S (2 ^ n)).r₀ ^ (9 * P / 10) ≤
          (2 * (S (2 ^ n)).g) ^ (9 * P / 10) :=
        Real.rpow_le_rpow hgs.le h.coupling_le (by linarith)
      rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans (add_le_add
        (h1.trans (ENNReal.ofReal_le_ofReal hmono))
        (h2.trans (ENNReal.ofReal_le_ofReal hmono)))
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => hone z).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard := card_tileBox_le hL h
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    change _ = K * (S (2 ^ n)).g ^ a
    rw [hK, ha, Real.mul_rpow zero_le_two hg.le, sub_eq_add_neg (9 * P / 10),
      Real.rpow_add hg]
    ring
  have hbc := ae_eventually_notMem_of_le ((hPS η Q a hη0 hμ.nondegenerate ha1).mul_left K)
    (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (coupling_two_pow_pos hη0
      hμ.nondegenerate n).le _)) (eventually_atTop.2 ⟨n₀, hbound⟩)
  filter_upwards [hbc] with b hb
  filter_upwards [hb] with n hnot z hz
  simp only [hE, mem_iUnion₂, not_exists, mem_union, not_or, mem_compl_iff, not_not,
    mem_ofPred_eq] at hnot
  exact hnot z hz

end PlanarDrift
