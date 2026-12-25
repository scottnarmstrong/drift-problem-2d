module

public import PlanarDrift.Proofs.Residual.LeadingB.CellSums
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Sharp.TestLeading

/-! Section 13, Lemma 13.1, Step 3, §13.1: proof of `Sharp.Test.TrueLeading`. The field
`φ(h ·) p` is the sum of the fields `ω_z φ(h ·) p`, so Lemma 11.7 bounds the difference of the two
integrals by `C h⁻¹ g^{P/5}` in `L²(μ)`; then Chebyshev's inequality at the level `g`, and the
lemma of Borel and Cantelli. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

namespace TrueLeading

open LeadingB

variable {S : Scales} {M : ℝ} {ω : Plane → ℝ} {ψ : Plane → Plane}

/-- The two integrals differ by a finite sum of the differences of Lemma 11.7, §13.1. -/
lemma sub_eq_sum (hω : IsLatticeProfile ω) (T : TrueFacts S M) {s : Finset (Fin 2 → ℤ)} {B : ℝ}
    (hs : ∀ z ∉ s, cellFun S ω ψ z = fun _ => 0)
    (hc : ∀ z, IsCkTest 2 1 (openSquare (latticePoint z) 4) B (cellFun S ω ψ z)) (b : Drift) :
    S.leading ω b ψ - S.h * S.trueInt (fun y => ψ (S.h • y)) b =
      S.h * ∑ z ∈ s, (S.localInt z (cellFun S ω ψ z) b - S.trueInt (cellFun S ω ψ z) b) := by
  rw [leading_eq_sum hs, ← funext (sum_cellFun hω hs),
    T.trueInt_sum (fun z _ => (hc z).contDiff) (fun z _ => (hc z).compact),
    Finset.sum_sub_distrib, mul_sub]

/-- The difference is at most `C h⁻¹ g^{P/5}` in `L²(μ)`, §13.1. -/
lemma eLpNorm_sub_le (hω : IsLatticeProfile ω) {Kω : ℝ}
    (hKb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω) (T : TrueFacts S M)
    (hg : 0 < S.g) (hh : 0 < S.h) (hh1 : S.h ≤ 1)
    (hloc : ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (S.g ^ (S.P / 5) * B))
    {ρ B : ℝ} (hρ : 0 < ρ) (hψ : IsCkTest 4 1 (Metric.ball 0 ρ) B ψ) :
    eLpNorm (fun b : Drift => S.leading ω b ψ - S.h * S.trueInt (fun y => ψ (S.h • y)) b) 2 S.μ ≤
        ENNReal.ofReal ((2 * ρ + 3) ^ 2 * (4 * (Kω * B)) * (S.g ^ (S.P / 5) / S.h)) := by
  have hcell := isCkTest_cellFun hω hKb hψ hh.le one_pos hh1
  set s := near (S.h⁻¹ • (0 : Plane)) (ρ / S.h + 1) with hs
  have hs0 : ∀ z ∉ s, cellFun S ω ψ z = fun _ => 0 := fun z hz =>
    cellFun_eq_zero hω hh hψ.support hz
  simp only [sub_eq_sum hω T hs0 hcell]
  have hB : 0 ≤ 4 * (Kω * B) := IsCkTest.nonneg (hcell 0)
  have hG : 0 ≤ S.g ^ (S.P / 5) * (4 * (Kω * B)) := mul_nonneg (Real.rpow_nonneg hg.le _) hB
  have h1 : eLpNorm (fun b : Drift => ∑ z ∈ s,
      (S.localInt z (cellFun S ω ψ z) b - S.trueInt (cellFun S ω ψ z) b)) 2 S.μ ≤
        ENNReal.ofReal (s.card * (S.g ^ (S.P / 5) * (4 * (Kω * B)))) := by
    have e : (fun b : Drift => ∑ z ∈ s,
        (S.localInt z (cellFun S ω ψ z) b - S.trueInt (cellFun S ω ψ z) b)) =
        ∑ z ∈ s, fun b : Drift =>
          S.localInt z (cellFun S ω ψ z) b - S.trueInt (cellFun S ω ψ z) b := by
      ext b; simp
    rw [e]
    refine (eLpNorm_sum_le (by norm_num)).trans
      ((Finset.sum_le_sum fun z _ => hloc z _ _ (hcell z)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have h2 : (s.card : ℝ) ≤ ((2 * ρ + 3) / S.h) ^ 2 := by
    refine (card_near_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [show 2 * (ρ / S.h + 1) + 1 = (2 * ρ + 3 * S.h) / S.h by field_simp; ring]
    gcongr
    linarith
  calc _ = ‖S.h‖ₑ * eLpNorm (fun b : Drift => ∑ z ∈ s,
        (S.localInt z (cellFun S ω ψ z) b - S.trueInt (cellFun S ω ψ z) b)) 2 S.μ :=
        eLpNorm_const_smul S.h _ _ _
    _ ≤ ENNReal.ofReal S.h * ENNReal.ofReal (s.card * (S.g ^ (S.P / 5) * (4 * (Kω * B)))) := by
        rw [Real.enorm_of_nonneg hh.le]; gcongr
    _ = ENNReal.ofReal (S.h * (s.card * (S.g ^ (S.P / 5) * (4 * (Kω * B))))) :=
        (ENNReal.ofReal_mul hh.le).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ S.h * (((2 * ρ + 3) / S.h) ^ 2 * (S.g ^ (S.P / 5) * (4 * (Kω * B)))) := by gcongr
          _ = _ := by field_simp

/-- Chebyshev's inequality at the level `g`, §13.1. -/
lemma measure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {g h P D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 10 ≤ P)
    (hh : g ^ (1 / 10 : ℝ) / 2 ≤ h) (hD : 0 ≤ D)
    (hL : eLpNorm X 2 μ ≤ ENNReal.ofReal (D * (g ^ (P / 5) / h))) :
    μ {b | g ≤ |X b|} ≤ ENNReal.ofReal ((2 * D) ^ 2 * g ^ (9 / 5 : ℝ)) := by
  have ha : 0 < g ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hg _
  have h1 : D * (g ^ (P / 5) / h) ≤ g * (2 * D * g ^ (9 / 10 : ℝ)) := by
    have h2 : g ^ (P / 5) ≤ g * g ^ (9 / 10 : ℝ) * g ^ (1 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hg]
      calc _ ≤ g ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
        _ = _ := by norm_num; ring
    calc _ ≤ D * (g * g ^ (9 / 10 : ℝ) * g ^ (1 / 10 : ℝ) / (g ^ (1 / 10 : ℝ) / 2)) := by gcongr
      _ = _ := by field_simp
  have h3 := meas_ge_le_mul_pow_eLpNorm_enorm μ (p := 2) (f := X) (by norm_num) (by norm_num)
    (ε := ENNReal.ofReal g) (by simpa using hg) (by simp)
  have e : {b | g ≤ |X b|} = {b | ENNReal.ofReal g ≤ ‖X b‖ₑ} := by
    ext b
    rw [mem_ofPred_eq, mem_ofPred_eq, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [e]
  refine h3.trans ?_
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, ← mul_pow,
    ← ENNReal.ofReal_inv_of_pos hg]
  calc _ ≤ (ENNReal.ofReal g⁻¹ * ENNReal.ofReal (g * (2 * D * g ^ (9 / 10 : ℝ)))) ^ 2 := by
        gcongr; exact hL.trans (ENNReal.ofReal_le_ofReal h1)
    _ = ENNReal.ofReal ((2 * D * g ^ (9 / 10 : ℝ)) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hg.ne',
          ENNReal.ofReal_pow (by positivity)]
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg.le]; norm_num

end TrueLeading

open LeadingB SharpBasic SharpFrame SharpIterated TrueLeading in
/-- §13.1: almost surely the true residual may be replaced by the local ones. -/
theorem Sharp.Test.TrueLeading.proof_of (hpar : Residual.Params.Stmt)
    (hL : Residual.Local.Stmt) (hC : Model.Continuous.Stmt) (hR : Gauge.Residual.Stmt)
    (hP : Sharp.PowerSum.Stmt) :
    Sharp.Test.TrueLeading.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨Kω, hKω, hKb⟩ := exists_profile_bound hω
  obtain ⟨A₀, hL⟩ := hL μ Q hμ
  refine ⟨max 100 A₀, fun A hA => ?_⟩
  refine atAll_mono (atAll_of_standing (standing_and
    (standing_numbers Residual.SmallPower.proof hpar hμ le_rfl ((le_max_left _ _).trans hA))
    (hL A ((le_max_right _ _).trans hA)))) ?_
  rintro Cst P η - hη - hS φ hφ
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  obtain ⟨ρ, B, hρ, hB, hψ⟩ := exists_isCkTest hφ unitX
  set D : ℝ := (2 * ρ + 3) ^ 2 * (4 * (Kω * B)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have hbc : ∀ᵐ b ∂μ, ∀ᶠ n : ℕ in atTop, b ∉ {b : Drift | (S (2 ^ n)).g ≤
      |(S (2 ^ n)).leading ω b (fun x => φ x • unitX) -
        (S (2 ^ n)).h * (S (2 ^ n)).trueInt (fun y => φ ((S (2 ^ n)).h • y) • unitX) b|} := by
    refine ae_eventually_notMem_of_le ((hP η Q (9 / 5) hη hμ.nondegenerate
      (by norm_num)).mul_left ((2 * D) ^ 2))
      (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (hg n).le _)) ?_
    filter_upwards [hS] with n hn
    obtain ⟨N, hloc⟩ := hn
    have hr0 : 0 < (S (2 ^ n)).r₀ := by linarith [N.one_le_r₀]
    have hg1 := N.g_le_one le_rfl
    obtain ⟨M, T⟩ := exists_trueFacts hC hR N.eta_mem.1.le hr0 N.sigma
    have h2 := eLpNorm_sub_le hω hKb T (hg n) N.h_pos
      (N.h_le.trans (Real.rpow_le_one (hg n).le hg1 (by norm_num))) hloc hρ hψ
    exact measure_le (hg n) hg1 N.P_ge N.h_ge hD0 h2
  filter_upwards [hbc] with b hb ε hε
  filter_upwards [hb, (tendsto_coupling η Q).eventually_le_const (by positivity : 0 < ε ^ 2)]
    with n h1 h2
  have h3 : √(S (2 ^ n)).g ≤ ε := (Real.sqrt_le_left hε.le).2 h2
  rw [abs_sub_comm]
  refine (not_le.1 h1).le.trans ?_
  calc (S (2 ^ n)).g = √(S (2 ^ n)).g * √(S (2 ^ n)).g := (Real.mul_self_sqrt (hg n).le).symm
    _ ≤ _ := by gcongr

end PlanarDrift
