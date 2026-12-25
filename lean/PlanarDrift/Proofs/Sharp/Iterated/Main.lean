module

public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Statements.Bg.RiemannSum
public import PlanarDrift.Statements.Sharp.Iterated

/-! Lemma 13.2, §13.2: the assembly of `Sharp.Iterated` from the upper bound for all `φ`, the
lower bound for `φ` which vanish near the origin, and the density of these functions, §13.2. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

namespace SharpIterated

private lemma integrable_sq {f : Plane → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable fun x => f x ^ 2 := by
  have h := (hc.mul hc).integrable_of_hasCompactSupport (μ := volume) (hs.mul_right (f' := f))
  exact h.congr (.of_forall fun x => (sq (f x)).symm)

/-- The triangle inequality in `L²` for test functions. -/
lemma sqrt_integral_le {φ ψ : Plane → ℝ} (hφ : IsTest univ φ) (hψ : IsTest univ ψ) :
    √(∫ x, φ x ^ 2) ≤ √(∫ x, ψ x ^ 2) + √(∫ x, (φ x - ψ x) ^ 2) := by
  have hc := hφ.contDiff.continuous
  have hc' := hψ.contDiff.continuous
  have i1 : Integrable fun x => ψ x ^ 2 := integrable_sq hc' hψ.compact
  have hd : HasCompactSupport fun x => φ x - ψ x := hφ.compact.sub hψ.compact
  have i2 : Integrable fun x => (φ x - ψ x) ^ 2 := integrable_sq (hc.sub hc') hd
  have i3 : Integrable fun x => ψ x * (φ x - ψ x) :=
    (hc'.mul (hc.sub hc')).integrable_of_hasCompactSupport hψ.compact.mul_right
  set a := ∫ x, ψ x ^ 2
  set d := ∫ x, (φ x - ψ x) ^ 2
  set m := ∫ x, ψ x * (φ x - ψ x)
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hd0 : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∀ t : ℝ, 0 ≤ a * (t * t) + 2 * m * t + d := fun t => by
    have h2 : 0 ≤ ∫ x, (t * ψ x + (φ x - ψ x)) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e : (fun x => (t * ψ x + (φ x - ψ x)) ^ 2) = fun x =>
        t ^ 2 * ψ x ^ 2 + 2 * t * (ψ x * (φ x - ψ x)) + (φ x - ψ x) ^ 2 := by
      funext x; ring
    have j1 : Integrable fun x => t ^ 2 * ψ x ^ 2 := i1.const_mul _
    have j3 : Integrable fun x => 2 * t * (ψ x * (φ x - ψ x)) := i3.const_mul _
    have j : Integrable fun x => t ^ 2 * ψ x ^ 2 + 2 * t * (ψ x * (φ x - ψ x)) := j1.add j3
    rw [e, integral_add j i2, integral_add j1 j3, integral_const_mul, integral_const_mul] at h2
    linarith
  have h3 := discrim_le_zero h1
  rw [discrim] at h3
  have h4 : m ≤ √a * √d := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have e : ∫ x, φ x ^ 2 = a + 2 * m + d := by
    have e1 : (fun x => φ x ^ 2) = fun x =>
        ψ x ^ 2 + 2 * (ψ x * (φ x - ψ x)) + (φ x - ψ x) ^ 2 := by
      funext x; ring
    have j3 : Integrable fun x => 2 * (ψ x * (φ x - ψ x)) := i3.const_mul _
    have j : Integrable fun x => ψ x ^ 2 + 2 * (ψ x * (φ x - ψ x)) := i1.add j3
    rw [e1, integral_add j i2, integral_add i1 j3, integral_const_mul]
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hd0]

lemma finite_support {φ : Plane → ℝ} (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    {z : Fin 2 → ℤ | φ (h • latticePoint z) ≠ 0}.Finite := by
  obtain ⟨ρ, hρ⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  refine (Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(⌈ρ / h⌉₊ : ℤ)) ⌈ρ / h⌉₊).finite_toSet.subset ?_
  intro z hz
  have h1 := hρ (subset_tsupport φ hz)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hh.le, mul_comm,
    ← le_div_iff₀ hh] at h1
  have h2 : ∀ i, |z i| ≤ ⌈ρ / h⌉₊ := fun i => by
    have h3 : |(z i : ℝ)| ≤ ‖latticePoint z‖ := by
      simpa [latticePoint] using PiLp.norm_apply_le (latticePoint z) i
    exact_mod_cast (h3.trans h1).trans (Nat.le_ceil _)
  exact Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (h2 i))

/-- `S_r` is linear. -/
lemma testSum_sub (S : Scales) (hh : 0 < S.h) (ω : Plane → ℝ) {φ ψ : Plane → ℝ}
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) (b : Drift) :
    S.testSum ω (fun x => φ x - ψ x) b = S.testSum ω φ b - S.testSum ω ψ b := by
  simp only [Scales.testSum]
  rw [← mul_sub, ← finsum_sub_distrib]
  · simp only [sub_mul]
  · exact (finite_support hφ hh).subset fun z hz h => hz (by simp [h])
  · exact (finite_support hψ hh).subset fun z hz h => hz (by simp [h])

/-- An upper limit from an upper bound which holds eventually and a lower one which holds
infinitely often. -/
lemma limsup_eq {x D : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hD : ∀ᶠ n in atTop, 0 < D n)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ (L + ε) * D n)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, (L - ε) * D n ≤ x n) :
    limsup (fun n => ENNReal.ofReal (x n / D n)) atTop = ENNReal.ofReal L := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hD, h1 ε (by exact_mod_cast hε)] with n h3 h4
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hL ε.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h3).2 h4)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h3 : ENNReal.ofReal (L - ε) ≤ limsup (fun n => ENNReal.ofReal (x n / D n)) atTop := by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine ((h2 ε (by exact_mod_cast hε)).and_eventually hD).mono fun n h => ?_
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h.2).2 h.1)
    calc ENNReal.ofReal L ≤ ENNReal.ofReal (L - ε) + ENNReal.ofReal ε := by
          rw [← sub_add_cancel L (ε : ℝ)]
          simpa using ENNReal.ofReal_add_le (p := L - ε) (q := ε)
      _ ≤ _ := by rw [ENNReal.ofReal_coe_nnreal]; gcongr

end SharpIterated

open SharpIterated SharpFrame in
/-- Lemma 13.2, §13.2. -/
theorem Sharp.Iterated.proof_of (hN : Sharp.Numbers.Stmt) (hU : Sharp.IteratedUpper.Stmt)
    (hLo : Sharp.IteratedLower.Stmt) (hC : Bg.CutOrigin.Stmt) : Sharp.Iterated.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, -, hN⟩ := hN μ Q hμ
  obtain ⟨A₁, hU⟩ := hU ω hω μ Q hμ
  obtain ⟨A₂, hLo⟩ := hLo ω hω μ Q hμ
  refine ⟨max 100 (max A₁ A₂), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (hN A hA.1) (atAll_and (hU A hA.2.1) (hLo A hA.2.2))) ?_
  rintro Cst P η - - - ⟨hN, hU, hLo⟩ ahom hah φ hφ
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hah0 : 0 ≤ ahom := ge_of_tendsto' hah fun r => by
    unfold runningDiffusivity; positivity
  have hsub : ∀ ψ : Plane → ℝ, IsTest univ ψ → IsTest univ fun x => φ x - ψ x := fun ψ hψ =>
    ⟨hφ.contDiff.sub hψ.contDiff, hφ.compact.sub hψ.compact, subset_univ _⟩
  choose ψ hψ hψ0 hψ2 using fun i : ℕ => hC φ hφ (1 / ((i : ℝ) + 1) ^ 2) (by positivity)
  choose c hc hψ0 using hψ0
  set a := √(8 * Real.pi) * ahom with ha
  have ha0 : 0 ≤ a := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, 0 < (S (2 ^ n)).h ∧ 0 < (S (2 ^ n)).D := by
    filter_upwards [hN (1 / 2) 1 1 (by norm_num) one_pos] with n h
    have hr := h.1
    have hg := hr.g_pos
    refine ⟨(show (0 : ℝ) < (S (2 ^ n)).g ^ (1 / 10 : ℝ) / 2 by positivity).trans_le hr.le_h, ?_⟩
    have h1 := hr.le_log
    norm_num at h1
    exact Real.sqrt_pos.2 (mul_pos hg (by
      rw [Real.log_inv]; linarith))
  filter_upwards [hU ahom hah φ hφ, ae_all_iff.2 fun i => hU ahom hah _ (hsub _ (hψ i)),
    ae_all_iff.2 fun i => hLo ahom hah _ _ (hψ i) (hc i) (hψ0 i)] with b h1 h2 h3
  refine limsup_eq (by positivity) (hev.mono fun n h => h.2) h1 fun ε hε => ?_
  obtain ⟨i, hi⟩ := exists_nat_gt (4 * a / ε)
  have hi0 : (0 : ℝ) < i + 1 := by positivity
  have hd : a * √(∫ x, (φ x - ψ i x) ^ 2) ≤ ε / 4 := by
    have h4 : √(∫ x, (φ x - ψ i x) ^ 2) ≤ 1 / ((i : ℝ) + 1) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (hψ2 i).trans_eq ?_⟩
      rw [div_pow, one_pow]
    calc _ ≤ a * (1 / ((i : ℝ) + 1)) := by gcongr
      _ ≤ ε / 4 := by
        rw [mul_one_div, div_le_iff₀ hi0]
        rw [div_lt_iff₀ hε] at hi
        nlinarith
  have ht := mul_le_mul_of_nonneg_left (sqrt_integral_le hφ (hψ i)) ha0
  rw [mul_add] at ht
  refine ((h3 i (ε / 4) (by positivity)).and_eventually
    (hev.and (h2 i (ε / 4) (by positivity)))).mono ?_
  rintro n ⟨h4, ⟨h5, h6⟩, h7⟩
  rw [testSum_sub _ h5 ω hφ.compact (hψ i).compact] at h7
  have h8 := abs_sub_abs_le_abs_sub ((S (2 ^ n)).testSum ω (ψ i) b) ((S (2 ^ n)).testSum ω φ b)
  rw [abs_sub_comm] at h8
  have h9 : (a * √(∫ x, φ x ^ 2) - ε) * (S (2 ^ n)).D ≤
      ((a * √(∫ x, ψ i x ^ 2) - ε / 4) - (a * √(∫ x, (φ x - ψ i x) ^ 2) + ε / 4)) *
        (S (2 ^ n)).D := by
    refine mul_le_mul_of_nonneg_right ?_ h6.le
    linarith
  rw [sub_mul (a * √(∫ x, ψ i x ^ 2) - ε / 4)] at h9
  linarith

end PlanarDrift
