module

public import PlanarDrift.Proofs.Density.Shell.EventLog
public import PlanarDrift.Proofs.Density.Shell.EventRatio
public import PlanarDrift.Proofs.Density.Shell.Net

/-! The event of the proof of Proposition 9.7 holds if finitely many conditions hold, §9.3: the
deterministic part, and the number of the conditions. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

/-- The square with centre `x` and side `T` is good at the length `ℓ`. -/
abbrev GoodAt (μ : Measure Drift) (η δ : ℝ) (b : Drift) (x : Plane) (ℓ T : ℝ) : Prop :=
  IsGoodSquare η (runningDiffusivity μ η ℓ) ℓ δ b x T

/-- The assertion of l.SC.log.octave. -/
@[expose] def OctaveAt (μ : Measure Drift) (Q η ℓ s : ℝ) (a₀ : Plane) (b : Drift) : Prop :=
  ∀ a ∈ closedBall a₀ s, |octaveTerm μ η ℓ s a b| ≤ coupling η Q ℓ ^ (2 / 5 : ℝ) ∧
    ∀ w ∈ posSols η b (ball a₀ (64 * coupling η Q ℓ ^ (-(1 / 6) : ℝ) * s)),
      |Real.log ((∫ x, ringDensity s (x - a) * w x) / ∫ x, ringDensity (2 * s) (x - a) * w x) -
        octaveTerm μ η ℓ s a b| ≤ coupling η Q ℓ ^ (13 / 25 : ℝ)

/-- The first part of (iii). -/
@[expose] def CloseAt (Q η C : ℝ) (j : ℕ) (b : Drift) : Prop :=
  ∃ w ∈ posSols η b (ball 0 (shellOuter η Q j)), ∀ x ∈ ball 0 (shellOuter η Q j),
    |Real.log (density η b (shellLength η Q j) x / w x)| ≤
      C * coupling η Q (shellOuter η Q j)

/-- (v). -/
@[expose] def MeanAt (Q η : ℝ) (j : ℕ) (b : Drift) : Prop :=
  |∫ a, shellWeight η Q j a * localTerm η b (shellFactor η Q j) (shellTile η Q j) a| ≤
    shellCoupling η Q j ^ (1 / 2 : ℝ)

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

lemma Comparable.outer_eq (j : ℕ) :
    shellOuter η Q j = (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) := by
  rw [shellOuter, rpow_neg_two (H.coupling_pos j)]

/-- The lower end of `Comparable.wide` is at most `r'`. -/
lemma Comparable.low_le (j : ℕ) :
    shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 ≤ shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hr := one_le_shellRadius η Q j
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  have h1 : shellCoupling η Q j ^ 4 * shellRadius η Q j ≤ 1 * shellRadius η Q j := by
    gcongr
    exact pow_le_one₀ hg.le (by linarith [H.coupling_small j])
  linarith

lemma Comparable.wide_tile (j : ℕ) : 1 ≤ shellTile η Q j ∧
    shellTile η Q j ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ∧
      coupling η Q (shellTile η Q j) ≤ 2 * shellCoupling η Q j := by
  have hg := H.coupling_pos j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  refine H.wide j (H.tile j).2.1.le ?_
  calc _ ≤ shellCoupling η Q j ^ 4 * shellRadius η Q j := (H.tile j).2.2
    _ ≤ 1 * shellRadius η Q (j + 1) := by
        gcongr; exact pow_le_one₀ hg.le (by linarith [H.coupling_small j])
    _ ≤ _ := by
        gcongr
        have : 1 ≤ (shellCoupling η Q j ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2
          (pow_le_one₀ hg.le (by linarith [H.coupling_small j]))
        linarith

lemma Comparable.wide_outer (j : ℕ) : 1 ≤ shellOuter η Q j ∧
    shellOuter η Q j ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ∧
      coupling η Q (shellOuter η Q j) ≤ 2 * shellCoupling η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr' := one_le_shellRadius η Q (j + 1)
  have h1 : 1 ≤ (shellCoupling η Q j ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2
    (pow_le_one₀ hg.le (by linarith))
  have h2 : (shellCoupling η Q j ^ 2)⁻¹ ≤ (shellCoupling η Q j ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le (by linarith) (by norm_num))
  rw [H.outer_eq j]
  refine H.wide j ((H.low_le j).trans (le_mul_of_one_le_left (by linarith) h1)) ?_
  gcongr
  linarith

lemma Comparable.wide_top (j : ℕ) : 1 ≤ shellOctave η Q j (shellOctaves η Q j) ∧
    shellOctave η Q j (shellOctaves η Q j) ≤
      (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ∧
      coupling η Q (shellOctave η Q j (shellOctaves η Q j)) ≤ 2 * shellCoupling η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr' := one_le_shellRadius η Q (j + 1)
  have h1 : 1 ≤ (shellCoupling η Q j)⁻¹ := (one_le_inv₀ hg).2 (by linarith)
  have h2 : (shellCoupling η Q j)⁻¹ ≤ (shellCoupling η Q j ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_of_le_one hg.le (by linarith) (by norm_num))
  obtain ⟨t1, t2⟩ := H.top j
  refine H.wide j ((H.low_le j).trans ((le_mul_of_one_le_left (by linarith) h1).trans t1))
    (t2.le.trans ?_)
  gcongr
  norm_num

lemma Comparable.wide_length (j : ℕ) : 1 ≤ shellLength η Q j ∧
    coupling η Q (shellLength η Q j) ≤ 2 * shellCoupling η Q j := by
  obtain ⟨h1, -, h3⟩ := H.wide_outer j
  have h4 := (H.outer j).1
  exact ⟨h1.trans h4, (H.anti _ _ h4).trans h3⟩

lemma Comparable.gauge_le (j i : ℕ) :
    coupling η Q (shellGauge η Q j i) ≤ 2 * shellCoupling η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  obtain ⟨-, h1, h2⟩ := H.tile j
  obtain ⟨h3, h4, h5⟩ := H.wide_tile j
  have hh : 0 < shellTile η Q j := by linarith
  have hx0 := H.pos (shellTile η Q j)
  have h6 : shellCoupling η Q j ^ 5 * shellRadius η Q j ≤ shellTile η Q j := by
    refine le_trans ?_ h1.le
    have : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by positivity
    rw [pow_succ]
    nlinarith
  have hx1 := (H.window j h6 h4).1
  have hx3 : 2 * shellCoupling η Q j ≤ coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) := by
    calc _ ≤ √(coupling η Q (shellTile η Q j)) := by
          refine Real.le_sqrt_of_sq_le (le_trans ?_ hx1)
          nlinarith
      _ = coupling η Q (shellTile η Q j) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) (by norm_num)
  have h7 : 2 * shellCoupling η Q j * shellTile η Q j ≤ shellTile η Q j :=
    mul_le_of_le_one_left hh.le (by linarith)
  have h8 : shellCoupling η Q j ^ 5 * shellRadius η Q j ≤
      2 * shellCoupling η Q j * shellTile η Q j := by
    calc _ = 2 * shellCoupling η Q j * (shellCoupling η Q j ^ 4 * shellRadius η Q j / 2) := by ring
      _ ≤ _ := by gcongr
  refine (H.anti _ _ ?_).trans (H.window j h8 (h7.trans h4)).2
  have h9 : shellTile η Q j ≤ shellOctave η Q j i :=
    le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  exact mul_le_mul hx3 h9 hh.le (by positivity)

/-- The net of the proof has at most `g⁻²⁹` points. -/
lemma Comparable.net (j : ℕ) : ∃ S : Finset Plane, (∀ x ∈ S, ‖x‖ ≤ 11 / 10 *
    shellRadius η Q (j + 1)) ∧ (S.card : ℝ) ≤ (shellCoupling η Q j ^ 29)⁻¹ ∧
      ∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
        ∃ x ∈ S, dist a x < shellTile η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  obtain ⟨-, h1, h2⟩ := H.tile j
  have hh : 0 < shellTile η Q j := by linarith [(H.wide_tile j).1]
  have hhr : shellTile η Q j ≤ 1 * shellRadius η Q j := h2.trans (by
    gcongr; exact pow_le_one₀ hg.le (by linarith))
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_net hh (T := 11 / 10 * shellRadius η Q (j + 1))
    (by linarith)
  refine ⟨S, hS1, hS2.trans ?_, hS3⟩
  have h3 : 11 / 10 * shellRadius η Q (j + 1) / shellTile η Q j ≤
      5 * (shellCoupling η Q j ^ 14)⁻¹ := by
    rw [div_le_iff₀ hh]
    calc _ ≤ 11 / 10 * (2 * (shellCoupling η Q j ^ 10)⁻¹ *
          (2 * (shellCoupling η Q j ^ 4)⁻¹ * shellTile η Q j)) := by
          refine mul_le_mul_of_nonneg_left ((H.radius_succ j).2.le.trans ?_) (by norm_num)
          gcongr
          rw [mul_assoc, ← div_eq_inv_mul, ← div_le_iff₀' (by norm_num),
            le_div_iff₀ (by positivity)]
          linarith
      _ = 22 / 5 * ((shellCoupling η Q j ^ 14)⁻¹ * shellTile η Q j) := by field_simp; norm_num
      _ ≤ _ := by rw [mul_assoc]; gcongr; norm_num
  calc _ ≤ 64 * (5 * (shellCoupling η Q j ^ 14)⁻¹) ^ 2 := by gcongr
    _ = 1600 * shellCoupling η Q j * (shellCoupling η Q j ^ 29)⁻¹ := by field_simp; norm_num
    _ ≤ 1 * (shellCoupling η Q j ^ 29)⁻¹ := by gcongr; linarith
    _ = _ := one_mul _

end

/-- The numbers `n` in p.EX.ratios. -/
lemma exists_exponent {N : ℕ} (hN : 8 ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, (N : ℝ) ^ n ≤ x ∧ x < (N : ℝ) ^ (n + 1) ∧ (n : ℝ) ≤ x := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx hN1
  refine ⟨n, h1, h2, le_trans ?_ h1⟩
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < N)).le

/-- `x^a ≤ 2 g^a` for `x ≤ 2g` and `0 ≤ a ≤ 1`. -/
lemma rpow_le_two_mul {x g a : ℝ} (hx : 0 < x) (hg : 0 < g) (h : x ≤ 2 * g) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) : x ^ a ≤ 2 * g ^ a := by
  refine (Real.rpow_le_rpow hx.le h ha).trans ?_
  rw [Real.mul_rpow (by norm_num) hg.le]
  gcongr
  calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
    _ = 2 := Real.rpow_one 2

/-- The event holds if the conditions hold. The constants `N`, `δ₁`, `L` are universal, and
`C` depends on the constant in `CloseAt` only. -/
theorem exists_typical (hRt : Good.Ratios.Stmt) (hV : Density.SolutionRules.Stmt)
    (hR : Density.Ring.Stmt) (hD : Good.Densities.Stmt) (hA : Density.SmallAverage.Stmt)
    (hG : Gauge.Density.Stmt) :
    ∃ (N : ℕ) (δ₁ L CR : ℝ), 8 ≤ N ∧ δ₁ ∈ Ioc (0 : ℝ) 1 ∧ 0 < CR ∧
      ∀ (μ : Measure Drift) (η Q δ₀ δ CD : ℝ), Comparable η Q → δ₀ ∈ Ioc (0 : ℝ) 1 → δ ≤ δ₀ →
      δ ≤ δ₁ → ∀ (j : ℕ) (b : Drift) (S : Finset Plane) (n₁ n₂ : ℕ),
      (N : ℝ) ≤ (shellCoupling η Q j)⁻¹ → L ≤ Real.log (shellCoupling η Q j)⁻¹ →
      (N : ℝ) ^ n₁ ≤ 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ →
      2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ < (N : ℝ) ^ (n₁ + 1) →
      (N : ℝ) ^ n₂ ≤ 1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ →
      1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ < (N : ℝ) ^ (n₂ + 1) →
      (∀ x ∈ S, ‖x‖ ≤ 11 / 10 * shellRadius η Q (j + 1)) →
      (∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
        ∃ x ∈ S, dist a x < shellTile η Q j) →
      (∀ T ∈ ringSides η Q j N n₁, GoodAt μ η δ b 0 T T) →
      (∀ x ∈ S, ∀ T ∈ tileSides η Q j N n₂, GoodAt μ η δ b x T T) →
      CloseAt Q η CD j b →
      GoodAt μ η δ b 0 (shellLength η Q j) (shellLength η Q j) →
      (∀ x ∈ S, GoodAt μ η δ b x (shellTile η Q j) (16 * shellTile η Q j)) →
      (∀ x ∈ S, ∀ i < shellOctaves η Q j,
        OctaveAt μ Q η (shellGauge η Q j i) (shellOctave η Q j i) x b) →
      GoodAt μ η δ b 0 (shellOctave η Q j (shellOctaves η Q j))
        (16 * shellOctave η Q j (shellOctaves η Q j)) →
      MeanAt Q η j b → IsTypicalShell μ η Q (CR + 2 * |CD| + 41) δ₀ j b := by
  obtain ⟨N, δR, CR, hN, hδR, hCR, hRt⟩ := exists_ratios hRt hV
  obtain ⟨δL, L, hδL, hlog⟩ := exists_log_le hR hD hA hG
  refine ⟨N, min δR δL, L, CR, hN, ⟨lt_min hδR.1 hδL.1, (min_le_left _ _).trans hδR.2⟩, hCR, ?_⟩
  intro μ η Q δ₀ δ CD H hδ₀ hδ hδ₁ j b S n₁ n₂ hNg hL p1 p2 p3 p4 S1 S2 c1 c2 c3 c4 c5 c6 c7 c8
  have hg := H.coupling_pos j
  have mono : ∀ {x : Plane} {T δ' : ℝ} {ℓ τ : ℝ}, δ ≤ δ' → δ' ≤ 1 → IsGoodSquare η τ ℓ δ b x T →
      IsGoodSquare η τ ℓ δ' b x T := fun {x T δ' ℓ τ} hδ hδ' hg =>
    ⟨hg.eta_pos, hg.length_pos, hg.length_le, hg.sigma_mem, ⟨hg.delta_mem.1.trans_le hδ, hδ'⟩,
      ⟨hg.good.residual.trans (ENNReal.ofReal_le_ofReal hδ), fun z hz =>
        (hg.good.excess z hz).trans (ENNReal.ofReal_le_ofReal hδ)⟩⟩
  have hdR := hδ₁.trans (min_le_left _ _)
  have hdL := hδ₁.trans (min_le_right _ _)
  have hC1 : CR ≤ CR + 2 * |CD| + 41 := by linarith [abs_nonneg CD]
  have hC2 : 2 * |CD| ≤ CR + 2 * |CD| + 41 := by linarith
  have hC3 : 41 ≤ CR + 2 * |CD| + 41 := by linarith [abs_nonneg CD]
  have hC4 : 2 ≤ CR + 2 * |CD| + 41 := by linarith [abs_nonneg CD]
  have hlog0 : 0 ≤ Real.log (shellCoupling η Q j)⁻¹ := by linarith [H.one_le_log j]
  refine ⟨?_, ?_, ?_, ?_, ?_, mono hδ hδ₀.2 c7, c8⟩
  · intro w₁ hw₁ w₂ hw₂ x x' hx hx'
    exact ((hRt η Q H j b hNg n₁).1 p1 p2 (fun T hT => ⟨_, _, mono hdR hδR.2 (c1 T hT)⟩)
      w₁ hw₁ w₂ hw₂ x x' hx hx').trans (mul_le_mul_of_nonneg_right hC1 hg.le)
  · intro a ha w₁ hw₁ w₂ hw₂ x hx x' hx'
    obtain ⟨a₀, h0, h1⟩ := S2 a ha
    exact ((hRt η Q H j b hNg n₂).2 p3 p4 a₀ (fun T hT => ⟨_, _, mono hdR hδR.2 (c2 a₀ h0 T hT)⟩)
      a h1 w₁ hw₁ w₂ hw₂ x hx x' hx').trans (mul_le_mul_of_nonneg_right hC1 hg.le)
  · obtain ⟨w, hw, h⟩ := c3
    refine ⟨w, hw, fun x hx => (h x hx).trans ?_⟩
    have h1 := (H.wide_outer j).2.2
    have h2 := H.pos (shellOuter η Q j)
    calc _ ≤ |CD| * (2 * shellCoupling η Q j) := by gcongr; exact le_abs_self _
      _ = 2 * |CD| * shellCoupling η Q j := by ring
      _ ≤ _ := by gcongr
  · intro a ha
    obtain ⟨a₀, h0, h1⟩ := S2 a ha
    exact (hlog η Q _ _ H j b a a₀ hL ha h1 (mono hdL hδL.2 c4) (mono hdL hδL.2 (c5 a₀ h0))).trans
      (mul_le_mul_of_nonneg_right hC3 hlog0)
  · intro i hi a ha
    obtain ⟨a₀, h0, h1⟩ := S2 a ha
    have hh : 0 < shellTile η Q j := by linarith [(H.wide_tile j).1]
    have h2 : shellTile η Q j ≤ shellOctave η Q j i :=
      le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
    obtain ⟨h3, h4⟩ := c6 a₀ h0 i hi a (by rw [mem_closedBall]; linarith)
    have h5 := H.pos (shellGauge η Q j i)
    have h6 := H.gauge_le j i
    have h7 : shellOctave η Q j (i + 1) = 2 * shellOctave η Q j i := by
      unfold shellOctave; rw [pow_succ]; ring
    refine ⟨h3.trans ((rpow_le_two_mul h5 hg h6 (by norm_num) (by norm_num)).trans
      (by gcongr)), fun w hw => ?_⟩
    rw [h7]
    refine (h4 w ?_).trans ((rpow_le_two_mul h5 hg h6 (by norm_num) (by norm_num)).trans
      (by gcongr))
    exact (hV η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _
      ((H.octave j i hi le_rfl).2 a₀ (S1 a₀ h0)) isOpen_ball w hw

end DensShell

end PlanarDrift
