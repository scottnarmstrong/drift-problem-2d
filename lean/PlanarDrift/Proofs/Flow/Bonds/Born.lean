module

public import PlanarDrift.Proofs.Flow.Bonds.Osc
public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! The Neumann series of the mean resolvent, §7.3 (`docs/mean-resolvent.md`, first row
of the table): convergence, the two forms of the equation, and the bounds. -/

public section

namespace PlanarDrift.FlowBonds

section conv

variable {U V X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Absolute convergence of the composition of two families of operators. -/
theorem summable_comp {ι : Type*} {P : ι → V →L[ℝ] X} {Q : ι → U →L[ℝ] V} {p q : ι → ℝ}
    (hP : ∀ i, ‖P i‖ ≤ p i) (hQ : ∀ i, ‖Q i‖ ≤ q i) (h : Summable fun i => p i * q i) :
    Summable fun i => (P i).comp (Q i) :=
  Summable.of_norm_bounded h fun i => (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hP i) (hQ i) (norm_nonneg _) ((norm_nonneg _).trans (hP i)))

end conv

variable {ℓ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace} {γ B A M C₀ : ℝ}

/-- The data of the Neumann series. -/
structure Small (γ B A M C₀ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  bond : IsBond B (1 / 4) M R
  norm_T : ‖T‖ ≤ A
  one : T (LocalSpace.one ℓ) = 0
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  one_le : 1 ≤ M
  conv : ConvConst C₀
  small : B * A * (C₀ * M) ≤ 1 / 2

/-- An operator into the data whose values have small distance from the constants, followed by `T`.
-/
theorem norm_T_comp_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (hA : 0 ≤ A)
    (hT : ‖T‖ ≤ A) (h1 : T (LocalSpace.one ℓ) = 0) {Q : U →L[ℝ] LocalSpace ℓ} {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ u, (Q u).osc ≤ q * ‖u‖) : ‖T.comp Q‖ ≤ A * q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  calc ‖T (Q u)‖ ≤ ‖T‖ * (Q u).osc := norm_apply_le_osc T h1 _
    _ ≤ A * (q * ‖u‖) := mul_le_mul hT (hQ u) (osc_nonneg _) hA
    _ = _ := by ring

namespace Small

variable (h : Small γ B A M C₀ R T)
include h

theorem M_pos : 0 < M := by linarith [h.one_le]

theorem C_pos : 0 < C₀ := by linarith [h.conv.one_le]

/-- One step of the series: the convolution with `R ∘ T`. -/
theorem step {Q : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ y u, (Q y u).osc ≤ q * Bg.weight 1 (1 / 10) M y * ‖u‖) (x : Fin 2 → ℤ) :
    Summable (fun y => ((R (x - y)).comp T).comp (Q y)) ∧
    ‖∑' y, ((R (x - y)).comp T).comp (Q y)‖ ≤
      B * A * (C₀ * M) * q * Bg.weight 0 (1 / 10) M x ∧
    ∀ u, ((∑' y, ((R (x - y)).comp T).comp (Q y)) u).osc ≤
      B * A * (C₀ * M) * q * Bg.weight 1 (1 / 10) M x * ‖u‖ := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hTQ : ∀ y, ‖T.comp (Q y)‖ ≤ A * (q * Bg.weight 1 (1 / 10) M y) := fun y =>
    norm_T_comp_le hA h.norm_T h.one (mul_nonneg hq (weight_nonneg _ _ _ _)) (hQ y)
  have e : ∀ a y, (B * Bg.weight a (1 / 4) M (x - y)) * (A * (q * Bg.weight 1 (1 / 10) M y)) =
      B * A * q * (Bg.weight a (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y) := fun a y => by ring
  have hs : ∀ a ≤ 1, Summable fun y =>
      (B * Bg.weight a (1 / 4) M (x - y)) * (A * (q * Bg.weight 1 (1 / 10) M y)) := fun a ha => by
    simp only [e]
    exact (h.conv.summable M x a 1 h.one_le (by omega) (by norm_num)).mul_left _
  have hb : ∀ a ≤ 1, ∑' y, (B * Bg.weight a (1 / 4) M (x - y)) *
      (A * (q * Bg.weight 1 (1 / 10) M y)) ≤
        B * A * (C₀ * M) * q * Bg.weight a (1 / 10) M x := fun a ha => by
    simp only [e]
    rw [tsum_mul_left]
    have h2 := h.conv.le M x a 1 h.one_le (by omega) (by norm_num)
    rw [max_eq_right ha, min_eq_left ha] at h2
    calc _ ≤ B * A * q * (C₀ * M * Bg.weight a (1 / 10) M x) := by gcongr; exact h2
      _ = _ := by ring
  have hsum : Summable (fun y => ((R (x - y)).comp T).comp (Q y)) :=
    summable_comp (P := fun y => R (x - y)) (Q := fun y => T.comp (Q y))
      (fun y => h.bond.norm_le _) hTQ (hs 0 zero_le_one)
  refine ⟨hsum, ?_, fun u => ?_⟩
  · refine (tsum_of_norm_bounded (hs 0 zero_le_one).hasSum fun y => ?_).trans (hb 0 zero_le_one)
    exact (ContinuousLinearMap.opNorm_comp_le (R (x - y)) (T.comp (Q y))).trans
      (mul_le_mul (h.bond.norm_le _) (hTQ y) (norm_nonneg _)
        (mul_nonneg hB (weight_nonneg _ _ _ _)))
  · have h3 : HasSum (fun y => ((R (x - y)).comp T).comp (Q y) u)
        ((∑' y, ((R (x - y)).comp T).comp (Q y)) u) :=
      hsum.hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)
    refine (osc_hasSum_le h3 (fun y => ?_) ((hs 1 le_rfl).hasSum.mul_right ‖u‖)).trans
      (mul_le_mul_of_nonneg_right (hb 1 le_rfl) (norm_nonneg u))
    calc (R (x - y) (T (Q y u))).osc ≤ B * Bg.weight 1 (1 / 4) M (x - y) * ‖T (Q y u)‖ :=
          h.bond.osc_le _ _
      _ ≤ B * Bg.weight 1 (1 / 4) M (x - y) * (A * (q * Bg.weight 1 (1 / 10) M y) * ‖u‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (weight_nonneg _ _ _ _))
        exact ((T.comp (Q y)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hTQ y) (norm_nonneg u))
      _ = _ := by ring

/-- The terms of the series decay geometrically. -/
theorem born_bounds (m : ℕ) (x : Fin 2 → ℤ) :
    ‖bornBond γ R T m x‖ ≤ B * (B * A * (C₀ * M)) ^ m * Bg.weight 0 (1 / 10) M x ∧
    ∀ u, (bornBond γ R T m x u).osc ≤
      B * (B * A * (C₀ * M)) ^ m * Bg.weight 1 (1 / 10) M x * ‖u‖ := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hC := h.C_pos.le
  have hM := h.M_pos
  induction m generalizing x with
  | zero =>
    have hw : ∀ a, Bg.weight a (1 / 4) M x ≤ Bg.weight a (1 / 10) M x := fun a =>
      weight_mono le_rfl (by norm_num) (by norm_num) hM le_rfl x
    simp only [bornBond, pow_zero, mul_one]
    refine ⟨(h.bond.norm_le x).trans (by gcongr; exact hw 0), fun u =>
      (h.bond.osc_le x u).trans (by gcongr; exact hw 1)⟩
  | succ m ih =>
    obtain ⟨-, h2, h3⟩ := h.step (Q := bornBond γ R T m) (q := B * (B * A * (C₀ * M)) ^ m)
      (by positivity) (fun y u => (ih y).2 u) x
    have hw0 := weight_nonneg 0 (1 / 10) M x
    have hw1 := weight_nonneg 1 (1 / 10) M x
    refine ⟨?_, fun u => ?_⟩
    · rw [bornBond, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg, pow_succ]
      refine (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans (h2.trans_eq (by ring))
    · rw [bornBond, smul_apply, pow_succ]
      refine (osc_smul_le _ _).trans ?_
      rw [abs_of_nonneg h.nonneg]
      refine (mul_le_of_le_one_left (osc_nonneg _) h.le_one).trans ((h3 u).trans_eq (by ring))

theorem q_nonneg : 0 ≤ B * A * (C₀ * M) :=
  mul_nonneg (mul_nonneg h.B_nonneg h.A_nonneg) (mul_nonneg h.C_pos.le h.M_pos.le)

theorem summable_geom : Summable fun m : ℕ => (B * A * (C₀ * M)) ^ m :=
  summable_geometric_of_lt_one h.q_nonneg (h.small.trans_lt (by norm_num))

theorem summable_inner (m : ℕ) (x : Fin 2 → ℤ) :
    Summable fun y => ((R (x - y)).comp T).comp (bornBond γ R T m y) :=
  (h.step (q := B * (B * A * (C₀ * M)) ^ m)
    (mul_nonneg h.B_nonneg (pow_nonneg h.q_nonneg m)) (fun y u => (h.born_bounds m y).2 u) x).1

theorem summable_born (x : Fin 2 → ℤ) : Summable fun m => bornBond γ R T m x :=
  Summable.of_norm_bounded ((h.summable_geom.mul_left B).mul_right _)
    fun m => (h.born_bounds m x).1

theorem hasSum_born_succ (x : Fin 2 → ℤ) :
    HasSum (fun m => bornBond γ R T (m + 1) x) (meanBond γ R T x - R x) := by
  have h1 := (hasSum_nat_add_iff' (f := fun m => bornBond γ R T m x) 1).2 (h.summable_born x).hasSum
  simpa [bornBond, meanBond] using h1

theorem tsum_geom_le : ∑' m : ℕ, (B * A * (C₀ * M)) ^ m ≤ 2 := by
  rw [tsum_geometric_of_lt_one h.q_nonneg (h.small.trans_lt (by norm_num))]
  rw [inv_le_comm₀ (by linarith [h.small]) (by norm_num)]
  linarith [h.small]

/-- The bounds for the mean bond. -/
theorem isBond_mean : IsBond (2 * B) (1 / 10) M (meanBond γ R T) := by
  have hB := h.B_nonneg
  constructor
  · intro x
    refine (tsum_of_norm_bounded ((h.summable_geom.mul_left B).mul_right _).hasSum
      fun m => (h.born_bounds m x).1).trans ?_
    rw [tsum_mul_right, tsum_mul_left]
    nlinarith [h.tsum_geom_le, mul_nonneg hB (weight_nonneg 0 (1 / 10) M x)]
  · intro x u
    refine (osc_hasSum_le ((h.summable_born x).hasSum.mapL
      (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)) (fun m => (h.born_bounds m x).2 u)
      (((h.summable_geom.mul_left B).mul_right _).mul_right _).hasSum).trans ?_
    rw [tsum_mul_right, tsum_mul_right, tsum_mul_left]
    nlinarith [h.tsum_geom_le, mul_nonneg (mul_nonneg hB (weight_nonneg 1 (1 / 10) M x))
      (norm_nonneg u)]

/-- The bounds for the difference of the mean bond and the free bond. -/
theorem isBond_mean_sub :
    IsBond (2 * B * (B * A * (C₀ * M))) (1 / 10) M (fun x => meanBond γ R T x - R x) := by
  have hB := h.B_nonneg
  have hq := h.q_nonneg
  have hs := ((h.summable_geom.mul_left B).mul_right (B * A * (C₀ * M)))
  have e : ∀ (m : ℕ) (w : ℝ), B * (B * A * (C₀ * M)) ^ (m + 1) * w =
      B * (B * A * (C₀ * M)) ^ m * (B * A * (C₀ * M)) * w := fun m w => by ring
  constructor
  · intro x
    rw [← (h.hasSum_born_succ x).tsum_eq]
    refine (tsum_of_norm_bounded (hs.mul_right _).hasSum
      fun m => ((h.born_bounds (m + 1) x).1.trans_eq (e m _))).trans ?_
    rw [tsum_mul_right, tsum_mul_right, tsum_mul_left]
    nlinarith [h.tsum_geom_le, mul_nonneg (mul_nonneg hB hq) (weight_nonneg 0 (1 / 10) M x)]
  · intro x u
    refine (osc_hasSum_le ((h.hasSum_born_succ x).mapL
      (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u))
      (fun m => ((h.born_bounds (m + 1) x).2 u).trans_eq (by rw [e m]))
      ((hs.mul_right _).mul_right _).hasSum).trans ?_
    rw [tsum_mul_right, tsum_mul_right, tsum_mul_right, tsum_mul_left]
    nlinarith [h.tsum_geom_le, mul_nonneg (mul_nonneg (mul_nonneg hB hq)
      (weight_nonneg 1 (1 / 10) M x)) (norm_nonneg u)]

/-- The equation, with the free bond on the left. -/
theorem equation_left (x : Fin 2 → ℤ) :
    HasSum (fun y => γ • ((R (x - y)).comp T).comp (meanBond γ R T y))
      (meanBond γ R T x - R x) := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hM := h.M_pos
  have hq := h.q_nonneg
  set f : ℕ × (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ :=
    fun p => ((R (x - p.2)).comp T).comp (bornBond γ R T p.1 p.2) with hf
  have hs : Summable f := by
    have h1 := (h.summable_geom.mul_left (B * A * B)).mul_of_nonneg
      (h.conv.summable M x 0 1 h.one_le (by norm_num) (by norm_num))
      (fun m => mul_nonneg (by positivity) (pow_nonneg hq m))
      (fun y => mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _))
    refine Summable.of_norm_bounded h1 fun p => ?_
    have h2 := norm_T_comp_le hA h.norm_T h.one (Q := bornBond γ R T p.1 p.2)
      (mul_nonneg (mul_nonneg hB (pow_nonneg hq p.1)) (weight_nonneg 1 (1 / 10) M p.2))
      ((h.born_bounds p.1 p.2).2)
    calc ‖f p‖ ≤ ‖R (x - p.2)‖ * ‖T.comp (bornBond γ R T p.1 p.2)‖ :=
          ContinuousLinearMap.opNorm_comp_le (R (x - p.2)) (T.comp (bornBond γ R T p.1 p.2))
      _ ≤ (B * Bg.weight 0 (1 / 4) M (x - p.2)) *
          (A * (B * (B * A * (C₀ * M)) ^ p.1 * Bg.weight 1 (1 / 10) M p.2)) :=
        mul_le_mul (h.bond.norm_le _) h2 (norm_nonneg _) (mul_nonneg hB (weight_nonneg _ _ _ _))
      _ = _ := by ring
  have h3 : HasSum (fun m => ∑' y, f (m, y)) (∑' p, f p) :=
    hs.hasSum.prod_fiberwise fun m => (h.summable_inner m x).hasSum
  have h4 : HasSum (fun m => bornBond γ R T (m + 1) x) (γ • ∑' p, f p) := h3.const_smul γ
  rw [(h.hasSum_born_succ x).unique h4]
  have h5 : HasSum (fun y => ((R (x - y)).comp T).comp (meanBond γ R T y)) (∑' p, f p) := by
    refine ((Equiv.prodComm _ _).hasSum_iff.2 hs.hasSum).prod_fiberwise fun y => ?_
    exact (h.summable_born y).hasSum.mapL
      ((ContinuousLinearMap.compL ℝ SourceSpace (LocalSpace ℓ) (LocalSpace ℓ)) ((R (x - y)).comp T))
  exact h5.const_smul γ

end Small

end PlanarDrift.FlowBonds
