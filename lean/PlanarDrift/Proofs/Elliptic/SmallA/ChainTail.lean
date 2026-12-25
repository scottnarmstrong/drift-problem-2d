module

public import PlanarDrift.Proofs.Elliptic.SmallA.Conv
public import PlanarDrift.Proofs.Bg.Elementary.Chaining
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Section 5, Step 2 (§5.1): the chaining along the dyadic points of a square. The increments
of a random continuous function have Gaussian tails with the exponent `.995`; outside an event of
probability `e^{-q}/4` it is Hölder continuous with the exponent `.99` and the constant `C√q`. The
events need not be measurable: `μ` is used as an outer measure. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.SmallA

/-- The choice of the constant in the sum over the levels, §5.1. -/
theorem exists_level_constant {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ D : ℝ, 0 < D ∧ ∀ (q : ℝ) (n : ℕ), 1 ≤ q →
    C₀ * Real.exp (-(D * q * (2 : ℝ) ^ (1 / 100 * n : ℝ))) ≤
      Real.exp (-q) * ((1 / 2) ^ (5 * n) / 256) := by
  set L := Real.log (256 * (C₀ + 1)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  refine ⟨1 + L + 500, by positivity, fun q n hq => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 + 1 / 100 * n * Real.log 2 ≤ (2 : ℝ) ^ (1 / 100 * n : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * (1 / 100 * n : ℝ))
    linarith
  have hn : (0 : ℝ) ≤ n * Real.log 2 := by positivity
  have h2 : q + L + 5 * n * Real.log 2 ≤
      (1 + L + 500) * q * (2 : ℝ) ^ (1 / 100 * n : ℝ) := by
    calc q + L + 5 * n * Real.log 2 ≤ (1 + L + 500) * q * (1 + 1 / 100 * n * Real.log 2) := by
          nlinarith [mul_nonneg hL0 (sub_nonneg.2 hq), mul_nonneg hn (sub_nonneg.2 hq),
            mul_nonneg (mul_nonneg hn hL0) (by linarith : 0 ≤ q)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : Real.exp (-(q + L + 5 * n * Real.log 2)) =
      Real.exp (-q) * ((256 * (C₀ + 1))⁻¹ * (1 / 2) ^ (5 * n)) := by
    rw [show -(q + L + 5 * n * Real.log 2) = -q + (-L + (5 * n : ℕ) * -Real.log 2) by
      push_cast; ring, Real.exp_add, Real.exp_add, Real.exp_neg L, hL,
      Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_neg (Real.log 2),
      Real.exp_log (by norm_num)]
    norm_num
  calc _ ≤ C₀ * (Real.exp (-q) * ((256 * (C₀ + 1))⁻¹ * (1 / 2) ^ (5 * n))) := by
        rw [← h3]; gcongr
    _ = Real.exp (-q) * ((1 / 2) ^ (5 * n) / 256) * (C₀ / (C₀ + 1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)

/-- The dyadic points of level `n` of the square. -/
noncomputable def gridPoint (z : Plane) (r : ℝ) (n : ℕ) (k : Fin 2 → ℕ) : Plane :=
  WithLp.toLp 2 fun i => z i - r / 2 + r * k i / 2 ^ n

theorem norm_gridPoint_sub_le {z : Plane} {r : ℝ} (hr : 0 < r) {n : ℕ} {k k' : Fin 2 → ℕ}
    (h : ∀ i, |(k i : ℤ) - k' i| ≤ 3) :
    ‖gridPoint z r n k - gridPoint z r n k'‖ / r ≤ 6 * (1 / 2) ^ n := by
  rw [div_le_iff₀ hr]
  refine (Basic.norm_le_two_mul (K := 3 * (1 / 2) ^ n * r) fun i => ?_).trans (le_of_eq (by ring))
  have h1 : (gridPoint z r n k - gridPoint z r n k') i =
      ((k i : ℝ) - k' i) * ((1 / 2) ^ n * r) := by
    simp only [gridPoint, PiLp.sub_apply, one_div, inv_pow]
    ring
  have h2 : |(k i : ℝ) - k' i| ≤ 3 := by exact_mod_cast h i
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n * r), mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem exists_chain_tail {C₀ c : ℝ} (hC₀ : 0 < C₀) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Plane → ℝ) (z : Plane) (r N : ℝ),
    0 < r → 0 ≤ N → (∀ ω, Continuous (F ω)) →
    (∀ (x y : Plane) (t : ℝ), 0 ≤ t →
      μ {ω | t * (N * (‖x - y‖ / r) ^ (0.995 : ℝ)) < |F ω x - F ω y|} ≤
        ENNReal.ofReal (C₀ * Real.exp (-(c * t ^ 2)))) →
    ∀ q : ℝ, 1 ≤ q →
      μ {ω | ¬ ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r,
        |F ω x - F ω y| ≤ C * N * √q * (‖x - y‖ / r) ^ (99 / 100 : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-q) / 4) := by
  obtain ⟨D, hD, hlev⟩ := exists_level_constant hC₀
  obtain ⟨Cc, hCc, hch⟩ := Bg.Chaining.proof (99 / 100) (by norm_num)
  set m := √(D / c) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  refine ⟨Cc * (6 * m), by positivity, fun {Ω} _ μ F z r N hr hN hF htail q hq => ?_⟩
  set A := 6 * m * N * √q with hA
  have hA0 : 0 ≤ A := by positivity
  set E : (n : ℕ) → (Fin 2 → Fin (2 ^ n + 1)) → (Fin 2 → Fin (2 ^ n + 1)) → Set Ω := fun n k k' =>
    {ω | (∀ i, |((k i : ℕ) : ℤ) - (k' i : ℕ)| ≤ 3) ∧ A * (2 : ℝ) ^ (-(99 / 100 * n) : ℝ) <
      |F ω (gridPoint z r n fun i => k i) - F ω (gridPoint z r n fun i => k' i)|} with hE
  have hsub : {ω | ¬ ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r,
      |F ω x - F ω y| ≤ Cc * (6 * m) * N * √q * (‖x - y‖ / r) ^ (99 / 100 : ℝ)} ⊆
      ⋃ n, ⋃ k, ⋃ k', E n k k' := by
    intro ω hω
    by_contra hno
    refine hω fun x hx y hy => ?_
    have h1 := hch (99 / 100) le_rfl (by norm_num) z r hr (F ω) A (hF ω).continuousOn hA0
      (fun n k k' hk => by
        by_contra hlt
        refine hno (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨fun i => ⟨k i, Nat.lt_succ_of_le (hk i).1⟩,
          mem_iUnion.2 ⟨fun i => ⟨k' i, Nat.lt_succ_of_le (hk i).2.1⟩, ?_⟩⟩⟩)
        exact ⟨fun i => (hk i).2.2, not_le.1 hlt⟩)
      x (subset_closure hx) y (subset_closure hy)
    refine h1.trans (le_of_eq ?_)
    rw [hA]; ring
  have hEn (n : ℕ) (k k' : Fin 2 → Fin (2 ^ n + 1)) :
      μ (E n k k') ≤ ENNReal.ofReal (Real.exp (-q) * ((1 / 2) ^ (5 * n) / 256)) := by
    by_cases hk : ∀ i, |((k i : ℕ) : ℤ) - (k' i : ℕ)| ≤ 3
    swap
    · have : E n k k' = ∅ := eq_empty_of_forall_notMem fun ω hω => hk hω.1
      rw [this, measure_empty]; exact bot_le
    set t := m * √q * (2 : ℝ) ^ (1 / 200 * n : ℝ) with ht
    refine le_trans (measure_mono ?_) ((htail (gridPoint z r n fun i => k i)
      (gridPoint z r n fun i => k' i) t (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hlev q n hq))))
    · rintro ω ⟨-, hω⟩
      refine lt_of_le_of_lt ?_ hω
      have h1 := norm_gridPoint_sub_le (z := z) hr (n := n) hk
      set d := ‖gridPoint z r n (fun i => k i) - gridPoint z r n fun i => k' i‖ / r
      have h2 : d ^ (0.995 : ℝ) ≤ 6 * (2 : ℝ) ^ (-(0.995 * n) : ℝ) := by
        calc d ^ (0.995 : ℝ) ≤ (6 * (1 / 2) ^ n : ℝ) ^ (0.995 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = 6 ^ (0.995 : ℝ) * (2 : ℝ) ^ (-(0.995 * n) : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), one_div, inv_pow,
                ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
              ring_nf
          _ ≤ 6 ^ (1 : ℝ) * (2 : ℝ) ^ (-(0.995 * n) : ℝ) := by
              gcongr <;> norm_num
          _ = _ := by rw [Real.rpow_one]
      calc t * (N * d ^ (0.995 : ℝ)) ≤ t * (N * (6 * (2 : ℝ) ^ (-(0.995 * n) : ℝ))) := by gcongr
        _ = A * ((2 : ℝ) ^ (1 / 200 * n : ℝ) * (2 : ℝ) ^ (-(0.995 * n) : ℝ)) := by
            rw [ht, hA]; ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    · have h3 : c * t ^ 2 = D * q * (2 : ℝ) ^ (1 / 100 * n : ℝ) := by
        rw [ht, mul_pow, mul_pow, hm, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 200 * n : ℝ)), ← Real.rpow_mul (by norm_num)]
        field_simp
        congr 1
        push_cast; ring
      rw [h3]
  have hsum (n : ℕ) : μ (⋃ k, ⋃ k', E n k k') ≤
      ENNReal.ofReal (Real.exp (-q) / 16 * (1 / 2) ^ n) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ =>
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k' _ => hEn n k k')).trans ?_)
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    have h4 : (2 : ℝ) ^ n + 1 ≤ 2 * 2 ^ n := by
      linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := n)]
    calc _ ≤ (2 * 2 ^ n : ℝ) ^ 2 * (2 * 2 ^ n) ^ 2 *
          (Real.exp (-q) * ((1 / 2) ^ (5 * n) / 256)) := by gcongr
      _ = Real.exp (-q) / 16 * ((2 ^ n) ^ 4 * ((1 / 2) ^ n) ^ 5) := by ring
      _ = Real.exp (-q) / 16 * ((2 ^ n * (1 / 2) ^ n) ^ 4 * (1 / 2) ^ n) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  calc _ ≤ μ (⋃ n, ⋃ k, ⋃ k', E n k k') := measure_mono hsub
    _ ≤ ∑' n, ENNReal.ofReal (Real.exp (-q) / 16 * (1 / 2) ^ n) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hsum)
    _ = ENNReal.ofReal (∑' n : ℕ, Real.exp (-q) / 16 * (1 / 2) ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_two.mul_left _)).symm
    _ ≤ _ := by
        rw [tsum_mul_left, tsum_geometric_two]
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-q)])

end PlanarDrift.SmallA
