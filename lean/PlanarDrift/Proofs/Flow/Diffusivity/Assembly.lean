module

public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds

/-! Proposition 7.11, §7.6 (`Flow.Diffusivity.Stmt`), from its parts: the expansion
`Flow.Moment.Stmt`, the sizes `Flow.SecondOrders.Stmt` and `Flow.FourSecond.Stmt`, and
`Flow.MeanSum.Stmt` for the contribution of the mean `T` of the corrections (§7.6). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowSeries (norm_coord_le norm_sq_le)

namespace PlanarDrift.FlowDiff

/-- The sum over the number of corrections: two and three, four, five to forty, and the tail. -/
theorem abs_series_le {f : ℕ → ℝ} {S b₀ b₂ b₃ c r : ℝ} (hf : HasSum f S) (hr : 0 ≤ r)
    (hr2 : r ≤ 1 / 2) (h0 : ∀ m < 2, |f m| ≤ b₀) (h2 : |f 2| ≤ b₂)
    (h3 : ∀ m, 3 ≤ m → m < 38 → |f m| ≤ b₃) (ht : ∀ m, 38 ≤ m → |f m| ≤ c * r ^ (m + 2)) :
    |S| ≤ 2 * b₀ + b₂ + 35 * b₃ + 2 * c * r ^ 40 := by
  have hr1 : r < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one hr hr1).mul_left (c * r ^ 40)
  have t : |∑' m, f (m + 38)| ≤ c * r ^ 40 * (1 - r)⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hg fun m => ?_
    rw [Real.norm_eq_abs]
    refine (ht (m + 38) (by omega)).trans (le_of_eq ?_)
    ring
  have hc : 0 ≤ c * r ^ 40 := (abs_nonneg _).trans (ht 38 le_rfl)
  have t2 : c * r ^ 40 * (1 - r)⁻¹ ≤ c * r ^ 40 * 2 := by
    gcongr
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have e : S = ∑ m ∈ Finset.range 38, f m + ∑' m, f (m + 38) := by
    rw [hf.summable.sum_add_tsum_nat_add 38, hf.tsum_eq]
  have m1 : |∑ m ∈ Finset.range 35, f (3 + m)| ≤ 35 * b₃ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ b₃ fun m hm => ?_).trans (le_of_eq (by simp))
    have := Finset.mem_range.1 hm
    exact h3 _ (by omega) (by omega)
  rw [e, show 38 = 3 + 35 from rfl, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have a0 := h0 0 (by norm_num)
  have a1 := h0 1 (by norm_num)
  norm_num at t t2 ⊢
  rw [abs_le] at *
  constructor <;> linarith

/-- §7.6: the terms with at least forty corrections are at most `g²`. -/
theorem eventually_tail (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, 0 ≤ K →
    K ≤ 3 * g ^ (-(1 / 3) : ℝ) → 0 ≤ logs C g * g ^ (49 / 100 : ℝ) * K ∧
      logs C g * g ^ (49 / 100 : ℝ) * K ≤ 1 / 2 ∧
      4 * (logs C g * g ^ (49 / 100 : ℝ) * K) ^ 40 ≤ g ^ 2 := by
  filter_upwards [eventually_const_logs_mul_rpow_le 3 C
    (show (1 / 8 : ℝ) < 49 / 100 - 1 / 3 by norm_num), eventually_pos,
    eventually_const_mul_rpow_le 1 (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_le (show (0 : ℝ) < 1 / 4 by norm_num)]
    with g h1 hg h2 h3 K hK0 hK
  have hl := logs_nonneg (C := C) hg (by linarith)
  have hε := Real.rpow_nonneg hg.le (49 / 100 : ℝ)
  have h4 : logs C g * g ^ (49 / 100 : ℝ) * K ≤ g ^ (1 / 8 : ℝ) := by
    calc _ ≤ logs C g * g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr
      _ = 3 * (logs C g * (g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ))) := by ring
      _ ≤ _ := by rwa [← Real.rpow_add hg, ← sub_eq_add_neg]
  have h0 : 0 ≤ logs C g * g ^ (49 / 100 : ℝ) * K := by positivity
  refine ⟨h0, h4.trans (by linarith), ?_⟩
  calc _ ≤ 4 * (g ^ (1 / 8 : ℝ)) ^ 40 := by gcongr
    _ = 4 * g ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_natCast]
      norm_num
    _ = g ^ 2 * (4 * g ^ 3) := by ring
    _ ≤ g ^ 2 * 1 := by
      gcongr
      have : g ^ 3 ≤ (1 / 4) ^ 3 := by gcongr
      linarith
    _ = _ := mul_one _

/-- The contribution of the mean `T` of the corrections to `4(ã - σ)`, §7.6. -/
@[expose] noncomputable def meanPart {ℓ : ℕ} (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  meanFunctional K R (T (LocalSpace.sq ℓ)) -
    2 * ∑ i, momentFunctional K R i (T (LocalSpace.coord ℓ i))

/-- §7.6: the mean part is at most `Λ ε`, and its difference at most `Λ ε² K⁻²`. -/
theorem exists_meanPart (h1 : Flow.MeanSum.Stmt) (L : ℕ) : ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧
    ∀ (g σ K K' A : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace), g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' →
    IsMeanCorrection ℓ A T →
      |meanPart K (meanBond (1 - (K ^ 2)⁻¹) R T) T| ≤ logs C g * g ^ (49 / 100 : ℝ) ∧
      |meanPart K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) T -
          meanPart K (meanBond (1 - (K ^ 2)⁻¹) R T) T| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ := by
  obtain ⟨C₁, g₁, hg₁, H⟩ := h1 L
  obtain ⟨C, hC⟩ : LogBd fun g => (9 + logs C₁ g) * (logs L g * (11 * logs L g ^ 2)) :=
    ((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).add (.logs C₁)).mul ((LogBd.logs L).mul
      ((LogBd.const (by norm_num)).mul ((LogBd.logs L).pow 2)))
  refine ⟨C, g₁, hg₁, fun g σ K K' A ℓ R R' T hg h hT => ?_⟩
  have hgm := h.range.g_mem
  obtain ⟨-, s2, -, -⟩ := H g σ K K' A ℓ R R' T _ _ hg h hT rfl rfl
  have hF := (hC g hgm).2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  set ε := g ^ (49 / 100 : ℝ)
  set Λ := logs C₁ g with hΛ
  set l := logs L g with hl
  have p1 : 0 ≤ Λ := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ l := logs_nonneg hgm.1 hgm.2.le
  have hℓ : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.range.three_le
  have hA := h.range.size_nonneg
  have hAl : A ≤ l * ε := h.range.size_le
  have hℓl : (ℓ : ℝ) ≤ l := h.range.side_le
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have n (w : LocalSpace ℓ) : ‖T w‖ ≤ A * ‖w‖ :=
    (T.le_opNorm w).trans (by gcongr; exact hT.norm_le)
  have n1 := (n (LocalSpace.sq ℓ)).trans (mul_le_mul_of_nonneg_left
    (norm_sq_le (l := ℓ) (by linarith)) hA)
  have n2 (i : Fin 2) := (n (LocalSpace.coord ℓ i)).trans (mul_le_mul_of_nonneg_left
    (norm_coord_le (l := ℓ) (by linarith) i) hA)
  set B := l * ε * (11 * l ^ 2) with hB
  -- the sum of the norms of the sources
  have n3 : ‖T (LocalSpace.sq ℓ)‖ + 2 * ∑ i, ‖T (LocalSpace.coord ℓ i)‖ ≤ B := by
    rw [Fin.sum_univ_two]
    have n4 := n2 0
    have n5 := n2 1
    have n6 : A * (11 * (ℓ : ℝ) ^ 2) ≤ B := by rw [hB]; gcongr
    have n7 : A * (ℓ : ℝ) ≤ A * (ℓ : ℝ) ^ 2 := by gcongr; nlinarith
    linarith
  have key {X : SourceSpace → ℝ} {Y : Fin 2 → SourceSpace → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (hX : ∀ u, |X u| ≤ c * ‖u‖) (hY : ∀ i u, |Y i u| ≤ c * ‖u‖) :
      |X (T (LocalSpace.sq ℓ)) - 2 * ∑ i, Y i (T (LocalSpace.coord ℓ i))| ≤ c * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left n3 hc)
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have q0 := abs_le.1 (hX (T (LocalSpace.sq ℓ)))
    have q1 := abs_le.1 (hY 0 (T (LocalSpace.coord ℓ 0)))
    have q2 := abs_le.1 (hY 1 (T (LocalSpace.coord ℓ 1)))
    rw [abs_le]
    constructor <;> linarith [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2]
  constructor
  · refine (key (X := meanFunctional K (meanBond (1 - δ) R T))
      (Y := momentFunctional K (meanBond (1 - δ) R T)) (c := 9 + Λ) (by linarith) (fun u => ?_)
      fun i u => ?_).trans ?_
    · have a1 := (s2 u).2.1
      have a3 := abs_sub_abs_le_abs_sub (meanFunctional K (meanBond (1 - δ) R T) u) u.integral
      have a4 : Λ * ε * ‖u‖ ≤ Λ * ‖u‖ := by gcongr; exact mul_le_of_le_one_right p1 hε1
      linarith [abs_integral_le u]
    · have a1 := ((s2 u).2.2.2 i).1
      have a3 := abs_sub_abs_le_abs_sub (momentFunctional K (meanBond (1 - δ) R T) i u)
        (u.moment i)
      have a4 : Λ * ε * ‖u‖ ≤ Λ * ‖u‖ := by gcongr; exact mul_le_of_le_one_right p1 hε1
      linarith [abs_moment_le u i]
    · calc _ = (9 + Λ) * (l * (11 * l ^ 2)) * ε := by rw [hB]; ring
        _ ≤ _ := by gcongr
  · have e : meanPart K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) T - meanPart K (meanBond (1 - δ) R T) T =
        (meanFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) (T (LocalSpace.sq ℓ)) -
          meanFunctional K (meanBond (1 - δ) R T) (T (LocalSpace.sq ℓ))) - 2 * ∑ i,
          (momentFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) i (T (LocalSpace.coord ℓ i)) -
            momentFunctional K (meanBond (1 - δ) R T) i (T (LocalSpace.coord ℓ i))) := by
      rw [meanPart, meanPart, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (key (X := fun u => meanFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) u -
        meanFunctional K (meanBond (1 - δ) R T) u)
      (Y := fun i u => momentFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) i u -
        momentFunctional K (meanBond (1 - δ) R T) i u) (c := Λ * ε * δ) (by positivity)
      (fun u => (s2 u).2.2.1) fun i u => ((s2 u).2.2.2 i).2).trans ?_
    calc _ = Λ * (l * (11 * l ^ 2)) * (ε ^ 2 * δ) := by rw [hB]; ring
      _ ≤ (9 + Λ) * (l * (11 * l ^ 2)) * (ε ^ 2 * δ) := by gcongr; linarith
      _ ≤ logs C g * (ε ^ 2 * δ) := by gcongr
      _ = _ := by ring

theorem combine_size {c c₂ c₃ c₄ ε K σ x M t G : ℝ} (hc : 200 * c₂ + 2 * c₃ + c₄ ≤ c)
    (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 0 ≤ ε ^ 5 * K ^ 2)
    (h : |4 * (x - σ) - M| ≤ 2 * (c₂ * ε ^ 2) + c₃ * ε ^ 4 + 35 * (c₂ * ε ^ 5 * K ^ 2) + 2 * 1 * t)
    (hM : |M| ≤ c₄ * ε) (ht : 4 * t ≤ G) :
    |x - σ| ≤ c * (ε + ε ^ 5 * K ^ 2) + G := by
  have q1 : c₂ * ε ^ 2 ≤ c₂ * ε := by gcongr; exact pow_le_of_le_one hε hε1 (by norm_num)
  have q2 : c₃ * ε ^ 4 ≤ c₃ * ε := by gcongr; exact pow_le_of_le_one hε hε1 (by norm_num)
  rw [mul_assoc c₂] at h
  set X := ε ^ 5 * K ^ 2
  have q3 := mul_le_mul_of_nonneg_right hc (add_nonneg hε hX)
  have q4 := mul_nonneg h2 hε
  have q5 := mul_nonneg h3 hε
  have q6 := mul_nonneg h4 hε
  have q7 := mul_nonneg h2 hX
  have q8 := mul_nonneg h3 hX
  have q9 := mul_nonneg h4 hX
  have e : (200 * c₂ + 2 * c₃ + c₄) * (ε + X) = 200 * (c₂ * ε) + 2 * (c₃ * ε) + c₄ * ε +
    200 * (c₂ * X) + 2 * (c₃ * X) + c₄ * X := by ring
  rw [e] at q3
  rw [abs_le] at h hM ⊢
  constructor <;> linarith [h.1, h.2, hM.1, hM.2]

theorem combine_difference {c c₂ c₃ c₄ ε K σ x x' M M' δ t G : ℝ}
    (hc : 200 * c₂ + 2 * c₃ + c₄ ≤ c) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄)
    (hX : 0 ≤ ε ^ 5 * K ^ 2) (hY : 0 ≤ ε ^ 2 * δ) (hZ : 0 ≤ ε ^ 4)
    (h : |4 * (x' - σ) - M' - (4 * (x - σ) - M)| ≤ 2 * (3 * (c₂ * ε ^ 2 * δ)) + 2 * (c₃ * ε ^ 4) +
      35 * (5 * (c₂ * ε ^ 5 * K ^ 2)) + 2 * 2 * t)
    (hM : |M' - M| ≤ c₄ * ε ^ 2 * δ) (ht : 4 * t ≤ G) :
    |x' - x| ≤ c * (ε ^ 2 * δ + ε ^ 4 + ε ^ 5 * K ^ 2) + G := by
  rw [mul_assoc c₂, mul_assoc c₂] at h
  rw [mul_assoc c₄] at hM
  set X := ε ^ 5 * K ^ 2
  set Y := ε ^ 2 * δ
  set Z := ε ^ 4
  have q3 := mul_le_mul_of_nonneg_right hc (add_nonneg (add_nonneg hY hZ) hX)
  have r1 := mul_nonneg h2 hY
  have r2 := mul_nonneg h3 hY
  have r3 := mul_nonneg h4 hY
  have r4 := mul_nonneg h2 hZ
  have r5 := mul_nonneg h3 hZ
  have r6 := mul_nonneg h4 hZ
  have r7 := mul_nonneg h2 hX
  have r8 := mul_nonneg h3 hX
  have r9 := mul_nonneg h4 hX
  have e : (200 * c₂ + 2 * c₃ + c₄) * (Y + Z + X) = 200 * (c₂ * Y) + 2 * (c₃ * Y) + c₄ * Y +
    200 * (c₂ * Z) + 2 * (c₃ * Z) + c₄ * Z + 200 * (c₂ * X) + 2 * (c₃ * X) + c₄ * X := by ring
  rw [e] at q3
  rw [abs_le] at h hM ⊢
  constructor <;> linarith [h.1, h.2, hM.1, hM.2]

/-- The two series, for the parts of `4(ã - σ)` at `K` and `K'`. -/
theorem combine_series {a a' : ℕ → ℝ} {c c₂ c₃ c₄ ε K K' σ x x' M M' G : ℝ}
    (hc : 200 * c₂ + 2 * c₃ + c₄ ≤ c) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hKK : K ≤ K') (hK2 : K' ≤ 2 * K)
    (S1 : HasSum (fun m : ℕ => (1 - (K ^ 2)⁻¹) ^ (m + 1) * a (m + 1)) (4 * (x - σ) - M))
    (S1' : HasSum (fun m : ℕ => (1 - (K' ^ 2)⁻¹) ^ (m + 1) * a' (m + 1)) (4 * (x' - σ) - M'))
    (O1 : ∀ m : ℕ, m = 1 ∨ m = 2 → |a m| ≤ c₂ * ε ^ 2 ∧ |a' m - a m| ≤ c₂ * ε ^ 2 * (K ^ 2)⁻¹)
    (O2 : ∀ m : ℕ, |a m| ≤ (c₂ * ε * K) ^ (m + 1) ∧
      (4 ≤ m → m < 39 → |a m| ≤ c₂ * ε ^ 5 * K ^ 2))
    (O2' : ∀ m : ℕ, |a' m| ≤ (c₂ * ε * K') ^ (m + 1) ∧
      (4 ≤ m → m < 39 → |a' m| ≤ c₂ * ε ^ 5 * K' ^ 2))
    (F1 : |a 3| ≤ c₃ * ε ^ 4) (F1' : |a' 3| ≤ c₃ * ε ^ 4) (M1 : |M| ≤ c₄ * ε)
    (M2 : |M' - M| ≤ c₄ * ε ^ 2 * (K ^ 2)⁻¹) (T1 : c₂ * ε * K' ≤ 1 / 2)
    (T2 : 4 * (c₂ * ε * K') ^ 40 ≤ G) :
    |x - σ| ≤ c * (ε + ε ^ 5 * K ^ 2) + G ∧
      |x' - x| ≤ c * (ε ^ 2 * (K ^ 2)⁻¹ + ε ^ 4 + ε ^ 5 * K ^ 2) + G := by
  set q := c₂ * ε * K' with hqd
  set r := c₂ * ε * K with hrd
  have hr : 0 ≤ r := by positivity
  have hq : r ≤ q := mul_le_mul_of_nonneg_left hKK (by positivity)
  have K2 : K' ^ 2 ≤ 4 * K ^ 2 := by nlinarith only [hK2, hKK, hK]
  set δ := (K ^ 2)⁻¹ with hδ
  set δ' := (K' ^ 2)⁻¹ with hδ'
  have d0 : 0 ≤ δ := by positivity
  have d0' : 0 ≤ δ' := by positivity
  have d1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have d2 : δ' ≤ δ := inv_anti₀ (by positivity) (by gcongr)
  have g1 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (y : ℝ) : |(1 - t) ^ m * y| ≤ |y| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith only [ht1]) m)]
    exact mul_le_of_le_one_left (abs_nonneg y)
      (pow_le_one₀ (by linarith only [ht1]) (by linarith only [ht]))
  have g2 := g1 d0 d1
  have g2' := g1 d0' (d2.trans d1)
  have B1 := abs_series_le S1 hr (hq.trans T1) (b₀ := c₂ * ε ^ 2) (b₂ := c₃ * ε ^ 4)
    (b₃ := c₂ * ε ^ 5 * K ^ 2) (c := 1)
    (fun m hm => (g2 _ _).trans (O1 (m + 1) (by omega)).1) ((g2 _ _).trans F1)
    (fun m hm hm' => (g2 _ _).trans ((O2 (m + 1)).2 (by omega) (by omega)))
    fun m _ => by rw [one_mul]; exact (g2 _ _).trans (O2 (m + 1)).1
  have B2 := abs_series_le (S1'.sub S1) (hr.trans hq) T1 (b₀ := 3 * (c₂ * ε ^ 2 * δ))
    (b₂ := 2 * (c₃ * ε ^ 4)) (b₃ := 5 * (c₂ * ε ^ 5 * K ^ 2)) (c := 2)
    (fun m hm => ?_) ?_ (fun m hm hm' => ?_) fun m _ => ?_
  · have T3 : 4 * r ^ 40 ≤ G := (by gcongr : 4 * r ^ 40 ≤ 4 * q ^ 40).trans T2
    exact ⟨combine_size hc h2 h3 h4 hε.le hε1 (by positivity) B1 M1 T3,
      combine_difference hc h2 h3 h4 (by positivity) (by positivity) (by positivity) B2 M2 T2⟩
  · -- two and three corrections
    obtain ⟨o1, o2⟩ := O1 (m + 1) (by omega)
    have e : (1 - δ') ^ (m + 1) * a' (m + 1) - (1 - δ) ^ (m + 1) * a (m + 1) =
        (1 - δ') ^ (m + 1) * (a' (m + 1) - a (m + 1)) +
          ((1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)) * a (m + 1) := by ring
    have e2 : |(1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)| ≤ 2 * δ := by
      interval_cases m
      · rw [abs_le]
        constructor <;> norm_num <;> linarith only [d0, d0', d1, d2]
      · rw [abs_le]
        constructor <;> norm_num <;> nlinarith only [d0, d0', d1, d2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e3 := (g2' (m + 1) _).trans o2
    have e4 : |((1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)) * a (m + 1)| ≤
        2 * δ * (c₂ * ε ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul e2 o1 (abs_nonneg _) (by positivity)
    linarith only [e3, e4]
  · refine (abs_sub _ _).trans ?_
    linarith only [(g2' 3 (a' 3)).trans F1', (g2 3 (a 3)).trans F1]
  · refine (abs_sub _ _).trans ?_
    have e1 := (g2' (m + 1) _).trans ((O2' (m + 1)).2 (by omega) (by omega))
    have e2 := (g2 (m + 1) _).trans ((O2 (m + 1)).2 (by omega) (by omega))
    have e3 : c₂ * ε ^ 5 * K' ^ 2 ≤ c₂ * ε ^ 5 * (4 * K ^ 2) := by gcongr
    linarith only [e1, e2, e3]
  · refine (abs_sub _ _).trans ?_
    have e1 := (g2' (m + 1) _).trans (O2' (m + 1)).1
    have e2 := (g2 (m + 1) _).trans (O2 (m + 1)).1
    have e3 : r ^ (m + 1 + 1) ≤ q ^ (m + 1 + 1) := by gcongr
    linarith only [e1, e2, e3]

end PlanarDrift.FlowDiff

namespace PlanarDrift

open FlowDiff in
theorem Flow.Diffusivity.proof_of (h1 : Flow.Moment.Stmt) (h2 : Flow.SecondOrders.Stmt)
    (h3 : Flow.FourSecond.Stmt) (h4 : Flow.MeanSum.Stmt) (h5 : Flow.MeanCorrection.Stmt) :
    Flow.Diffusivity.Stmt := by
  intro L
  obtain ⟨g₁, hg₁, H1⟩ := h1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := h2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := h3 L
  obtain ⟨C₄, g₄, hg₄, H4⟩ := exists_meanPart h4 L
  obtain ⟨g₅, hg₅, H5⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1 (eventually_tail C₂)
  obtain ⟨C, hC⟩ : LogBd fun g => 200 * logs C₂ g + 2 * logs C₃ g + logs C₄ g :=
    (((LogBd.const (by norm_num)).mul (.logs C₂)).add ((LogBd.const (by norm_num)).mul
      (.logs C₃))).add (.logs C₄)
  refine ⟨C, min (min g₁ g₂) (min (min g₃ g₄) g₅), by
    have : (0 : ℝ) < g₅ := hg₅
    positivity, fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  obtain ⟨⟨hg1, hg2⟩, ⟨hg3, hg4⟩, hg5⟩ := hg
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hK := h.range.length_mem.1
  have hK' := h.range'.length_mem.1
  obtain ⟨-, S1⟩ := H1 g σ K A ℓ R D μ Q hg1 h.range h.free hμ hD
  obtain ⟨-, S1'⟩ := H1 g σ K' A ℓ R' D μ Q hg1 h.range' h.free' hμ hD
  obtain ⟨O1, O2⟩ := H2 g σ K K' A ℓ R R' D μ Q hg2 h hμ hD
  obtain ⟨-, O2'⟩ := H2 g σ K' K' A ℓ R' R' D μ Q hg2
    ⟨h.range', h.range', le_rfl, by linarith, h.free', h.free'⟩ hμ hD
  obtain ⟨-, F1⟩ := H3 g σ K A ℓ R D μ Q hg3 h.range h.free hμ hD
  obtain ⟨-, F1'⟩ := H3 g σ K' A ℓ R' D μ Q hg3 h.range' h.free' hμ hD
  obtain ⟨M1, M2⟩ := H4 g σ K K' A ℓ R R' _ hg4 h (h5 μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨-, T1, T2⟩ := H5 ⟨hgm.1, hg5⟩ K' (by linarith) h.range'.length_mem.2
  have hε := eps_mem hgm
  exact combine_series (hC g hgm).2 (logs_nonneg hgm.1 hgm.2.le) (logs_nonneg hgm.1 hgm.2.le)
    (logs_nonneg hgm.1 hgm.2.le) hε.1 hε.2 hK h.le h.le_two S1 S1' O1 O2 O2' F1 F1' M1 M2 T1 T2

end PlanarDrift
