module

public import PlanarDrift.Proofs.Flow.Diffusivity.Terms
public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! For `Flow.SecondOrders.Stmt`, first clause (§7.6): two or three corrections form one
cluster, so all points are at a distance of at most `2ℓ`, and there are at most `Cℓ⁴`
configurations. This gives the size of the terms and of their differences between `K` and `K'`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (weight_le_one)

namespace PlanarDrift.FlowDiff

theorem norm_le_of_noIsolated {ℓ m : ℕ} (hm : m ≤ 2) {z : Fin (m + 1) → Fin 2 → ℤ} (h0 : z 0 = 0)
    (h : NoIsolated ℓ z) (k : Fin (m + 1)) : ‖z k‖ ≤ 2 * ℓ := by
  obtain ⟨j, hj, h1⟩ := h 0
  rw [h0, zero_sub, norm_neg] at h1
  by_cases hk0 : k = 0
  · rw [hk0, h0, norm_zero]
    positivity
  by_cases hkj : k = j
  · rw [hkj]
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  obtain ⟨i, hi, h2⟩ := h k
  have h3 : ‖z i‖ ≤ ℓ := by
    by_cases hi0 : i = 0
    · rw [hi0, h0, norm_zero]
      positivity
    · have : i = j := by
        have := Fin.val_ne_of_ne hj
        have := Fin.val_ne_of_ne hk0
        have := Fin.val_ne_of_ne hkj
        have := Fin.val_ne_of_ne hi
        have := Fin.val_ne_of_ne hi0
        simp only [Fin.val_zero] at *
        exact Fin.ext (by omega)
      rwa [this]
  have := norm_add_le (z k - z i) (z i)
  rw [sub_add_cancel] at this
  linarith

/-- A sum over one or two points at a distance of at most `2ℓ` from `0`. -/
theorem exists_near_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m ℓ : ℕ) (F : (Fin m → Fin 2 → ℤ) → ℝ) (B : ℝ),
    m ≤ 2 → 1 ≤ ℓ → 0 ≤ B → (∀ p, (∀ j, ‖p j‖ ≤ 2 * ℓ) → |F p| ≤ B) →
    (∀ p, (¬∀ j, ‖p j‖ ≤ 2 * ℓ) → F p = 0) → Summable F ∧ |∑' p, F p| ≤ C * (ℓ : ℝ) ^ 4 * B := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_near
  refine ⟨(1 + 4 * C) ^ 2, by positivity, fun m ℓ F B hm hℓ hB h1 h2 => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨s1, s2⟩ := hC (2 * ℓ) (by omega)
  have h3 := hasSum_prod_fin (m := m) (f := fun _ => near (2 * ℓ)) (fun _ => near_nonneg _)
    fun _ => s1.hasSum
  obtain ⟨h4, h5⟩ := abs_tsum_le (h3.summable.mul_left B) (f := F) fun p => by
    by_cases hp : ∀ j, ‖p j‖ ≤ 2 * ℓ
    · have : ∏ j, near (2 * ℓ) (p j) = 1 := Finset.prod_eq_one fun j _ =>
        near_eq_one (by push_cast; exact hp j)
      rw [this, mul_one]
      exact h1 p hp
    · rw [h2 p hp, abs_zero]
      exact mul_nonneg hB (Finset.prod_nonneg fun j _ => near_nonneg _ _)
  refine ⟨h4, h5.trans ?_⟩
  rw [tsum_mul_left, h3.tsum_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
  have h6 : 0 ≤ ∑' x, near (2 * ℓ) x := tsum_nonneg (near_nonneg _)
  have h7 : ∑' x, near (2 * ℓ) x ≤ (1 + 4 * C) * (ℓ : ℝ) ^ 2 := by
    refine s2.trans ?_
    push_cast
    nlinarith
  have h8 : 1 ≤ (1 + 4 * C) * (ℓ : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ hℓ')
  calc _ ≤ ((1 + 4 * C) * (ℓ : ℝ) ^ 2) ^ m := by gcongr
    _ ≤ ((1 + 4 * C) * (ℓ : ℝ) ^ 2) ^ 2 := pow_le_pow_right₀ h8 hm
    _ = _ := by ring

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G ε K K' : ℝ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

omit [IsProbabilityMeasure μ] in
theorem second_eq_zero (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (hm : m ≤ 2) {p : Fin m → Fin 2 → ℤ} (hp : ¬∀ j, ‖p j‖ ≤ 2 * ℓ) (w : Fin 2 → ℤ) :
    secondMoment K Rm T (meanChain μ D Rm p) w = 0 := by
  obtain ⟨Φ, hΦ⟩ := h.exists_second w
  rw [← hΦ, meanChain_eq_zero hc, map_zero]
  exact fun hn => hp fun j => by
    simpa using norm_le_of_noIsolated hm (z := Fin.cons 0 p) (by simp) hn j.succ

omit [IsProbabilityMeasure μ] in
theorem last_le {m : ℕ} {p : Fin m → Fin 2 → ℤ}
    (hp : ∀ j, ‖p j‖ ≤ 2 * ℓ) (j : Fin (m + 1)) :
    ‖(Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j‖ ≤ 2 * ℓ := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simpa using hp i

/-- The operators of the bonds are at most `G`. -/
theorem Level.osc_le {T : Oper ℓ} (h : Level G K ℓ Rm T) (x : Fin 2 → ℤ) (u : SourceSpace) :
    (Rm x u).osc ≤ G * ‖u‖ := by
  refine (h.bond.osc_le x u).trans ?_
  have hG := h.one_le
  gcongr
  exact mul_le_of_le_one_right (by linarith) (weight_le_one (a := 1) (by norm_num)
    (by linarith [h.length, h.one_le_side]) x)

theorem oscBd_meanChain' (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (p : Fin m → Fin 2 → ℤ) : OscBd (meanChain μ D Rm p) ((2 * A) ^ (m + 1) * G ^ m) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine OscBd.integral (by positivity) (hc.measurable_chainAt _ _) fun b => ?_
  have := oscBd_chain hA (E := fun j => centredAt μ D b
      ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j)) (w := fun _ => G)
    (β := fun j => Rm ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j.castSucc -
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j.succ))
    (fun j => hc.bound b _) (fun _ => by linarith) fun j u => h.osc_le _ u
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem weight_near_le {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ} {p : Fin m → Fin 2 → ℤ}
    (hp : ∀ j, ‖p j‖ ≤ 2 * ℓ) : 1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)
      (Fin.last m))‖ ≤ 5 * G := by
  have := norm_lattice_le ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
  linarith [last_le hp (Fin.last m), h.side, h.one_le]

/-- The size of the terms with two or three corrections. -/
theorem abs_second_near_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    {p : Fin m → Fin 2 → ℤ} (hp : ∀ j, ‖p j‖ ≤ 2 * ℓ) :
    |secondMoment K Rm T (meanChain μ D Rm p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))| ≤
      45 * G ^ 3 * ((2 * A) ^ (m + 1) * G ^ m) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine (h.abs_second_le (by positivity) (oscBd_meanChain' hc h p) _).trans ?_
  calc _ ≤ 9 * G ^ 2 * (5 * G * ((2 * A) ^ (m + 1) * G ^ m)) := by
        gcongr
        exact weight_near_le h hp
    _ = _ := by ring

/-- The difference of these terms between `K` and `K'`. -/
theorem abs_second_near_sub_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Levels G ε K K' ℓ Rm Rm' T)
    (hε1 : ε ≤ 1) {m : ℕ} (hm : m ≤ 2) {p : Fin m → Fin 2 → ℤ} (hp : ∀ j, ‖p j‖ ≤ 2 * ℓ) :
    |secondMoment K' Rm' T (meanChain μ D Rm' p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) -
      secondMoment K Rm T (meanChain μ D Rm p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))| ≤
      900 * G ^ 5 * ((2 * A) ^ (m + 1) * G ^ m) * (K ^ 2)⁻¹ := by
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  set z : Fin (m + 1) → Fin 2 → ℤ := Fin.cons 0 p with hz
  set w := z (Fin.last m) with hw
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set N := (2 * A) ^ (m + 1) * G ^ m with hN
  have hN0 : 0 ≤ N := by positivity
  have hw1 : 1 + ‖latticePoint w‖ ≤ 5 * G := weight_near_le h.fst hp
  have h1 := h.abs_second_sub_le hε1 hN0 (oscBd_meanChain' hc h.snd p) w
  have h2 : OscBd (meanChain μ D Rm' p - meanChain μ D Rm p) (m * (N * (9 * G ^ 2 * δ))) := by
    have e : meanChain μ D Rm' p - meanChain μ D Rm p =
        ∫ b, (chainAt (fun _ => centredAt μ D b) (fun _ => Rm') z -
          chainAt (fun _ => centredAt μ D b) (fun _ => Rm) z) ∂μ :=
      (integral_sub (integrable_of_oscBd
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (bondProd_nonneg _ _ _ _)))
          (hc.measurable_chainAt _ _) fun b =>
        oscBd_chainAt h.snd hA (fun _ z => hc.bound b z) _) (integrable_of_oscBd
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (bondProd_nonneg _ _ _ _)))
          (hc.measurable_chainAt _ _) fun b =>
        oscBd_chainAt h.fst hA (fun _ z => hc.bound b z) _)).symm
    rw [e]
    refine OscBd.integral (by positivity) ((hc.measurable_chainAt _ _).sub
      (hc.measurable_chainAt _ _)) fun b => ?_
    refine oscBd_chain_sub hA hG (by positivity) (fun j => hc.bound b _)
      (fun j u => h.fst.osc_le _ u) (fun j u => h.snd.osc_le _ u) fun j u => ?_
    refine (h.bond _ u).trans ?_
    have h3 := norm_lattice_le (z j.castSucc - z j.succ)
    have h4 := norm_sub_le (z j.castSucc) (z j.succ)
    have h5 := last_le hp j.castSucc
    have h6 := last_le hp j.succ
    have h7 : 1 + ‖latticePoint (z j.castSucc - z j.succ)‖ ≤ 9 * G := by
      linarith [h.fst.side]
    calc _ ≤ G * δ * (9 * G) * ‖u‖ := by gcongr
      _ = _ := by ring
  have h3 := h.fst.abs_second_le (by positivity) h2 w
  obtain ⟨Φ, hΦ⟩ := h.fst.exists_second w
  have e : secondMoment K' Rm' T (meanChain μ D Rm' p) w -
      secondMoment K Rm T (meanChain μ D Rm p) w =
      (secondMoment K' Rm' T (meanChain μ D Rm' p) w -
        secondMoment K Rm T (meanChain μ D Rm' p) w) +
      secondMoment K Rm T (meanChain μ D Rm' p - meanChain μ D Rm p) w := by
    rw [← hΦ, ← hΦ, ← hΦ, map_sub]
    ring
  rw [e]
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  calc _ ≤ 18 * G ^ 2 * δ * ((1 + ‖latticePoint w‖) * N) +
        9 * G ^ 2 * ((1 + ‖latticePoint w‖) * (m * (N * (9 * G ^ 2 * δ)))) :=
        (abs_add_le _ _).trans (add_le_add h1 h3)
    _ ≤ 18 * G ^ 2 * δ * ((5 * G) * N) + 9 * G ^ 2 * ((5 * G) * (2 * (N * (9 * G ^ 2 * δ)))) := by
        gcongr
    _ = 90 * (G ^ 3 * (N * δ)) + 810 * G ^ 5 * (N * δ) := by ring
    _ ≤ 90 * (G ^ 5 * (N * δ)) + 810 * G ^ 5 * (N * δ) := by
        have : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ hG (by norm_num)
        gcongr
    _ = _ := by ring

end

/-- §7.6, for two or three corrections: the size of the terms and the difference. -/
theorem exists_term_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ}
    {A : ℝ} {D : Drift → Oper ℓ} {G ε K K' : ℝ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, Cor μ ℓ A D → ε ≤ 1 →
    Levels G ε K K' ℓ Rm Rm' (∫ d, D d ∂μ) → ∀ m : ℕ, m ≤ 2 →
      |diffusivityTerm μ K Rm D m| ≤ C * G ^ 7 * ((2 * A) ^ (m + 1) * G ^ m) ∧
      |diffusivityTerm μ K' Rm' D m - diffusivityTerm μ K Rm D m| ≤
        C * G ^ 9 * ((2 * A) ^ (m + 1) * G ^ m) * (K ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_near_sum
  refine ⟨900 * C, by positivity, fun {μ _ ℓ A D G ε K K' Rm Rm'} hc hε1 h m hm => ?_⟩
  have hG := h.fst.one_le
  have hA := hc.two_nonneg
  have hℓ : 1 ≤ ℓ := by have := h.fst.three_le; omega
  have hside := h.fst.side
  have hℓ4 : (ℓ : ℝ) ^ 4 ≤ G ^ 4 := by gcongr
  obtain ⟨s1, b1⟩ := hC m ℓ _ _ hm hℓ (by positivity) (fun p hp => abs_second_near_le hc h.fst hp)
    fun p hp => second_eq_zero hc h.fst hm hp _
  obtain ⟨s2, -⟩ := hC m ℓ _ _ hm hℓ (by positivity) (fun p hp => abs_second_near_le hc h.snd hp)
    fun p hp => second_eq_zero hc h.snd hm hp _
  obtain ⟨-, b3⟩ := hC m ℓ _ _ hm hℓ (by positivity)
    (fun p hp => abs_second_near_sub_le hc h hε1 hm hp)
    fun p hp => by rw [second_eq_zero hc h.fst hm hp, second_eq_zero hc h.snd hm hp, sub_zero]
  rw [diffusivityTerm_eq hc h.fst, diffusivityTerm_eq hc h.snd, ← s2.tsum_sub s1]
  have h0 : 0 ≤ C * G ^ 7 * ((2 * A) ^ (m + 1) * G ^ m) := by positivity
  constructor
  · refine b1.trans ?_
    calc _ ≤ C * G ^ 4 * (45 * G ^ 3 * ((2 * A) ^ (m + 1) * G ^ m)) := by gcongr
      _ = 45 * (C * G ^ 7 * ((2 * A) ^ (m + 1) * G ^ m)) := by ring
      _ ≤ 900 * (C * G ^ 7 * ((2 * A) ^ (m + 1) * G ^ m)) := by gcongr; norm_num
      _ = _ := by ring
  · refine b3.trans ?_
    calc _ ≤ C * G ^ 4 * (900 * G ^ 5 * ((2 * A) ^ (m + 1) * G ^ m) * (K ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

end PlanarDrift.FlowDiff
