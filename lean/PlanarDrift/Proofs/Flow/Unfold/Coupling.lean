module

public import PlanarDrift.Proofs.Flow.Series.Range

/-! The assembly of Proposition 7.10, `Flow.Coupling.Stmt` (§7.6), from `Flow.Unfold.Stmt`,
`Flow.Orders.Stmt`, `Flow.FourDifference.Stmt`, `Flow.FourShort.Stmt` and `Flow.FourLong.Stmt`: the
series over the pairs of chains is cut at 40 corrections, and the factors `γ^{m+m'}` are replaced
by one for four corrections. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PlanarDrift.FlowUnfold

/-! ### The series over the pairs of chains -/

/-- The pairs of chains with at most four corrections. -/
private def low : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0)}

/-- The pairs of chains with at least five and less than 40 corrections. -/
private def mid : Finset (ℕ × ℕ) :=
  (Finset.range 38 ×ˢ Finset.range 38).filter fun p => 3 ≤ p.1 + p.2 ∧ p.1 + p.2 < 38

private theorem disjoint_low_mid : Disjoint low mid := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [low, mid, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Finset.mem_filter] at h1 h2
  omega

private theorem card_mid : (mid.card : ℝ) ≤ 1444 := by
  have h : mid.card ≤ 1444 := (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast h

private theorem le_of_notMem {p : ℕ × ℕ} (h : p ∉ low ∪ mid) : 38 ≤ p.1 + p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [low, mid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  simp only
  omega

private theorem sum_low (f : ℕ × ℕ → ℝ) : ∑ p ∈ low, f p =
    f (0, 0) + f (0, 1) + f (1, 0) + (f (0, 2) + f (1, 1) + f (2, 0)) := by
  simp [low]
  ring

/-- The bounds of the terms at one length. -/
private structure Terms (M e K q Z₀ : ℝ) (Z : ℕ → ℕ → ℝ) : Prop where
  zero : |Z 0 0 - Z₀| ≤ M * e ^ 3
  one : ∀ m m', m + m' = 1 → |Z m m'| ≤ M * e ^ 3
  two : ∀ m m', m + m' = 2 → |Z m m'| ≤ M * e ^ 4 * K
  many : ∀ m m', 3 ≤ m + m' → m + m' < 38 → |Z m m'| ≤ M * e ^ 5 * K
  all : ∀ m m', |Z m m'| ≤ q ^ (m + m' + 2)

variable {M e K K' q q' Z₀ γ γ' S S' τ : ℝ} {Z Z' : ℕ → ℕ → ℝ}

/-- The series up to the terms with more than four corrections. -/
private theorem abs_series_le (h : Terms M e K q Z₀ Z) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ M * e ^ 5 * K)
    (hS : HasSum (fun p : ℕ × ℕ => γ ^ (p.1 + p.2) * Z p.1 p.2) S) :
    |S - (Z 0 0 + γ * Z 0 1 + γ * Z 1 0 +
      (γ ^ 2 * Z 0 2 + γ ^ 2 * Z 1 1 + γ ^ 2 * Z 2 0))| ≤
      1444 * (M * e ^ 5 * K) + 2 ^ 40 * q ^ 40 := by
  have hγ1 (n : ℕ) (x : ℝ) : |γ ^ n * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ.1 n)]
    exact mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hγ.1 hγ.2)
  have h1 := FlowSeries.abs_tail_le (fun p => le_of_notMem) hq0 hq
    (fun p => (hγ1 _ _).trans (h.all p.1 p.2)) hS
  rw [Finset.sum_union disjoint_low_mid, sum_low] at h1
  have h2 : |∑ p ∈ mid, γ ^ (p.1 + p.2) * Z p.1 p.2| ≤ 1444 * (M * e ^ 5 * K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * e ^ 5 * K)
      fun p hp => ?_).trans ?_)
    · rw [mid, Finset.mem_filter] at hp
      exact (hγ1 _ _).trans (h.many _ _ hp.2.1 hp.2.2)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card_mid hB
  simp only [add_zero, zero_add, pow_zero, one_mul, pow_one, Nat.reduceAdd] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The second bound of p.FL.coupling. -/
private theorem abs_sub_le (h : Terms M e K q Z₀ Z) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1) (hK : 1 ≤ K)
    (hτ : 2 ^ 40 * q ^ 40 ≤ τ)
    (hS : HasSum (fun p : ℕ × ℕ => γ ^ (p.1 + p.2) * Z p.1 p.2) S) :
    |S - Z₀| ≤ 1447 * M * (e ^ 3 + e ^ 4 * K) + τ := by
  have h1 := abs_series_le h hq0 hq hγ (by positivity) hS
  have hγ1 (x : ℝ) : |γ * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg hγ.1]; exact mul_le_of_le_one_left (abs_nonneg x) hγ.2
  have hγ2 (x : ℝ) : |γ ^ 2 * x| ≤ |x| := by
    rw [pow_two, mul_assoc]; exact (hγ1 _).trans (hγ1 x)
  have a0 := h.zero
  have a1 := (hγ1 _).trans (h.one 0 1 rfl)
  have a2 := (hγ1 _).trans (h.one 1 0 rfl)
  have a3 := (hγ2 _).trans (h.two 0 2 rfl)
  have a4 := (hγ2 _).trans (h.two 1 1 rfl)
  have a5 := (hγ2 _).trans (h.two 2 0 rfl)
  have h2 : M * e ^ 5 * K ≤ M * e ^ 4 * K := by
    gcongr M * ?_ * K
    exact pow_le_pow_of_le_one he he1 (by norm_num)
  have h3 : 0 ≤ M * e ^ 3 := by positivity
  rw [abs_le] at h1 a0 a1 a2 a3 a4 a5 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2, h3, hτ, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2,
    a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

/-- The third bound of p.FL.coupling. `t = K⁻²`, and `X` is the main term. -/
private theorem abs_diff_le {t E X : ℝ} (h : Terms M e K q Z₀ Z) (h' : Terms M e K' q' Z₀ Z')
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hq0' : 0 ≤ q') (hq' : q' ≤ 1 / 2)
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hγ' : γ' ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hK : 1 ≤ K) (hKK : K ≤ K') (hKK' : K' ≤ 2 * K) (ht0 : 0 ≤ t) (ht : t * K = K⁻¹)
    (hγt : 1 - γ ≤ t) (hγt' : 1 - γ' ≤ t)
    (d0 : |Z' 0 0 - Z 0 0| ≤ M * e ^ 3 * t)
    (d1 : ∀ m m', m + m' = 1 → |Z' m m' - Z m m'| ≤ M * e ^ 3 * t)
    (d2 : |(Z' 0 2 - Z 0 2) + (Z' 1 1 - Z 1 1) + (Z' 2 0 - Z 2 0) + X| ≤ E)
    (hτ : 2 ^ 40 * q ^ 40 ≤ τ) (hτ' : 2 ^ 40 * q' ^ 40 ≤ τ)
    (hS : HasSum (fun p : ℕ × ℕ => γ ^ (p.1 + p.2) * Z p.1 p.2) S)
    (hS' : HasSum (fun p : ℕ × ℕ => γ' ^ (p.1 + p.2) * Z' p.1 p.2) S') :
    |S' - S + X| ≤ E + 5000 * M * (e ^ 3 * t + e ^ 4 * K⁻¹ + e ^ 5 * K) + 2 * τ := by
  have hK0 : 0 < K := by linarith
  have h1 := abs_series_le h hq0 hq hγ (by positivity) hS
  have h1' := abs_series_le h' hq0' hq' hγ' (by have : 0 < K' := by linarith
                                                positivity) hS'
  have b5 : M * e ^ 5 * K' ≤ 2 * (M * e ^ 5 * K) := by
    calc _ ≤ M * e ^ 5 * (2 * K) := by gcongr
      _ = _ := by ring
  have b4 : t * (M * e ^ 4 * K') ≤ 2 * (M * e ^ 4 * K⁻¹) := by
    calc _ ≤ t * (M * e ^ 4 * (2 * K)) := by gcongr
      _ = 2 * (M * e ^ 4 * (t * K)) := by ring
      _ = _ := by rw [ht]
  have b4' : t * (M * e ^ 4 * K) = M * e ^ 4 * K⁻¹ := by rw [← ht]; ring
  -- one correction less than four: the factor changes by `t`
  have key1 (m m' : ℕ) (hm : m + m' = 1) : |γ' * Z' m m' - γ * Z m m'| ≤ 2 * (M * e ^ 3 * t) := by
    have e1 : γ' * Z' m m' - γ * Z m m' = γ' * (Z' m m' - Z m m') + (γ' - γ) * Z m m' := by ring
    have h2 : |γ' - γ| ≤ t := abs_le.2 ⟨by linarith [hγ.2], by linarith [hγ'.2]⟩
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hγ'.1]
    have h3 := mul_le_of_le_one_left (abs_nonneg (Z' m m' - Z m m')) hγ'.2
    have h4 : |γ' - γ| * |Z m m'| ≤ t * (M * e ^ 3) :=
      mul_le_mul h2 (h.one m m' hm) (abs_nonneg _) ht0
    linarith [d1 m m' hm]
  have key2 {δ x B : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (hδt : 1 - δ ≤ t) (hx : |x| ≤ B) :
      |δ ^ 2 * x - x| ≤ 2 * (t * B) := by
    have e1 : δ ^ 2 * x - x = -((1 - δ) * (1 + δ) * x) := by ring
    rw [e1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith [hδ.2] : 0 ≤ 1 - δ),
      abs_of_nonneg (by linarith [hδ.1] : 0 ≤ 1 + δ)]
    calc (1 - δ) * (1 + δ) * |x| ≤ t * 2 * B := by
          gcongr
          · linarith [hδ.1]
          · linarith [hδ.2]
      _ = _ := by ring
  have a1 := key1 0 1 rfl
  have a2 := key1 1 0 rfl
  have c1 := key2 hγ hγt (h.two 0 2 rfl)
  have c2 := key2 hγ hγt (h.two 1 1 rfl)
  have c3 := key2 hγ hγt (h.two 2 0 rfl)
  have c1' := key2 hγ' hγt' (h'.two 0 2 rfl)
  have c2' := key2 hγ' hγt' (h'.two 1 1 rfl)
  have c3' := key2 hγ' hγt' (h'.two 2 0 rfl)
  have p1 : 0 ≤ M * e ^ 3 * t := by positivity
  have p2 : 0 ≤ M * e ^ 4 * K⁻¹ := by positivity
  have p3 : 0 ≤ M * e ^ 5 * K := by positivity
  rw [abs_le] at h1 h1' d0 d2 a1 a2 c1 c2 c3 c1' c2' c3' ⊢
  constructor <;> linarith only [h1.1, h1.2, h1'.1, h1'.2, d0.1, d0.2, d2.1, d2.2, a1.1, a1.2,
    a2.1, a2.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c1'.1, c1'.2, c2'.1, c2'.2, c3'.1, c3'.2,
    b4, b4', b5, hτ, hτ', p1, p2, p3]

/-! ### The pairings -/

/-- The sum over the pairings is the sum over the four long ones up to the others. -/
private theorem abs_pairings_le {m m' : ℕ} (hm : m + m' = 2)
    {f : (Fin (m + 1) ⊕ Fin (m' + 1) → Bool) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, IsPairing c → ¬IsLongPairing c → |f c| ≤ B) :
    |∑ᶠ (c) (_ : IsPairing c), f c - ∑ᶠ (c) (_ : IsLongPairing c), f c| ≤ 16 * B := by
  classical
  have e1 : ∑ᶠ (c) (_ : IsPairing c), f c = ∑ c with IsPairing c, f c :=
    finsum_cond_eq_sum_of_cond_iff f fun _ => by simp
  have e2 : ∑ᶠ (c) (_ : IsLongPairing c), f c = ∑ c with IsLongPairing c, f c :=
    finsum_cond_eq_sum_of_cond_iff f fun _ => by simp
  rw [e1, e2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B
    fun c _ => ?_).trans ?_)
  · by_cases h1 : IsLongPairing c
    · simp [h1, h1.1, hB]
    · by_cases h2 : IsPairing c
      · simpa [h1, h2] using h c h2 h1
      · simp [h1, h2, hB]
  · have h3 : (Finset.univ : Finset (Fin (m + 1) ⊕ Fin (m' + 1) → Bool)).card = 16 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, show m + 1 + (m' + 1) = 4 by omega]
      norm_num
    rw [h3, nsmul_eq_mul]
    norm_num

/-! ### The constants -/

private theorem mul_logs_le {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) (n C : ℕ) (hn : 1 ≤ n) :
    n * logs C g ≤ logs (n * C) g := by
  have h1 := FlowSeries.one_le_base hg
  unfold logs
  push_cast
  rw [mul_assoc]
  gcongr
  exact Nat.le_mul_of_pos_left C hn

end PlanarDrift.FlowUnfold

namespace PlanarDrift

open FlowUnfold in
/-- Proposition 7.10 from its parts. -/
theorem Flow.Coupling.proof_of (H1 : Flow.Unfold.Stmt) (H2 : Flow.Orders.Stmt)
    (H3 : Flow.FourDifference.Stmt) (H4 : Flow.FourShort.Stmt) (H5 : Flow.FourLong.Stmt) :
    Flow.Coupling.Stmt := by
  intro L
  obtain ⟨g₁, hg₁, H1⟩ := H1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := H2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := H3 L
  obtain ⟨C₄, g₄, hg₄, H4⟩ := H4 L
  obtain ⟨C₅, g₅, hg₅, H5⟩ := H5 L
  obtain ⟨g₆, hg₆, H6⟩ := FlowSeries.exists_tail C₂
  set C := C₂ + C₃ + C₄ + C₅ with hC
  refine ⟨5100 * C, min (min g₁ (min g₂ g₃)) (min g₄ (min g₅ g₆)), by positivity,
    fun g σ K K' A ℓ R R' D μ _ Q hg hr hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ := hg
  have hg0 := hr.range.g_mem
  have hK := hr.range.length_mem.1
  have hK0 : 0 < K := by linarith
  have hK' := hK.trans hr.le
  have hr' : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨hr.range', hr.range', le_rfl, by linarith, hr.free', hr.free'⟩
  obtain ⟨o0, ⟨o1, o1'⟩, o2, o3, o4⟩ := H2 g σ K K' A ℓ R R' D μ Q k2 hr hμ hD
  obtain ⟨-, ⟨u1, -⟩, u2, u3, u4⟩ := H2 g σ K' K' A ℓ R' R' D μ Q k2 hr' hμ hD
  have s1 := (H1 g σ K A ℓ R D μ Q k1 hr.range hr.free hμ hD).2
  have s1' := (H1 g σ K' A ℓ R' D μ Q k1 hr.range' hr.free' hμ hD).2
  have t1 := H6 g hg0 k6 K hK hr.range.length_mem.2
  have t1' := H6 g hg0 k6 K' hK' hr.range'.length_mem.2
  set e := g ^ (49 / 100 : ℝ) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hg0.1.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hg0.1.le hg0.2.le (by norm_num)
  set M := logs C g with hM
  have hM0 : 0 ≤ M := FlowSeries.logs_nn hg0 C
  have m2 : logs C₂ g ≤ M := FlowSeries.logs_mono hg0 (by omega)
  have m3 : logs C₃ g ≤ M := FlowSeries.logs_mono hg0 (by omega)
  have m4 : logs C₄ g ≤ M := FlowSeries.logs_mono hg0 (by omega)
  have m5 : logs C₅ g ≤ M := FlowSeries.logs_mono hg0 (by omega)
  have m2' := FlowSeries.logs_nn hg0 C₂
  have he2 := pow_nonneg he0 2
  have he3 := pow_nonneg he0 3
  have he4 := pow_nonneg he0 4
  have he5 := pow_nonneg he0 5
  have le3 : logs C₂ g * e ^ 3 ≤ M * e ^ 3 := mul_le_mul_of_nonneg_right m2 he3
  have le4 : logs C₂ g * e ^ 4 ≤ M * e ^ 4 := mul_le_mul_of_nonneg_right m2 he4
  have le5 : logs C₂ g * e ^ 5 ≤ M * e ^ 5 := mul_le_mul_of_nonneg_right m2 he5
  have hK'0 : 0 ≤ K' := hK0.le.trans hr.le
  have hbig : 5100 * M ≤ logs (5100 * C) g := by
    exact_mod_cast mul_logs_le hg0 5100 C (by norm_num)
  have hM1 : M ≤ logs (5100 * C) g := by linarith
  set Z := fun m m' => strengthTerm μ K (lawBond μ K R D) D m m' with hZ
  set Z' := fun m m' => strengthTerm μ K' (lawBond μ K' R' D) D m m' with hZ'
  have T : Terms M e K (logs C₂ g * e * K) (leadingStrength μ D) Z :=
    ⟨o1.trans le3, fun m m' h => (o2 m m' h).1.trans le3,
      fun m m' h => (o3 m m' h).trans (mul_le_mul_of_nonneg_right le4 hK0.le),
      fun m m' h h1 => ((o4 m m').2 h h1).trans (mul_le_mul_of_nonneg_right le5 hK0.le),
      fun m m' => (o4 m m').1⟩
  have T' : Terms M e K' (logs C₂ g * e * K') (leadingStrength μ D) Z' :=
    ⟨u1.trans le3, fun m m' h => (u2 m m' h).1.trans le3,
      fun m m' h => (u3 m m' h).trans (mul_le_mul_of_nonneg_right le4 hK'0),
      fun m m' h h1 => ((u4 m m').2 h h1).trans (mul_le_mul_of_nonneg_right le5 hK'0),
      fun m m' => (u4 m m').1⟩
  have q0 : 0 ≤ logs C₂ g * e * K := mul_nonneg (mul_nonneg m2' he0) hK0.le
  have q0' : 0 ≤ logs C₂ g * e * K' := mul_nonneg (mul_nonneg m2' he0) hK'0
  have hg3 : 0 ≤ g ^ 3 := pow_nonneg hg0.1.le 3
  set t := (K ^ 2)⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have htK : t * K = K⁻¹ := by rw [ht]; field_simp
  have htt : (K' ^ 2)⁻¹ ≤ t :=
    inv_anti₀ (pow_pos hK0 2) (pow_le_pow_left₀ hK0.le hr.le 2)
  have γm := FlowSeries.gamma_mem hr.range
  have γm' := FlowSeries.gamma_mem hr.range'
  have ht1 : t ≤ K⁻¹ := by
    rw [← htK]; exact le_mul_of_one_le_right ht0 hK
  refine ⟨o0.trans (mul_le_mul_of_nonneg_right (m2.trans hM1) he2), ?_, ?_⟩
  · refine (abs_sub_le T q0 t1.1 γm hM0 he0 he1 hK t1.2 s1).trans ?_
    have : 0 ≤ e ^ 3 + e ^ 4 * K := add_nonneg he3 (mul_nonneg he4 hK0.le)
    have h1 : 1447 * M ≤ logs (5100 * C) g := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 this
    linarith
  -- the four corrections
  have p4 (m m' : ℕ) (hm : m + m' = 2) : |(Z' m m' - Z m m') -
      ∑ᶠ (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (_ : IsLongPairing c),
        (pairingTerm μ K' (lawBond μ K' R' D) D c - pairingTerm μ K (lawBond μ K R D) D c)| ≤
      17 * (M * e ^ 4 * t) := by
    have h1 := (H3 g σ K K' A ℓ R R' D μ Q k3 hr hμ hD m m' hm).2
    have h2 := abs_pairings_le hm (B := M * e ^ 4 * t) (mul_nonneg (mul_nonneg hM0 he4) ht0)
      fun c hc hc' => (H4 g σ K K' A ℓ R R' D μ Q k4 hr hμ hD m m' hm c hc hc').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m4 he4) ht0)
    have h3 : logs C₃ g * e ^ 4 * t ≤ M * e ^ 4 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m3 he4) ht0
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]
  have h5 := H5 g σ K K' A ℓ R R' D μ Q k5 hr hμ hD
  have i4 : 0 ≤ e ^ 4 * K⁻¹ := mul_nonneg he4 (inv_nonneg.2 hK0.le)
  have i5 : 0 ≤ e ^ 5 * K := mul_nonneg he5 hK0.le
  have h5' : logs C₅ g * (e ^ 4 * K⁻¹ + e ^ 5 * K) ≤ M * (e ^ 4 * K⁻¹ + e ^ 5 * K) :=
    mul_le_mul_of_nonneg_right m5 (add_nonneg i4 i5)
  have d2 : |(Z' 0 2 - Z 0 2) + (Z' 1 1 - Z 1 1) + (Z' 2 0 - Z 2 0) +
      leadingStrength μ D ^ 2 / (4 * Real.pi * σ ^ 2) * Real.log (K' / K)| ≤
      M * (e ^ 4 * K⁻¹ + e ^ 5 * K) + 51 * (M * e ^ 4 * K⁻¹) := by
    have a1 := p4 0 2 rfl
    have a2 := p4 1 1 rfl
    have a3 := p4 2 0 rfl
    have h6 : M * e ^ 4 * t ≤ M * e ^ 4 * K⁻¹ :=
      mul_le_mul_of_nonneg_left ht1 (mul_nonneg hM0 he4)
    have h7 := h5.trans h5'
    rw [abs_le] at a1 a2 a3 h7 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, h6, h7.1, h7.2]
  refine (abs_diff_le T T' q0 t1.1 q0' t1'.1 γm γm' hM0 he0 hK hr.le hr.le_two ht0 htK
    (sub_sub_cancel 1 t).le ((sub_sub_cancel 1 (K' ^ 2)⁻¹).le.trans htt)
    (o1'.trans (mul_le_mul_of_nonneg_right le3 ht0))
    (fun m m' h => (o2 m m' h).2.trans (mul_le_mul_of_nonneg_right le3 ht0))
    d2 t1.2 t1'.2 s1 s1').trans ?_
  have i3 : 0 ≤ e ^ 3 * t := mul_nonneg he3 ht0
  have h8 := mul_le_mul_of_nonneg_right hbig (add_nonneg (add_nonneg i3 i4) i5)
  have p1 : 0 ≤ M * (e ^ 3 * t) := mul_nonneg hM0 i3
  have p2 : 0 ≤ M * (e ^ 4 * K⁻¹) := mul_nonneg hM0 i4
  have p3 : 0 ≤ M * (e ^ 5 * K) := mul_nonneg hM0 i5
  linarith only [h8, p1, p2, p3]

end PlanarDrift
