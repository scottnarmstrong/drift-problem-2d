module

public import PlanarDrift.Proofs.Density.Lower.PointLower
public import PlanarDrift.Proofs.Density.Lower.Point

/-! `Density.Trials.Stmt`, Step 2 of the proof of Lemma 10.3, §10.2: the first distance at
which the hypotheses of Lemma 10.2 hold. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensLower

/-- The index `j` succeeds, §10.2. -/
def Succeeds (η γ c r d₀ : ℝ) (x : Plane) (j : ℕ) (b : Drift) : Prop :=
  b ∈ tubeEvent η γ (d₀ / 32 ^ j) x ∧
    max (theta η b (d₀ / 32 ^ j) x) (theta η b (8 * (d₀ / 32 ^ j)) x) ^ 4 ≤
      c * (r / (d₀ / 32 ^ j)) ^ 2

/-- Markov's inequality, §10.2: the probability that `Θ⁴ > t`. -/
theorem measure_theta_gt_le {μ : Measure Drift} {f g : Drift → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ b, 0 ≤ f b) (hg0 : ∀ b, 0 ≤ g b) {p t : ℝ} (hp : 0 < p)
    (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (hf1 : ∫⁻ b, ENNReal.ofReal (f b ^ (16 * p)) ∂μ ≤ ENNReal.ofReal M)
    (hg1 : ∫⁻ b, ENNReal.ofReal (g b ^ (16 * p)) ∂μ ≤ ENNReal.ofReal M) :
    μ {b | t < max (f b) (g b) ^ 4} ≤ ENNReal.ofReal (2 * M * t ^ (-(4 * p))) := by
  have key : ∀ h : Drift → ℝ, Measurable h → (∀ b, 0 ≤ h b) →
      ∫⁻ b, ENNReal.ofReal (h b ^ (16 * p)) ∂μ ≤ ENNReal.ofReal M →
      μ {b | t < h b ^ 4} ≤ ENNReal.ofReal (M * t ^ (-(4 * p))) := by
    intro h hh h0 h1
    have ht' : 0 < t ^ (4 * p) := Real.rpow_pos_of_pos ht _
    calc μ {b | t < h b ^ 4}
        ≤ μ {b | ENNReal.ofReal (t ^ (4 * p)) ≤ ENNReal.ofReal (h b ^ (16 * p))} := by
          refine measure_mono fun b hb => ENNReal.ofReal_le_ofReal ?_
          have hb : t < h b ^ 4 := hb
          calc t ^ (4 * p) ≤ (h b ^ 4) ^ (4 * p) := by gcongr
            _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 b)]; congr 1; push_cast; ring
      _ ≤ (∫⁻ b, ENNReal.ofReal (h b ^ (16 * p)) ∂μ) / ENNReal.ofReal (t ^ (4 * p)) :=
          meas_ge_le_lintegral_div (by fun_prop) (by simpa using ht') ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M / ENNReal.ofReal (t ^ (4 * p)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_div_of_pos ht', Real.rpow_neg ht.le, div_eq_mul_inv]
  have h1 : {b | t < max (f b) (g b) ^ 4} ⊆ {b | t < f b ^ 4} ∪ {b | t < g b ^ 4} := by
    intro b hb
    have hb : t < max (f b) (g b) ^ 4 := hb
    rcases max_choice (f b) (g b) with h | h <;> rw [h] at hb
    exacts [Or.inl hb, Or.inr hb]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (key f hf hf0 hf1) (key g hg hg0 hg1)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- `∑_{m ≤ i < j} 32^{-pi} ≤ 2 · 32^{-pm}`. -/
theorem sum_Ico_geometric_le {p : ℝ} (hp : 1 ≤ p) (m j : ℕ) :
    ∑ i ∈ Finset.Ico m j, ENNReal.ofReal ((32 : ℝ) ^ (-(p * i))) ≤
      ENNReal.ofReal ((32 : ℝ) ^ (-(p * m))) * 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h : ∀ k : ℕ, ENNReal.ofReal ((32 : ℝ) ^ (-(p * (m + k : ℕ)))) =
      ENNReal.ofReal ((32 : ℝ) ^ (-(p * m))) * ENNReal.ofReal ((32 : ℝ) ^ (-(p * k))) := fun k => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    congr 2; push_cast; ring
  simp only [h]
  rw [← Finset.mul_sum]
  exact mul_le_mul_right ((ENNReal.sum_le_tsum _).trans (tsum_geometric_le hp)) _

/-- §10.2, the arithmetic of the bound for `ℙ[J = j]`. -/
theorem trial_arith {p K G : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (hG : 1 ≤ G) (j : ℕ) :
    ENNReal.ofReal ((32 : ℝ) ^ (-(8 * p))) ^ (Finset.Ico ((j + 1) / 2) j).card +
      ∑ i ∈ Finset.Ico ((j + 1) / 2) j, ENNReal.ofReal (K * G * (32 : ℝ) ^ (-(8 * p * i))) ≤
      ENNReal.ofReal (((32 : ℝ) ^ (4 * p) + 2 * K) * G * 32 ^ (-(4 * p * j))) := by
  have h1 : ∀ i : ℕ, ENNReal.ofReal (K * G * (32 : ℝ) ^ (-(8 * p * i))) =
      ENNReal.ofReal (K * G) * ENNReal.ofReal ((32 : ℝ) ^ (-(8 * p * i))) := fun i =>
    ENNReal.ofReal_mul (by positivity)
  simp only [h1]
  rw [← Finset.mul_sum]
  have e1 : ((32 : ℝ) ^ (-(8 * p))) ^ (Finset.Ico ((j + 1) / 2) j).card ≤
      32 ^ (4 * p) * G * 32 ^ (-(4 * p * j)) := by
    rw [Nat.card_Ico, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h2 : (j : ℝ) - 1 ≤ 2 * ((j - (j + 1) / 2 : ℕ) : ℝ) := by
      have : j ≤ 2 * (j - (j + 1) / 2) + 1 := by omega
      have : (j : ℝ) ≤ ((2 * (j - (j + 1) / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    calc (32 : ℝ) ^ (-(8 * p) * ((j - (j + 1) / 2 : ℕ) : ℝ))
        ≤ 32 ^ (4 * p + -(4 * p * j)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * p)])
      _ = 32 ^ (4 * p) * 1 * 32 ^ (-(4 * p * j)) := by rw [Real.rpow_add (by norm_num), mul_one]
      _ ≤ _ := by gcongr
  have e2 : (32 : ℝ) ^ (-(8 * p * ((j + 1) / 2 : ℕ))) ≤ 32 ^ (-(4 * p * j)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : j ≤ 2 * ((j + 1) / 2) := by omega
    have : (j : ℝ) ≤ ((2 * ((j + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith only [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * p)]
  calc _ ≤ ENNReal.ofReal (32 ^ (4 * p) * G * 32 ^ (-(4 * p * j))) +
        ENNReal.ofReal (K * G) * (ENNReal.ofReal ((32 : ℝ) ^ (-(4 * p * j))) * 2) := by
        refine add_le_add ?_ (mul_le_mul_right ((sum_Ico_geometric_le
          (by linarith : (1 : ℝ) ≤ 8 * p) _ _).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal e2) _)) _)
        rw [← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal e1
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; ring

/-- (10.8), §10.2: the bound at an index which succeeds. -/
theorem inv_le_of_success {c Θ s ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hΘ : 0 < Θ) (hs : 1 ≤ s)
    (h1 : Θ ^ 4 ≤ c * s ^ 2) (h2 : c * s⁻¹ ^ 2 * Θ⁻¹ ≤ ρ) : ρ⁻¹ ≤ c⁻¹ * s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have h3 : Θ ≤ s := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hs0.le (h1.trans ?_)
    calc c * s ^ 2 ≤ 1 * s ^ 4 :=
          mul_le_mul hc1.le (pow_le_pow_right₀ hs (by norm_num)) (by positivity) zero_le_one
      _ = _ := one_mul _
  calc ρ⁻¹ ≤ (c * s⁻¹ ^ 2 * Θ⁻¹)⁻¹ := inv_anti₀ (by positivity) h2
    _ = c⁻¹ * s ^ 2 * Θ := by field_simp
    _ ≤ c⁻¹ * s ^ 2 * s := by gcongr
    _ = _ := by ring

/-- §10.2: `r/d ≤ 6 g_r⁻⁵`. -/
theorem ratio_le {r R g G e : ℝ} (hR : 1 ≤ R) (hr : R ≤ r) (hr2 : r ≤ 2 * R) (hg : 0 < g)
    (hgG : g ≤ G) (hg1 : g ≤ 1) :
    r / (min r (max e (G ^ 5 * R)) / 3) ≤ 6 * g ^ (-5 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have e1 : g ^ (-5 : ℝ) = (g ^ 5)⁻¹ := by
    rw [Real.rpow_neg hg.le]; congr 1; exact_mod_cast Real.rpow_natCast g 5
  have hG : 0 < G := hg.trans_le hgG
  have h5 : g ^ 5 ≤ G ^ 5 := by gcongr
  have h51 : g ^ 5 ≤ 1 := pow_le_one₀ hg.le hg1
  have h : g ^ 5 * r / 2 ≤ min r (max e (G ^ 5 * R)) := by
    refine le_min (by linarith only [mul_le_of_le_one_left hr0.le h51, hr0])
      (le_max_of_le_right ?_)
    calc g ^ 5 * r / 2 ≤ g ^ 5 * (2 * R) / 2 := by gcongr
      _ = g ^ 5 * R := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  calc r / (min r (max e (G ^ 5 * R)) / 3) ≤ r / (g ^ 5 * r / 2 / 3) := by gcongr
    _ = _ := by field_simp; norm_num

theorem exists_small (E : ℝ) {c : ℝ} (hc : 0 < c) : ∃ i : ℕ, E / 32 ^ i ≤ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (E / c) (by norm_num : (1 : ℝ) < 32)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hc] at hn
  rw [div_le_iff₀ (by positivity)]
  linarith

end DensLower

open DensLower in
/-- `u.s910.trials`, §10.2. -/
theorem Density.Trials.proof_of (hL : Density.LowerTube.Stmt)
    (hM : Density.ThetaMoments.Stmt) : Density.Trials.Stmt := by
  classical
  obtain ⟨γ, c₁, hγ, hc₁, hc₁1, hsmall, hprob, hmeas⟩ := hL
  obtain ⟨c₂, hc₂, hc₂1, hpoint⟩ := Density.LowerPoint.proof γ hγ
  obtain ⟨CΘ, hCΘ⟩ := Density.Theta.proof.2.1
  intro μ _ Q hμ p hp
  have hQ := hμ.nondegenerate
  obtain ⟨B₁, P₁, hB₁, H1⟩ := hM μ Q hμ (16 * p) (by linarith only [hp])
  obtain ⟨C₂, P₂, H2⟩ := hprob μ Q hμ
  set M := max CΘ 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  set a := min (1 / 8) (√c₂ / M ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have ha8 : a ≤ 1 / 8 := min_le_left _ _
  have haM : M ^ 4 * a ^ 2 ≤ c₂ := by
    have h : a * M ^ 2 ≤ √c₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc M ^ 4 * a ^ 2 = (a * M ^ 2) ^ 2 := by ring
      _ ≤ √c₂ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = c₂ := Real.sq_sqrt hc₂.le
  set K := 2 * c₂ ^ (-(4 * p)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨B₁ + 1, c₂⁻¹ * (6 / a) ^ 3, max (max P₁ P₂) 1, by positivity, by positivity, ?_⟩
  refine (((H1.and H2).and (UnderInduction.of_eventually (P₀ := 1) hQ
    ((eventually_absorb ((32 : ℝ) ^ (4 * p) + 2 * K) (lt_add_one B₁)).and
      ((eventually_le one_pos).and (eventually_const_mul_rpow_le (max C₂ 0) one_pos
        (by positivity : (0 : ℝ) < 32 ^ (-(8 * p)))))))).and
    (UnderInduction.of_small (P₀ := 1) (by positivity : 0 < c₁ / 128))).mono (by simp) ?_
  rintro Cst P η R hP hη hR ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ r ⟨hr, hr2⟩ x
  have hP1 : 1 ≤ P := (le_max_right _ _).trans hP
  have hr0 : 0 < r := by linarith only [hR, hr]
  obtain ⟨hg0, hgK, hg1, -⟩ := h3 r
  set g := coupling η Q r with hg
  set d := min r (max η⁻¹ (coupling η Q R ^ 5 * R)) / 3 with hd
  have hd0 : 0 < d := by positivity
  have hdr : 3 * d ≤ r := by
    have := min_le_left r (max η⁻¹ (coupling η Q R ^ 5 * R)); rw [hd]; linarith only [this]
  have hdm : 3 * d ≤ max η⁻¹ (coupling η Q R ^ 5 * R) := by
    have := min_le_right r (max η⁻¹ (coupling η Q R ^ 5 * R)); rw [hd]; linarith only [this]
  have hrd : r / d ≤ 6 * g ^ (-5 : ℝ) := ratio_le hR hr hr2 hg0 (coupling_anti hη hQ hr) hg1
  set d₀ := a * d with hd₀
  have hd₀0 : 0 < d₀ := by positivity
  have hdi0 : ∀ i : ℕ, 0 < d₀ / 32 ^ i := fun i => by positivity
  have hdi1 : ∀ i : ℕ, 8 * (d₀ / 32 ^ i) ≤ d := fun i => by
    have h : d₀ / 32 ^ i ≤ d₀ := div_le_self hd₀0.le (one_le_pow₀ (by norm_num))
    have : d₀ ≤ 1 / 8 * d := mul_le_mul_of_nonneg_right ha8 hd0.le
    linarith only [h, this]
  have hrdi : ∀ i : ℕ, r / (d₀ / 32 ^ i) = 32 ^ i * (r / d) / a := fun i => by
    rw [hd₀]; field_simp
  have hrd1 : 1 ≤ r / d := (one_le_div hd0).2 (by linarith only [hdr, hd0])
  have hri : ∀ i : ℕ, 32 ^ i ≤ r / (d₀ / 32 ^ i) := fun i => by
    rw [hrdi, le_div_iff₀ ha0]
    calc (32 : ℝ) ^ i * a ≤ 32 ^ i * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [ha8]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hrd1 (by positivity)
  have hri1 : ∀ i : ℕ, 1 ≤ r / (d₀ / 32 ^ i) := fun i =>
    (one_le_pow₀ (by norm_num)).trans (hri i)
  have hθ1 : ∀ (s : ℝ) (b : Drift), 0 < s → 1 ≤ theta η b s x := fun s b hs =>
    (Density.Theta.proof.1 η s b x hη.le hs b.measurable_coe b.norm_value_le).1
  -- the indices which succeed for every realization
  have hsucc : ∀ (i : ℕ) (b : Drift), 8 * η * d₀ / 32 ^ i ≤ c₁ →
      Succeeds η γ c₂ r d₀ x i b := by
    intro i b hi
    have hi' : 8 * (η * (d₀ / 32 ^ i)) ≤ c₁ := le_trans (le_of_eq (by ring)) hi
    have hpos : 0 < η * (d₀ / 32 ^ i) := mul_pos hη (hdi0 i)
    refine ⟨hsmall η _ b x hη.le (hdi0 i) (by linarith only [hi', hpos]) b.measurable_coe
      b.norm_value_le, ?_⟩
    have t1 : theta η b (d₀ / 32 ^ i) x ≤ M := (hCΘ η _ b x hη.le (hdi0 i)
      (by linarith only [hi', hpos, hc₁1])
      b.measurable_coe b.norm_value_le).trans (le_max_left _ _)
    have t2 : theta η b (8 * (d₀ / 32 ^ i)) x ≤ M := (hCΘ η _ b x hη.le
      (by linarith only [hdi0 i]) (by linarith only [hi', hpos, hc₁1]) b.measurable_coe
      b.norm_value_le).trans
      (le_max_left _ _)
    have t3 : 0 ≤ max (theta η b (d₀ / 32 ^ i) x) (theta η b (8 * (d₀ / 32 ^ i)) x) :=
      le_max_of_le_left (zero_le_one.trans (hθ1 _ b (hdi0 i)))
    have t4 : a⁻¹ ≤ r / (d₀ / 32 ^ i) := by
      rw [hrdi, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul (one_le_pow₀ (by norm_num)) hrd1 zero_le_one (by positivity)
    calc _ ≤ M ^ 4 := pow_le_pow_left₀ t3 (max_le t1 t2) 4
      _ = M ^ 4 * a ^ 2 * a⁻¹ ^ 2 := by field_simp
      _ ≤ c₂ * (r / (d₀ / 32 ^ i)) ^ 2 := mul_le_mul haM
          (pow_le_pow_left₀ (inv_nonneg.2 ha0.le) t4 2) (sq_nonneg _) hc₂.le
  have hex : ∃ i : ℕ, 8 * η * d₀ / 32 ^ i ≤ c₁ := exists_small _ hc₁
  have hJ : ∀ b : Drift, ∃ i, Succeeds η γ c₂ r d₀ x i b := fun b =>
    ⟨Nat.find hex, hsucc _ b (Nat.find_spec hex)⟩
  have hθm : ∀ s : ℝ, 0 < s → Measurable fun b : Drift => theta η b s x := fun s hs =>
    Density.Theta.proof.2.2 η s x hη.le hs
  have hWm : ∀ i : ℕ, MeasurableSet (tubeEvent η γ (d₀ / 32 ^ i) x) := fun i =>
    Drift.sigma_le (isOpen_tubeDomain _ x).measurableSet _ (hmeas η _ x hη.le (hdi0 i))
  refine ⟨fun b => Nat.find (hJ b), measurable_find hJ fun i => ?_, fun b => ?_, fun j => ?_⟩
  · have hS : MeasurableSet {b : Drift | max (theta η b (d₀ / 32 ^ i) x)
        (theta η b (8 * (d₀ / 32 ^ i)) x) ^ 4 ≤ c₂ * (r / (d₀ / 32 ^ i)) ^ 2} :=
      measurableSet_le (((hθm _ (hdi0 i)).max (hθm _ (mul_pos (by norm_num) (hdi0 i)))).pow_const 4)
        measurable_const
    exact (hWm i).inter hS
  · -- (10.8)
    obtain ⟨s1, s2⟩ := Nat.find_spec (hJ b)
    set i := Nat.find (hJ b)
    have h := hpoint η r (d₀ / 32 ^ i) _ b x hη hr0 (hdi0 i) b.measurable_coe b.norm_value_le s1
      rfl s2
    rw [← inv_div r] at h
    refine (inv_le_of_success hc₂ hc₂1 (zero_lt_one.trans_le
      (le_max_of_le_left (hθ1 _ b (hdi0 i)))) (hri1 i) s2 h).trans ?_
    calc c₂⁻¹ * (r / (d₀ / 32 ^ i)) ^ 3 = c₂⁻¹ * (32 ^ i * (r / d) / a) ^ 3 := by rw [hrdi]
      _ ≤ c₂⁻¹ * (32 ^ i * (6 * g ^ (-5 : ℝ)) / a) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrd (by positivity)) ha0.le) 3) (inv_nonneg.2 hc₂.le)
      _ = _ := by ring
  · -- the probability
    have hG : 1 ≤ g ^ (-B₁) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (neg_nonpos.2 hB₁.le)
    have hGG : g ^ (-B₁) ≤ g ^ (-(B₁ + 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (by linarith only)
    rcases Nat.lt_or_ge (Nat.find hex) j with hj | hj
    · have : {b : Drift | Nat.find (hJ b) = j} = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => ?_
        have hb : Nat.find (hJ b) = j := hb
        have := Nat.find_min' (hJ b) (hsucc _ b (Nat.find_spec hex))
        omega
      rw [this, measure_empty]
      exact zero_le
    -- the indices `j/2 ≤ i < j`
    set s := Finset.Ico ((j + 1) / 2) j with hs
    have hlt : ∀ i ∈ s, c₁ < 8 * η * d₀ / 32 ^ i := fun i hi =>
      not_le.1 (Nat.find_min hex ((Finset.mem_Ico.1 hi).2.trans_le hj))
    have h16 : ∀ i ∈ s, 16 ≤ d₀ / 32 ^ i := fun i hi => by
      have h5 : 128 * η ≤ c₁ := by linarith only [h4]
      have h6 : 128 * η < 8 * η * d₀ / 32 ^ i := h5.trans_lt (hlt i hi)
      have h7 : 8 * η * d₀ / 32 ^ i = 8 * η * (d₀ / 32 ^ i) := by ring
      rw [h7, show 128 * η = 8 * η * 16 by ring] at h6
      exact (lt_of_mul_lt_mul_left h6 (by positivity)).le
    have hsub : {b : Drift | Nat.find (hJ b) = j} ⊆
        {b | ∀ i ∈ s, b ∉ tubeEvent η γ (d₀ / 32 ^ i) x} ∪
          ⋃ i ∈ s, {b | c₂ * (r / (d₀ / 32 ^ i)) ^ 2 <
            max (theta η b (d₀ / 32 ^ i) x) (theta η b (8 * (d₀ / 32 ^ i)) x) ^ 4} := by
      intro b hb
      have hb : Nat.find (hJ b) = j := hb
      by_cases hc : ∀ i ∈ s, b ∉ tubeEvent η γ (d₀ / 32 ^ i) x
      · exact Or.inl hc
      push Not at hc
      obtain ⟨i, hi, hW⟩ := hc
      refine Or.inr (mem_iUnion₂.2 ⟨i, hi, ?_⟩)
      have h := Nat.find_min (hJ b) (m := i) (by rw [hb]; exact (Finset.mem_Ico.1 hi).2)
      exact not_le.1 fun h' => h ⟨hW, h'⟩
    have hθM : ∀ s : ℝ, 0 < s → s ≤ d →
        ∫⁻ b : Drift, ENNReal.ofReal (theta η b s x ^ (16 * p)) ∂μ ≤
          ENNReal.ofReal (g ^ (-B₁)) := fun s hs0 hs1 => by
      have hsr : s ≤ r := by linarith only [hs1, hdr, hd0]
      refine (h1 s hs0 (by linarith only [hs1, hdm, hd0]) x).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact Real.rpow_le_rpow_of_nonpos hg0 (coupling_anti hη hQ hsr) (neg_nonpos.2 hB₁.le)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine le_trans (add_le_add (measure_all_fail_le hμ hd₀0.le s h16
      (fun i _ => hmeas η _ x hη.le (hdi0 i)) (q := ENNReal.ofReal ((32 : ℝ) ^ (-(8 * p))))
      fun i hi => ?_) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum
        (g := fun i : ℕ => ENNReal.ofReal (K * g ^ (-B₁) * (32 : ℝ) ^ (-(8 * p * i))))
          fun i hi => ?_)))
      ((trial_arith hp hK0 hG j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hgK (by positivity))))
    · -- the event fails
      have hRi : d₀ / 32 ^ i ≤ R := by linarith only [hdi1 i, hdi0 i, hdr, hr2]
      refine (h2 _ ⟨by linarith only [h16 i hi], hRi⟩ x).trans (ENNReal.ofReal_le_ofReal ?_)
      obtain ⟨k0, -, k1, k2⟩ := h3 (d₀ / 32 ^ i)
      refine le_trans ?_ k2
      calc C₂ * coupling η Q (d₀ / 32 ^ i) ^ P ≤ max C₂ 0 * coupling η Q (d₀ / 32 ^ i) ^ P :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg k0.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge k0 k1 hP1)
            (le_max_right _ _)
    · -- the norm is large
      have hθi := measure_theta_gt_le (μ := μ) (hθm _ (hdi0 i))
        (hθm (8 * (d₀ / 32 ^ i)) (mul_pos (by norm_num) (hdi0 i)))
        (fun b => zero_le_one.trans (hθ1 _ b (hdi0 i)))
        (fun b => zero_le_one.trans (hθ1 _ b (mul_pos (by norm_num) (hdi0 i)))) (p := p)
        (t := c₂ * (r / (d₀ / 32 ^ i)) ^ 2) (zero_lt_one.trans_le hp)
        (mul_pos hc₂ (pow_pos (zero_lt_one.trans_le (hri1 i)) 2)) (Real.rpow_nonneg hg0.le _)
        (hθM _ (hdi0 i) (by linarith only [hdi1 i, hdi0 i]))
        (hθM _ (mul_pos (by norm_num) (hdi0 i)) (hdi1 i))
      refine hθi.trans (ENNReal.ofReal_le_ofReal ?_)
      have e : (c₂ * (r / (d₀ / 32 ^ i)) ^ 2) ^ (-(4 * p)) ≤
          c₂ ^ (-(4 * p)) * 32 ^ (-(8 * p * i)) := by
        calc _ ≤ (c₂ * ((32 : ℝ) ^ i) ^ 2) ^ (-(4 * p)) := by
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (hri i) 2) hc₂.le) (by linarith only [hp])
          _ = _ := by
              rw [Real.mul_rpow hc₂.le (by positivity), ← pow_mul, ← Real.rpow_natCast 32,
                ← Real.rpow_mul (by norm_num)]
              congr 2; push_cast; ring
      have h2G : 0 ≤ 2 * g ^ (-B₁) := mul_nonneg zero_le_two (zero_le_one.trans hG)
      calc _ ≤ 2 * g ^ (-B₁) * (c₂ ^ (-(4 * p)) * 32 ^ (-(8 * p * i))) :=
            mul_le_mul_of_nonneg_left e h2G
        _ = _ := by rw [hK]; ring

end PlanarDrift
