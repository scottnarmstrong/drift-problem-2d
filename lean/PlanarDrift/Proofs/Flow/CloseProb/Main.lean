module

public import PlanarDrift.Proofs.Flow.CloseProb.Event
public import PlanarDrift.Proofs.Flow.ComparisonB.CloseDet
public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Flow3

/-! `Flow.Close.Stmt`, (7.26), §7.7, from its deterministic part
`FlowClose.CloseDet`: the bad event has a probability at most `g^{145}`, and there the second
moment is enough. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowCloseProb

open FlowComparison

/-- The numbers for one `g`, with `G = g⁻¹`. -/
theorem numbers {T g K : ℝ} (hT : T * g ^ (1 : ℝ) ≤ g ^ (0 : ℝ)) (hg : 0 < g)
    (hK : K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ))) : T ≤ g⁻¹ ∧ K ^ 3 ≤ 27 * g⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_one, Real.rpow_zero] at hT
    rwa [← one_div, le_div_iff₀ hg]
  · have h1 : (g ^ (-(1 / 3) : ℝ)) ^ 3 = g⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg_one]
      norm_num
    calc K ^ 3 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 3 := by
          have := hK.1
          exact pow_le_pow_left₀ (by linarith) hK.2 3
      _ = _ := by rw [mul_pow, h1]; norm_num

/-- A power of `K` in terms of `G`. -/
theorem const_mul_pow_le {C K G : ℝ} {n k : ℕ} (hK : 1 ≤ K) (h : K ^ 3 ≤ 27 * G)
    (hn : n ≤ 3 * k) : C * K ^ n ≤ 27 ^ k * |C| * G ^ k := by
  calc _ ≤ |C| * K ^ (3 * k) := by
        refine mul_le_mul (le_abs_self C) (pow_le_pow_right₀ hK hn) (by positivity) (abs_nonneg _)
    _ ≤ |C| * (27 * G) ^ k := by rw [pow_mul]; gcongr
    _ = _ := by rw [mul_pow]; ring

theorem ofReal_combine {G x : ℝ} (hG : 10 ^ 6 ≤ G) (hx : 0 ≤ x) (hxG : x ≤ 4 * G) {s : ℝ}
    (hs : s ≤ G ^ 2) :
    ENNReal.ofReal (G ^ 5) + 2 * ENNReal.ofReal x * ENNReal.ofReal (G ^ 5) + ENNReal.ofReal s ≤
      ENNReal.ofReal (G ^ 8) := by
  have hG0 : 0 < G := by linarith
  have hG1 : 1 ≤ G := by linarith
  calc _ ≤ ENNReal.ofReal (G ^ 5) + 2 * ENNReal.ofReal x * ENNReal.ofReal (G ^ 5) +
        ENNReal.ofReal (G ^ 2) := by gcongr
    _ = ENNReal.ofReal (G ^ 5 + 2 * x * G ^ 5 + G ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : G ^ 5 ≤ G ^ 6 := pow_le_pow_right₀ hG1 (by norm_num)
      have h2 : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ hG1 (by norm_num)
      have h3 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ hG1 (by norm_num)
      calc _ ≤ G ^ 6 + 2 * (4 * G) * G ^ 5 + G ^ 6 := by gcongr
        _ = 10 * G ^ 6 := by ring
        _ ≤ G * G ^ 6 := by gcongr; linarith
        _ = G ^ 7 := by ring
        _ ≤ _ := h3

theorem final_sum {G : ℝ} (hG : 10 ^ 6 ≤ G) :
    ENNReal.ofReal (G⁻¹ ^ 42) + (ENNReal.ofReal (G ^ 100)⁻¹ * ENNReal.ofReal (G ^ 20) +
      ENNReal.ofReal (G ^ 100)⁻¹⁻¹ * ENNReal.ofReal (G ^ 145)⁻¹) ≤ ENNReal.ofReal (G⁻¹ ^ 40) := by
  have hG0 : 0 < G := by linarith
  have hG1 : 1 ≤ G := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG1
  have e1 : (G ^ 100)⁻¹ * G ^ 20 = G⁻¹ ^ 80 := by field_simp
  have e2 : (G ^ 100)⁻¹⁻¹ * (G ^ 145)⁻¹ = G⁻¹ ^ 45 := by field_simp
  have h1 : G⁻¹ ^ 80 ≤ G⁻¹ ^ 42 := pow_le_pow_of_le_one (by positivity) h0 (by norm_num)
  have h2 : G⁻¹ ^ 45 ≤ G⁻¹ ^ 42 := pow_le_pow_of_le_one (by positivity) h0 (by norm_num)
  have h3 : G⁻¹ ^ 2 ≤ 1 / 3 := by
    rw [inv_pow, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  rw [e1, e2]
  calc _ ≤ 3 * G⁻¹ ^ 42 := by linarith
    _ = 3 * G⁻¹ ^ 2 * G⁻¹ ^ 40 := by ring
    _ ≤ 1 * G⁻¹ ^ 40 := by gcongr; linarith
    _ = _ := one_mul _

end FlowCloseProb

open FlowCloseProb FlowComparison in
/-- (7.26), §7.7, from the estimate for one realization.
The hypothesis is the lemma `FlowClose.closeDet`; `Proofs/Flow/Close.lean` inserts its proof. -/
theorem Flow.Close.proof_of_closeDet (hCloseDet : FlowClose.CloseDet) :
    Flow.Close.Stmt := by
  obtain ⟨κ, hdet⟩ := hCloseDet
  obtain ⟨δ₀, hδ₀, hMo⟩ := Flow.Moments.proof
  obtain ⟨C₁, hC₁⟩ := hMo 1 60
  obtain ⟨C₂, hC₂⟩ := hMo 2 60
  obtain ⟨D₁, hD₁⟩ := hMo 1 4
  obtain ⟨D₂, hD₂⟩ := hMo 2 4
  refine ⟨κ, 150, fun ω hω L => ?_⟩
  obtain ⟨g₁, hg₁, hdet⟩ := hdet ω hω L
  obtain ⟨C', g₂, hg₂, hmod⟩ := Flow.Modified.proof L
  set c₁ := (27 : ℝ) ^ 80 * |C₁| with hc₁
  set c₂ := (27 : ℝ) ^ 80 * |C₂| with hc₂
  set d₁ := (27 : ℝ) ^ 6 * |D₁| with hd₁
  set d₂ := (27 : ℝ) ^ 6 * |D₂| with hd₂
  have c₁0 : 0 ≤ c₁ := by positivity
  have c₂0 : 0 ≤ c₂ := by positivity
  have d₁0 : 0 ≤ d₁ := by positivity
  have d₂0 : 0 ≤ d₂ := by positivity
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ),
      (10 ^ 6 + (c₁ + c₂ + (d₁ + d₂))) * g ^ (1 : ℝ) ≤ g ^ (0 : ℝ) ∧
      δ₀⁻¹ * g ^ (49 / 100 : ℝ) ≤ g ^ (0 : ℝ) ∧ logs L g * g ^ (1 : ℝ) ≤ g ^ (0 : ℝ) ∧
      logs C' g * g ^ (1 : ℝ) ≤ g ^ (0 : ℝ) := by
    filter_upwards [eventually_const_mul_rpow_le_rpow _ zero_lt_one,
      eventually_const_mul_rpow_le_rpow δ₀⁻¹ (by norm_num : (0 : ℝ) < 49 / 100),
      eventually_logs_mul_rpow_le L zero_lt_one,
      eventually_logs_mul_rpow_le C' zero_lt_one] with g h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨g₃, hg₃, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨min g₁ (min g₂ g₃), lt_min hg₁ (lt_min hg₂ hg₃), ?_⟩
  intro a g σ K A ℓ R D μ _ Q ha hg hr hκ hR hμ hA hD hloc
  have hg0 := hr.g_mem.1
  have hK1 := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have hσ := hr.sigma_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  obtain ⟨e1, e2, e3, e4⟩ := hsub ⟨hg0, hg.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hT, hK3⟩ := numbers e1 hg0 hr.length_mem
  have hLG := (numbers e3 hg0 hr.length_mem).1
  have hCG := (numbers e4 hg0 hr.length_mem).1
  have hdet := hdet a g σ K A ℓ R D ha (hg.trans (min_le_left _ _)) hr hκ hR hD hloc
  have hmod := (hmod g σ K A ℓ R D (hg.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hr hR hD).1 0
  set G := g⁻¹ with hGdef
  have hgG : g = G⁻¹ := (inv_inv g).symm
  have hG : 10 ^ 6 ≤ G := by linarith
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 < G := by linarith
  -- the hypothesis on the cells
  have hη : g ^ (49 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hg0.le hr.g_mem.2.le (by norm_num)
  have hηδ : g ^ (49 / 100 : ℝ) ≤ δ₀ := by
    rw [Real.rpow_zero, inv_mul_le_iff₀ hδ₀, mul_one] at e2
    exact e2
  have hA' : IsAnchored μ a σ δ₀ δ₀ := hA.mono hηδ
    ((Real.rpow_le_rpow_of_exponent_ge hg0 hr.g_mem.2.le (by norm_num)).trans hηδ)
  have hF : FiniteRange μ := hμ.independent
  -- the majorants
  have hK2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
  have p1 : C₁ * K ^ (2 * 1 * 60) ≤ (c₁ + c₂) * G ^ 80 :=
    (const_mul_pow_le hK1 hK3 (k := 80) (by norm_num)).trans (by gcongr; linarith)
  have p2 : C₂ * K ^ (2 * 2 * 60) ≤ (c₁ + c₂) * G ^ 80 :=
    (const_mul_pow_le hK1 hK3 (k := 80) (by norm_num)).trans (by gcongr; linarith)
  have p3 : ∀ d : ℝ, d ≤ G → d * G ^ 6 ≤ G ^ 16 := fun d hd => calc
    _ ≤ G * G ^ 6 := by gcongr
    _ = G ^ 7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hG1 (by norm_num)
  choose F₁ mF₁ bF₁ iF₁ using fun z : Fin 2 → ℤ =>
    hC₁ μ a σ ha hσ hF hA' K ((1 / 2 : ℝ) • latticePoint z) hK1
  choose F₂ mF₂ bF₂ iF₂ using fun z : Fin 2 → ℤ =>
    hC₂ μ a σ ha hσ hF hA' K ((1 / 2 : ℝ) • latticePoint z) hK1
  obtain ⟨H₁, mH₁, bH₁, iH₁⟩ := hD₁ μ a σ ha hσ hF hA' K 0 hK1
  obtain ⟨H₂, mH₂, bH₂, iH₂⟩ := hD₂ μ a σ ha hσ hF hA' K 0 hK1
  have iH₁ := iH₁.trans (ENNReal.ofReal_le_ofReal
    ((const_mul_pow_le hK1 hK3 (k := 6) (by norm_num)).trans (p3 _ (by linarith))))
  have iH₂ := iH₂.trans (ENNReal.ofReal_le_ofReal
    ((const_mul_pow_le hK1 hK3 (k := 6) (by norm_num)).trans (p3 _ (by linarith))))
  simp only [pow_one] at bF₁ bH₁
  -- the bad event
  have hp : g ^ (150 : ℝ) = (G ^ 150)⁻¹ := by
    rw [← inv_pow, ← hgG]
    exact_mod_cast Real.rpow_natCast g 150
  obtain ⟨B, hBm, hB, hoff⟩ := exists_event (μ := μ) (M := ⌈9 * G⌉₊) hG
    (C := c₁ + c₂) (by linarith) (Nat.ceil_lt_add_one (by positivity)).le
    (P := fun z b => IsGoodCell a b σ (g ^ (49 / 100 : ℝ)) (latticePoint z))
    (fun z => hp ▸ hA z) mF₁ mF₂
    (fun z => (iF₁ z).trans (ENNReal.ofReal_le_ofReal p1))
    (fun z => (iF₂ z).trans (ENNReal.ofReal_le_ofReal p2))
  have hM : 9 * G ≤ (⌈9 * G⌉₊ : ℝ) := Nat.le_ceil _
  have hgood : ∀ b ∉ B, ∀ z : Fin 2 → ℤ, ‖latticePoint z‖ ≤ 4 * G →
      IsGoodCell a b σ (g ^ (49 / 100 : ℝ)) (latticePoint z) := fun b hb z hz =>
    (hoff b hb z (mem_box_of_norm_le (by linarith))).1
  have hdisp : ∀ b ∉ B, ∀ x : Plane, ‖x‖ ≤ 4 * G →
      ∫⁻ y, ‖y - x‖ₑ ∂(resolventLaw a b K x) ≤ ENNReal.ofReal (G ^ 5) ∧
      ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw a b K x) ≤ ENNReal.ofReal (G ^ 5) := fun b hb x hx => by
    obtain ⟨z, hz, hxz⟩ := exists_half_cell (M := ⌈9 * G⌉₊) (x := x) (by linarith)
    have := hoff b hb z hz
    exact ⟨(bF₁ z b x hxz).trans this.2.1, (bF₂ z b x hxz).trans this.2.2⟩
  have hs0 : 0 ≤ 4 * σ * K ^ 2 := by have := hσ.1; positivity
  have hs : 4 * σ * K ^ 2 ≤ G ^ 2 := calc
    _ ≤ 4 * 2 * (27 * G) := by
      have := hσ.2
      gcongr
      exact hK2.trans hK3
    _ = 216 * G := by ring
    _ ≤ G * G := by gcongr; linarith
    _ = _ := by ring
  -- the assembly for one function
  have key : ∀ (U : Drift → Plane → ℝ) (w : Drift → LocalSpace ℓ),
      (∀ b, ∀ x ∈ openSquare 0 1, ‖U b x‖ₑ ≤ H₂ b + 2 * H₁ b + ENNReal.ofReal (G ^ 4)) →
      (∀ b, ‖w b‖ ≤ 27 * G ^ 2) →
      (∀ b ∉ B, ∫⁻ x in openSquare 0 1, ‖U b x - (w b).fn x‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 42)) →
      ∫⁻ b, (∫⁻ x in openSquare 0 1, ‖U b x - (w b).fn x‖ₑ ^ 2) ∂μ ≤ ENNReal.ofReal (g ^ 40) := by
    intro U w h1 h2 h3
    have h4 : ∀ b, ENNReal.ofReal (ℓ * ‖w b‖) ≤ ENNReal.ofReal (G ^ 4) := fun b => by
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ G * (27 * G ^ 2) := by
            gcongr
            · exact hr.side_le.trans hLG
            · exact h2 b
        _ = 27 * G ^ 3 := by ring
        _ ≤ G * G ^ 3 := by gcongr; linarith
        _ = _ := by ring
    refine (lintegral_le_of_event (t := (G ^ 100)⁻¹) hBm (by fun_prop)
      (fun b => lintegral_cell_le hℓ (w b) (h1 b) (h4 b)) h3 (by positivity)).trans ?_
    refine le_trans ?_ (hgG ▸ final_sum hG)
    gcongr
    exact majorant_sq_le hG mH₁ mH₂ iH₁ iH₂
  have hx1 : ∀ x ∈ openSquare 0 1, ‖x‖ₑ ≤ 1 := fun x hx => by
    have := norm_sub_lt_one hx
    rw [sub_zero] at this
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 this.le
  have hl0 : 0 ≤ logs C' g := logs_nonneg hg0 hr.g_mem.2.le
  have hKG : K ^ 3 * logs C' g * g ^ (49 / 100 : ℝ) ≤ 27 * G ^ 2 := calc
    _ ≤ 27 * G * G * 1 := by gcongr
    _ = _ := by ring
  have hr0 : 0 ≤ g ^ (49 / 100 : ℝ) := by positivity
  refine ⟨fun i => key (fun b x => resolventMean a b K (fun y => y i) x - x i) _
    (fun b x hx => ?_) (fun b => ?_) fun b hb => ?_,
    key (fun b x => resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2) _
    (fun b x hx => ?_) (fun b => ?_) fun b hb => ?_⟩
  · refine (enorm_coord_mean_le ha hK0 b i x).trans ((bH₁ b x hx).trans ?_)
    refine le_add_right (le_add_left ?_)
    rw [two_mul]
    exact le_self_add
  · refine (((hmod i).2.2 b).1).trans (le_trans ?_ hKG)
    calc _ = K ^ 2 * (logs C' g * g ^ (49 / 100 : ℝ)) := by ring
      _ ≤ K ^ 3 * (logs C' g * g ^ (49 / 100 : ℝ)) := by gcongr
      _ = _ := by ring
  · refine (hdet b (hgood b hb)).1 i fun x hx => ?_
    have h1 := (enorm_coord_mean_le ha hK0 b i x).trans (hdisp b hb x hx).1
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1.trans (pow_le_pow_right₀ hG1 (by norm_num))
  · refine (enorm_sq_mean_le ha hK0 b x hs0).trans ?_
    gcongr
    · exact bH₂ b x hx
    · exact mul_le_of_le_one_right' (hx1 x hx)
    · exact bH₁ b x hx
    · exact hs.trans (pow_le_pow_right₀ hG1 (by norm_num))
  · refine (((hmod 0).2.2 b).2).trans (le_trans (le_of_eq ?_) hKG)
    have : latticePoint 0 = 0 := by ext i; simp [latticePoint]
    rw [this, norm_zero]; ring
  · refine (hdet b (hgood b hb)).2 fun x hx => ?_
    have h1 : ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2‖ₑ ≤
        ENNReal.ofReal (G ^ 8) := by
      refine (enorm_sq_mean_le ha hK0 b x hs0).trans
        (le_trans ?_ (ofReal_combine hG (norm_nonneg x) hx hs))
      rw [ofReal_norm]
      gcongr
      · exact (hdisp b hb x hx).2
      · exact (hdisp b hb x hx).1
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1

end PlanarDrift

end
