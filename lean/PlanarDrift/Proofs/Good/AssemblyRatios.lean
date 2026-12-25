module

public import PlanarDrift.Proofs.Bg.Basic.Disk
public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupSpace

/-! Section 8, assembly of Proposition 8.13 from one step of the contraction,
`Good.RatioStep`: Step 3 of the proof, §8.5. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Positive solutions with zero flux: restriction and differences -/

theorem IsFluxTest.mono {U V : Set Plane} {φ : Plane → ℝ} (h : IsFluxTest V φ) (hVU : V ⊆ U) :
    IsFluxTest U φ := ⟨h.contDiff, h.compact, h.support.trans hVU⟩

theorem setIntegral_fluxTest_mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U)
    {φ : Plane → ℝ} (hφ : IsFluxTest V φ) (F : Plane → Plane) :
    ∫ x in V, ⟪F x, ∇ φ x⟫ = ∫ x in U, ⟪F x, ∇ φ x⟫ :=
  (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ.support h), inner_zero_right]).symm

theorem IsTest.isFluxTest {V : Set Plane} {φ : Plane → ℝ} (h : IsTest V φ) : IsFluxTest V φ := by
  refine ⟨h.contDiff, h.compact, (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans
    h.support⟩
  by_contra hn
  refine hx ?_
  have : φ =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
  rw [gradient, this.fderiv_eq]
  simp

/-- Restriction of a positive solution with zero flux to a smaller open set. -/
theorem fluxSols.mono {η : ℝ} {b : Plane → Plane} {U V : Set Plane} (hU : IsOpen U) (hVU : V ⊆ U)
    {w : Plane → ℝ} (hw : w ∈ fluxSols η b U) : w ∈ fluxSols η b V := by
  obtain ⟨⟨p, hp, hf⟩, hpos⟩ := hw
  have hf' : ∀ φ, IsFluxTest V φ → ∫ x in V, ⟪p x + (η * w x) • b x, ∇ φ x⟫ = 0 := fun φ hφ => by
    rw [setIntegral_fluxTest_mono hU.measurableSet hVU hφ]
    exact hf φ (hφ.mono hVU)
  exact ⟨⟨p, ⟨hp.continuousOn.mono hVU, fun z l h => hp.h1Loc z l (h.trans hVU),
    fun φ hφ => hf' φ hφ.isFluxTest⟩, hf'⟩, fun x hx => hpos x (hVU hx)⟩

theorem posSols.mono {η : ℝ} {b : Plane → Plane} {U V : Set Plane} (hU : IsOpen U) (hVU : V ⊆ U)
    {w : Plane → ℝ} (hw : w ∈ posSols η b U) : w ∈ posSols η b V := by
  obtain ⟨⟨p, hp⟩, hpos⟩ := hw
  refine ⟨⟨p, ⟨hp.continuousOn.mono hVU, fun z l h => hp.h1Loc z l (h.trans hVU), fun φ hφ => ?_⟩⟩,
    fun x hx => hpos x (hVU hx)⟩
  rw [setIntegral_fluxTest_mono hU.measurableSet hVU hφ.isFluxTest]
  exact hp.eqn φ (hφ.mono hVU)

/-- The integrand of the equation is integrable against a test function of (8.8). -/
theorem IsAdjointSol.integrableOn {η : ℝ} {b p : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : IsAdjointSol η b V w p) (hV : IsOpen V) (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    {φ : Plane → ℝ} (hφ : IsFluxTest V φ) :
    IntegrableOn (fun x => ⟪p x + (η * w x) • b x, ∇ φ x⟫) V := by
  have hK : IsCompact (tsupport (∇ φ)) :=
    hφ.compact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by
        by_contra hn
        refine hx ?_
        have : φ =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
        rw [gradient, this.fderiv_eq]
        simp) (isClosed_tsupport φ))
  have hcg : Continuous (∇ φ) := by
    have := hφ.contDiff.continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp this
  have hloc : LocallyIntegrableOn (fun x => p x + (η * w x) • b x) V := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
    have hsub : closure (openSquare x ε) ⊆ V := by
      refine Subset.trans (fun y hy => ?_) hball
      have h1 := closure_openSquare_subset x (show ε < 5 / 4 * ε by linarith) hy
      rw [mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq]
      have h2 := mul_self_le_mul_self (abs_nonneg _) (h1 0).le
      have h3 := mul_self_le_mul_self (abs_nonneg _) (h1 1).le
      nlinarith
    have hH := h.h1Loc x ε hsub
    have hfin := Spaces.isFiniteMeasure_openSquare x ε
    refine ⟨openSquare x ε, mem_nhdsWithin_of_mem_nhds
      ((Spaces.isOpen_openSquare x ε).mem_nhds fun i => by simpa using hε), ?_⟩
    refine (hH.gradMemLp.integrable one_le_two).add ?_
    have h1 : Integrable (fun y => η * w y) (volume.restrict (openSquare x ε)) :=
      (hH.memLp.integrable one_le_two).const_mul η
    refine h1.norm.mono' (h1.aestronglyMeasurable.smul hbm.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb y)
  have hint : IntegrableOn (fun x => p x + (η * w x) • b x) (tsupport (∇ φ)) :=
    hloc.integrableOn_compact_subset hφ.support hK
  have h1 : IntegrableOn (fun x => ⟪p x + (η * w x) • b x, ∇ φ x⟫) (tsupport (∇ φ)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcg.continuousOn
    refine (hint.norm.mul_const M).mono' (hint.aestronglyMeasurable.inner
      hcg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
  exact (integrableOn_iff_integrable_of_support_subset (fun x hx => by
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn]))).1 h1 |>.integrableOn

/-- `w₁ - m w₂` is a positive solution with zero flux where it is positive. -/
theorem fluxSols.sub_const_mul {η : ℝ} {b : Plane → Plane} {V : Set Plane} (hV : IsOpen V)
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) {w₁ w₂ : Plane → ℝ} (h₁ : w₁ ∈ fluxSols η b V)
    (h₂ : w₂ ∈ fluxSols η b V) (m : ℝ) (hm : ∀ x ∈ V, 0 < w₁ x - m * w₂ x) :
    (fun x => w₁ x - m * w₂ x) ∈ fluxSols η b V := by
  obtain ⟨⟨p₁, hp₁, hf₁⟩, -⟩ := h₁
  obtain ⟨⟨p₂, hp₂, hf₂⟩, -⟩ := h₂
  have key : ∀ φ, IsFluxTest V φ → ∫ x in V, ⟪(p₁ x - m • p₂ x) + (η * (w₁ x - m * w₂ x)) • b x,
      ∇ φ x⟫ = 0 := by
    intro φ hφ
    have e : ∀ x, ⟪(p₁ x - m • p₂ x) + (η * (w₁ x - m * w₂ x)) • b x, ∇ φ x⟫ =
        ⟪p₁ x + (η * w₁ x) • b x, ∇ φ x⟫ - m * ⟪p₂ x + (η * w₂ x) • b x, ∇ φ x⟫ := by
      intro x
      rw [← real_inner_smul_left, ← inner_sub_left]
      congr 1
      module
    simp_rw [e]
    rw [integral_sub (hp₁.integrableOn hV hbm hb hφ) ((hp₂.integrableOn hV hbm hb hφ).const_mul m),
      integral_const_mul, hf₁ φ hφ, hf₂ φ hφ, mul_zero, sub_zero]
  refine ⟨⟨fun x => p₁ x - m • p₂ x,
    ⟨?_, fun z l h => ?_, fun φ hφ => key φ hφ.isFluxTest⟩, key⟩, hm⟩
  · exact hp₁.continuousOn.sub (continuousOn_const.mul hp₂.continuousOn)
  · exact (hp₁.h1Loc z l h).sub ((hp₂.h1Loc z l h).const_smul m)

theorem posSols.sub_const_mul {η : ℝ} {b : Plane → Plane} {V : Set Plane} (hV : IsOpen V)
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) {w₁ w₂ : Plane → ℝ} (h₁ : w₁ ∈ posSols η b V)
    (h₂ : w₂ ∈ posSols η b V) (m : ℝ) (hm : ∀ x ∈ V, 0 < w₁ x - m * w₂ x) :
    (fun x => w₁ x - m * w₂ x) ∈ posSols η b V := by
  obtain ⟨⟨p₁, hp₁⟩, -⟩ := h₁
  obtain ⟨⟨p₂, hp₂⟩, -⟩ := h₂
  refine ⟨⟨fun x => p₁ x - m • p₂ x, ⟨?_, fun z l h => ?_, fun φ hφ => ?_⟩⟩, hm⟩
  · exact hp₁.continuousOn.sub (continuousOn_const.mul hp₂.continuousOn)
  · exact (hp₁.h1Loc z l h).sub ((hp₂.h1Loc z l h).const_smul m)
  · have e : ∀ x, ⟪(p₁ x - m • p₂ x) + (η * (w₁ x - m * w₂ x)) • b x, ∇ φ x⟫ =
        ⟪p₁ x + (η * w₁ x) • b x, ∇ φ x⟫ - m * ⟪p₂ x + (η * w₂ x) • b x, ∇ φ x⟫ := by
      intro x
      rw [← real_inner_smul_left, ← inner_sub_left]
      congr 1
      module
    simp_rw [e]
    rw [integral_sub (hp₁.integrableOn hV hbm hb hφ.isFluxTest)
      ((hp₂.integrableOn hV hbm hb hφ.isFluxTest).const_mul m), integral_const_mul, hp₁.eqn φ hφ,
      hp₂.eqn φ hφ, mul_zero, sub_zero]

/-! ### The iteration -/

theorem subset_of_succ_subset {X : Type*} {A : ℕ → Set X} (hA : ∀ j, A (j + 1) ⊆ A j) (n : ℕ) :
    A n ⊆ A 0 := antitone_nat_of_succ_le (f := A) hA (Nat.zero_le n)

/-- (8.11) for `j = 1, …, n`. If `osc_{A (j+1)} f ≤ ε inf_{A (j+1)} (f - m)` whenever
`0 ≤ m < f` in `A j`, then `osc_{A n} f ≤ εⁿ inf_{A n} f`. -/
theorem ratio_iterate {X : Type*} (A : ℕ → Set X) (f : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ j, A (j + 1) ⊆ A j) (hpos : ∀ x ∈ A 0, 0 < f x) (n : ℕ)
    (h : ∀ j < n, ∀ m : ℝ, 0 ≤ m → (∀ x ∈ A j, m < f x) → ∀ x ∈ A (j + 1), ∀ y ∈ A (j + 1),
      ∀ u ∈ A (j + 1), f x - f y ≤ ε * (f u - m)) :
    ∀ j < n, ∀ x ∈ A (j + 1), ∀ y ∈ A (j + 1), ∀ u ∈ A (j + 1),
      f x - f y ≤ ε ^ (j + 1) * f u := by
  have hA0 : ∀ j, ∀ x ∈ A j, 0 < f x := by
    intro j
    induction j with
    | zero => exact hpos
    | succ j ih => exact fun x hx => ih x (hA j hx)
  intro j
  induction j with
  | zero =>
    intro hj x hx y hy u hu
    simpa using h 0 hj 0 le_rfl hpos x hx y hy u hu
  | succ j ih =>
    intro hj x hx y hy u hu
    have ih := ih (Nat.lt_of_succ_lt hj)
    set B := ε ^ (j + 1) * f u with hB
    have hu0 : 0 < f u := hA0 _ u hu
    have hB0 : 0 ≤ B := by positivity
    refine le_of_forall_pos_le_add fun s hs => ?_
    -- `m = max 0 (f u - B - s')` with a small `s'`
    set s' := s / (ε + 1) with hs'
    have hs'0 : 0 < s' := by positivity
    have hm : ∀ z ∈ A (j + 1), max 0 (f u - B - s') < f z := fun z hz =>
      max_lt (hA0 _ z hz) (by linarith [ih u (hA _ hu) z hz u (hA _ hu)])
    have h1 := h (j + 1) hj _ (le_max_left _ _) hm x hx y hy u hu
    have h2 : f u - max 0 (f u - B - s') ≤ B + s' := by
      linarith [le_max_right 0 (f u - B - s')]
    have h3 : ε * s' ≤ s := by
      rw [hs', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc f x - f y ≤ ε * (B + s') := h1.trans (mul_le_mul_of_nonneg_left h2 hε)
      _ = ε ^ (j + 1 + 1) * f u + ε * s' := by rw [hB]; ring
      _ ≤ _ := by linarith

/-- The powers in the last lines of the proof, §8.5. -/
theorem ratio_power {C F : ℝ} {N n : ℕ} (hC : 0 < C) (hN : 8 ≤ N) (hCN : C ^ 4 ≤ N)
    (h2 : F < (N : ℝ) ^ (n + 1)) (hF : 0 < F) :
    (C / N) ^ n ≤ (N : ℝ) ^ (3 / 4 : ℝ) * F ^ (-(3 / 4) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : C ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.pow_rpow_inv_natCast hC.le (show (4 : ℕ) ≠ 0 by norm_num)]
    simpa using Real.rpow_le_rpow (by positivity) hCN (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have h3 : C / N ≤ (N : ℝ) ^ (-(3 / 4) : ℝ) := by
    rw [div_le_iff₀ hN0]
    calc C ≤ (N : ℝ) ^ (1 / 4 : ℝ) := h1
      _ = (N : ℝ) ^ (-(3 / 4) : ℝ) * N := by
        rw [← Real.rpow_add_one hN0.ne']
        norm_num
  calc (C / N) ^ n ≤ ((N : ℝ) ^ (-(3 / 4) : ℝ)) ^ n := by gcongr
    _ = ((N : ℝ) ^ n) ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) n,
        ← Real.rpow_mul hN0.le, mul_comm]
    _ ≤ (F / N) ^ (-(3 / 4) : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [div_le_iff₀ hN0, ← pow_succ]
      exact h2.le
    _ = _ := by
      rw [Real.div_rpow hF.le hN0.le, Real.rpow_neg hN0.le, div_inv_eq_mul, mul_comm]

/-- Proposition 8.13 from one step of the contraction, §8.5. -/
theorem Good.Ratios.proof_of (hR : Good.RatioStep.Stmt) : Good.Ratios.Stmt := by
  obtain ⟨C, hC, hR⟩ := hR
  obtain ⟨N, hN⟩ := exists_nat_ge (max 8 (C ^ 4))
  have hN8' : (8 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN8 : 8 ≤ N := by exact_mod_cast hN8'
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨δ₀, hδ₀, hR⟩ := hR N hN8'
  refine ⟨N, δ₀, (N : ℝ) ^ (3 / 4 : ℝ), hN8, hδ₀, by positivity,
    fun η b a F dp n hNF hF1 hF2 hdp hgp => ?_⟩
  have hF0 : 0 < F := by linarith
  have hbm : Measurable b := Drift.measurable_coe b
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := Drift.norm_value_le b
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    simp at hF2
    linarith
  have hpow : ∀ j : ℕ, (0 : ℝ) < (N : ℝ) ^ j := fun j => by positivity
  -- the last lines
  have fin : ∀ {w₁ w₂ : Plane → ℝ} {x y : Plane}, 0 < w₁ x / w₂ x → 0 < w₁ y / w₂ y →
      w₁ x / w₂ x - w₁ y / w₂ y ≤ (C / N) ^ (n' + 1) * (w₁ y / w₂ y) →
      Real.log (w₁ x / w₂ x) - Real.log (w₁ y / w₂ y) ≤
        (N : ℝ) ^ (3 / 4 : ℝ) * F ^ (-(3 / 4) : ℝ) := by
    intro w₁ w₂ x y hx hy h
    refine le_trans ?_ (ratio_power hC hN8 ((le_max_right _ _).trans hN) hF2 hF0)
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [div_sub_one hy.ne', div_le_iff₀ hy]
    exact h
  have hdiv : ∀ j : ℕ, dp / (N : ℝ) ^ (j + 1) = dp / (N : ℝ) ^ j / N := fun j => by
    rw [pow_succ, div_div]
  have hdiv_le : ∀ j : ℕ, dp / (N : ℝ) ^ (j + 1) ≤ dp / (N : ℝ) ^ j := fun j => by
    rw [hdiv]
    exact div_le_self (by positivity) hN1
  have hmem : ∀ j < n' + 1, j + 1 ∈ Finset.Icc 1 (n' + 1) := fun j hj =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hsub : ∀ {w₁ w₂ : Plane → ℝ} {m : ℝ} {x : Plane}, 0 < w₂ x →
      (w₁ x - m * w₂ x) / w₂ x = w₁ x / w₂ x - m := fun {w₁ w₂ m x} h => by
    field_simp
  constructor
  · intro dm hdm hdmp hgm w₁ hw₁ w₂ hw₂ x y hx1 hx2 hy1 hy2
    have hVo := isOpen_annulus a dm dp
    let A : ℕ → Set Plane := fun j =>
      Nat.rec (annulus a dm dp)
        (fun i _ => {x | (N : ℝ) ^ (i + 1) * dm ≤ dist x a ∧ dist x a ≤ dp / (N : ℝ) ^ (i + 1)}) j
    have hAs : ∀ j, A (j + 1) = {x | (N : ℝ) ^ (j + 1) * dm ≤ dist x a ∧
      dist x a ≤ dp / (N : ℝ) ^ (j + 1)} := fun j => rfl
    -- the open annulus in `A j`
    have hann : ∀ j, annulus a ((N : ℝ) ^ j * dm) (dp / (N : ℝ) ^ j) ⊆ A j := by
      intro j
      cases j with
      | zero => simp [A]
      | succ j => exact fun x hx => ⟨hx.1.le, hx.2.le⟩
    have hann0 : ∀ j, annulus a ((N : ℝ) ^ j * dm) (dp / (N : ℝ) ^ j) ⊆ annulus a dm dp := by
      intro j x hx
      exact ⟨(le_mul_of_one_le_left hdm.le (one_le_pow₀ hN1)).trans_lt hx.1,
        hx.2.trans_le (div_le_self hdp.le (one_le_pow₀ hN1))⟩
    have hAA : ∀ j, A (j + 1) ⊆ A j := by
      intro j x hx
      rw [hAs] at hx
      refine hann j ⟨lt_of_lt_of_le ?_ hx.1, lt_of_le_of_lt hx.2 ?_⟩
      · gcongr
        · linarith
        · omega
      · rw [hdiv]
        exact div_lt_self (by positivity) (by linarith)
    have hpos1 : ∀ x ∈ A 0, 0 < w₁ x / w₂ x := fun x hx => div_pos (hw₁.2 x hx) (hw₂.2 x hx)
    have hN2 : ∀ j ≤ n', (N : ℝ) * ((N : ℝ) ^ j * dm) ≤ dp / (N : ℝ) ^ j / N := by
      intro j hj
      rw [← hdiv, le_div_iff₀ (hpow _)]
      have h1 : dm * F ^ 2 < dp := by
        rwa [inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hdmp
      have h2 : ((N : ℝ) ^ (j + 1)) ^ 2 ≤ F ^ 2 := by
        have : (N : ℝ) ^ (j + 1) ≤ F := (pow_le_pow_right₀ hN1 (by omega)).trans hF1
        gcongr
      calc (N : ℝ) * ((N : ℝ) ^ j * dm) * (N : ℝ) ^ (j + 1) = dm * ((N : ℝ) ^ (j + 1)) ^ 2 := by
            ring
        _ ≤ dm * F ^ 2 := by gcongr
        _ ≤ dp := h1.le
    have hstep : ∀ j < n' + 1, ∀ m : ℝ, 0 ≤ m → (∀ x ∈ A j, m < w₁ x / w₂ x) →
        ∀ x ∈ A (j + 1), ∀ y ∈ A (j + 1), ∀ u ∈ A (j + 1),
        w₁ x / w₂ x - w₁ y / w₂ y ≤ C / N * (w₁ u / w₂ u - m) := by
      intro j hj m _ hm x hx y hy u hu
      have hVj := isOpen_annulus a ((N : ℝ) ^ j * dm) (dp / (N : ℝ) ^ j)
      have hp2 : ∀ x ∈ A (j + 1), 0 < w₂ x := fun x hx =>
        hw₂.2 x (subset_of_succ_subset hAA (j + 1) hx)
      have hv : (fun x => w₁ x - m * w₂ x) ∈
          fluxSols η b (annulus a ((N : ℝ) ^ j * dm) (dp / (N : ℝ) ^ j)) := by
        refine fluxSols.sub_const_mul hVj hbm hb1 (fluxSols.mono hVo (hann0 j) hw₁)
          (fluxSols.mono hVo (hann0 j) hw₂) m
          fun x hx => ?_
        have := hm x (hann j hx)
        rw [lt_div_iff₀ (hw₂.2 x (hann0 j hx))] at this
        linarith
      have e1 : (N : ℝ) * ((N : ℝ) ^ j * dm) = (N : ℝ) ^ (j + 1) * dm := by ring
      have key := (hR η b a (dp / (N : ℝ) ^ j) (by positivity)
        (by rw [← hdiv]; exact hgp _ (hmem j hj))).1 ((N : ℝ) ^ j * dm) (by positivity)
        (hN2 j (by omega)) (by rw [e1]; exact hgm _ (hmem j hj)) _ hv w₂
        (fluxSols.mono hVo (hann0 j) hw₂) x y u
      rw [e1, ← hdiv] at key
      have := key hx.1 hx.2 hy.1 hy.2 hu.1 hu.2
      rw [hsub (hp2 x hx), hsub (hp2 y hy), hsub (hp2 u hu)] at this
      linarith
    have hAn : ∀ z, F * dm ≤ dist z a → dist z a ≤ dp / F → z ∈ A (n' + 1) := fun z h1 h2 =>
      ⟨(mul_le_mul_of_nonneg_right hF1 hdm.le).trans h1,
        h2.trans (div_le_div_of_nonneg_left hdp.le (hpow _) hF1)⟩
    have hsubA : A (n' + 1) ⊆ A 0 := subset_of_succ_subset hAA (n' + 1)
    have hx := hAn x hx1 hx2
    have hy := hAn y hy1 hy2
    exact fin (hpos1 x (hsubA hx)) (hpos1 y (hsubA hy))
      (ratio_iterate A (fun x => w₁ x / w₂ x) (by positivity) hAA hpos1 (n' + 1) hstep n'
        (Nat.lt_succ_self _) x hx y hy y hy)
  · intro w₁ hw₁ w₂ hw₂ x hx y hy
    let A : ℕ → Set Plane := fun j =>
      Nat.rec (ball a dp) (fun i _ => closedBall a (dp / (N : ℝ) ^ (i + 1))) j
    have hann : ∀ j, ball a (dp / (N : ℝ) ^ j) ⊆ A j := by
      intro j
      cases j with
      | zero => simp [A]
      | succ j => exact ball_subset_closedBall
    have hann0 : ∀ j, ball a (dp / (N : ℝ) ^ j) ⊆ ball a dp := fun j =>
      ball_subset_ball (div_le_self hdp.le (one_le_pow₀ hN1))
    have hAA : ∀ j, A (j + 1) ⊆ A j := by
      intro j x hx
      refine hann j (lt_of_le_of_lt (mem_closedBall.1 hx) ?_)
      rw [hdiv]
      exact div_lt_self (by positivity) (by linarith)
    have hpos1 : ∀ x ∈ A 0, 0 < w₁ x / w₂ x := fun x hx => div_pos (hw₁.2 x hx) (hw₂.2 x hx)
    have hstep : ∀ j < n' + 1, ∀ m : ℝ, 0 ≤ m → (∀ x ∈ A j, m < w₁ x / w₂ x) →
        ∀ x ∈ A (j + 1), ∀ y ∈ A (j + 1), ∀ u ∈ A (j + 1),
        w₁ x / w₂ x - w₁ y / w₂ y ≤ C / N * (w₁ u / w₂ u - m) := by
      intro j hj m _ hm x hx y hy u hu
      have hp2 : ∀ x ∈ A (j + 1), 0 < w₂ x := fun x hx =>
        hw₂.2 x (subset_of_succ_subset hAA (j + 1) hx)
      have hv : (fun x => w₁ x - m * w₂ x) ∈ posSols η b (ball a (dp / (N : ℝ) ^ j)) := by
        refine posSols.sub_const_mul isOpen_ball hbm hb1 (posSols.mono isOpen_ball (hann0 j) hw₁)
          (posSols.mono isOpen_ball (hann0 j) hw₂) m fun x hx => ?_
        have := hm x (hann j hx)
        rw [lt_div_iff₀ (hw₂.2 x (hann0 j hx))] at this
        linarith
      have key := (hR η b a (dp / (N : ℝ) ^ j) (by positivity)
        (by rw [← hdiv]; exact hgp _ (hmem j hj))).2 _ hv w₂
        (posSols.mono isOpen_ball (hann0 j) hw₂)
      rw [← hdiv] at key
      have := key x hx y hy u hu
      rw [hsub (hp2 x hx), hsub (hp2 y hy), hsub (hp2 u hu)] at this
      linarith
    have hAn : ball a (dp / F) ⊆ A (n' + 1) := (ball_subset_ball
      (div_le_div_of_nonneg_left hdp.le (hpow _) hF1)).trans ball_subset_closedBall
    have hsubA : A (n' + 1) ⊆ A 0 := subset_of_succ_subset hAA (n' + 1)
    exact fin (hpos1 x (hsubA (hAn hx))) (hpos1 y (hsubA (hAn hy)))
      (ratio_iterate A (fun x => w₁ x / w₂ x) (by positivity) hAA hpos1 (n' + 1) hstep n'
        (Nat.lt_succ_self _) x (hAn hx) y (hAn hy) y (hAn hy))

end PlanarDrift
