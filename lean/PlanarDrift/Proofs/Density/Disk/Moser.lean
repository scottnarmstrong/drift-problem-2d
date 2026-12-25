module

public import PlanarDrift.Proofs.Density.Disk.Truncation
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Statements.Model.Killed

/-! The target `Density.Moser` (Lemma 10.1, §10.1) from the truncation bound: the function
`𝖦1` and the quotient `w⁻¹𝖦*f` solve equations with the leading coefficient `w` and the drifts
`± (∇w + η w b)`, which have no divergence. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensityDisk

open Spaces DirichletAux HarnackProof

/-- A field in `L²` times a function which is bounded in `U` is in `L²`. -/
theorem memLp_smul_of_bound {U : Set Plane} {v : Plane → ℝ} {p : Plane → Plane} {M : ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict U)) (hM : ∀ᵐ x ∂volume.restrict U, |v x| ≤ M)
    (hp : MemLp p 2 (volume.restrict U)) : MemLp (fun x => v x • p x) 2 (volume.restrict U) := by
  refine hp.of_le_mul (c := M) (hv.smul hp.aestronglyMeasurable) (hM.mono fun x hx => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- What the proof of the lemma uses of a positive solution in `B_{3d}(x)`. -/
structure Weight (η : ℝ) (b : Plane → Plane) (x : Plane) (d : ℝ) (w : Plane → ℝ)
    (q : Plane → Plane) (c₀ c₁ : ℝ) : Prop where
  pos : 0 < c₀
  cont : ContinuousOn w (closedBall x d)
  bounds : ∀ y ∈ closedBall x d, c₀ ≤ w y ∧ w y ≤ c₁
  isH1 : IsH1 (ball x d) w q
  memLp : MemLp (fun y => q y + (η * w y) • b y) 2 (volume.restrict (ball x d))
  div : ∀ φ, IsTest (ball x d) φ → ∫ y in ball x d, ⟪q y + (η * w y) • b y, ∇ φ y⟫ = 0

theorem exists_weight {η d : ℝ} {b : Plane → Plane} {x : Plane} (hd : 0 < d) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {w : Plane → ℝ} (hw : w ∈ posSols η b (ball x (3 * d))) :
    ∃ q c₀ c₁, Weight η b x d w q c₀ c₁ := by
  obtain ⟨⟨q, hq⟩, hpos⟩ := hw
  have hsub : closedBall x d ⊆ ball x (3 * d) := closedBall_subset_ball (by linarith)
  have hc := hq.continuousOn.mono hsub
  have hne : (closedBall x d).Nonempty := ⟨x, mem_closedBall_self hd.le⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall x d).exists_isMinOn hne hc
  obtain ⟨y₁, hy₁, hmax⟩ := (isCompact_closedBall x d).exists_isMaxOn hne hc
  have hH : IsH1 (ball x d) w q := isH1_of_isH1Loc isOpen_ball isOpen_ball isBounded_ball
    (closure_ball_subset_closedBall.trans hsub) hq.h1Loc
  have hBV : ball x d ⊆ ball x (3 * d) := ball_subset_closedBall.trans hsub
  refine ⟨q, w y₀, w y₁, hpos _ (hsub hy₀), hc, fun y hy => ⟨hmin hy, hmax hy⟩, hH, ?_,
    fun φ hφ => ?_⟩
  · refine hH.gradMemLp.add ((hH.memLp.const_mul η).of_le_mul (c := 1)
      ((hH.memLp.const_mul η).aestronglyMeasurable.smul hb.aestronglyMeasurable)
      (.of_forall fun y => ?_))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb1 y) (norm_nonneg _)
  · have h := hq.eqn φ (hφ.mono hBV)
    rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hBV fun y hy => by
      rw [hφ.gradient_eq_zero_of_notMem hy.2, inner_zero_right]] at h

variable {η d : ℝ} {b : Plane → Plane} {x : Plane} {w : Plane → ℝ} {q : Plane → Plane} {c₀ c₁ : ℝ}

theorem Weight.ae_bound (h : Weight η b x d w q c₀ c₁) :
    ∀ᵐ y ∂volume.restrict (ball x d), |w y| ≤ c₁ :=
  (ae_restrict_mem measurableSet_ball).mono fun y hy => by
    have h1 := h.bounds y (ball_subset_closedBall hy)
    rw [abs_of_pos (h.pos.trans_le h1.1)]
    exact h1.2

/-- The equation of `𝖦1`, multiplied by `w`. -/
theorem Weight.eq_drift (h : Weight η b x d w q c₀ c₁) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 (ball x d) u p)
    (hs : IsWeakDriftSol (ball x d) η b 0 (fun _ => 1) u p) {φ : Plane → ℝ}
    (hφ : IsTest (ball x d) φ) :
    ∫ y in ball x d, (w y * ⟪p y, ∇ φ y⟫ + ⟪q y + (η * w y) • b y, p y⟫ * φ y) =
      ∫ y in ball x d, |w y| * φ y := by
  have := isFiniteMeasure_disk x d
  have hψ := Bg.H1Cutoff.proof _ isOpen_ball w q φ h.isH1 hφ
  have hbp : MemLp (fun y => η * ⟪b y, p y⟫ + 0 * u y) 2 (volume.restrict (ball x d)) := by
    refine hu.gradMemLp.of_le_mul (c := |η|) (((hb.aestronglyMeasurable.inner
      hu.gradMemLp.aestronglyMeasurable).const_mul η).add
        (hu.memLp.aestronglyMeasurable.const_mul 0)) (.of_forall fun y => ?_)
    rw [zero_mul, add_zero, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (hb1 y)
  have h1 := eq_of_isTest (g := 0) (q := fun _ => 1) hu.gradMemLp MemLp.zero hbp
    (memLp_const 1) (fun φ hφ => by simpa using hs φ hφ) hψ
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (h1.trans (integral_congr_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy => ?_)))
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm (q y)]
    ring
  · simp only [Pi.zero_apply, inner_zero_left, sub_zero, one_mul]
    rw [abs_of_pos (h.pos.trans_le (h.bounds y (ball_subset_closedBall hy)).1), mul_comm]

/-- The quotient `w⁻¹𝖦*f` and its equation. -/
theorem Weight.eq_quotient (h : Weight η b x d w q c₀ c₁) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {f u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 (ball x d) u p)
    {M : ℝ} (hM : ∀ y, |u y| ≤ M) (hs : IsWeakAdjointSol (ball x d) η b 0 f u p) :
    ∃ s, IsH10 (ball x d) (fun y => u y / w y) s ∧ ∀ φ, IsTest (ball x d) φ →
      ∫ y in ball x d, (w y * ⟪s y, ∇ φ y⟫ + ⟪-(q y + (η * w y) • b y), s y⟫ * φ y) =
        ∫ y in ball x d, f y * φ y := by
  have hlow : ∀ᵐ y ∂volume.restrict (ball x d), c₀ ≤ w y :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy =>
      (h.bounds y (ball_subset_closedBall hy)).1
  have hv := (Bg.H1Div.proof _ isOpen_ball u w p q c₀ h.pos h.isH1 hlow (memLp_smul_of_bound
    hu.memLp.aestronglyMeasurable (.of_forall hM) h.isH1.gradMemLp)).2 hu
  refine ⟨_, hv, fun φ hφ => ?_⟩
  have h1 := integral_inner_eq_zero h.memLp h.div
    (Bg.H1Cutoff.proof _ isOpen_ball _ _ φ hv.toIsH1 hφ)
  have h2 := hs φ hφ
  have hub : MemLp (fun y => p y + (η * u y) • b y) 2 (volume.restrict (ball x d)) := by
    refine hu.gradMemLp.add ((hu.memLp.const_mul η).of_le_mul (c := 1)
      ((hu.memLp.const_mul η).aestronglyMeasurable.smul hb.aestronglyMeasurable)
      (.of_forall fun y => ?_))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb1 y) (norm_nonneg _)
  simp only [zero_mul, add_zero] at h2
  rw [← h2, ← sub_zero (∫ y in ball x d, ⟪p y + (η * u y) • b y, ∇ φ y⟫), ← h1,
    ← integral_sub (integrable_inner hub (hφ.memLp_gradient 2 _)) (integrable_inner h.memLp
      (Bg.H1Cutoff.proof _ isOpen_ball _ _ φ hv.toIsH1 hφ).gradMemLp)]
  refine integral_congr_ae (hlow.mono fun y hy => ?_)
  have hwy : w y ≠ 0 := (h.pos.trans_le hy).ne'
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_neg_left, conj_trivial]
  field_simp
  ring

/-- The fourth root of an average. -/
theorem rpow_average_le {g : Plane → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ⨍ y in ball x d, g y ^ 4 ≤ a ^ 4) :
    (⨍ y in ball x d, g y ^ 4) ^ (1 / 4 : ℝ) ≤ a := by
  have h0 : 0 ≤ ⨍ y in ball x d, g y ^ 4 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  refine (Real.rpow_le_rpow h0 h (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

theorem average_const_mul (c : ℝ) (g : Plane → ℝ) :
    ⨍ y in ball x d, c * g y = c * ⨍ y in ball x d, g y := by
  rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem average_pow_nonneg (g : Plane → ℝ) : 0 ≤ ⨍ y in ball x d, g y ^ 4 := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)

/-- The two bounds (10.1) for a solution which is not normalized. -/
theorem weight_norms (hT : Density.Theta.Stmt) (hη : 0 ≤ η) (hd : 0 < d) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hw : w ∈ posSols η b (ball x (3 * d))) :
    (⨍ y in ball x d, |w y| ^ 4) ^ (1 / 4 : ℝ) ≤ w x * theta η b d x ∧
      (⨍ y in ball x d, (w y)⁻¹ ^ 4) ^ (1 / 4 : ℝ) ≤ theta η b d x / w x := by
  obtain ⟨h1, h2⟩ := hT.1 η d b x hη hd hb hb1
  obtain ⟨⟨-, h3⟩, ⟨-, h4⟩, -⟩ := h2 w hw
  have hx : 0 < w x := hw.2 x (mem_ball_self (by linarith))
  have h0 : 0 ≤ theta η b d x := zero_le_one.trans h1
  constructor
  · refine rpow_average_le (by positivity) ?_
    have e : ∀ y, |w y| ^ 4 = w x ^ 4 * (w y / w x) ^ 4 := fun y => by
      rw [← mul_pow, mul_div_cancel₀ _ hx.ne', ← abs_pow, abs_of_nonneg (by positivity)]
    simp only [e]
    rw [average_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · refine rpow_average_le (by positivity) ?_
    have e : ∀ y, (w y)⁻¹ ^ 4 = (w x ^ 4)⁻¹ * (w x / w y) ^ 4 := fun y => by
      rw [div_pow, div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity), inv_pow]
    simp only [e]
    rw [average_const_mul, div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- There is a positive solution in each disk. -/
theorem exists_posSol (hL : Density.LocalTerm.Stmt) (hη : 0 ≤ η) (hd : 0 < d) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) : (posSols η b (ball x d)).Nonempty := by
  rcases hη.eq_or_lt with rfl | hη
  · refine ⟨fun _ => 1, ⟨0, continuousOn_const, fun z l _ => ?_, fun φ _ => by simp⟩,
      fun _ _ => one_pos⟩
    have := isFiniteMeasure_openSquare z l
    exact IsH1.const 1
  · obtain ⟨w, hw, -⟩ := hL.2.1 η 8 (d / 8) b x hη le_rfl (by positivity) hb hb1
    rw [mul_div_cancel₀ d (by norm_num)] at hw
    exact ⟨w, hw⟩

/-- The solutions in `L²` data are bounded. -/
theorem exists_bound (hK : Killed.Kernel.Stmt) (hd : 0 < d) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {f u : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (ball x d)))
    (hu : u = killedSol (ball x d) η b 0 f ∨ u = killedAdjoint (ball x d) η b 0 f) :
    ∃ M : ℝ, ∀ y, |u y| ≤ M := by
  obtain ⟨C, hC⟩ := hK (|η| * d)
  have h := ((hC (ball x d) x d η 0 b isOpen_ball subset_rfl hd le_rfl le_rfl hb hb1).2.2.2 f hf
    u hu).1
  refine ⟨(ENNReal.ofReal (C * d) * eLpNorm f 2 (volume.restrict (ball x d))).toReal, fun y => ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).1 (h y)

end DensityDisk

open DensityDisk

theorem Density.Moser.proof_of (hS : Killed.Solves.Stmt) (hA : Killed.Adjoint.Stmt)
    (hK : Killed.Kernel.Stmt) (hT : Density.Theta.Stmt) (hL : Density.LocalTerm.Stmt) :
    Density.Moser.Stmt := by
  obtain ⟨C, hC⟩ := Density.Truncation.proof
  refine ⟨max C 0, fun η d b x hη hd hb hb1 => ⟨?_, fun f hf0 hf w hw => ?_⟩⟩
  · have := isFiniteMeasure_disk x d
    obtain ⟨w, hw⟩ := exists_posSol (x := x) hL hη (by positivity : 0 < 3 * d) hb hb1
    obtain ⟨q, c₀, c₁, h⟩ := exists_weight hd hb hb1 hw
    have hx : 0 < w x := hw.2 x (mem_ball_self (by linarith))
    have hΘ := (hT.1 η d b x hη hd hb hb1).1
    have m1 : MemLp (fun _ : Plane => (1 : ℝ)) 2 (volume.restrict (ball x d)) := memLp_const 1
    obtain ⟨-, -, hcont, p, hp, hsol, -⟩ :=
      hS (ball x d) η 0 b isOpen_ball (.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _ m1
    obtain ⟨M, hM⟩ := exists_bound (η := η) hK hd hb hb1 m1 (.inl rfl)
    have hw4 : MemLp (fun y => |w y|) 4 (volume.restrict (ball x d)) :=
      MemLp.of_bound h.isH1.memLp.aestronglyMeasurable.norm c₁ (h.ae_bound.mono fun y hy => by
        rwa [Real.norm_eq_abs, abs_abs])
    have key := hC x d w (fun y => |w y|) _ p _ hd h.cont
      (fun y hy => h.pos.trans_le (h.bounds y hy).1) h.memLp h.div (fun y => abs_nonneg _) hw4 hp
      ⟨M, .of_forall hM⟩ fun φ hφ => h.eq_drift hb hb1 hp hsol hφ
    obtain ⟨n1, n2⟩ := weight_norms hT hη hd hb hb1 hw
    have h2 := forall_le_of_ae isOpen_ball hcont continuousOn_const key
    intro y hy
    have e : (killedGreen (ball x d) η b 0 y).real univ =
        killedSol (ball x d) η b 0 (fun _ => 1) y := by simp [killedSol]
    rw [e]
    refine (h2 y hy).trans ?_
    have n0 : 0 ≤ (⨍ y in ball x d, |w y| ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (average_pow_nonneg _) _
    have n0' : 0 ≤ (⨍ y in ball x d, (w y)⁻¹ ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (average_pow_nonneg _) _
    calc _ ≤ max C 0 * d ^ 2 * (theta η b d x / w x) * (w x * theta η b d x) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by field_simp
  · have := isFiniteMeasure_disk x d
    obtain ⟨q, c₀, c₁, h⟩ := exists_weight hd hb hb1 hw
    have hx : 0 < w x := hw.2 x (mem_ball_self (by linarith))
    have hΘ := (hT.1 η d b x hη hd hb hb1).1
    have hf2 : MemLp f 2 (volume.restrict (ball x d)) := hf.mono_exponent (by norm_num)
    obtain ⟨-, -, hcont, p, hp, hsol, -⟩ :=
      hA (ball x d) η 0 b isOpen_ball (.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 f hf2
    obtain ⟨M, hM⟩ := exists_bound (η := η) hK hd hb hb1 hf2 (.inr rfl)
    obtain ⟨s, hs, heq⟩ := h.eq_quotient hb hb1 hp hM hsol
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
    have hin : ∀ y ∈ ball x d, 0 < w y := fun y hy =>
      h.pos.trans_le (h.bounds y (ball_subset_closedBall hy)).1
    have key := hC x d w f _ s _ hd h.cont
      (fun y hy => h.pos.trans_le (h.bounds y hy).1) h.memLp.neg (fun φ hφ => by
        simp only [Pi.neg_apply, inner_neg_left, integral_neg, h.div φ hφ, neg_zero]) hf0 hf hs
      ⟨M / c₀, (ae_restrict_mem measurableSet_ball).mono fun y hy => by
        rw [abs_div, abs_of_pos (hin y hy)]
        exact div_le_div₀ hM0 (hM y) h.pos (h.bounds y (ball_subset_closedBall hy)).1⟩ heq
    have hwc : ContinuousOn w (ball x d) := h.cont.mono ball_subset_closedBall
    have h2 := forall_le_of_ae isOpen_ball (hcont.div hwc fun y hy => (hin y hy).ne')
      continuousOn_const key
    intro y hy
    have h3 : killedAdjoint (ball x d) η b 0 f y / w y ≤ _ := h2 y hy
    rw [div_le_iff₀ (hin y hy)] at h3
    refine h3.trans ?_
    obtain ⟨-, n2⟩ := weight_norms hT hη hd hb hb1 hw
    have n0 : 0 ≤ (⨍ y in ball x d, f y ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (average_pow_nonneg _) _
    have n0' : 0 ≤ (⨍ y in ball x d, (w y)⁻¹ ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (average_pow_nonneg _) _
    have hy0 := (hin y hy).le
    calc _ ≤ max C 0 * d ^ 2 * (theta η b d x / w x) *
          (⨍ y in ball x d, f y ^ 4) ^ (1 / 4 : ℝ) * w y := by
          gcongr
          exact le_max_left _ _
      _ = _ := by ring

end PlanarDrift
