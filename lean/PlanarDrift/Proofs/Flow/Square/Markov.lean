module

public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Proofs.Good.AssemblyRatioStep
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Order
public import PlanarDrift.Proofs.Flow.Square.Exit

/-! `Flow.Markov.Stmt` (`u.s7.markov`, (7.5), §7.1): a power of the exit probability
is a supersolution, and the maximum principle. If `M = 1`, the set `O` is replaced by `V`; if
`M < 1`, the closure of `V` is a compact subset of `O`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

variable {η r θ : ℝ} {b : Plane → Plane} {O V : Set Plane} {w : Plane → ℝ} {p : Plane → Plane}

/-- The exit probability of an open set, bounded or not, solves `(r⁻²+𝓛)w = 0`. -/
theorem exitProb_sol_loc (hDf : Killed.Difference.Stmt) (hOr : Killed.Order.Stmt)
    (hLaw : Resolvent.Law.Stmt) (hO : IsOpen O) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ContinuousOn (exitProb O η b r) O ∧ ∃ p, IsH1Loc O (exitProb O η b r) p ∧
      IsWeakDriftSol O η b (r ^ 2)⁻¹ 0 (exitProb O η b r) p := by
  have h := hDf O univ η r b hO isOpen_univ (subset_univ _) hr hb hb1 (fun _ => 1) 1 0
    aestronglyMeasurable_const (.of_forall fun x => by simp)
  have e : (fun x => killedMean univ η b r (fun _ => (1 : ℝ)) x -
      killedMean O η b r (fun _ => (1 : ℝ)) x) = exitProb O η b r := by
    ext x
    have := KilledB.isProbabilityMeasure_resolventLaw hLaw (η := η) hr hb hb1 x
    rw [killedMean, killedMean, (hOr O univ η r b hO isOpen_univ (subset_univ _) hr hb hb1).1 x,
      exitProb]
    simp
  rw [e] at h
  exact h

/-- The exit probability of a bounded set is bounded below. -/
theorem exists_exitProb_ge (hDf : Killed.Difference.Stmt) (hOr : Killed.Order.Stmt)
    (hLaw : Resolvent.Law.Stmt) (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ V, m ≤ exitProb V η b r x := by
  obtain ⟨R, hR⟩ := hVb.subset_ball (0 : Plane)
  have hsub : V ⊆ Metric.ball 0 (max R 0 + 1) :=
    hR.trans (Metric.ball_subset_ball (by linarith [le_max_left R 0]))
  have hcl : Metric.closedBall (0 : Plane) (max R 0) ⊆ Metric.ball 0 (max R 0 + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  have hc := (exitProb_sol_loc (η := η) hDf hOr hLaw
    (Metric.isOpen_ball (x := (0 : Plane)) (ε := max R 0 + 1)) hr hb hb1).1
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Plane) (max R 0)).exists_isMinOn
    ⟨0, by simp⟩ (hc.mono hcl)
  have hor := hOr V _ η r b hV (Metric.isOpen_ball (x := (0 : Plane)) (ε := max R 0 + 1)) hsub hr
    hb hb1
  have hor' := hOr _ _ η r b (Metric.isOpen_ball (x := (0 : Plane)) (ε := max R 0 + 1))
    Metric.isOpen_ball le_rfl hr hb hb1
  refine ⟨_, hor'.2.2.2.2 Metric.isBounded_ball x₀, fun x hx => ?_⟩
  exact (hx₀ (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (le_max_left R 0) (hR hx)))).trans (hor.2.1 x).2.2.1

/-- A power of a function in `H¹` with values in `[m,1]`, `m > 0`. -/
theorem isH1_rpow (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hw : IsH1 V w p) {m : ℝ}
    (hm : 0 < m) (hw0 : ∀ x ∈ V, m ≤ w x) (hw1 : ∀ x ∈ V, w x ≤ 1) (s : ℝ) (hs : s ≤ 1) :
    IsH1 V (fun x => w x ^ s) (fun x => (s * w x ^ (s - 1)) • p x) ∧
      ∀ x ∈ V, |w x ^ s| ≤ max 1 (m ^ s) := by
  have hfin : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hVb.measure_lt_top⟩
  have hbd : ∀ x ∈ V, |w x ^ s| ≤ max 1 (m ^ s) := fun x hx => by
    have h0 := hm.trans_le (hw0 x hx)
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le s)]
    rcases le_total 0 s with h | h
    · exact (Real.rpow_le_one h0.le (hw1 x hx) h).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm (hw0 x hx) h).trans (le_max_right _ _)
  refine ⟨?_, hbd⟩
  have hmem : MemLp (fun x => w x ^ s) 2 (volume.restrict V) :=
    MemLp.of_bound (hw.memLp.aestronglyMeasurable.aemeasurable.pow_const s).aestronglyMeasurable
      (max 1 (m ^ s)) ((ae_restrict_iff' hV.measurableSet).2 (.of_forall hbd))
  refine (Bg.H1Chain.proof V hV w p hw (fun t => t ^ s) (fun t => s * t ^ (s - 1))
    (|s| * m ^ (s - 1)) hmem).2 m (fun t ht => ?_) ?_
    ((ae_restrict_iff' hV.measurableSet).2 (.of_forall hw0))
  · have ht0 : 0 < t := hm.trans_le ht
    refine ⟨Real.hasDerivAt_rpow_const (.inl ht0.ne'), ?_⟩
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm ht (by linarith))
      (abs_nonneg _)
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      .inl (hm.trans_le ht).ne')

/-- The equation of the exit probability, tested with an element of `H¹₀`. -/
theorem drift_test (hV : IsOpen V) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hw : IsH1 V w p)
    (hs : IsWeakDriftSol V η b θ 0 w p) {ψ : Plane → ℝ} {q : Plane → Plane} (hψ : IsH10 V ψ q) :
    ∫ x in V, (⟪p x, q x⟫ + (η * ⟪b x, p x⟫ + θ * w x) * ψ x) = 0 := by
  have hp := hw.gradMemLp
  have hQ : MemLp (fun x => -(η * ⟪b x, p x⟫ + θ * w x)) 2 (volume.restrict V) :=
    ((KilledB.memLp_drift hb hb1 hp η).add (hw.memLp.const_mul θ)).neg
  have h1 : IsCoeff V (fun _ => 1) (fun _ => 0) :=
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos, by simp⟩
  have hfl : ∀ x, flux (fun _ => 1) (fun _ => 0) p x = p x := fun x => by simp [flux]
  have hsol : IsWeakSol V (fun _ => 1) (fun _ => 0) 0
      (fun x => -(η * ⟪b x, p x⟫ + θ * w x)) p := by
    intro φ hφ
    have i1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict V) :=
      DirichletAux.integrable_inner hp (hφ.memLp_gradient 2 _)
    have i2 : Integrable (fun x => -(η * ⟪b x, p x⟫ + θ * w x) * φ x) (volume.restrict V) :=
      hQ.integrable_mul (hφ.memLp 2 _)
    have h := hs φ hφ
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h
    simp only [hfl, Pi.zero_apply, inner_zero_left, sub_zero]
    rw [← sub_eq_zero, ← integral_sub i1 i2, ← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  have key := Bg.WeakSolH10.proof V _ _ 0 p _ hV h1 (MemLp.zero) hQ hp hsol ψ q hψ
  have i1 : Integrable (fun x => ⟪p x, q x⟫) (volume.restrict V) :=
    DirichletAux.integrable_inner hp hψ.gradMemLp
  have i2 : Integrable (fun x => -(η * ⟪b x, p x⟫ + θ * w x) * ψ x) (volume.restrict V) :=
    hQ.integrable_mul hψ.memLp
  simp only [hfl, Pi.zero_apply, inner_zero_left, sub_zero] at key
  rw [← sub_eq_zero, ← integral_sub i1 i2] at key
  rw [← key]
  refine integral_congr_ae (.of_forall fun x => ?_)
  ring

/-- §7.1: `(θ+𝓛)w^θ ≥ 0`, if `(1+𝓛)w = 0` and `0 < θ ≤ 1`. -/
theorem rpow_super (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hw : IsH1 V w p) {m : ℝ} (hm : 0 < m) (hw0 : ∀ x ∈ V, m ≤ w x)
    (hw1 : ∀ x ∈ V, w x ≤ 1) (hs : IsWeakDriftSol V η b 1 0 w p) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    {φ : Plane → ℝ} (hφ : IsTest V φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in V, (⟪(θ * w x ^ (θ - 1)) • p x, ∇ φ x⟫ +
      (η * ⟪b x, (θ * w x ^ (θ - 1)) • p x⟫ + θ * w x ^ θ) * φ x) := by
  obtain ⟨hS, _⟩ := isH1_rpow hV hVb hw hm hw0 hw1 (θ - 1) (by linarith [hθ.2])
  have hψ := Bg.H1Cutoff.proof V hV _ _ φ hS hφ
  have key := drift_test hV hb hb1 hw hs hψ
  have hS' := (isH1_rpow hV hVb hw hm hw0 hw1 θ hθ.2).1
  have e0 : ∫ x in V, θ * (⟪p x, φ x • ((θ - 1) * w x ^ (θ - 1 - 1)) • p x +
      w x ^ (θ - 1) • ∇ φ x⟫ + (η * ⟪b x, p x⟫ + 1 * w x) * (φ x * w x ^ (θ - 1))) = 0 := by
    rw [integral_const_mul, key, mul_zero]
  rw [← e0]
  have i1 : Integrable (fun x => θ * (⟪p x, φ x • ((θ - 1) * w x ^ (θ - 1 - 1)) • p x +
      w x ^ (θ - 1) • ∇ φ x⟫ + (η * ⟪b x, p x⟫ + 1 * w x) * (φ x * w x ^ (θ - 1))))
      (volume.restrict V) := by
    refine Integrable.const_mul ?_ θ
    exact (DirichletAux.integrable_inner hw.gradMemLp hψ.gradMemLp).add
      (((KilledB.memLp_drift hb hb1 hw.gradMemLp η).add
        (hw.memLp.const_mul 1)).integrable_mul hψ.memLp)
  have i2 : Integrable (fun x => ⟪(θ * w x ^ (θ - 1)) • p x, ∇ φ x⟫ +
      (η * ⟪b x, (θ * w x ^ (θ - 1)) • p x⟫ + θ * w x ^ θ) * φ x) (volume.restrict V) :=
    KilledB.integrableOn_lhs hV hb hb1 (KilledB.isH1Loc_of_isH1 hS') hφ
  refine integral_mono_ae i1 i2 ((ae_restrict_iff' hV.measurableSet).2 (.of_forall fun x hx => ?_))
  have hw00 : 0 < w x := hm.trans_le (hw0 x hx)
  have e1 : w x * w x ^ (θ - 1) = w x ^ θ := by
    rw [← Real.rpow_one_add' hw00.le (by simpa using hθ.1.ne')]; congr 1; ring
  have h1 : 0 ≤ θ * (1 - θ) * (φ x * w x ^ (θ - 1 - 1) * ‖p x‖ ^ 2) :=
    mul_nonneg (mul_nonneg hθ.1.le (by linarith [hθ.2]))
      (mul_nonneg (mul_nonneg (hφ0 x) (Real.rpow_nonneg hw00.le _)) (sq_nonneg _))
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [← e1]
  linarith

/-- §7.1: the comparison of a solution `W` of `(θ+𝓛)W = 0` with `M w^θ`, if the excess of
`W` over `M w^θ` is at most a function in `H¹₀(V)`. -/
theorem compare (hMax : Good.MaxPrinciple.Stmt) (hη : 0 ≤ η) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hw : IsH1 V w p)
    (hwc : ContinuousOn w V) {m : ℝ} (hm : 0 < m) (hw0 : ∀ x ∈ V, m ≤ w x)
    (hw1 : ∀ x ∈ V, w x ≤ 1) (hs : IsWeakDriftSol V η b 1 0 w p) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    {W : Plane → ℝ} {P : Plane → Plane} (hW : IsH1 V W P) (hWc : ContinuousOn W V)
    (hWs : IsWeakDriftSol V η b θ 0 W P) {M : ℝ} (hM : 0 ≤ M) {g : Plane → ℝ} {q : Plane → Plane}
    (hg : IsH10 V g q) (hbd : ∀ x ∈ V, max (W x - M * w x ^ θ) 0 ≤ g x) :
    ∀ x ∈ V, W x ≤ M * w x ^ θ := by
  obtain ⟨hS, _⟩ := isH1_rpow hV hVb hw hm hw0 hw1 θ hθ.2
  have hMS := hS.const_smul M
  have hu : IsH1 V (fun x => M * w x ^ θ - W x)
      (fun x => M • (θ * w x ^ (θ - 1)) • p x - P x) := hMS.sub hW
  -- the case of the strength zero
  obtain ⟨η', b', hη', hb', hb1', he⟩ : ∃ (η' : ℝ) (b' : Plane → Plane), 0 < η' ∧ Measurable b' ∧
      (∀ x, ‖b' x‖ ≤ 1) ∧ ∀ x v, η' * ⟪b' x, v⟫ = η * ⟪b x, v⟫ := by
    rcases hη.eq_or_lt with h | h
    · exact ⟨1, fun _ => 0, one_pos, measurable_const, by simp, fun x v => by simp [← h]⟩
    · exact ⟨η, b, h, hb, hb1, fun _ _ => rfl⟩
  have hneg : IsH1 V (fun x => max (-(M * w x ^ θ - W x)) 0) _ :=
    (Bg.PositivePart.proof V hV _ _).1 hu.neg
  have h0 := Bg.H10Sandwich.proof V hV _ g _ q hneg hg
    ((ae_restrict_iff' hV.measurableSet).2 (.of_forall fun x hx =>
      ⟨le_max_right _ _, by rw [neg_sub]; exact hbd x hx⟩))
  have key := hMax V η' b' θ hV hVb hη' hb' hb1' hθ.1.le _ _ hu (fun φ hφ hφ0 => ?_) ⟨_, h0⟩
  · have hc : ContinuousOn (fun x => M * w x ^ θ - W x) V :=
      (continuousOn_const.mul (hwc.rpow_const fun x hx => .inl (hm.trans_le (hw0 x hx)).ne')).sub
        hWc
    exact fun x hx => sub_nonneg.1 (nonneg_of_ae_nonneg hV hc key x hx)
  · have i1 := KilledB.integrableOn_lhs (η := η) (θ := θ) hV hb hb1 (KilledB.isH1Loc_of_isH1 hS) hφ
    have i2 := KilledB.integrableOn_lhs (η := η) (θ := θ) hV hb hb1 (KilledB.isH1Loc_of_isH1 hW) hφ
    have h1 := rpow_super hV hVb hb hb1 hw hm hw0 hw1 hs hθ hφ hφ0
    have h2 := hWs φ hφ
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h2
    have h3 : 0 ≤ M * (∫ x in V, (⟪(θ * w x ^ (θ - 1)) • p x, ∇ φ x⟫ +
        (η * ⟪b x, (θ * w x ^ (θ - 1)) • p x⟫ + θ * w x ^ θ) * φ x)) -
        ∫ x in V, (⟪P x, ∇ φ x⟫ + (η * ⟪b x, P x⟫ + θ * W x) * φ x) := by
      rw [h2, sub_zero]; exact mul_nonneg hM h1
    rw [← integral_const_mul, ← integral_sub (i1.const_mul M) i2] at h3
    refine h3.trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_)))
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination (-(M * (θ * w x ^ (θ - 1)) * φ x)) * he x (p x) + φ x * he x (P x)

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- `u.s7.markov`, (7.5), §7.1. -/
theorem Flow.Markov.proof_of (hK : Killed.Solves.Stmt) (hDf : Killed.Difference.Stmt)
    (hOr : Killed.Order.Stmt) : Flow.Markov.Stmt := by
  have hLaw := Resolvent.Law.proof
  have hMax := Good.MaxPrinciple.proof
  intro a K M b O V ha hK1 hb hb1 hO hV hVb hVO hM hfr y hy
  have hK0 : 0 < K := by linarith
  have hθ : (K ^ 2)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hK1)⟩
  obtain ⟨hwc, _, p, hw, hw1, hs⟩ := exitProb_sol (η := a) hK hV hVb one_pos hb hb1
  rw [one_pow, inv_one] at hs
  obtain ⟨m, hm, hge⟩ := exists_exitProb_ge (η := a) hDf hOr hLaw hV hVb one_pos hb hb1
  have hle : ∀ x ∈ V, exitProb V a b 1 x ≤ 1 := fun x _ =>
    ((hOr V V a 1 b hV hV le_rfl one_pos hb hb1).2.1 x).2.2.2
  set θ := (K ^ 2)⁻¹ with hθd
  set w := exitProb V a b 1
  -- `1 - w^θ ≤ 1 - w`
  have hpow : ∀ x ∈ V, w x ≤ w x ^ θ := fun x hx => by
    simpa using Real.rpow_le_rpow_of_exponent_ge (hm.trans_le (hge x hx)) (hle x hx) hθ.2
  have hle1 : ∀ x ∈ V, w x ^ θ ≤ 1 := fun x hx =>
    Real.rpow_le_one (hm.le.trans (hge x hx)) (hle x hx) hθ.1.le
  rw [mul_comm]
  rcases hM.2.eq_or_lt with h1 | h1
  · -- `M = 1`: the set `V` in place of `O`
    obtain ⟨hWc, _, P, hW, _, hWs⟩ := exitProb_sol (η := a) hK hV hVb hK0 hb hb1
    have hW1 : ∀ x, exitProb V a b K x ≤ 1 := fun x =>
      ((hOr V V a K b hV hV le_rfl hK0 hb hb1).2.1 x).2.2.2
    refine (((hOr V O a K b hV hO hVO hK0 hb hb1).2.1 y).2.2.1).trans ?_
    refine compare hMax ha hV hVb hb hb1 hw hwc hm hge hle hs hθ hW hWc hWs hM.1 hw1
      (fun x hx => ?_) y hy
    rw [h1, one_mul]
    exact max_le (by linarith [hW1 x, hpow x hx]) (by linarith [hle x hx])
  · -- `M < 1`: the closure of `V` is in `O`
    have hor := (hOr O O a K b hO hO le_rfl hK0 hb hb1).2.1
    have hcl : closure V ⊆ O := by
      rw [closure_eq_self_union_frontier]
      refine union_subset hVO fun x hx => ?_
      by_contra hxO
      have := hfr x hx
      rw [KilledB.exitProb_of_notMem hK hO hK0 hb hb1 hxO] at this
      linarith
    have hcomp : IsCompact (closure V) := hVb.isCompact_closure
    obtain ⟨hWc, P, hWl, hWs⟩ := exitProb_sol_loc (η := a) hDf hOr hLaw hO hK0 hb hb1
    have hW := hWl.isH1_of_isCompact hO hV hcomp hcl
    have hWs' := KilledB.weakSol_mono hVO hWs
    set W := exitProb O a b K
    have hfin : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hVb.measure_lt_top⟩
    have hWM : IsH1 V (fun x => W x - M) fun x => P x - 0 := hW.sub (IsH1.const M)
    have hpos := (Bg.PositivePart.proof V hV _ _).1 hWM
    have h10 := Bg.H10OfContinuous.proof V hV hVb _ _ hpos
      (((hWc.mono hcl).sub continuousOn_const).sup continuousOn_const)
      fun x hx => max_eq_right (sub_nonpos.2 (hfr x hx))
    refine compare hMax ha hV hVb hb hb1 hw hwc hm hge hle hs hθ hW (hWc.mono hVO) hWs' hM.1
      (h10.add hw1) (fun x hx => ?_) y hy
    have e1 := le_max_left (W x - M) 0
    have e2 := le_max_right (W x - M) 0
    have e3 : M * (1 - w x ^ θ) ≤ 1 * (1 - w x) :=
      mul_le_mul h1.le (by linarith [hpow x hx]) (by linarith [hle1 x hx]) zero_le_one
    change _ ≤ max (W x - M) 0 + (1 - w x)
    exact max_le (by linarith) (by linarith [hle x hx])

end PlanarDrift

end
