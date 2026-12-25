module

public import PlanarDrift.Proofs.Bg.Basic.Square
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Model.SetupTransfer
public import PlanarDrift.Statements.Excess.Main
public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Statements.Flow.Limit
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Good.Dirichlet

/-! The deduction of Theorems A and B from Theorem 4.1, Proposition 4.3 and Proposition 4.6 (§4.6),
for a
law on the space of drifts. The step to a random drift on a probability space is in
`Proofs/Model/SetupTransfer.lean`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

/-- `g_r → 0`. -/
lemma tendsto_coupling (η Q : ℝ) :
    Tendsto (fun r => coupling η Q r) atTop (𝓝 0) := by
  have h : Tendsto (fun r => (η ^ 2 * Q / (4 * Real.pi))⁻¹ + Real.log r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  refine (tendsto_inv_atTop_zero.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [Function.comp_apply, ← coupling_inv hr, inv_inv]

/-- `g_r log r → 1`. -/
lemma tendsto_coupling_mul_log {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) :
    Tendsto (fun r => coupling η Q r * Real.log r) atTop (𝓝 1) := by
  have h := ((tendsto_coupling η Q).mul_const (η ^ 2 * Q / (4 * Real.pi))⁻¹).const_sub 1
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h1 := coupling_inv (η := η) (Q := Q) hr
  have h2 : coupling η Q r * (coupling η Q r)⁻¹ = 1 := mul_inv_cancel₀ (coupling_pos hη hQ r).ne'
  rw [h1, mul_add] at h2
  linarith

/-- `g_r^{-1/16} ≤ r` for all large `r`. -/
lemma eventually_coupling_rpow_le {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) :
    ∀ᶠ r in atTop, coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r := by
  have h1 : Tendsto (fun r : ℝ => (η ^ 2 * Q / (4 * Real.pi))⁻¹ / r + Real.log r / r) atTop
      (𝓝 (0 + 0)) := (tendsto_const_nhds.div_atTop tendsto_id).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop 1,
    (tendsto_coupling η Q).eventually_le_const one_pos] with r hr hr1 hg1
  have hg := coupling_pos hη hQ r
  calc coupling η Q r ^ (-(1 / 16) : ℝ) ≤ coupling η Q r ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    _ = (η ^ 2 * Q / (4 * Real.pi))⁻¹ + Real.log r := by
        rw [Real.rpow_neg_one, coupling_inv hr1]
    _ ≤ r := by
        rwa [← add_div, div_le_one (by linarith)] at hr

/-- `(ā_r - ahom) log r → 2 ahom`, from the second order of `ā_r - ahom`, §4.6. -/
lemma tendsto_sub_mul_log {η Q C ahom : ℝ} {a : ℝ → ℝ} (hη : 0 < η) (hQ : 0 < Q)
    (h : ∀ r, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
      |a r - ahom - 2 * ahom * coupling η Q r| ≤ C * coupling η Q r ^ (11 / 10 : ℝ)) :
    Tendsto (fun r => (a r - ahom) * Real.log r) atTop (𝓝 (2 * ahom)) := by
  have h1 := tendsto_coupling_mul_log hη hQ
  have h2 : Tendsto (fun r => C * coupling η Q r ^ (1 / 10 : ℝ) * (coupling η Q r * Real.log r))
      atTop (𝓝 0) := by
    have := (((tendsto_coupling η Q).rpow_const (p := (1 / 10 : ℝ))
      (.inr (by norm_num))).const_mul C).mul h1
    simpa using this
  have h3 : Tendsto (fun r => (a r - ahom - 2 * ahom * coupling η Q r) * Real.log r) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1, eventually_coupling_rpow_le hη hQ] with r hr hr2
    have hg := coupling_pos hη hQ r
    have hl := Real.log_nonneg hr
    have h4 : coupling η Q r ^ (11 / 10 : ℝ) =
        coupling η Q r ^ (1 / 10 : ℝ) * coupling η Q r := by
      rw [← Real.rpow_add_one hg.ne']; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
    calc _ ≤ C * coupling η Q r ^ (11 / 10 : ℝ) * Real.log r := by gcongr; exact h r hr hr2
      _ = _ := by rw [h4]; ring
  have h5 := h3.add (h1.const_mul (2 * ahom))
  rw [zero_add, mul_one] at h5
  exact h5.congr fun r => by ring

/-- `𝒮(R)` for all `R`, the limit of `ā_r` and its second order, from Theorem 4.1, Proposition 4.3
and
p.limit. -/
theorem Drift.Limit.proof_of (hI : InductionTheorem.Stmt) (hF : Flow.Running.Stmt)
    (hP : Flow.Limit.Stmt) : Drift.Limit.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cst, P₁, hCst, -, hI⟩ := hI μ Q hQ
  obtain ⟨C, P₂, hF⟩ := hF μ Q hQ
  obtain ⟨CL, P₃, hPL⟩ := hP μ Q hQ
  set C' := max (max C CL) 1 with hC'
  have hC0 : 0 < C' := lt_max_of_lt_right one_pos
  have hCC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hCL : CL ≤ 2 * C' := by
    have : CL ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  refine ⟨Cst, 2 * C', max P₁ (max P₂ P₃), hCst, by positivity, fun P hP => ?_⟩
  obtain ⟨η₁, hη₁, hI⟩ := hI P ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hF⟩ := hF Cst P hCst
    ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨η₄, hη₄, hPL⟩ := hPL Cst P hCst
    ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually ((eventually_le one_pos).and
    ((eventually_const_mul_rpow_le C' (by norm_num : (0 : ℝ) < 3 / 5)
        (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_const_mul_rpow_le C' (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num : (0 : ℝ) < 1 / 2)))) hQ0
  refine ⟨min η₁ (min η₂ (min η₃ η₄)), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩
  simp only [le_min_iff] at hη
  have hind := hI η ⟨hη0, hη.1⟩
  have hg := coupling_pos hη0 hQ0
  have hs := hst η ⟨hη0, hη.2.2.1⟩
  have flow : ∀ s r : ℝ, 1 ≤ s → s ≤ r →
      |(runningCoupling μ η r)⁻¹ - (coupling η Q r)⁻¹| ≤ C' * coupling η Q r ^ (-(9 / 10) : ℝ) ∧
      |runningDiffusivity μ η r - runningDiffusivity μ η s| ≤ C' * coupling η Q s ^ (3 / 5 : ℝ) ∧
      |runningDiffusivity μ η r - 1| ≤ C' * coupling η Q 1 ^ (3 / 5 : ℝ) := by
    intro s r hs1 hsr
    have hr : 1 ≤ r := hs1.trans hsr
    have h1 : r ≤ coupling η Q r ^ (-(1 / 4) : ℝ) * r := le_mul_of_one_le_left (by linarith)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hg r) (hs r).1 (by norm_num))
    obtain ⟨-, a1, a2, a3⟩ := hF η ⟨hη0, hη.2.1⟩ r hr (hind r hr) s r hs1 hsr h1
    have := hg r
    have := hg s
    have := hg 1
    exact ⟨a1.trans (by gcongr), a2.trans (by gcongr), a3.trans (by gcongr)⟩
  have range : ∀ r, 1 ≤ r → |runningDiffusivity μ η r - 1| ≤ 1 / 4 := fun r hr =>
    (flow 1 r le_rfl hr).2.2.trans (hs 1).2.1
  refine ⟨hind, fun r hr => ?_, ?_⟩
  · have := abs_le.1 (range r hr)
    constructor <;> linarith [this.1, this.2]
  -- the limit
  set A : ℝ → ℝ := fun r => runningDiffusivity μ η (max 1 r) with hA
  have hcoup : ∀ r, coupling η Q (max 1 r) = coupling η Q r := fun r => by
    simp [coupling]
  have hdiff : ∀ s r, s ≤ r → |A r - A s| ≤ C' * coupling η Q s ^ (3 / 5 : ℝ) := fun s r hsr => by
    have := (flow (max 1 s) (max 1 r) (le_max_left _ _) (max_le_max le_rfl hsr)).2.1
    rwa [hcoup] at this
  have hzero : Tendsto (fun r => C' * coupling η Q r ^ (3 / 5 : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_coupling η Q).rpow_const (p := (3 / 5 : ℝ)) (.inr (by norm_num))).const_mul
      C'
    simpa using this
  have hcau : CauchySeq A := by
    refine cauchySeq_of_le_tendsto_0 (fun r => 2 * (C' * coupling η Q r ^ (3 / 5 : ℝ)))
      (fun n m N hn hm => ?_) (by simpa using hzero.const_mul 2)
    have h1 := hdiff N n hn
    have h2 := hdiff N m hm
    rw [abs_sub_comm] at h2
    calc dist (A n) (A m) ≤ |A n - A N| + |A N - A m| := by
          rw [Real.dist_eq]; exact abs_sub_le _ _ _
      _ ≤ _ := by linarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim : Tendsto (runningDiffusivity μ η) atTop (𝓝 a) := by
    refine ha.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp only [hA, max_eq_right hr]
  obtain ⟨hrate, hsecond⟩ := hPL η ⟨hη0, hη.2.2.2⟩ hind a hlim
  have hsecond' : ∀ r, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
      |runningDiffusivity μ η r - a - 2 * a * coupling η Q r| ≤
        2 * C' * coupling η Q r ^ (11 / 10 : ℝ) := fun r hr hr2 =>
    (hsecond r hr hr2).trans (by have := hg r; gcongr)
  have hamem : |a - 1| ≤ 1 / 4 := le_of_tendsto ((ha.sub_const _).abs)
    (.of_forall fun r => range _ (le_max_left _ _))
  have hratio : ∀ r, 1 ≤ r → |runningCoupling μ η r / coupling η Q r - 1| ≤
      2 * C' * coupling η Q r ^ (1 / 10 : ℝ) := by
    intro r hr
    have h1 := (flow 1 r le_rfl hr).1
    have g0 := hg r
    set g := coupling η Q r with hgd
    set x := (runningCoupling μ η r)⁻¹ with hx
    have h2 : g ^ (-(9 / 10) : ℝ) = g ^ (1 / 10 : ℝ) * g⁻¹ := by
      rw [← Real.rpow_neg_one g, ← Real.rpow_add g0]; norm_num
    rw [h2, ← mul_assoc] at h1
    have h3 := (hs r).2.2
    have hgi : 0 < g⁻¹ := inv_pos.2 g0
    have h4 : C' * g ^ (1 / 10 : ℝ) * g⁻¹ ≤ 1 / 2 * g⁻¹ := by gcongr
    have h5 : 1 / 2 * g⁻¹ ≤ x := by linarith [(abs_le.1 (h1.trans h4)).1]
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h5
    have h6 : runningCoupling μ η r = x⁻¹ := by rw [hx, inv_inv]
    have h7 : runningCoupling μ η r / g - 1 = (g⁻¹ - x) / x := by
      rw [h6]; field_simp
    rw [h7, abs_div, abs_of_pos hx0, div_le_iff₀ hx0, abs_sub_comm]
    have h8 : 0 ≤ C' * g ^ (1 / 10 : ℝ) := by positivity
    calc |x - g⁻¹| ≤ C' * g ^ (1 / 10 : ℝ) * g⁻¹ := h1
      _ = 2 * C' * g ^ (1 / 10 : ℝ) * (1 / 2 * g⁻¹) := by ring
      _ ≤ _ := by gcongr
  refine ⟨a, ?_, fun r hr => (hrate r hr).trans ?_, hsecond', hratio, ?_,
    tendsto_sub_mul_log hη0 hQ0 hsecond'⟩
  · have := abs_le.1 hamem
    constructor <;> linarith [this.1, this.2]
  · have := hg r
    gcongr
  · have h1 : Tendsto (fun r => runningCoupling μ η r / coupling η Q r) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun r => 2 * C' * coupling η Q r ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
        have := ((tendsto_coupling η Q).rpow_const (p := (1 / 10 : ℝ))
          (.inr (by norm_num))).const_mul (2 * C')
        simpa using this
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [eventually_ge_atTop 1] with r hr using hratio r hr
    have h3 := h1.mul (tendsto_coupling_mul_log hη0 hQ0)
    rw [one_mul] at h3
    refine h3.congr fun r => ?_
    have := (hg r).ne'
    field_simp

/-- The estimate (1.3) for the number `ahom` of Theorem B, §4.6. -/
theorem homogenizesOn_of (hDir : Good.Dirichlet.Stmt)
    (hS : Drift.ShortLength.Stmt) (hCh : Drift.DiffusivityChange.Stmt) (hR : Drift.Rescale.Stmt)
    (hD : Killed.Data.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hQ : 0 < Q) {η₀ C : ℝ} (hC : 0 < C) (hη₀ : η₀ ≤ 1) {ahom : ℝ → ℝ}
    (hahom : ∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4 : ℝ) (4 / 3))
    (hσ : ∀ η ∈ Ioc 0 η₀, ∀ r : ℝ, 1 ≤ r →
      runningDiffusivity μ η r ∈ Icc (3 / 4 : ℝ) (4 / 3) ∧ coupling η Q r ≤ 1 ∧
        |runningDiffusivity μ η r - ahom η| ≤ C * coupling η Q r ^ (3 / 5 : ℝ))
    (hgood : ∀ ε δ₀ : ℝ, 0 < ε → 0 < δ₀ → ∃ c₀ C : ℝ, 0 < c₀ ∧ ∀ η ∈ Ioc 0 η₀,
      ∀ r : ℝ, 1 < r → coupling η Q r ≤ c₀ →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ C * Real.log r ^ (-(1 / 2) : ℝ) ∧
          μ {b | ¬IsGoodAt μ η r δ 0 r b} ≤ ENNReal.ofReal ε) :
    HomogenizesOn μ η₀ ahom := by
  refine ⟨hahom, fun U hU ε hε => ?_⟩
  obtain ⟨K, hK, hV⟩ := Basic.exists_dilation hU.isBounded
  obtain ⟨r1, r2, r3, r4⟩ := hR U K hU.isOpen hK
  set V := (K • ·) ⁻¹' U with hVd
  obtain ⟨δ₀, Cd, hδ₀, hCd, hDir⟩ := hDir V (r1 hU) hV
  obtain ⟨c₀, Cg, hc₀, hgood⟩ := hgood ε δ₀ hε hδ₀
  obtain ⟨Cs, hCs, hS⟩ := hS U hU.isOpen hU.isBounded (Real.exp c₀⁻¹)
  obtain ⟨Cc, hCc, hCh⟩ := hCh U hU.isOpen hU.isBounded
  have widen : Icc (3 / 4 : ℝ) (4 / 3) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hK0 : 0 < K := by linarith
  refine ⟨max (2 * Cs * c₀⁻¹ ^ (1 / 2 : ℝ)) (K ^ 3 * Cd * Cg + Cc * C), fun η hη R hR => ?_⟩
  have hη0 := hη.1
  have hη1 : η ≤ 1 := hη.2.trans hη₀
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  set r := K * R with hr
  have hRr : R ≤ r := le_mul_of_one_le_left (by linarith) hK
  have hr1 : 1 < r := by linarith
  have hlr : Real.log R ≤ Real.log r := Real.log_le_log (by linarith) hRr
  have hlr0 : 0 < Real.log r := hlR.trans_le hlr
  have hgr := coupling_pos hη0 hQ r
  have hglog := coupling_mul_log_le hη0 hQ hr1.le
  have ha0 : 0 < ahom η := lt_of_lt_of_le (by norm_num) (hahom η hη).1
  have hL : Real.log r ^ (-(1 / 2) : ℝ) ≤ Real.log R ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlR hlr (by norm_num)
  have hLR : 0 < Real.log R ^ (-(1 / 2) : ℝ) := by positivity
  have mdrift : ∀ b : Drift, Measurable fun x : Plane => (η * R) • b (R • x) := fun b =>
    ((Drift.measurable_coe b).comp (measurable_const_smul R)).const_smul (η * R)
  rcases le_or_gt (coupling η Q r) c₀ with hc | hc
  · -- the square is good
    obtain ⟨δ, hδ, hδ1, hδ2, hprob⟩ := hgood η hη r hr1 hc
    obtain ⟨hsig, hg1, hsa⟩ := hσ η hη r hr1.le
    refine ⟨(toMeasurable μ {b | ¬IsGoodAt μ η r δ 0 r b})ᶜ,
      (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
    · rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable,
        ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hprob _
    intro b hb f Df h Dh D2h hf hh uR ubar h1 h2
    have hbg : IsGoodAt μ η r δ 0 r b := by
      by_contra hneg
      exact hb (subset_toMeasurable _ _ hneg)
    have hs0 : 0 < runningDiffusivity μ η r := lt_of_lt_of_le (by norm_num) hsig.1
    -- the solution for `ā_r`
    obtain ⟨w, hw, -⟩ := uniquelySolvable_of hD hU.isOpen hU.isBounded hs0 (b := 0) (β := 0)
      measurable_zero (fun x => by simp) hf.memLp hh.isH1
    have hw : SolvesDirichlet U (runningDiffusivity μ η r) 0 f h w := by
      simp only [zero_smul] at hw
      exact hw
    obtain ⟨p', ph', H', q1, q2, q3⟩ := r2 f h Df Dh D2h hf hh
    set N := h1Norm U f Df + h2Norm U h Dh D2h with hN
    have e1 := r3 _ _ _ _ _ h1
    have e2 := r3 _ _ _ _ _ hw
    have e1' : SolvesDirichlet V 1 (fun x => (η * r) • b (r • x)) (fun x => K ^ 2 * f (K • x))
        (fun x => h (K • x)) (fun x => uR (K • x)) := by
      convert e1 using 2 with x
      rw [smul_smul, smul_smul, hr]
      congr 1
      · ring
      · rw [mul_comm K R]
    have e2' : SolvesDirichlet V (runningDiffusivity μ η r) 0 (fun x => K ^ 2 * f (K • x))
        (fun x => h (K • x)) (fun x => w (K • x)) := by
      convert e2 using 1
      funext x; simp
    have e3 := hDir μ η r δ b hη0 hr1.le (widen hsig) hδ hδ1 hbg _ _ _ _ p' ph' H' q1 q2 e1' e2'
    have hCg : 0 < Cg := by
      by_contra hneg
      have : Cg * Real.log r ^ (-(1 / 2) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (by positivity)
      linarith
    have e4 : eLpNorm (fun x => uR x - w x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (K ^ 3 * Cd * Cg * Real.log R ^ (-(1 / 2) : ℝ)) * N := by
      rw [r4]
      have a1 : K * (Cd * δ * K ^ 2) ≤ K ^ 3 * Cd * Cg * Real.log R ^ (-(1 / 2) : ℝ) :=
        calc K * (Cd * δ * K ^ 2) = K ^ 3 * Cd * δ := by ring
          _ ≤ K ^ 3 * Cd * (Cg * Real.log r ^ (-(1 / 2) : ℝ)) := by gcongr
          _ = K ^ 3 * Cd * Cg * Real.log r ^ (-(1 / 2) : ℝ) := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (Cd * δ) * (ENNReal.ofReal (K ^ 2) * N)) := by
            gcongr; exact e3.trans (by gcongr)
        _ = ENNReal.ofReal (K * (Cd * δ * K ^ 2)) * N := by
            rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_mul (q := K ^ 2) (by positivity)]; ring
        _ ≤ _ := by gcongr
    have e5 : eLpNorm (fun x => w x - ubar x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (Cc * C * Real.log R ^ (-(1 / 2) : ℝ)) * N := by
      have a1 : coupling η Q r ^ (3 / 5 : ℝ) ≤ Real.log R ^ (-(1 / 2) : ℝ) :=
        calc coupling η Q r ^ (3 / 5 : ℝ) ≤ coupling η Q r ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hgr hg1 (by norm_num)
          _ ≤ ((Real.log r)⁻¹) ^ (1 / 2 : ℝ) := by
              gcongr
              rwa [← one_div, le_div_iff₀ hlr0]
          _ = Real.log r ^ (-(1 / 2) : ℝ) := by
              rw [Real.inv_rpow hlr0.le, ← Real.rpow_neg hlr0.le]
          _ ≤ _ := hL
      have a2 : Cc * |runningDiffusivity μ η r - ahom η| ≤
          Cc * C * Real.log R ^ (-(1 / 2) : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsa.trans (by gcongr)) hCc.le
      exact (hCh _ (widen hsig) _ (widen (hahom η hη)) f h w ubar Df hf hw h2).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal a2) le_self_add)
    have e6 : (fun x => uR x - ubar x) = (fun x => uR x - w x) + fun x => w x - ubar x := by
      funext x; simp
    rw [e6]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add e4 e5).trans ?_)
    rw [← add_mul]
    gcongr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_right _ _
  · -- the length is bounded
    refine ⟨univ, .univ, by simp [hε.le], ?_⟩
    intro b _ f Df h Dh D2h hf hh uR ubar h1 h2
    have hlc : Real.log R ≤ c₀⁻¹ := by
      refine hlr.trans ?_
      rw [← one_div, le_div_iff₀ hc₀]
      nlinarith
    have hRB : R ≤ Real.exp c₀⁻¹ := by
      rw [← Real.exp_log (by linarith : 0 < R)]; exact Real.exp_le_exp.2 hlc
    have e1 := hS 1 ⟨by norm_num, by norm_num⟩ _ (mdrift b).aestronglyMeasurable
      (.of_forall fun x => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc η * R * ‖b (R • x)‖ ≤ 1 * R * 1 := by
              gcongr; exact Drift.norm_value_le b _
          _ ≤ _ := by linarith) f h uR Df Dh D2h hf hh h1
    have e2 := hS _ (widen (hahom η hη)) 0 aestronglyMeasurable_zero
      (.of_forall fun x => by simp [Real.exp_nonneg]) f h ubar Df Dh D2h hf hh h2
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add e1 e2).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add hCs.le hCs.le]
    gcongr
    have h3 : 1 ≤ c₀⁻¹ ^ (1 / 2 : ℝ) * Real.log R ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hlR.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    calc Cs + Cs = 2 * Cs * 1 := by ring
      _ ≤ 2 * Cs * (c₀⁻¹ ^ (1 / 2 : ℝ) * Real.log R ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = 2 * Cs * c₀⁻¹ ^ (1 / 2 : ℝ) * Real.log R ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- **Theorem B** on the space of drifts. -/
theorem Drift.TheoremB.proof_of (hL : Drift.Limit.Stmt) (hG : Drift.GoodSquare.Stmt)
    (hDir : Good.Dirichlet.Stmt) (hS : Drift.ShortLength.Stmt) (hCh : Drift.DiffusivityChange.Stmt)
    (hR : Drift.Rescale.Stmt) (hD : Killed.Data.Stmt) : Drift.TheoremB.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cst, C, P₁, hCst, hC, hL⟩ := hL μ Q hQ
  obtain ⟨P₂, hG⟩ := hG μ Q hQ
  obtain ⟨η₁, hη₁, hL⟩ := hL (max P₁ P₂) (le_max_left _ _)
  obtain ⟨η₂, hη₂, hG⟩ := hG Cst (max P₁ P₂) hCst (le_max_right _ _)
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually (eventually_le one_pos) hQ0
  have hsub : ∀ η, η ∈ Ioc 0 (min 1 (min η₁ (min η₂ η₃))) →
      η ∈ Ioc 0 η₁ ∧ η ∈ Ioc 0 η₂ ∧ η ∈ Ioc 0 η₃ := fun η hη => by
    obtain ⟨h0, h⟩ := hη
    simp only [le_min_iff] at h
    exact ⟨⟨h0, h.2.1⟩, ⟨h0, h.2.2.1⟩, ⟨h0, h.2.2.2⟩⟩
  choose! ahom hahom hrun using fun η hη => (hL η hη).2.2
  refine ⟨min 1 (min η₁ (min η₂ η₃)), by positivity, ahom, ?_, C, fun η hη =>
    hrun η (hsub η hη).1⟩
  refine homogenizesOn_of hDir hS hCh hR hD hQ0 hC (min_le_left _ _)
    (fun η hη => hahom η (hsub η hη).1) (fun η hη r hr => ⟨(hL η (hsub η hη).1).2.1 r hr,
      hst η (hsub η hη).2.2 r, ((hrun η (hsub η hη).1).diffusivity r hr).trans ?_⟩)
      fun ε δ₀ hε hδ₀ => ?_
  · have hg := coupling_pos (hsub η hη).1.1 hQ0 r
    have h1 := hst η (hsub η hη).2.2 r
    gcongr
    calc coupling η Q r = coupling η Q r ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg h1 (by norm_num)
  obtain ⟨c₀, Cg, hc₀, h⟩ := hG ε δ₀ hε hδ₀
  exact ⟨c₀, Cg, hc₀, fun η hη => h η (hsub η hη).2.1 (hL η (hsub η hη).1).1⟩

/-- **The estimate (1.3)** on the space of drifts, with the same number `ahom`. -/
theorem Drift.SingleScale.proof_of (hB : Drift.TheoremB.Stmt) : Drift.SingleScale.Stmt := by
  intro μ _ Q hQ
  obtain ⟨η₀, h0, ahom, h, -⟩ := hB μ Q hQ
  exact ⟨η₀, h0, ahom, h⟩

end PlanarDrift
