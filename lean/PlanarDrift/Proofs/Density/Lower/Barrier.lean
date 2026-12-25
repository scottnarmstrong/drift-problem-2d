module

public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Proofs.Bg.SpacesNew.Continuous
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Statements.Good.Comparison
public import PlanarDrift.Proofs.Bg.Basic.Disk
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Comparison with a function `v` with `𝓛v ≥ 0`, §10.1: the two steps along a chain of disks
of Lemma 10.2 (ii), for abstract functions of comparison in a disk and in an annulus. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensLower

variable {η s c m : ℝ} {b : Plane → Plane} {z : Plane} {U W : Set Plane}

/-- The integral `∫_U (p·∇φ + η φ b·p)`, that is `𝓛u` tested with `φ`, if `p = ∇u`. -/
@[expose] noncomputable def driftForm (U : Set Plane) (η : ℝ) (b p : Plane → Plane)
    (φ : Plane → ℝ) : ℝ :=
  ∫ x in U, (⟪p x, ∇ φ x⟫ + η * ⟪b x, p x⟫ * φ x)

theorem integrable_driftForm (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) {φ : Plane → ℝ} (hφ : IsTest W φ) :
    IntegrableOn (fun x => ⟪p x, ∇ φ x⟫ + η * ⟪b x, p x⟫ * φ x) U :=
  (DirichletAux.integrable_inner hp (hφ.memLp_gradient 2 _)).add
    ((KilledB.memLp_drift hb hb1 hp η).integrable_mul (hφ.memLp 2 _))

theorem driftForm_sub (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U)) {φ : Plane → ℝ}
    (hφ : IsTest W φ) :
    driftForm U η b (p - q) φ = driftForm U η b p φ - driftForm U η b q φ := by
  rw [driftForm, driftForm, driftForm, ← integral_sub (integrable_driftForm hb hb1 hp hφ)
    (integrable_driftForm hb hb1 hq hφ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
  ring

theorem driftForm_smul (a : ℝ) (p : Plane → Plane) (φ : Plane → ℝ) :
    driftForm U η b (a • p) φ = a * driftForm U η b p φ := by
  rw [driftForm, driftForm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

theorem driftForm_zero (φ : Plane → ℝ) : driftForm U η b 0 φ = 0 := by
  simp [driftForm]

/-- For a test function in a subset the set of integration does not matter. -/
theorem driftForm_mono (h : W ⊆ U) (p : Plane → Plane) {φ : Plane → ℝ} (hφ : IsTest W φ) :
    driftForm U η b p φ = driftForm W η b p φ := by
  have h0 : ∀ x ∉ W, ⟪p x, ∇ φ x⟫ + η * ⟪b x, p x⟫ * φ x = 0 := fun x hx => by
    rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx, inner_zero_right]; simp
  rw [driftForm, driftForm, setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h' => hx (h h')]

/-- The maximum principle for `𝓛` with `η ≥ 0`, in the form of a comparison. -/
theorem le_of_driftForm_le (hM : Good.MaxPrinciple.Stmt) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hη : 0 ≤ η) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {u v a : Plane → ℝ} {p q r : Plane → Plane} (hu : IsH1 W u p) (hv : IsH1 W v q)
    (h : ∀ φ, IsTest W φ → (∀ x, 0 ≤ φ x) → driftForm W η b p φ ≤ driftForm W η b q φ)
    (ha : IsH10 W a r) (hle : ∀ x ∈ W, max (u x - v x) 0 ≤ a x) :
    ∀ᵐ x ∂volume.restrict W, u x ≤ v x := by
  obtain ⟨η', b', hη', hb', hb1', e⟩ : ∃ (η' : ℝ) (b' : Plane → Plane), 0 < η' ∧ Measurable b' ∧
      (∀ x, ‖b' x‖ ≤ 1) ∧ ∀ x v, η' * ⟪b' x, v⟫ = η * ⟪b x, v⟫ := by
    rcases hη.eq_or_lt with rfl | h0
    · exact ⟨1, 0, one_pos, measurable_const, fun x => by simp, fun x v => by simp⟩
    · exact ⟨η, b, h0, hb, hb1, fun _ _ => rfl⟩
  have hd := hv.sub hu
  have key := hM W η' b' 0 hW hWb hη' hb' hb1' le_rfl (v - u) (q - p) hd (fun φ hφ hφ0 => ?_) ?_
  · exact key.mono fun x hx => sub_nonneg.1 hx
  · have h1 := h φ hφ hφ0
    have h2 := driftForm_sub (η := η) hb hb1 hv.gradMemLp hu.gradMemLp hφ
    simp only [e, zero_mul, add_zero]
    have h3 : 0 ≤ driftForm W η b (q - p) φ := by rw [h2]; linarith
    exact h3
  · have h1 := hd.neg.posPart hW
    refine ⟨_, Bg.H10Sandwich.proof W hW _ a _ r h1 ha ?_⟩
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    refine ⟨le_max_right _ _, ?_⟩
    have h2 := hle x hx
    rwa [show u x - v x = (-(v - u)) x by simp] at h2

/-! ### Functions of comparison -/

/-- A function `τ ∈ H¹₀(B_{4s}(z))` with `𝓛τ ≤ 1` and `τ ≥ c s²` in `B_s(z)`. -/
@[expose] def DiskBarrier (η : ℝ) (b : Plane → Plane) (z : Plane) (s c : ℝ) : Prop :=
  ∃ (τ : Plane → ℝ) (p : Plane → Plane), IsH10 (ball z (4 * s)) τ p ∧
    (∀ φ, IsTest (ball z (4 * s)) φ → (∀ x, 0 ≤ φ x) →
      driftForm (ball z (4 * s)) η b p φ ≤ ∫ x in ball z (4 * s), φ x) ∧
    ∀ᵐ y ∂volume.restrict (ball z s), c * s ^ 2 ≤ τ y

/-- A function `u` in the annulus `B_{2s}(z) ∖ B̄_{s/2}(z)` with `𝓛u ≤ 0`, with the boundary values
one and zero, and `u ≥ 1/5` on the circle with radius `s`. -/
@[expose] def RingBarrier (η : ℝ) (b : Plane → Plane) (z : Plane) (s : ℝ) : Prop :=
  ∃ (u h : Plane → ℝ) (p q : Plane → Plane), IsTest (ball z (2 * s)) h ∧
    (∀ y ∈ closedBall z (s / 2), h y = 1) ∧ IsH1 (annulus z (s / 2) (2 * s)) u p ∧
    IsH10 (annulus z (s / 2) (2 * s)) (fun y => u y - h y) q ∧
    (∀ φ, IsTest (annulus z (s / 2) (2 * s)) φ → (∀ x, 0 ≤ φ x) →
      driftForm (annulus z (s / 2) (2 * s)) η b p φ ≤ 0) ∧
    ContinuousOn u (annulus z (s / 2) (2 * s)) ∧ ∀ y, dist y z = s → 1 / 5 ≤ u y

/-- A nonnegative continuous function `v ∈ H¹(U)` with `𝓛v ≥ 0` in `U`. -/
structure IsSuper (U : Set Plane) (η : ℝ) (b : Plane → Plane) (v : Plane → ℝ)
    (q : Plane → Plane) : Prop where
  isOpen : IsOpen U
  isH1 : IsH1 U v q
  cont : ContinuousOn v U
  nonneg : ∀ y, 0 ≤ v y
  form : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ driftForm U η b q φ

variable {v : Plane → ℝ} {q : Plane → Plane}

/-- §10.1: the first disk. -/
theorem IsSuper.disk (hM : Good.MaxPrinciple.Stmt) (hv : IsSuper U η b v q) (hη : 0 ≤ η)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hs : 0 < s) (hU : ball z (4 * s) ⊆ U)
    (h1 : ∀ φ, IsTest (ball z (4 * s)) φ → (∀ x, 0 ≤ φ x) →
      ∫ x in ball z (4 * s), φ x ≤ driftForm U η b q φ) (hB : DiskBarrier η b z s c) :
    ∀ y ∈ ball z s, c * s ^ 2 ≤ v y := by
  obtain ⟨τ, p, hτ, hτ1, hτ2⟩ := hB
  have hsub : ball z s ⊆ ball z (4 * s) := ball_subset_ball (by linarith)
  have h := le_of_driftForm_le hM isOpen_ball isBounded_ball hη hb hb1 hτ.toIsH1
    (hv.isH1.mono isOpen_ball hU) (fun φ hφ hφ0 => (hτ1 φ hφ hφ0).trans
      ((h1 φ hφ hφ0).trans (driftForm_mono hU q hφ).le)) (hτ.posPart isOpen_ball)
    fun x _ => max_le_max (by linarith [hv.nonneg x]) le_rfl
  refine forall_le_of_ae isOpen_ball continuousOn_const (hv.cont.mono (hsub.trans hU)) ?_
  filter_upwards [hτ2, ae_restrict_of_ae_restrict_of_subset hsub h] with y h2 h3
  exact h2.trans h3

/-- §10.1, the annulus: `v ≥ m` in the disk with radius `s/2` gives a bound on the circle. -/
theorem IsSuper.ring (hM : Good.MaxPrinciple.Stmt) (hv : IsSuper U η b v q) (hη : 0 ≤ η)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hs : 0 < s) (hU : ball z (2 * s) ⊆ U)
    (hm : 0 < m) (h1 : ∀ y ∈ closedBall z (s / 2), m ≤ v y) (hB : RingBarrier η b z s) :
    ∀ y, dist y z = s → m / 10 ≤ v y := by
  obtain ⟨u, h, p, q', hh, hh1, hu, huh, hform, huc, hu5⟩ := hB
  set A := annulus z (s / 2) (2 * s) with hA
  have hAo : IsOpen A := isOpen_annulus _ _ _
  have hAb : A ⊆ ball z (2 * s) := fun y hy => hy.2
  have hAU : A ⊆ U := hAb.trans hU
  have hvA := hv.isH1.mono hAo hAU
  -- the part near the boundary has compact support
  set w : Plane → ℝ := fun y => max (m / 2 * h y - v y) 0 with hw
  set K : Set Plane := {y ∈ tsupport h ∩ {y | s / 2 ≤ dist y z} | v y - m / 2 * h y ≤ 0} with hK
  have hKs : tsupport h ∩ {y | s / 2 ≤ dist y z} ⊆ U :=
    inter_subset_left.trans (hh.support.trans hU)
  have hKc : IsCompact K := by
    have h2 : IsCompact (tsupport h ∩ {y | s / 2 ≤ dist y z}) :=
      hh.compact.isCompact.inter_right (isClosed_le continuous_const (by fun_prop))
    refine h2.of_isClosed_subset ?_ (sep_subset _ _)
    exact ((hv.cont.mono hKs).sub (hh.continuous.continuousOn.const_smul (m / 2))
      ).preimage_isClosed_of_isClosed h2.isClosed isClosed_Iic
  have hKA : K ⊆ A := by
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    have hy2 : s / 2 ≤ dist y z := hy2
    refine ⟨lt_of_le_of_ne hy2 fun h3 => ?_, hh.support hy1⟩
    have h4 : y ∈ closedBall z (s / 2) := h3.symm.le
    have := h1 y h4
    rw [hh1 y h4] at hy3
    linarith
  have hw1 : IsH1 A w ({x | 0 < ((m / 2) • h - v) x}.indicator ((m / 2) • ∇ h - q)) :=
    (((hh.isH1 _ Subset.rfl).mono hAo hAb).const_smul (m / 2) |>.sub hvA).posPart hAo
  have hw0 : ∀ y ∉ K, y ∈ A → w y = 0 := fun y hy hyA => by
    refine max_eq_right ?_
    by_contra! h3
    have h4 : y ∈ tsupport h := by
      refine subset_tsupport _ fun h5 => ?_
      rw [h5] at h3
      linarith [hv.nonneg y]
    exact hy ⟨⟨h4, hyA.1.le⟩, by linarith⟩
  have hw10 : IsH10 A w ({x | 0 < ((m / 2) • h - v) x}.indicator ((m / 2) • ∇ h - q)) := by
    have e : A.indicator w =ᵐ[volume.restrict A] w := indicator_ae_eq_restrict hAo.measurableSet
    refine (Bg.H10OfCompact.proof A K hAo hKc hKA (A.indicator w) _
      (hw1.congr_ae e.symm (Filter.EventuallyEq.refl _ _)) fun y hy => ?_).congr_ae e
        (Filter.EventuallyEq.refl _ _)
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, hw0 y hy hyA]
    · exact indicator_of_notMem hyA _
  have ha := ((huh.const_smul (m / 2)).posPart hAo).add hw10
  have key := le_of_driftForm_le hM hAo (isBounded_ball.subset hAb) hη hb hb1
    (hu.const_smul (m / 2)) hvA (fun φ hφ hφ0 => ?_) ha fun x _ => ?_
  · have h2 := forall_le_of_ae hAo (huc.const_smul (m / 2)) (hv.cont.mono hAU) key
    intro y hy
    have h3 : m / 2 * u y ≤ v y := h2 y ⟨by rw [hy]; linarith, by rw [hy]; linarith⟩
    have h4 := hu5 y hy
    nlinarith
  · rw [driftForm_smul]
    have h2 := hform φ hφ hφ0
    have h3 := hv.form φ (hφ.mono hAU) hφ0
    rw [driftForm_mono hAU q hφ] at h3
    nlinarith
  · have h2 : ((m / 2) • u) x - v x = (m / 2) * (u x - h x) + (m / 2 * h x - v x) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

/-- §10.1, the disk: the bound on the circle holds in the disk. -/
theorem IsSuper.ball (hM : Good.MaxPrinciple.Stmt) (hv : IsSuper U η b v q) (hη : 0 ≤ η)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hs : 0 < s) (hU : closedBall z s ⊆ U)
    (h1 : ∀ y, dist y z = s → m ≤ v y) : ∀ y ∈ Metric.ball z s, m ≤ v y := by
  have hBU : Metric.ball z s ⊆ U := ball_subset_closedBall.trans hU
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball z s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hvB := hv.isH1.mono isOpen_ball hBU
  have hc : IsH1 (Metric.ball z s) (fun _ => m) 0 := IsH1.const m
  have hw := (hc.sub hvB).posPart isOpen_ball
  have hw0 : IsH10 (Metric.ball z s) _ _ :=
    Bg.H10OfContinuous.proof _ isOpen_ball isBounded_ball _ _ hw (by
      rw [closure_ball z hs.ne']
      exact (continuousOn_const.sub (hv.cont.mono hU)).sup continuousOn_const) fun x hx => by
      rw [frontier_ball z hs.ne'] at hx
      exact max_eq_right (sub_nonpos.2 (h1 x hx))
  have key := le_of_driftForm_le hM isOpen_ball isBounded_ball hη hb hb1 hc hvB
    (fun φ hφ hφ0 => ?_) hw0 fun x _ => le_rfl
  · exact forall_le_of_ae isOpen_ball continuousOn_const (hv.cont.mono hBU) key
  · rw [driftForm_zero, ← driftForm_mono hBU q hφ]
    exact hv.form φ (hφ.mono hBU) hφ0

/-- One step of the chain, §10.1. -/
theorem IsSuper.step (hM : Good.MaxPrinciple.Stmt) (hv : IsSuper U η b v q) (hη : 0 ≤ η)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hs : 0 < s) (hU : Metric.ball z (2 * s) ⊆ U)
    (hm : 0 < m) (h1 : ∀ y ∈ closedBall z (s / 2), m ≤ v y) (hB : RingBarrier η b z s) :
    ∀ y ∈ Metric.ball z s, m / 10 ≤ v y :=
  hv.ball hM hη hb hb1 hs ((closedBall_subset_ball (by linarith)).trans hU)
    (hv.ring hM hη hb hb1 hs hU hm h1 hB)

end PlanarDrift.DensLower
