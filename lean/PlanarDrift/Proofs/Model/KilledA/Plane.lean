module

public import PlanarDrift.Proofs.Model.Resolvent.UniqueMain
public import PlanarDrift.Proofs.Model.KilledA.Solve
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The kernel `bornDensity` of the plane at large masses, and the kernel with exchanged variables,
satisfy `IsFam`: they give the solutions in `H¹(ℝ²)` for `𝓛` and for `𝓛*`, at every point
(§5.1, §7.1). For `𝓛*` this is duality, and continuity in the second variable. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {η Λ : ℝ} {b : Plane → Plane}

/-- The facts about the first series of `PlanarDrift.Defs.Resolvent` which are used. -/
structure IsBorn (η : ℝ) (b : Plane → Plane) : Prop where
  eta_nonneg : 0 ≤ η
  drift_meas : Measurable b
  drift_le : ∀ x, ‖b x‖ ≤ 1
  meas : ∀ Λ, 0 < Λ → 16 * η ^ 2 ≤ Λ → Measurable (Function.uncurry (bornDensity η b Λ))
  sol : ∀ Λ, 0 < Λ → 16 * η ^ 2 ≤ Λ → ∀ (h : Plane → ℝ) (C : ℝ), Measurable h →
    (∀ x, |h x| ≤ C) → ∃ u : Plane → ℝ, ContDiff ℝ 1 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
      IsWeakDriftSol univ η b Λ h u (∇ u) ∧
      ∀ x, Integrable (fun y => (bornDensity η b Λ x y).toReal * h y) ∧
        ∫ y, (bornDensity η b Λ x y).toReal * h y = u x
  flip : ∀ Λ, 0 < Λ → 16 * η ^ 2 ≤ Λ → ∀ (h : Plane → ℝ) (C : ℝ), Measurable h →
    (∀ x, |h x| ≤ C) → ∃ w : Plane → ℝ, Continuous w ∧ (∃ M, ∀ y, |w y| ≤ M) ∧
      ∀ y, Integrable (fun x => (bornDensity η b Λ x y).toReal * h x) ∧
        ∫ x, (bornDensity η b Λ x y).toReal * h x = w y

theorem weakDriftSol_iff {U : Set Plane} {θ : ℝ} {f u : Plane → ℝ} {p : Plane → Plane} :
    IsWeakDriftSol U η b θ f u p ↔ Eqn U 0 η b (fun _ => θ) f 0 u p := by
  simp [IsWeakDriftSol, Eqn]

theorem weakAdjointSol_iff {U : Set Plane} {θ : ℝ} {f u : Plane → ℝ} {p : Plane → Plane} :
    IsWeakAdjointSol U η b θ f u p ↔ Eqn U η 0 b (fun _ => θ) f 0 u p := by
  simp [IsWeakAdjointSol, Eqn]

/-- A solution in `H¹(ℝ²)` with a bounded right side is bounded. -/
theorem exists_bound (hD : Bg.DriftHolder.Stmt) {α β H : ℝ} (hα : |α| ≤ H) (hβ : |β| ≤ H)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {g u : Plane → ℝ} {p : Plane → Plane}
    (hg : MemLp g 2 volume) (hu : IsH10 univ u p) (h : Eqn univ α β b (fun _ => Λ) g 0 u p) :
    ∃ v : Plane → ℝ, Continuous v ∧ v =ᵐ[volume] u ∧ ∃ M, ∀ x, |v x| ≤ M := by
  obtain ⟨a, C, -, -, hC⟩ := hD 1
  have hum : MemLp u 2 volume := by simpa using hu.memLp
  have hH : 0 ≤ H := (abs_nonneg _).trans hα
  have hf : MemLp (fun x => g x - Λ * u x) 2 volume := hg.sub (hum.const_mul Λ)
  have bd : ∀ {c : ℝ}, |c| ≤ H → ∀ x, ‖c • b x‖ ≤ H := fun hc x => by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb1 x)).trans hc
  obtain ⟨v, hv, hvu, hv2⟩ := hC univ (fun x => α • b x) (fun x => β • b x) p u
    (fun x => g x - Λ * u x) H isOpen_univ (hb.const_smul α).aestronglyMeasurable
    (hb.const_smul β).aestronglyMeasurable (.of_forall fun x => ⟨bd hα x, bd hβ x⟩)
    (fun z l _ => hu.toIsH1.mono (Spaces.isOpen_openSquare z l) (subset_univ _))
    (fun z l _ => hf.restrict _) (fun φ hφ => by
      have e := (h.shift (μ' := fun _ => 0) hu.memLp hu.gradMemLp (by simpa using hg) hb hb1
        measurable_const measurable_const (M := |Λ|) (fun _ => le_rfl) (fun _ => by simp)) φ hφ
      simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (e.trans (integral_congr_ae (.of_forall fun x => ?_)))
      · simp only [real_inner_smul_left, smul_smul, mul_comm (u x) α]
        ring
      · simp only
        ring)
  rw [Measure.restrict_univ] at hvu
  refine ⟨v, continuousOn_univ.1 hv, hvu, ?_⟩
  set l := 1 / (H + 1) with hl
  have hl0 : 0 < l := by positivity
  have hHl : H * l ≤ 1 := by
    rw [hl, mul_one_div, div_le_one (by positivity)]
    linarith
  refine ⟨|C| * (l⁻¹ * √(∫ x, u x ^ 2) + l * √(∫ x, (g x - Λ * u x) ^ 2)), fun x => ?_⟩
  have h1 := (hv2 x l _ hl0 (subset_univ _) hHl rfl x
      (Hoelder.self_mem_openSquare x (half_pos hl0)) x
    (Hoelder.self_mem_openSquare x (half_pos hl0))).1
  refine h1.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral
    hum.integrable_sq (.of_forall fun x => sq_nonneg _))) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral
    hf.integrable_sq (.of_forall fun x => sq_nonneg _))) hl0.le)

/-- Uniqueness of bounded solutions in the plane for the equation of `𝓛`. -/
theorem bounded_unique (hη : 0 ≤ η) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hΛ : 0 < Λ) (hH : 16 * η ^ 2 ≤ Λ) {f u v : Plane → ℝ}
    {p q : Plane → Plane} (hu : IsH1Loc univ u p) (hv : IsH1Loc univ v q)
    (hfu : IsWeakDriftSol univ η b Λ f u p) (hfv : IsWeakDriftSol univ η b Λ f v q)
    {M : ℝ} (hM : ∀ᵐ x, |u x| ≤ M) (hM' : ∀ᵐ x, |v x| ≤ M) : u =ᵐ[volume] v := by
  obtain ⟨c, hc, h⟩ := Res.exists_unique_drift 1
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hr : ((√Λ)⁻¹ ^ 2)⁻¹ = Λ := by rw [inv_pow, inv_inv, Real.sq_sqrt hΛ.le]
  have hηr : η * (√Λ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg η])
  have hI : ∀ {w : Plane → ℝ} {r : Plane → Plane}, IsH1Loc univ w r → ∀ {φ : Plane → ℝ},
      IsTest univ φ → Integrable fun x => ⟪r x, ∇ φ x⟫ + (η * ⟪b x, r x⟫ + Λ * w x) * φ x := by
    intro w r hw φ hφ
    obtain ⟨R, -, hR⟩ := Spaces.exists_subset_openSquare hφ.compact.isCompact.isBounded
    have hQ := (Spaces.isOpen_openSquare 0 R).measurableSet
    have hw := hw 0 R (subset_univ _)
    have h1 := integrable_eqn (α := 0) (β := η) (μ := fun _ => Λ) hw.memLp hw.gradMemLp hb hb1
      measurable_const (M := |Λ|) (fun _ => le_rfl) (φ := φ) ⟨hφ.contDiff, hφ.compact, hR⟩
    refine (IntegrableOn.integrable_of_forall_notMem_eq_zero (s := openSquare 0 R)
      (h1.congr (.of_forall fun x => by simp)) fun x hx => ?_)
    have hx' : x ∉ tsupport φ := fun h => hx (hR h)
    have h2 : IsTest (tsupport φ) φ := ⟨hφ.contDiff, hφ.compact, Subset.rfl⟩
    rw [h2.eq_zero_of_notMem hx', h2.gradient_eq_zero_of_notMem hx']
    simp
  have key := h η (√Λ)⁻¹ b hη (inv_pos.2 hs) hηr hb hb1 (fun x => u x - v x)
    (fun x => p x - q x) 0 (M + M) (fun z l hzl => (hu z l hzl).sub (hv z l hzl)) ?_ ?_
  · exact key.mono fun x hx => sub_eq_zero.1 hx
  · filter_upwards [hM, hM'] with x h1 h2
    have h3 : 0 ≤ M := (abs_nonneg _).trans h1
    refine ((abs_sub _ _).trans (add_le_add h1 h2)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  · rw [hr]
    intro φ hφ
    have e1 := hfu φ hφ
    have e2 := hfv φ hφ
    rw [Measure.restrict_univ] at e1 e2 ⊢
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    rw [← sub_eq_zero.2 (e1.trans e2.symm), ← integral_sub (hI hu hφ) (hI hv hφ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left, inner_sub_right]
    ring

namespace IsBorn

theorem ap_eq {k : Plane → Plane → ℝ≥0∞} {g : Plane → ℝ} (hg0 : ∀ x, 0 ≤ g x) {x : Plane}
    (hk : ∀ y, k x y ≠ ∞) {u : ℝ}
    (h : Integrable (fun y => (k x y).toReal * g y) ∧ ∫ y, (k x y).toReal * g y = u) :
    ap k (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal u ∧ 0 ≤ u := by
  have h0 : ∀ y, 0 ≤ (k x y).toReal * g y := fun y => mul_nonneg ENNReal.toReal_nonneg (hg0 y)
  refine ⟨?_, h.2 ▸ integral_nonneg h0⟩
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall h0)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hk y)]

theorem born_ne_top (x y : Plane) : bornDensity η b Λ x y ≠ ∞ := ENNReal.ofReal_ne_top

variable (hB : IsBorn η b)

include hB

/-- `IsFam` for `𝓛`. -/
theorem isFam (hD : Bg.DriftHolder.Stmt) :
    IsFam 0 η η b (bornDensity η b) where
  drift_meas := hB.drift_meas
  drift_le := hB.drift_le
  prod := .inl rfl
  alpha_le := by simpa using hB.eta_nonneg
  beta_le := (abs_of_nonneg hB.eta_nonneg).le
  meas := hB.meas
  sol := by
    intro Λ hΛ hH g hg
    have hη := hB.eta_nonneg
    have ha : |(0 : ℝ)| ≤ η := by simpa using hη
    have hbe : |η| ≤ η := (abs_of_nonneg hη).le
    obtain ⟨C, hC⟩ := hg.bdd
    obtain ⟨u, hu1, ⟨M, hM⟩, hu2, hu3⟩ := hB.sol Λ hΛ hH g C hg.meas fun x => by
      rw [abs_of_nonneg (hg.nonneg x)]
      exact hC x
    have hgL : MemLp g 2 (volume.restrict univ) := by simpa using hg.memLp
    obtain ⟨u', p, hu', he⟩ := exists_eqn (V := univ) (f := g) (g := 0) (.inl rfl) ha hbe
      hB.drift_meas hB.drift_le hΛ hH hgL MemLp.zero
    obtain ⟨v, -, hvu, M', hM'⟩ := exists_bound hD ha hbe hB.drift_meas hB.drift_le hg.memLp hu' he
    have huu : u =ᵐ[volume] u' := by
      refine bounded_unique hη hB.drift_meas hB.drift_le hΛ hH (Res.isH1Loc_of_contDiff hu1)
        (fun z l _ => hu'.toIsH1.mono (Spaces.isOpen_openSquare z l) (subset_univ _)) hu2
        (weakDriftSol_iff.2 he) (M := max M M') (.of_forall fun x => (hM x).trans (le_max_left _ _))
        ?_
      filter_upwards [hvu] with x hx
      rw [← hx]
      exact (hM' x).trans (le_max_right _ _)
    have h10 : IsH10 univ u p := hu'.congr_ae (by simpa using huu.symm) .rfl
    have hnn := fun x => ap_eq hg.nonneg (born_ne_top x) (hu3 x)
    refine ⟨u, p, ⟨hu1.continuous.measurable, fun x => (hnn x).2,
      ⟨M, fun x => (le_abs_self _).trans (hM x)⟩, by simpa using h10.memLp⟩, hu1.continuous,
      fun x => (hnn x).1, h10, fun φ hφ => ?_⟩
    rw [← he φ hφ]
    refine integral_congr_ae ?_
    rw [Measure.restrict_univ]
    filter_upwards [huu] with x hx
    rw [hx]

/-- `IsFam` for `𝓛*`. -/
theorem isFam_flip (hD : Bg.DriftHolder.Stmt) :
    IsFam η 0 η b (fun Λ y x => bornDensity η b Λ x y) where
  drift_meas := hB.drift_meas
  drift_le := hB.drift_le
  prod := .inr rfl
  alpha_le := (abs_of_nonneg hB.eta_nonneg).le
  beta_le := by simpa using hB.eta_nonneg
  meas := fun Λ hΛ hH => (hB.meas Λ hΛ hH).comp measurable_swap
  sol := by
    intro Λ hΛ hH g hg
    have hη := hB.eta_nonneg
    have ha : |(0 : ℝ)| ≤ η := by simpa using hη
    have hbe : |η| ≤ η := (abs_of_nonneg hη).le
    have hkm := hB.meas Λ hΛ hH
    obtain ⟨C, hC⟩ := hg.bdd
    obtain ⟨u, hu1, ⟨M, hM⟩, hu3⟩ := hB.flip Λ hΛ hH g C hg.meas fun x => by
      rw [abs_of_nonneg (hg.nonneg x)]
      exact hC x
    have hgL : MemLp g 2 (volume.restrict univ) := by simpa using hg.memLp
    obtain ⟨u', p, hu', he⟩ := exists_eqn (V := univ) (f := g) (g := 0) (.inr rfl) hbe ha
      hB.drift_meas hB.drift_le hΛ hH hgL MemLp.zero
    have hnn := fun y => ap_eq (k := fun y x => bornDensity η b Λ x y) hg.nonneg
      (fun x => born_ne_top x y) (hu3 y)
    have hum : Measurable u := hu1.measurable
    have huu : u =ᵐ[volume] u' := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => ?_) (fun s _ hs => ?_)
        fun s hs hsv => ?_
      · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
        exact MemLp.integrable le_top (MemLp.of_bound hum.aestronglyMeasurable M (.of_forall hM))
      · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
        have h2 : MemLp u' 2 volume := by simpa using hu'.memLp
        exact (h2.restrict s).integrable one_le_two
      · -- duality with the solution for the indicator of `s`
        have hd : IsData (s.indicator fun _ => (1 : ℝ)) :=
          ⟨measurable_const.indicator hs, fun x => indicator_nonneg (fun _ _ => zero_le_one) x,
            ⟨1, fun x => indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one⟩,
            memLp_indicator_const 2 hs 1 (.inr hsv.ne)⟩
        obtain ⟨v, q, hv, -, hve, hv10, hvq⟩ := (hB.isFam hD).sol Λ hΛ hH _ hd
        have e := hvq.duality hB.drift_meas hB.drift_le he hv10 hu'
          (by simpa using hd.memLp) hgL
        rw [Measure.restrict_univ] at e
        have e1 : ∀ w : Plane → ℝ, ∫ x, s.indicator (fun _ => (1 : ℝ)) x * w x =
            ∫ x in s, w x := fun w => by
          rw [← integral_indicator hs]
          refine integral_congr_ae (.of_forall fun x => ?_)
          by_cases hx : x ∈ s <;> simp [hx]
        rw [e1] at e
        rw [e]
        have hu0 : ∀ y, 0 ≤ u y := fun y => (hnn y).2
        have hgv : ∀ x, 0 ≤ g x * v x := fun x => mul_nonneg (hg.nonneg x) (hv.nonneg x)
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hu0) hum.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall hgv)
            (hg.meas.mul hv.meas).aestronglyMeasurable]
        congr 1
        calc ∫⁻ y in s, ENNReal.ofReal (u y)
            = ∫⁻ y in s, ∫⁻ x, bornDensity η b Λ x y * ENNReal.ofReal (g x) :=
              lintegral_congr fun y => (hnn y).1.symm
          _ = ∫⁻ x, ∫⁻ y in s, bornDensity η b Λ x y * ENNReal.ofReal (g x) := by
              refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
              exact (hkm.comp measurable_swap).mul (hg.meas.ennreal_ofReal.comp measurable_snd)
          _ = ∫⁻ x, ENNReal.ofReal (g x * v x) := by
              refine lintegral_congr fun x => ?_
              rw [lintegral_mul_const _ hkm.of_uncurry_left, ENNReal.ofReal_mul (hg.nonneg x),
                mul_comm, ← hve x, ← lintegral_indicator hs]
              congr 1
              refine lintegral_congr fun y => ?_
              by_cases hy : y ∈ s <;> simp [hy]
    have h10 : IsH10 univ u p := hu'.congr_ae (by simpa using huu.symm) .rfl
    refine ⟨u, p, ⟨hum, fun x => (hnn x).2, ⟨M, fun x => (le_abs_self _).trans (hM x)⟩,
      by simpa using h10.memLp⟩, hu1, fun x => (hnn x).1, h10, fun φ hφ => ?_⟩
    rw [← he φ hφ]
    refine integral_congr_ae ?_
    rw [Measure.restrict_univ]
    filter_upwards [huu] with x hx
    rw [hx]

end IsBorn

end PlanarDrift.KilledAux
