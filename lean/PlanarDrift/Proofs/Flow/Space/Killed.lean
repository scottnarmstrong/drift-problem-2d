module

public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Model.SetupSpace

/-! The resolvent in a square with zero boundary values as a bounded operator from `L²(U)` to the
space of data, strongly continuous in the drift (`u.s7.measurable`, §7.2). Inputs:
`Killed.Solves.Stmt`, `Killed.Kernel.Stmt`, `Killed.Continuous.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowSpace

variable {l η r : ℝ}

theorem killedMean_eq_sol (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (f : Plane → ℝ)
    (x : Plane) : killedMean U η b r f x = (r ^ 2)⁻¹ * killedSol U η b (r ^ 2)⁻¹ f x := by
  rw [killedMean, killedLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, killedSol]

/-- The function `𝖯^U f` is in `H¹₀(U)`. -/
theorem exists_isH10_killedMean (hS : Killed.Solves.Stmt) (hr : 0 < r) (b : Drift)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare 0 l))) :
    ∃ p, IsH10 (openSquare 0 l) (killedMean (openSquare 0 l) η b r f) p := by
  obtain ⟨-, -, -, p, hp, -, -⟩ := hS (openSquare 0 l) η (r ^ 2)⁻¹ b (LocalSpace.isOpen_square 0 l)
    (.inl (by positivity)) b.measurable_coe b.norm_value_le f hf
  refine ⟨(r ^ 2)⁻¹ • p, ?_⟩
  rw [show killedMean (openSquare 0 l) η b r f =
    (r ^ 2)⁻¹ • killedSol (openSquare 0 l) η b (r ^ 2)⁻¹ f from
      funext fun x => killedMean_eq_sol _ _ _ _ _ _]
  exact hp.const_smul _

/-- `𝖯^U f` depends on the class of `f` in `U` only. -/
theorem killedMean_congr (hS : Killed.Solves.Stmt) (hr : 0 < r) (b : Drift)
    {f g : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare 0 l)))
    (h : f =ᵐ[volume.restrict (openSquare 0 l)] g) :
    killedMean (openSquare 0 l) η b r f =ᵐ[volume.restrict (openSquare 0 l)]
      killedMean (openSquare 0 l) η b r g := by
  have hθ : 0 < (r ^ 2)⁻¹ ∨ (0 ≤ (r ^ 2)⁻¹ ∧ Bornology.IsBounded (openSquare 0 l)) :=
    .inl (by positivity)
  obtain ⟨-, -, -, p, hp, hs, -⟩ := hS (openSquare 0 l) η (r ^ 2)⁻¹ b
    (LocalSpace.isOpen_square 0 l) hθ b.measurable_coe b.norm_value_le f hf
  obtain ⟨-, -, -, -, -, -, hu⟩ := hS (openSquare 0 l) η (r ^ 2)⁻¹ b
    (LocalSpace.isOpen_square 0 l) hθ b.measurable_coe b.norm_value_le g (hf.ae_eq h)
  have h1 := hu _ p hp fun φ hφ => (hs φ hφ).trans (integral_congr_ae (by
    filter_upwards [h] with x hx
    rw [hx]))
  filter_upwards [h1] with x hx
  rw [killedMean_eq_sol, killedMean_eq_sol, hx]

theorem killedMean_add (hS : Killed.Solves.Stmt) (hr : 0 < r) (b : Drift)
    {f g : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare 0 l)))
    (hg : MemLp g 2 (volume.restrict (openSquare 0 l))) (x : Plane) :
    killedMean (openSquare 0 l) η b r (f + g) x =
      killedMean (openSquare 0 l) η b r f x + killedMean (openSquare 0 l) η b r g x := by
  have h (f : Plane → ℝ) (hf : MemLp f 2 (volume.restrict (openSquare 0 l))) :=
    (hS (openSquare 0 l) η (r ^ 2)⁻¹ b (LocalSpace.isOpen_square 0 l) (.inl (by positivity))
      b.measurable_coe b.norm_value_le f hf).1 x
  simp only [killedMean_eq_sol]
  rw [← mul_add, killedSol, killedSol, killedSol, ← integral_add (h f hf) (h g hg)]
  rfl

theorem killedMean_smul (b : Drift) (c : ℝ) (f : Plane → ℝ) (x : Plane) :
    killedMean (openSquare 0 l) η b r (c • f) x =
      c * killedMean (openSquare 0 l) η b r f x :=
  integral_const_mul c f

/-- The norm of `𝖯^U f` in the space of data, from the norms of the function and its gradient. -/
theorem norm_ofH1_le (hl : 0 < l) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare 0 l) u p) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : eLpNorm u 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal A)
    (h2 : eLpNorm p 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal B) :
    ‖LocalSpace.ofH1 h‖ ≤ l⁻¹ * A + B := by
  rw [LocalSpace.norm_ofH1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [eLpNorm_restrict_eq hl] at h1 h2
  have h3 := LocalSpace.negNorm_le_avgNorm (s := 1 / 10) h.gradMemLp
  rw [funNorm, ENNReal.ofReal_add (by positivity) hB]
  refine add_le_add ?_ ((mul_le_mul_right h3 _).trans h2)
  calc avgNorm 2 0 l u = ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l * avgNorm 2 0 l u) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hl.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; gcongr

/-- The operators `𝖯^U(b)`, from `L²(U)` to the space of data. -/
theorem exists_killedOperator (hS : Killed.Solves.Stmt) (hK : Killed.Kernel.Stmt)
    (hC : Killed.Continuous.Stmt) (hl : 0 < l) (η : ℝ) (hr : 0 < r) :
    ∃ T : Drift → Lp ℝ 2 (squareMeasure 0 l) →L[ℝ] LocalSpace l,
      (∃ C, ∀ b, ‖T b‖ ≤ C) ∧ (∀ g, Continuous fun b => T b g) ∧
      ∀ (b : Drift) (g : Lp ℝ 2 (squareMeasure 0 l)) (f : Plane → ℝ),
        MemLp f 2 (volume.restrict (openSquare 0 l)) →
        g =ᵐ[volume.restrict (openSquare 0 l)] f →
        (T b g).fn =ᵐ[volume.restrict (openSquare 0 l)]
          killedMean (openSquare 0 l) η b r f := by
  have hm (g : Lp ℝ 2 (squareMeasure 0 l)) : MemLp g 2 (volume.restrict (openSquare 0 l)) :=
    (Norms.memLp_squareMeasure_iff hl).1 (Lp.memLp g)
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  choose p hp using fun (b : Drift) (g : Lp ℝ 2 (squareMeasure 0 l)) =>
    exists_isH10_killedMean (η := η) hS hr b (hm g)
  let F (b : Drift) (g : Lp ℝ 2 (squareMeasure 0 l)) : LocalSpace l :=
    LocalSpace.ofH1 (hp b g).toIsH1
  have hF (b g) : (F b g).fn =ᵐ[volume.restrict (openSquare 0 l)]
      killedMean (openSquare 0 l) η b r g := fn_ofH1 hl _
  -- the uniform bound
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 < D ∧ openSquare (0 : Plane) l ⊆ Metric.ball 0 D := by
    obtain ⟨D, hD⟩ := (Spaces.isBounded_openSquare (0 : Plane) l).subset_ball 0
    exact ⟨max D 1, by positivity, hD.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨C, hKC⟩ := hK (|η| * D)
  have hb (b : Drift) (g : Lp ℝ 2 (squareMeasure 0 l)) :
      ‖F b g‖ ≤ (l⁻¹ * ((r ^ 2)⁻¹ * (l * (|C| * D * l))) + (r ^ 2)⁻¹ * (|C| * D * l)) * ‖g‖ := by
    obtain ⟨-, -, -, h1⟩ := hKC (openSquare 0 l) 0 D η (r ^ 2)⁻¹ b (LocalSpace.isOpen_square 0 l)
      hD hD0 le_rfl hθ.le b.measurable_coe b.norm_value_le
    obtain ⟨h2, h3⟩ := h1 g (hm g) _ (.inl rfl)
    have hg : eLpNorm g 2 (volume.restrict (openSquare 0 l)) = ENNReal.ofReal (l * ‖g‖) := by
      rw [eLpNorm_restrict_eq hl, ENNReal.ofReal_mul hl.le, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
      rfl
    have hCD : ENNReal.ofReal (C * D) * eLpNorm g 2 (volume.restrict (openSquare 0 l)) ≤
        ENNReal.ofReal (|C| * D * l * ‖g‖) := by
      rw [hg, mul_assoc _ l, ENNReal.ofReal_mul (p := |C| * D) (by positivity)]
      gcongr
      exact le_abs_self C
    have hsol : IsH10 (openSquare 0 l) (killedSol (openSquare 0 l) η b (r ^ 2)⁻¹ g)
        ((r ^ 2) • p b g) := by
      have h4 := (hp b g).const_smul (r ^ 2)
      refine h4.congr_ae (.of_forall fun x => ?_) .rfl
      simp only [Pi.smul_apply, smul_eq_mul, killedMean_eq_sol]
      field_simp
    have hN : 0 ≤ |C| * D * l * ‖g‖ := by positivity
    refine (norm_ofH1_le hl (hp b g).toIsH1 (A := (r ^ 2)⁻¹ * (l * (|C| * D * l * ‖g‖)))
      (B := (r ^ 2)⁻¹ * (|C| * D * l * ‖g‖)) (by positivity) (by positivity) ?_ ?_).trans
      (le_of_eq (by ring))
    · have h5 : ∀ x, ‖killedMean (openSquare 0 l) η b r g x‖ₑ ≤
          ENNReal.ofReal ((r ^ 2)⁻¹ * (|C| * D * l * ‖g‖)) := fun x => by
        rw [killedMean_eq_sol, ← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hθ, ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_mul hθ.le]
        gcongr
        exact (ENNReal.ofReal_le_ofReal_iff hN).1 ((h2 x).trans hCD)
      have h6 : avgNorm 2 0 l (killedMean (openSquare 0 l) η b r g) ≤
          ENNReal.ofReal ((r ^ 2)⁻¹ * (|C| * D * l * ‖g‖)) := by
        have := Norms.isProbabilityMeasure_squareMeasure (z := 0) hl
        have h7 := eLpNorm_mono_enorm_ae
          (LocalSpace.memLp_squareMeasure (hp b g).toIsH1.memLp).aestronglyMeasurable
          (μ := squareMeasure 0 l) (p := 2)
          (g := fun _ => (r ^ 2)⁻¹ * (|C| * D * l * ‖g‖)) (.of_forall fun x => (h5 x).trans_eq
            (by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]))
        refine h7.trans (le_of_eq ?_)
        rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
          ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      rw [eLpNorm_restrict_eq hl, mul_left_comm, ENNReal.ofReal_mul hl.le]
      gcongr
    · have h8 := (h3 _ hsol).trans hCD
      have h9 : p b g = (r ^ 2)⁻¹ • ((r ^ 2) • p b g) := by
        rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [h9, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hθ.le,
        ENNReal.ofReal_mul hθ.le]
      gcongr
  set M := l⁻¹ * ((r ^ 2)⁻¹ * (l * (|C| * D * l))) + (r ^ 2)⁻¹ * (|C| * D * l) with hM
  let T (b : Drift) : Lp ℝ 2 (squareMeasure 0 l) →L[ℝ] LocalSpace l := LinearMap.mkContinuous
    { toFun := F b
      map_add' := fun g g' => by
        refine eq_of_fn hl ((hF b _).trans ?_)
        have h1 := (ae_square_iff hl).1 (Lp.coeFn_add g g')
        refine (killedMean_congr hS hr b (hm _) h1).trans ?_
        filter_upwards [ae_restrict_of_ae (fn_add hl (F b g) (F b g')), hF b g, hF b g']
          with x a c d
        rw [a, c, d, killedMean_add hS hr b (hm g) (hm g')]
      map_smul' := fun c g => by
        rw [RingHom.id_apply]
        refine eq_of_fn hl ((hF b _).trans ?_)
        have h1 := (ae_square_iff hl).1 (Lp.coeFn_smul c g)
        refine (killedMean_congr hS hr b (hm _) h1).trans ?_
        filter_upwards [ae_restrict_of_ae (fn_smul hl c (F b g)), hF b g] with x a d
        rw [a, d, killedMean_smul] } M (hb b)
  refine ⟨T, ⟨M, fun b => LinearMap.mkContinuous_norm_le _ (by positivity) _⟩, fun g => ?_,
    fun b g f _ hgf => (hF b g).trans (killedMean_congr hS hr b (hm g) hgf)⟩
  -- strong continuity
  refine continuous_iff_seqContinuous.2 fun bs b hbs => ?_
  have hsol (b : Drift) : IsH10 (openSquare 0 l) (killedSol (openSquare 0 l) η b (r ^ 2)⁻¹ g)
      ((r ^ 2) • p b g) := by
    refine ((hp b g).const_smul (r ^ 2)).congr_ae (.of_forall fun x => ?_) .rfl
    simp only [Pi.smul_apply, smul_eq_mul, killedMean_eq_sol]
    field_simp
  have hlim := (hC (openSquare 0 l) η (r ^ 2)⁻¹ (LocalSpace.isOpen_square 0 l) (.inl hθ) g (hm g)
    _ (.inl rfl)).2 bs b hbs _ _ (fun n => hsol (bs n)) (hsol b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) : ENNReal.ofReal ‖T (bs n) g - T b g‖ ≤
      ENNReal.ofReal (l⁻¹ * (r ^ 2)⁻¹ + (r ^ 2)⁻¹) *
        (eLpNorm (fun x => killedSol (openSquare 0 l) η (bs n) (r ^ 2)⁻¹ g x -
          killedSol (openSquare 0 l) η b (r ^ 2)⁻¹ g x) 2 (volume.restrict (openSquare 0 l)) +
        eLpNorm (fun x => ((r ^ 2) • p (bs n) g) x - ((r ^ 2) • p b g) x) 2
          (volume.restrict (openSquare 0 l))) := by
    set u := fun x => killedSol (openSquare 0 l) η (bs n) (r ^ 2)⁻¹ g x -
          killedSol (openSquare 0 l) η b (r ^ 2)⁻¹ g x with hu
    set q := fun x => ((r ^ 2) • p (bs n) g) x - ((r ^ 2) • p b g) x with hq
    have h1 : IsH1 (openSquare 0 l) ((r ^ 2)⁻¹ • u) ((r ^ 2)⁻¹ • q) :=
      ((hsol (bs n)).toIsH1.sub (hsol b).toIsH1).const_smul _
    have h2 : T (bs n) g - T b g = LocalSpace.ofH1 h1 := by
      refine eq_of_fn hl (EventuallyEq.trans ?_ (fn_ofH1 hl h1).symm)
      have h3 : T (bs n) g - T b g = F (bs n) g + (-1 : ℝ) • F b g := by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      rw [h3]
      filter_upwards [ae_restrict_of_ae (fn_add hl (F (bs n) g) ((-1 : ℝ) • F b g)),
        ae_restrict_of_ae (fn_smul hl (-1) (F b g)), hF (bs n) g, hF b g] with x a c d e
      rw [a, c, d, e, killedMean_eq_sol, killedMean_eq_sol, hu]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hut : eLpNorm u 2 (volume.restrict (openSquare 0 l)) ≠ ∞ :=
      ((hsol (bs n)).toIsH1.memLp.sub (hsol b).toIsH1.memLp).eLpNorm_ne_top
    have hqt : eLpNorm q 2 (volume.restrict (openSquare 0 l)) ≠ ∞ :=
      ((hsol (bs n)).toIsH1.gradMemLp.sub (hsol b).toIsH1.gradMemLp).eLpNorm_ne_top
    have hs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E)
        (hf : eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≠ ∞) :
        eLpNorm ((r ^ 2)⁻¹ • f) 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal
          ((r ^ 2)⁻¹ * (eLpNorm f 2 (volume.restrict (openSquare 0 l))).toReal) := by
      rw [eLpNorm_const_smul, ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_toReal hf, ← ofReal_norm,
        Real.norm_of_nonneg hθ.le]
    have h4 := norm_ofH1_le hl h1 (by positivity) (by positivity) (hs u hut) (hs q hqt)
    rw [h2]
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    set a := (eLpNorm u 2 (volume.restrict (openSquare 0 l))).toReal with ha
    set c := (eLpNorm q 2 (volume.restrict (openSquare 0 l))).toReal with hc
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hut, ← ENNReal.ofReal_toReal hqt, ← ENNReal.ofReal_add ha0 hc0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 0 ≤ l⁻¹ * (r ^ 2)⁻¹ * c := by positivity
    have e2 : 0 ≤ (r ^ 2)⁻¹ * a := by positivity
    linarith [mul_add (l⁻¹ * (r ^ 2)⁻¹ + (r ^ 2)⁻¹) a c, add_mul (l⁻¹ * (r ^ 2)⁻¹) (r ^ 2)⁻¹ a,
      add_mul (l⁻¹ * (r ^ 2)⁻¹) (r ^ 2)⁻¹ c, mul_assoc l⁻¹ (r ^ 2)⁻¹ a]
  have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (l⁻¹ * (r ^ 2)⁻¹ + (r ^ 2)⁻¹)) hlim
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h5
  have h6 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) hle
  have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_zero]
    using h7

end PlanarDrift.FlowSpace
