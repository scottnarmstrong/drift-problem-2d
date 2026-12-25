module

public import PlanarDrift.Proofs.Flow.Comparison.Far

/-! `Flow.Far.Stmt`, the first part of (7.31), §7.7: the assembly. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The condition on the cells for a larger `δ` and a larger probability. -/
theorem IsAnchored.mono {μ : Measure Drift} {a σ δ δ' p p' : ℝ} (h : IsAnchored μ a σ δ p)
    (hδ : δ ≤ δ') (hp : p ≤ p') : IsAnchored μ a σ δ' p' := fun z =>
  (measure_mono (ofPred_subset_ofPred.2 fun _ hb hg =>
    hb ⟨hg.residual.trans (ENNReal.ofReal_le_ofReal hδ),
      fun k hk => (hg.excess k hk).trans (ENNReal.ofReal_le_ofReal hδ)⟩)).trans
    ((h z).trans (ENNReal.ofReal_le_ofReal hp))

namespace FlowComparison

variable {a K : ℝ}

theorem norm_sub_lt_one {x w : Plane} (h : x ∈ openSquare w 1) : ‖x - w‖ < 1 := by
  have h0 := abs_lt.1 (h 0)
  have h1 := abs_lt.1 (h 1)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- The mean displacement is bounded, uniformly in the drift and the starting point. -/
theorem exists_disp_le (hL : Resolvent.Law.Stmt) (ha : 0 ≤ a) (hK : 0 < K) :
    ∃ C : ℝ, ∀ (b : Drift) (x : Plane), IsProbabilityMeasure (resolventLaw a b K x) ∧
      ∫⁻ y, ‖y - x‖ₑ ∂(resolventLaw a b K x) ≤ ENNReal.ofReal C := by
  obtain ⟨C, c, hc, h⟩ := hL (a * K)
  refine ⟨K / c * C, fun b x => ?_⟩
  have h1 := (h a K b ha hK le_rfl b.measurable_coe b.norm_value_le).2 x
  refine ⟨h1.1, ?_⟩
  have h2 : ∀ y : Plane, ‖y - x‖ₑ ≤ ENNReal.ofReal (K / c) *
      ENNReal.ofReal (Real.exp (c * ‖y - x‖ / K)) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := Real.add_one_le_exp (c * ‖y - x‖ / K)
    calc ‖y - x‖ = K / c * (c * ‖y - x‖ / K) := by field_simp
      _ ≤ _ := by gcongr; linarith
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact h1.2

/-- The moments of the resolvent are finite. -/
theorem integrable_disp (hL : Resolvent.Law.Stmt) (ha : 0 ≤ a) (hK : 0 < K) (b : Drift)
    (x : Plane) (i : Fin 2) : IsProbabilityMeasure (resolventLaw a b K x) ∧
      Integrable (fun y : Plane => x i - y i) (resolventLaw a b K x) := by
  obtain ⟨C, h⟩ := exists_disp_le hL ha hK
  have hc' : Continuous fun y : Plane => x i - y i :=
    continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ⟨(h b x).1, hc'.aestronglyMeasurable,
    (lintegral_mono fun y => enorm_coord_sub_le x y i).trans_lt
      ((h b x).2.trans_lt ENNReal.ofReal_lt_top)⟩

theorem ofReal_exitProb {U : Set Plane} {b : Drift} {x : Plane}
    (h : IsProbabilityMeasure (resolventLaw a b K x)) :
    ENNReal.ofReal (exitProb U a b K x) = 1 - killedLaw U a b K x univ := by
  have h1 : killedLaw U a b K x univ ≤ 1 := (killedLaw_le_resolventLaw U K x univ).trans prob_le_one
  rw [exitProb, ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, measureReal_def,
    ENNReal.ofReal_toReal (h1.trans_lt ENNReal.one_lt_top).ne]

theorem measurable_resolventLaw (hMe : Model.Measurable.Stmt.{0}) (a : ℝ) (hK0 : 0 < K) :
    Measurable fun q : Drift × Plane => resolventLaw a q.1 K q.2 :=
  measurable_kernel (m := fun b => resolventLaw a b K)
    ((hMe Drift (fun b => b) a (K ^ 2)⁻¹ Drift.measurable_value fun b x => b.norm_value_le x).1
      (by positivity)) (ENNReal.ofReal (K ^ 2)⁻¹) fun _ _ => rfl

theorem measurable_killedLaw (hMe : Model.Measurable.Stmt.{0}) (a : ℝ) (hK0 : 0 < K)
    {V : Set Plane} (hV : IsOpen V) :
    Measurable fun q : Drift × Plane => killedLaw V a q.1 K q.2 :=
  measurable_kernel (m := fun b => killedLaw V a b K)
    ((hMe Drift (fun b => b) a (K ^ 2)⁻¹ Drift.measurable_value fun b x => b.norm_value_le x).2
      V hV (.inl (by positivity))) (ENNReal.ofReal (K ^ 2)⁻¹) fun _ _ => rfl

/-- The displacement is integrable over a cell. -/
theorem integrableOn_disp (hL : Resolvent.Law.Stmt) (ha : 0 ≤ a) (hK0 : 0 < K) (i : Fin 2)
    (w : Plane) (b : Drift) {m : Drift → Plane → Measure Plane}
    (hm : Measurable fun q : Drift × Plane => m q.1 q.2)
    (hle : ∀ b x, m b x ≤ resolventLaw a b K x) :
    IntegrableOn (fun x : Plane => ∫ y, (x i - y i) ∂(m b x)) (openSquare w 1) := by
  obtain ⟨C, hC⟩ := exists_disp_le hL ha hK0
  have hm1 : ∀ b x, m b x univ ≤ 1 := fun b x => by
    have := (hC b x).1
    exact (hle b x univ).trans prob_le_one
  refine Measure.integrableOn_of_bounded (M := (ENNReal.ofReal C).toReal)
    (Spaces.volume_openSquare_ne_top w 1)
    (measurable_disp hm hm1 i b).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [← toReal_enorm]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono fun y => enorm_coord_sub_le x y i).trans
        ((lintegral_mono' (hle b x) le_rfl).trans (hC b x).2)))

/-- The difference of the displacements in a cell for the resolvent and for its restriction. -/
theorem enorm_cellDisp_sub_le (hMe : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (ha : 0 ≤ a) (hK0 : 0 < K) {d : ℝ} (i : Fin 2) (w : Plane) (b : Drift) {F E : ℝ≥0∞}
    (hF : ∀ x ∈ openSquare w 1, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw a b K x) ≤ F)
    (hE : ∀ x ∈ openSquare w 1, ENNReal.ofReal (exitProb (Metric.ball x d) a b K x) ≤ E) :
    ‖cellDisp (fun b => resolventLaw a b K) i w b -
      cellDisp (fun b => killedLaw (Metric.ball w (d + 1)) a b K) i w b‖ₑ ^ 2 ≤ F * E := by
  have hprob := fun (b : Drift) (x : Plane) => (integrable_disp hL ha hK0 b x i).1
  set V := Metric.ball w (d + 1) with hV
  have hVo : IsOpen V := Metric.isOpen_ball
  have hx : ∀ x ∈ openSquare w 1, ‖(∫ y, (x i - y i) ∂(resolventLaw a b K x)) -
      ∫ y, (x i - y i) ∂(killedLaw V a b K x)‖ₑ ≤ (F * E) ^ (1 / 2 : ℝ) := fun x hx => by
    have := hprob b x
    have h3 := enorm_disp_sub_le (killedLaw_le_resolventLaw V K x) x
      (integrable_disp hL ha hK0 b x i).2
    have hball : Metric.ball x d ⊆ V := Metric.ball_subset_ball' (by
      rw [dist_eq_norm]; linarith [norm_sub_lt_one hx])
    have h4 : resolventLaw a b K x univ - killedLaw V a b K x univ ≤ E := by
      rw [measure_univ]
      refine le_trans ?_ (hE x hx)
      rw [ofReal_exitProb this]
      exact tsub_le_tsub_left (killedLaw_mono hball K x univ) 1
    have h5 := h3.trans (mul_le_mul' (hF x hx) h4)
    calc _ = (‖(∫ y, (x i - y i) ∂(resolventLaw a b K x)) -
      ∫ y, (x i - y i) ∂(killedLaw V a b K x)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr
  have h6 := integral_sub
    (integrableOn_disp hL ha hK0 i w b (measurable_resolventLaw hMe a hK0) fun _ _ => le_rfl)
    (integrableOn_disp hL ha hK0 i w b (measurable_killedLaw hMe a hK0 hVo)
      fun _ x => killedLaw_le_resolventLaw V K x)
  simp only [cellDisp]
  rw [← h6]
  calc _ ≤ ((F * E) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr; exact enorm_cell_le hx
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem arith_far {C₁ C₂ Ce ce B d s t : ℝ} (hK0 : 0 < K) (hB : B = 1 + |C₁| + |C₂| + |Ce|)
    (hBB : B ≤ B ^ 2) (hs : s = ce * d / K ^ 2) (ht : t = Real.exp (-(s / 2)) / K ^ 4) :
    t * (|C₂| * K ^ (2 * 2 * 2)) + t⁻¹ * (|Ce| * Real.exp (-s)) ≤
      (B * K ^ 2 * Real.exp (-(ce / 4 * d / K ^ 2))) ^ 2 := by
  have e1 : Real.exp (-s) = Real.exp (-(s / 2)) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(ce / 4 * d / K ^ 2)) ^ 2 = Real.exp (-(s / 2)) := by
    rw [← Real.exp_nat_mul, hs]; congr 1; push_cast; ring
  rw [mul_pow, e2, e1, ht]
  have e3 : Real.exp (-(s / 2)) / K ^ 4 * (|C₂| * K ^ (2 * 2 * 2)) +
      (Real.exp (-(s / 2)) / K ^ 4)⁻¹ *
        (|Ce| * (Real.exp (-(s / 2)) * Real.exp (-(s / 2)))) =
      (|C₂| + |Ce|) * K ^ 4 * Real.exp (-(s / 2)) := by
    have := (Real.exp_pos (-(s / 2))).ne'
    field_simp
    ring
  rw [e3]
  have e4 : |C₂| + |Ce| ≤ B ^ 2 := by linarith [abs_nonneg C₁]
  calc _ ≤ B ^ 2 * K ^ 4 * Real.exp (-(s / 2)) := by gcongr
    _ = _ := by ring

/-- The displacement in a cell and its localization, with their second moments. -/
theorem exists_cell_bounds (hMe : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hEs : Flow.Escape.Stmt) (hMo : Flow.Moments.Stmt) :
    ∃ δ₀ B c : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 ≤ B ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ]
      (a σ K d : ℝ), 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 → FiniteRange μ → IsAnchored μ a σ δ₀ δ₀ →
      1 ≤ K → 1 ≤ d → ∀ (i : Fin 2) (w : Plane),
        Measurable (cellDisp (fun b => resolventLaw a b K) i w) ∧
        Measurable (cellDisp (fun b => killedLaw (Metric.ball w (d + 1)) a b K) i w) ∧
        eLpNorm (cellDisp (fun b => resolventLaw a b K) i w) 2 μ ≤ ENNReal.ofReal (B * K ^ 2) ∧
        eLpNorm (fun b => cellDisp (fun b => resolventLaw a b K) i w b -
          cellDisp (fun b => killedLaw (Metric.ball w (d + 1)) a b K) i w b) 2 μ ≤
            ENNReal.ofReal (B * K ^ 2 * Real.exp (-(c * d / K ^ 2))) := by
  obtain ⟨δe, Ce, ce, hδe, hce, hE⟩ := hEs
  obtain ⟨δm, hδm, hM⟩ := hMo
  obtain ⟨C₁, h1⟩ := hM 1 2
  obtain ⟨C₂, h2⟩ := hM 2 2
  set B := 1 + |C₁| + |C₂| + |Ce| with hB
  have hB1 : 1 ≤ B := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg Ce]
  have hBB : B ≤ B ^ 2 := by nlinarith
  refine ⟨min δe δm, B, ce / 4, lt_min hδe hδm, by positivity, by linarith,
    fun μ _ a σ K d ha hσ hF hA hK hd i w => ?_⟩
  have hK0 : 0 < K := by linarith
  have hprob := fun (b : Drift) (x : Plane) => (integrable_disp hL ha hK0 b x i).1
  set V := Metric.ball w (d + 1) with hV
  have hVo : IsOpen V := Metric.isOpen_ball
  have m1 := measurable_cellDisp (m := fun b => resolventLaw a b K)
    (measurable_resolventLaw hMe a hK0)
    (fun b x => (hprob b x).measure_univ.le) i w
  have m2 := measurable_cellDisp (m := fun b => killedLaw V a b K)
    (measurable_killedLaw hMe a hK0 hVo)
    (fun b x => (killedLaw_le_resolventLaw V K x univ).trans (hprob b x).measure_univ.le) i w
  obtain ⟨F₁, hF₁, hF₁b, hF₁i⟩ := h1 μ a σ ha hσ hF
    (hA.mono (min_le_right _ _) (min_le_right _ _)) K w hK
  obtain ⟨F₂, hF₂, hF₂b, hF₂i⟩ := h2 μ a σ ha hσ hF
    (hA.mono (min_le_right _ _) (min_le_right _ _)) K w hK
  obtain ⟨E, hEm, hE1, hEb, hEi⟩ := hE μ a σ ha hσ hF
    (hA.mono (min_le_left _ _) (min_le_left _ _)) K d w hK hd
  refine ⟨m1, m2, eLpNorm_two_le m1.aestronglyMeasurable (by positivity) ?_,
    eLpNorm_two_le (m1.sub m2).aestronglyMeasurable (by positivity) ?_⟩
  · calc _ ≤ ∫⁻ b, F₁ b ^ 2 ∂μ := lintegral_mono fun b => by
          gcongr
          refine enorm_cell_le fun x hx => (enorm_integral_le_lintegral_enorm _).trans ?_
          refine (lintegral_mono fun y => enorm_coord_sub_le x y i).trans ?_
          simpa using hF₁b b x hx
      _ ≤ _ := hF₁i.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * K ^ (2 * 1 * 2) ≤ B ^ 2 * K ^ 4 := by
          gcongr
          linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg Ce]
      _ = _ := by ring
  · set s := ce * d / K ^ 2 with hs
    set t := Real.exp (-(s / 2)) / K ^ 4 with ht
    have ht0 : 0 < t := by positivity
    calc _ ≤ ∫⁻ b, (ENNReal.ofReal t * F₂ b ^ 2 + ENNReal.ofReal t⁻¹ * E b) ∂μ :=
          lintegral_mono fun b =>
            (enorm_cellDisp_sub_le hMe hL ha hK0 i w b (hF₂b b) (hEb b)).trans
              ((mul_le_add_sq _ _ ht0).trans (by
            gcongr
            rw [sq]
            exact mul_le_of_le_one_left' (hE1 b)))
      _ = ENNReal.ofReal t * (∫⁻ b, F₂ b ^ 2 ∂μ) + ENNReal.ofReal t⁻¹ * ∫⁻ b, E b ∂μ := by
          rw [lintegral_add_left ((hF₂.pow_const 2).const_mul _),
            lintegral_const_mul _ (hF₂.pow_const 2), lintegral_const_mul _ hEm]
      _ ≤ ENNReal.ofReal t * ENNReal.ofReal (|C₂| * K ^ (2 * 2 * 2)) +
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal (|Ce| * Real.exp (-s)) := by
          gcongr
          · exact hF₂i.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
          · exact hEi.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact arith_far hK0 hB hBB hs ht

end FlowComparison

open FlowComparison in
/-- (7.31), §7.7, for the diffusion. -/
theorem Flow.Far.proof_of (hMe : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hLo : Killed.Local.Stmt) (hEs : Flow.Escape.Stmt) (hMo : Flow.Moments.Stmt) :
    Flow.Far.Stmt := by
  obtain ⟨δ₀, B, c, hδ₀, hc, hB, h⟩ := exists_cell_bounds hMe hL hEs hMo
  refine ⟨δ₀, 3 * B ^ 2 * Real.exp (c * 5), c / 5, hδ₀, by positivity,
    fun μ _ a σ K ha hσ hF hA hK i z => ?_⟩
  have hK0 : 0 < K := by linarith
  have hX : ∀ w : Plane, (fun b : Drift => ∫ x in openSquare w 1,
      (x i - resolventMean a b K (fun y => y i) x)) =
        cellDisp (fun b => resolventLaw a b K) i w := fun w => by
    ext b
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨hp, hi⟩ := integrable_disp hL ha hK0 b x i
    have hi' : Integrable (fun y : Plane => y i) (resolventLaw a b K x) := by
      refine ((integrable_const (x i)).sub hi).congr (.of_forall fun y => ?_)
      simp only [Pi.sub_apply]; ring
    simp only [resolventMean]
    rw [integral_sub (integrable_const _) hi']
    simp
  rw [hX, hX]
  have hM0 : 0 ≤ B * K ^ 2 := by positivity
  obtain ⟨m1, -, n1, -⟩ := h μ a σ K 1 ha hσ hF hA hK le_rfl i 0
  obtain ⟨m2, -, n2, -⟩ := h μ a σ K 1 ha hσ hF hA hK le_rfl i (latticePoint z)
  refine ⟨memLp_of_le n2, ?_⟩
  set r := ‖latticePoint z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  rcases lt_or_ge r 5 with hz | hz
  · refine (abs_cov_le_mul (memLp_of_le n1) (memLp_of_le n2) hM0 hM0 n1 n2).trans ?_
    have h1 : c / 5 * r / K ^ 2 ≤ c * 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc.le hr0, mul_nonneg hc.le (sub_nonneg.2 hK2)]
    have h2 : 1 ≤ Real.exp (c * 5) * Real.exp (-(c / 5 * r / K ^ 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h3 : 0 ≤ B ^ 2 * K ^ 4 := by positivity
    calc _ = B ^ 2 * K ^ 4 * 1 := by ring
      _ ≤ 3 * (B ^ 2 * K ^ 4) * (Real.exp (c * 5) * Real.exp (-(c / 5 * r / K ^ 2))) :=
          mul_le_mul (by linarith) h2 zero_le_one (by positivity)
      _ = _ := by ring
  · set d := (r - 3) / 2 with hd
    have hd1 : 1 ≤ d := by linarith
    obtain ⟨-, k1, -, p1⟩ := h μ a σ K d ha hσ hF hA hK hd1 i 0
    obtain ⟨-, k2, -, p2⟩ := h μ a σ K d ha hσ hF hA hK hd1 i (latticePoint z)
    set e := Real.exp (-(c * d / K ^ 2)) with he
    have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hsig : ∀ w : Plane, Measurable
        (cellDisp (fun b => killedLaw (Metric.ball w (d + 1)) a b K) i w) →
        Measurable[Drift.sigma (Metric.ball w (d + 1))]
          (cellDisp (fun b => killedLaw (Metric.ball w (d + 1)) a b K) i w) := fun w hw => by
      refine Drift.measurable_sigma hw fun b => ?_
      have h1 : ∀ᵐ x ∂volume.restrict (Metric.ball w (d + 1)),
          Drift.cut (Metric.ball w (d + 1)) b x = b x := by
        filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq (b := b)
          Metric.isOpen_ball.measurableSet), ae_restrict_mem Metric.isOpen_ball.measurableSet]
          with x hx hx'
        rw [hx, indicator_of_mem hx']
      have h2 := (hLo (Metric.ball w (d + 1)) a (K ^ 2)⁻¹ _ b Metric.isOpen_ball
        (.inl (by positivity)) (Drift.cut _ b).measurable_coe (Drift.cut _ b).norm_value_le
        b.measurable_coe b.norm_value_le h1).1
      simp only [cellDisp, killedLaw, h2]
    have hind : IndepFun (cellDisp (fun b => killedLaw (Metric.ball 0 (d + 1)) a b K) i 0)
        (cellDisp (fun b => killedLaw (Metric.ball (latticePoint z) (d + 1)) a b K) i
          (latticePoint z)) μ := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (hF (Metric.ball 0 (d + 1)) (Metric.ball (latticePoint z) (d + 1)) Metric.isOpen_ball
          Metric.isOpen_ball fun x hx y hy => ?_) (hsig _ k2).comap_le) (hsig _ k1).comap_le
      have t1 := dist_triangle4 (0 : Plane) x y (latticePoint z)
      rw [dist_zero_left, ← hr] at t1
      rw [Metric.mem_ball, dist_comm] at hx
      rw [Metric.mem_ball] at hy
      linarith
    have q1 := memLp_of_le n1
    have q2 := memLp_of_le n2
    have r1 : MemLp (cellDisp (fun b => killedLaw (Metric.ball 0 (d + 1)) a b K) i 0) 2 μ := by
      refine (q1.sub (memLp_of_le p1)).ae_eq (.of_forall fun b => ?_)
      simp only [Pi.sub_apply]; ring
    have r2 : MemLp (cellDisp (fun b => killedLaw (Metric.ball (latticePoint z) (d + 1)) a b K) i
        (latticePoint z)) 2 μ := by
      refine (q2.sub (memLp_of_le p2)).ae_eq (.of_forall fun b => ?_)
      simp only [Pi.sub_apply]; ring
    have key := abs_cov_sub_le q1 q2 r1 r2 hM0 (by positivity) n1 n2 p1 p2
    rw [hind.covariance_eq_zero r1 r2, sub_zero] at key
    refine key.trans ?_
    have h4 : e ≤ Real.exp (c * 5) * Real.exp (-(c / 5 * r / K ^ 2)) := by
      have h5 : e ≤ Real.exp (-(c / 5 * r / K ^ 2)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        gcongr ?_ / _
        nlinarith
      exact h5.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity)))
    calc _ ≤ B * K ^ 2 * e * (2 * (B * K ^ 2) + B * K ^ 2 * 1) := by gcongr
      _ = 3 * B ^ 2 * K ^ 4 * e := by ring
      _ ≤ 3 * B ^ 2 * K ^ 4 * (Real.exp (c * 5) * Real.exp (-(c / 5 * r / K ^ 2))) := by gcongr
      _ = _ := by ring

end PlanarDrift

end
