module

public import PlanarDrift.Proofs.Flow.Close
public import PlanarDrift.Proofs.Flow.Comparison.Assembly
public import PlanarDrift.Proofs.Flow.Space.Basic
public import PlanarDrift.Statements.Flow.Variance

/-! `Flow.SquareComparison.Stmt`, §7.10 (with §7.7): the comparison of the diffusion and
the modified operators with the mean square displacement as a third value. The first two values are
as in `Flow.Comparison.proof_of`. For the third one the squares of two functions with a small
difference `e` are compared by `|v² - f²| ≤ t f² + (1 + t⁻¹) e²`, with `t = g¹⁶`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.SquareComparison

/-- The datum in the cell `□_0`, as an element of `L²`. -/
noncomputable def cellL2 {ℓ : ℕ} (hℓ : (0 : ℝ) < ℓ) :
    LocalSpace ℓ →L[ℝ] Lp ℝ 2 ((volume : Measure Plane).restrict (openSquare 0 1)) :=
  (LpToLpRestrictCLM Plane ℝ ℝ volume 2 (openSquare 0 1)).comp (FlowSpace.dataL2 hℓ)

theorem cellL2_ae {ℓ : ℕ} (hℓ : (0 : ℝ) < ℓ) (w : LocalSpace ℓ) :
    cellL2 hℓ w =ᵐ[volume.restrict (openSquare 0 1)] w.fn :=
  (LpToLpRestrictCLM_coeFn ℝ (openSquare 0 1) (FlowSpace.dataL2 hℓ w)).trans
    (ae_restrict_of_ae (FlowSpace.dataL2_ae hℓ w))

theorem cellProduct_self {ℓ : ℕ} (hℓ : (0 : ℝ) < ℓ) (w : LocalSpace ℓ) :
    cellProduct w w = ‖cellL2 hℓ w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, cellProduct]
  refine integral_congr_ae ?_
  filter_upwards [cellL2_ae hℓ w] with x hx
  simp [hx, sq]

theorem cellProduct_self_le {ℓ : ℕ} (hℓ : (0 : ℝ) < ℓ) (w : LocalSpace ℓ) :
    cellProduct w w ≤ (ℓ * ‖w‖) ^ 2 := by
  rw [cellProduct_self hℓ]
  gcongr
  rw [Lp.norm_def, eLpNorm_congr_ae (cellL2_ae hℓ w)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (FlowSpace.eLpNorm_fn_le hℓ w))

theorem lintegral_sq {f : Plane → ℝ} {S : Set Plane} (hf : IntegrableOn (fun x => f x ^ 2) S) :
    ∫⁻ x in S, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in S, f x ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem abs_sq_sub_sq_le {t : ℝ} (ht : 0 < t) (v f : ℝ) :
    |v ^ 2 - f ^ 2| ≤ t * f ^ 2 + (1 + t⁻¹) * (v - f) ^ 2 := by
  have h1 : t * f ^ 2 + t⁻¹ * (v - f) ^ 2 - 2 * f * (v - f) = t⁻¹ * (t * f - (v - f)) ^ 2 := by
    field_simp; ring
  have h2 : t * f ^ 2 + t⁻¹ * (v - f) ^ 2 + 2 * f * (v - f) = t⁻¹ * (t * f + (v - f)) ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ t⁻¹ * (t * f - (v - f)) ^ 2 := by positivity
  have h4 : 0 ≤ t⁻¹ * (t * f + (v - f)) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h4, sq_nonneg (v - f)]

/-- The third value, §7.10. -/
theorem abs_square_sub_le (hMe : Model.Measurable.Stmt.{0}) (hSO : Flow.SquareObservables.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q a K : ℝ} (hμ : IsDriftLaw μ Q) (ha : 0 ≤ a)
    (hK : 1 ≤ K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε m t : ℝ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (ht : 0 < t)
    (h1 : ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => y 0) x - x 0 - (linearField K R D 0 b 0).fn x‖ₑ ^ 2) ∂μ ≤
        ENNReal.ofReal (ε ^ 2))
    (h2 : StronglyMeasurable (fun b => linearField K R D 0 b 0))
    (h3 : ∀ b, ‖linearField K R D 0 b 0‖ ≤ m) :
    |(K ^ 2)⁻¹ * meanSquare μ a K - 2 * modifiedSquare μ K R D| ≤
      2 * (t * (ℓ * m) ^ 2 + (1 + t⁻¹) * ε ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hc : Continuous fun x : Plane => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  set w : Drift → LocalSpace ℓ := fun b => linearField K R D 0 b 0 with hw
  set v : Drift → Plane → ℝ := fun b x => resolventMean a b K (fun y => y 0) x - x 0 with hv
  have cv : ∀ b, Continuous (v b) := fun b =>
    (FlowComparison.continuous_coord_mean ha hK0 b 0).2.sub hc
  set X : Drift → ℝ := fun b => ∫ x in openSquare 0 1, v b x ^ 2 with hX
  set Y : Drift → ℝ := fun b => cellProduct (w b) (w b) with hY
  have mf : ∀ b, MemLp (w b).fn 2 (volume.restrict (openSquare 0 1)) := fun b =>
    (FlowSpace.memLp_fn hℓ0 (w b)).restrict _
  have iX : ∀ b, IntegrableOn (fun x => v b x ^ 2) (openSquare 0 1) := fun b =>
    FlowComparison.integrableOn_cell ((cv b).pow 2)
  have mv : ∀ b, MemLp (v b) 2 (volume.restrict (openSquare 0 1)) := fun b =>
    (memLp_two_iff_integrable_sq (cv b).aestronglyMeasurable).2 (iX b)
  have iY : ∀ b, IntegrableOn (fun x => (w b).fn x ^ 2) (openSquare 0 1) := fun b =>
    (mf b).integrable_sq
  have iE : ∀ b, IntegrableOn (fun x => (v b x - (w b).fn x) ^ 2) (openSquare 0 1) := fun b =>
    ((mv b).sub (mf b)).integrable_sq
  have eY : ∀ b, Y b = ∫ x in openSquare 0 1, (w b).fn x ^ 2 := fun b => by
    simp only [hY, cellProduct, sq]
  have hY0 : ∀ b, 0 ≤ Y b := fun b => by rw [eY]; exact integral_nonneg fun x => sq_nonneg _
  have hYm : ∀ b, Y b ≤ (ℓ * m) ^ 2 := fun b => (cellProduct_self_le hℓ0 (w b)).trans (by
    have := h3 b
    gcongr)
  -- the difference for one drift
  have hD : ∀ b, |X b - Y b| ≤ t * (ℓ * m) ^ 2 +
      (1 + t⁻¹) * ∫ x in openSquare 0 1, (v b x - (w b).fn x) ^ 2 := fun b => by
    calc |X b - Y b| = |∫ x in openSquare 0 1, (v b x ^ 2 - (w b).fn x ^ 2)| := by
          rw [eY, integral_sub (iX b) (iY b)]
      _ ≤ ∫ x in openSquare 0 1, |v b x ^ 2 - (w b).fn x ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ x in openSquare 0 1,
          (t * (w b).fn x ^ 2 + (1 + t⁻¹) * (v b x - (w b).fn x) ^ 2) :=
        integral_mono ((iX b).sub (iY b)).abs
          (((iY b).const_mul t).add ((iE b).const_mul (1 + t⁻¹)))
          fun x => abs_sq_sub_sq_le ht _ _
      _ = t * Y b + (1 + t⁻¹) * ∫ x in openSquare 0 1, (v b x - (w b).fn x) ^ 2 := by
        rw [integral_add ((iY b).const_mul t) ((iE b).const_mul (1 + t⁻¹)), integral_const_mul,
          integral_const_mul, eY]
      _ ≤ _ := by
        have := hYm b
        gcongr
  have ht1 : 0 ≤ 1 + t⁻¹ := by positivity
  -- integration over the drift
  have hI : ∫⁻ b, ‖X b - Y b‖ₑ ∂μ ≤
      ENNReal.ofReal (t * (ℓ * m) ^ 2 + (1 + t⁻¹) * ε ^ 2) := by
    calc ∫⁻ b, ‖X b - Y b‖ₑ ∂μ ≤ ∫⁻ b, (ENNReal.ofReal (t * (ℓ * m) ^ 2) +
          ENNReal.ofReal (1 + t⁻¹) * ∫⁻ x in openSquare 0 1, ‖v b x - (w b).fn x‖ₑ ^ 2) ∂μ := by
          refine lintegral_mono fun b => ?_
          rw [lintegral_sq (iE b), ← ENNReal.ofReal_mul ht1,
            ← ENNReal.ofReal_add (by positivity)
              (mul_nonneg ht1 (integral_nonneg fun x => sq_nonneg _)), Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hD b)
      _ = ENNReal.ofReal (t * (ℓ * m) ^ 2) + ENNReal.ofReal (1 + t⁻¹) *
          ∫⁻ b, (∫⁻ x in openSquare 0 1, ‖v b x - (w b).fn x‖ₑ ^ 2) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (t * (ℓ * m) ^ 2) + ENNReal.ofReal (1 + t⁻¹) *
          ENNReal.ofReal (ε ^ 2) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul ht1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have sX : StronglyMeasurable X := by
    have h4 : Measurable fun q : Drift × Plane =>
        (resolventMean a q.1 K (fun y => y 0) q.2 - q.2 0) ^ 2 :=
      ((FlowComparison.measurable_resolventMean hMe ha hK0 hc.measurable).sub
        (hc.measurable.comp measurable_snd)).pow_const 2
    exact h4.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (openSquare 0 1))
  have sY : StronglyMeasurable Y := by
    have e : Y = fun b => ‖cellL2 hℓ0 (w b)‖ ^ 2 := funext fun b => cellProduct_self hℓ0 (w b)
    rw [e]
    exact ((cellL2 hℓ0).continuous.comp_stronglyMeasurable h2).norm.pow 2
  have jD : Integrable (fun b => X b - Y b) μ :=
    ⟨(sX.sub sY).aestronglyMeasurable, hI.trans_lt ENNReal.ofReal_lt_top⟩
  have jY : Integrable Y μ := Integrable.of_bound sY.aestronglyMeasurable ((ℓ * m) ^ 2)
    (.of_forall fun b => by rw [Real.norm_of_nonneg (hY0 b)]; exact hYm b)
  have hXY : (∫ b, X b ∂μ) - ∫ b, Y b ∂μ = ∫ b, (X b - Y b) ∂μ := by
    have h4 := integral_add jD jY
    simp only [sub_add_cancel] at h4
    linarith
  have hB : |∫ b, (X b - Y b) ∂μ| ≤ t * (ℓ * m) ^ 2 + (1 + t⁻¹) * ε ^ 2 := by
    have h4 := (enorm_integral_le_lintegral_enorm fun b => X b - Y b).trans hI
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have hM : ∫ b, X b ∂μ = meanSquare μ a K / 2 := by
    have h4 := (hSO μ Q hμ a K ha hK0).2 0
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun b => integral_nonneg fun x => sq_nonneg _) sX.aestronglyMeasurable]
    have h5 : ∫⁻ b, ENNReal.ofReal (X b) ∂μ = ENNReal.ofReal (meanSquare μ a K / 2) := by
      rw [← h4]
      exact lintegral_congr fun b => (lintegral_sq (iX b)).symm
    have h6 : 0 ≤ meanSquare μ a K := ENNReal.toReal_nonneg
    rw [h5, ENNReal.toReal_ofReal (by positivity)]
  have e : (K ^ 2)⁻¹ * meanSquare μ a K - 2 * modifiedSquare μ K R D =
      (K ^ 2)⁻¹ * (2 * ∫ b, (X b - Y b) ∂μ) := by
    rw [← hXY, hM, modifiedSquare]; ring
  rw [e, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 * (2 * |∫ b, (X b - Y b) ∂μ|) := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hK)
    _ ≤ _ := by rw [one_mul]; gcongr

/-- The arithmetic of the third value. -/
theorem arith_square {g l m : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 3) (hl0 : 0 ≤ l) (hl : l ≤ g⁻¹)
    (hm0 : 0 ≤ m) (hm : m ≤ 9 * g⁻¹ ^ 2) :
    2 * (g ^ 16 * (l * m) ^ 2 + (1 + (g ^ 16)⁻¹) * (g ^ 20) ^ 2) ≤ g ^ 3 := by
  have hgh : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have h1 : g ^ 16 * (l * m) ^ 2 ≤ 81 * g ^ 10 := by
    calc _ ≤ g ^ 16 * (g⁻¹ * (9 * g⁻¹ ^ 2)) ^ 2 := by gcongr
      _ = 81 * g ^ 10 * (g * g⁻¹) ^ 6 := by ring
      _ = _ := by rw [hgh]; ring
  have h2 : (1 + (g ^ 16)⁻¹) * (g ^ 20) ^ 2 = g ^ 30 * g ^ 10 + g ^ 14 * g ^ 10 := by
    field_simp
  have h3 : g ^ 30 * g ^ 10 ≤ 1 * g ^ 10 := by
    gcongr; exact pow_le_one₀ hg.le (by linarith)
  have h4 : g ^ 14 * g ^ 10 ≤ 1 * g ^ 10 := by
    gcongr; exact pow_le_one₀ hg.le (by linarith)
  have h5 : g ^ 7 ≤ (1 / 3) ^ 7 := by gcongr
  calc _ ≤ 166 * g ^ 7 * g ^ 3 := by rw [h2]; linarith [show g ^ 10 = g ^ 7 * g ^ 3 by ring]
    _ ≤ 1 * g ^ 3 := by gcongr; linarith [show (166 : ℝ) * (1 / 3) ^ 7 ≤ 1 by norm_num]
    _ = _ := one_mul _

end PlanarDrift.SquareComparison

open PlanarDrift.FlowComparison

namespace PlanarDrift

/-- `Flow.SquareComparison.Stmt`, §7.7 and §7.10. -/
theorem Flow.SquareComparison.proof_of (hMe : Model.Measurable.Stmt.{0})
    (hO : Flow.Observables.Stmt) (hCo : Flow.Corrections.Stmt) (hMo : Flow.Modified.Stmt)
    (hFa : Flow.Far.Stmt) (hSO : Flow.SquareObservables.Stmt) :
    Flow.SquareComparison.Stmt := by
  obtain ⟨κ, N₁, hcl⟩ := Flow.Close.proof
  obtain ⟨C, hco⟩ := hCo
  obtain ⟨ω, w1, w2, w3, w4⟩ := Bg.LatticePartition.proof
  have hω : IsWindow ω := ⟨w1, w2, w3, w4⟩
  obtain ⟨B, hB⟩ := hco ω hω
  obtain ⟨L, hL⟩ := exists_logs κ B C
  obtain ⟨g₁, hg₁, h1⟩ := hcl ω hω L
  obtain ⟨Cm, g₂, hg₂, h2⟩ := hMo L
  obtain ⟨δ₀, CF, c, hδ₀, hc, h3⟩ := hFa
  set c₀ := min c (1 / 200) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc (by norm_num)
  obtain ⟨Cs, h4⟩ := Bg.LatticeSum.proof (c₀ / 2) (by positivity)
  set P := 19 * (|CF| + 1) with hP
  have hP1 : 1 ≤ P := by linarith [abs_nonneg CF]
  -- the conditions on `g`
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ g₁ ∧ g ≤ g₂ ∧ g ≤ δ₀ ∧ g ≤ 1 / 3 ∧
      g ^ (49 / 100 : ℝ) ≤ δ₀ ∧
      logs L g * g ≤ 1 ∧ logs Cm g * g ≤ 1 ∧ logs L g * g ^ (49 / 100 : ℝ) ≤ 1 ∧
      P * |Cs| * 100 * g ≤ 1 := by
    filter_upwards [eventually_le hg₁, eventually_le hg₂, eventually_le hδ₀,
      eventually_le (show (0 : ℝ) < 1 / 3 by norm_num),
      eventually_const_mul_rpow_le 1 (show (0 : ℝ) < 49 / 100 by norm_num) hδ₀,
      eventually_logs_mul_rpow_le L one_pos, eventually_logs_mul_rpow_le Cm one_pos,
      eventually_logs_mul_rpow_le L (show (0 : ℝ) < 49 / 100 by norm_num),
      eventually_const_mul_rpow_le (P * |Cs| * 100) one_pos one_pos]
      with g e1 e2 e3 e4 e5 e6 e7 e8 e9
    simp only [Real.rpow_one, Real.rpow_zero, one_mul] at e5 e6 e7 e8 e9
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  obtain ⟨g₀, hg₀, hev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨L, max N₁ 1, g₀, hg₀, fun g hg => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hev hg
  have hg0 : 0 < g := hg.1
  have hg1 : g ≤ 1 := by linarith
  have hh : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).2 hg1
  obtain ⟨s1, s2, s3, -⟩ := side_bounds κ hg0 hg1
  obtain ⟨l1, l2, l3⟩ := hL g hg0 hg1
  set ℓ := side κ g with hℓ
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one hg0.le hg1 (by norm_num)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  set A := |B| * (ℓ : ℝ) ^ C * ε with hA
  have hA0 : 0 ≤ A := by positivity
  have hle : ∀ x : ℝ, x * g ≤ 1 → x ≤ g⁻¹ := fun x hx => (le_inv_mul_iff₀ hg0).2 (by linarith)
    |>.trans_eq (mul_one _)
  have hR : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), IsRange L g σ K ℓ A :=
    fun σ hσ K hK => ⟨⟨hg0, by linarith⟩, hσ, hK, s1, s2, l1, hA0,
      mul_le_mul_of_nonneg_right l3 hε0.le⟩
  refine ⟨ℓ, A, hR, fun μ _ Q a σ hμ ha hσ hAn => ?_⟩
  obtain ⟨D, hD, -, hD'⟩ := hB a σ A ℓ ha hσ hA0 s1 s2
  refine ⟨D, hD, fun K hK R hRf => ?_⟩
  have hK1 : 1 ≤ K := hK.1
  have hK0 : 0 < K := by linarith
  have hr := hR σ hσ K hK
  have hAn1 : IsAnchored μ a σ ε (g ^ N₁) := hAn.mono le_rfl
    (Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (le_max_left _ _))
  have hAn2 : IsAnchored μ a σ δ₀ δ₀ := hAn.mono e5
    ((Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (le_max_right N₁ 1)).trans (by simpa using e3))
  have hDg : ∀ b : Drift, IsGoodCells a b σ ε 0 ℓ → ∀ h,
      (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn := fun b hb =>
    hD' b ε hε0.le ((mul_le_mul_of_nonneg_right l2 hε0.le).trans e8)
      (by rw [hA]; gcongr; exact le_abs_self B) hb
  obtain ⟨q1, q2⟩ := h1 a g σ K A ℓ R D μ Q ha e1 hr s3 hRf hμ hAn1 hD hDg
  obtain ⟨r1, -, r2⟩ := h2 g σ K A ℓ R D e2 hr hRf hD
  have ep : g ^ 40 = (g ^ 20) ^ 2 := by ring
  rw [ep] at q1 q2
  -- the length
  have hK2 : K ^ 2 ≤ 9 * g⁻¹ := by
    have h5 : K ^ 2 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 2 := by gcongr; exact hK.2
    refine h5.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg0.le, ← Real.rpow_neg_one g]
    have := Real.rpow_le_rpow_of_exponent_ge hg0 hg1
      (show (-1 : ℝ) ≤ -(1 / 3) * ((2 : ℕ) : ℝ) by norm_num)
    linarith
  have hlm := hle _ e7
  have hlm0 : 0 ≤ logs Cm g := logs_nonneg hg0 hg1
  set m := logs Cm g * ε * K ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 9 * g⁻¹ ^ 2 := by
    calc m ≤ g⁻¹ * 1 * (9 * g⁻¹) := by rw [hm]; gcongr
      _ = _ := by ring
  have hW : 1 ≤ K ^ 2 + ℓ := le_add_of_le_of_nonneg (one_le_pow₀ hK1) hℓ0
  obtain ⟨t1, t2⟩ := h4 (K ^ 2 + ℓ) 0 hW
  have hF := h3 μ a σ K ha hσ hμ.independent hAn2 hK1 0
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_strength_sub_le hO hμ ha hK1 hℓ1 (ε := g ^ 20) (m := m) (T₁ := |CF|)
      (T₂ := logs Cm g) (c := c) (c₀ := c₀) (Cs := Cs) (by positivity) hm0 (abs_nonneg _) hlm0
      hc₀0 (min_le_left _ _) (min_le_right _ _) t1 t2 (q1 0) (r1 0 0).1
      (fun b => ((r1 0 0).2.2 b).1) (r2 μ Q hμ)
      fun z => ⟨(hF z).1, (hF z).2.trans (by gcongr; exact le_abs_self CF)⟩).trans ?_
    refine arith_strength hg0 hg1 hK1 hK2 hℓ0 (hle _ ((mul_le_mul_of_nonneg_right l1 hg0.le).trans
      e6)) hm0 hm1 (by positivity) hP1 ?_ e9
    calc 19 * (|CF| + logs Cm g) ≤ 19 * (|CF| * g⁻¹ + g⁻¹) := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hh
      _ = P * g⁻¹ := by rw [hP]; ring
  · refine (abs_diffusivity_sub_le hMe hO hμ ha hK1 hℓ1 (ε := g ^ 20) (m := m * K) (by positivity)
      q1 q2 fun i => ⟨(r1 0 i).1, (r1 0 i).2.1, fun b => ⟨?_, ?_⟩⟩).trans ?_
    · exact ((r1 0 i).2.2 b).1.trans (le_mul_of_one_le_right hm0 hK1)
    · have h5 := ((r1 0 i).2.2 b).2
      rwa [latticePoint_zero, norm_zero, add_zero] at h5
    · calc 3 * g ^ 20 = 3 * g * g ^ 16 * g ^ 3 := by ring
        _ ≤ 1 * 1 * g ^ 3 := by
            gcongr
            · linarith
            · exact pow_le_one₀ hg0.le hg1
        _ = _ := by ring
  · exact (SquareComparison.abs_square_sub_le hMe hSO hμ ha hK1 hℓ1 (ε := g ^ 20) (t := g ^ 16)
      (by positivity) (q1 0) (r1 0 0).1 fun b => ((r1 0 0).2.2 b).1).trans
        (SquareComparison.arith_square hg0 e4 hℓ0
          (hle _ ((mul_le_mul_of_nonneg_right l1 hg0.le).trans e6)) hm0 hm1)

end PlanarDrift

end
