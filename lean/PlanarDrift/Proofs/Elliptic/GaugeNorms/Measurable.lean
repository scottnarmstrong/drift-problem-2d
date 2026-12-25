module

public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Elliptic.Coarse.Square
public import PlanarDrift.Proofs.Model.SetupSpace

/-! `Gauge.NormsMeasurable` (`u.GAUGE.measurable`, §3.4): Hölder norms, coarse-grained forms,
defects and excesses of the gauge are measurable functions of the drift. The Hölder norm is lower
semicontinuous. For fixed competitors the average in (3.9) is continuous in the drift by dominated
convergence, so the infimum is measurable. The defect is a supremum over a circle, which reduces to
a countable dense set since the form is quadratic (`CG.Quadratic`). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GaugeNorms

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The Hölder norm of a field which is continuous in a parameter is measurable. -/
private lemma measurable_holderNorm {f : X → Plane → Plane} (hf : ∀ x, Continuous fun b => f b x)
    (α : ℝ) (z : Plane) (l : ℝ) : Measurable fun b => holderNorm α z l (f b) := by
  refine Measurable.add ?_ (Measurable.const_mul ?_ _)
  · refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ => ?_)
    exact (hf x).enorm.lowerSemicontinuous
  · refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ =>
      lowerSemicontinuous_biSup fun y _ => ?_)
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, enorm_zero]
      exact continuous_const.lowerSemicontinuous
    · refine Continuous.lowerSemicontinuous (ENNReal.continuous_div_const _ ?_ |>.comp
        ((hf x).sub (hf y)).enorm)
      have h1 : ‖x - y‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hxy
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 h1) enorm_ne_top).ne'

/-- For a coefficient field which is continuous in a parameter, with uniform bounds, the
coarse-grained form is measurable. -/
private lemma measurable_coarseForm [FirstCountableTopology X] {ρ k : X → Plane → ℝ} {C : ℝ}
    (hC : 0 < C) (hρ : ∀ b, Continuous (ρ b)) (hk : ∀ b, Continuous (k b))
    (hρ' : ∀ x, Continuous fun b => ρ b x) (hk' : ∀ x, Continuous fun b => k b x)
    (hb : ∀ b x, C⁻¹ ≤ ρ b x ∧ ρ b x ≤ C ∧ |k b x| ≤ C) (z : Plane) (l : ℝ) (p q : Plane) :
    Measurable fun b => coarseForm (openSquare z l) (ρ b) (k b) p q := by
  have hCi : 0 < C⁻¹ := inv_pos.2 hC
  have hpos : ∀ b x, 0 < ρ b x := fun b x => hCi.trans_le (hb b x).1
  have hrot : ∀ x, ‖rot x‖ = ‖x‖ := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [rot, Fin.sum_univ_two, add_comm]
  have hrc : Continuous rot := by unfold rot; fun_prop
  refine measurable_of_Iio fun c => IsOpen.measurableSet ?_
  have key : (fun b => coarseForm (openSquare z l) (ρ b) (k b) p q) ⁻¹' Iio c =
      ⋃ (φ : Plane → ℝ) (r : Plane → Plane) (G : Plane → Plane) (_ : IsH10 (openSquare z l) φ r)
        (_ : IsOrthGradients (openSquare z l) G), {b | ⨍ x in openSquare z l,
          (ρ b x * ‖p + r x‖ ^ 2 + (ρ b x)⁻¹ * ‖q + G x + k b x • rot (p + r x)‖ ^ 2) < c} := by
    ext b
    have h1 : BddBelow (coarseValues (openSquare z l) (ρ b) (k b) p q) := by
      refine ⟨0, ?_⟩
      rintro m ⟨φ, r, G, -, -, rfl⟩
      rw [setAverage_eq]
      refine smul_nonneg (by positivity) (integral_nonneg fun x => ?_)
      have := hpos b x
      positivity
    have h2 : (coarseValues (openSquare z l) (ρ b) (k b) p q).Nonempty :=
      ⟨_, 0, 0, 0, IsH10.zero, ⟨MemLp.zero, by simp⟩, rfl⟩
    rw [mem_preimage, mem_Iio, coarseForm, csInf_lt_iff h1 h2]
    simp only [coarseValues, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨φ, r, G, a1, a2, rfl⟩, a3⟩
      exact ⟨φ, r, G, a1, a2, a3⟩
    · rintro ⟨φ, r, G, a1, a2, a3⟩
      exact ⟨_, ⟨φ, r, G, a1, a2, rfl⟩, a3⟩
  rw [key]
  refine isOpen_iUnion fun φ => isOpen_iUnion fun r => isOpen_iUnion fun G =>
    isOpen_iUnion fun hφ => isOpen_iUnion fun hG => isOpen_lt ?_ continuous_const
  simp only [setAverage_eq]
  refine Continuous.fun_const_smul ?_ _
  have hF : MemLp (fun x => p + r x) 2 (volume.restrict (openSquare z l)) :=
    (memLp_const p).add hφ.gradMemLp
  have hH : MemLp (fun x => q + G x) 2 (volume.restrict (openSquare z l)) :=
    (memLp_const q).add hG.1
  refine continuous_of_dominated (bound := fun x => C * ‖p + r x‖ ^ 2 +
      C * (2 * ‖q + G x‖ ^ 2 + 2 * C ^ 2 * ‖p + r x‖ ^ 2)) (fun b => ?_)
    (fun b => .of_forall fun x => ?_) ?_ (.of_forall fun x => ?_)
  · have m1 := (hρ b).aestronglyMeasurable (μ := volume.restrict (openSquare z l))
    have m2 := (hk b).aestronglyMeasurable (μ := volume.restrict (openSquare z l))
    have m3 := hF.aestronglyMeasurable
    exact (m1.mul (m3.norm.pow 2)).add (m1.inv₀.mul
      ((hH.aestronglyMeasurable.add (m2.smul (hrc.comp_aestronglyMeasurable m3))).norm.pow 2))
  · obtain ⟨a1, a2, a3⟩ := hb b x
    have a4 : (ρ b x)⁻¹ ≤ C := by
      have := inv_anti₀ hCi a1
      rwa [inv_inv] at this
    have h0 := hpos b x
    have a5 : ‖q + G x + k b x • rot (p + r x)‖ ≤ ‖q + G x‖ + C * ‖p + r x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hrot, Real.norm_eq_abs]
      gcongr
    have a6 : ‖q + G x + k b x • rot (p + r x)‖ ^ 2 ≤
        2 * ‖q + G x‖ ^ 2 + 2 * C ^ 2 * ‖p + r x‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) a5 2).trans ?_
      nlinarith [sq_nonneg (‖q + G x‖ - C * ‖p + r x‖)]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  · have i1 := hF.integrable_norm_pow two_ne_zero
    have i2 := hH.integrable_norm_pow two_ne_zero
    exact (i1.const_mul C).add (((i2.const_mul 2).add (i1.const_mul (2 * C ^ 2))).const_mul C)
  · exact ((hρ' x).mul continuous_const).add (((hρ' x).inv₀ fun b => (hpos b x).ne').mul
      ((continuous_const.add ((hk' x).smul continuous_const)).norm.pow 2))

omit [TopologicalSpace X] [BorelSpace X] in
/-- The defect is a supremum over a countable set of directions. -/
private lemma measurable_defect {ρ k : X → Plane → ℝ} {z : Plane} {l : ℝ} (hl : 0 < l)
    (hc : ∀ b, IsCoeff (openSquare z l) (ρ b) (k b))
    (hm : ∀ p q, Measurable fun b => coarseForm (openSquare z l) (ρ b) (k b) p q) (σ : ℝ) :
    Measurable fun b => defect (openSquare z l) (ρ b) (k b) σ := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Metric.sphere (0 : Plane) 1)
  have := hDc.to_subtype
  have key : ∀ b, defect (openSquare z l) (ρ b) (k b) σ = ⨆ e : D, max
      (ENNReal.ofReal √(coarseForm (openSquare z l) (ρ b) (k b) ((√σ)⁻¹ • (e : Plane))
        ((1 * √σ) • (e : Plane)) - 2))
      (ENNReal.ofReal √(coarseForm (openSquare z l) (ρ b) (k b) ((√σ)⁻¹ • (e : Plane))
        ((-1 * √σ) • (e : Plane)) - 2)) := fun b => by
    obtain ⟨B, -, hB⟩ := CG.Quadratic.proof z l (ρ b) (k b) hl (hc b)
    have hcont : ∀ s t : ℝ, Continuous fun e : Metric.sphere (0 : Plane) 1 => ENNReal.ofReal
        √(coarseForm (openSquare z l) (ρ b) (k b) (s • (e : Plane)) (t • (e : Plane)) - 2) := by
      intro s t
      simp only [hB]
      have h1 : Continuous fun v : Plane × Plane => B v v := by
        have h2 : Continuous fun v => LinearMap.toContinuousLinearMap (B v) :=
          (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).continuous_of_finiteDimensional
        exact h2.clm_apply continuous_id
      have h3 : Continuous fun e : Metric.sphere (0 : Plane) 1 =>
          (s • (e : Plane), t • (e : Plane)) := by fun_prop
      exact ENNReal.continuous_ofReal.comp
        (Real.continuous_sqrt.comp ((h1.comp h3).sub continuous_const))
    refine Eq.trans ?_ (hD.ciSup' ((hcont _ _).max (hcont _ _))).symm
    rw [iSup_subtype]
    refine iSup_congr fun e => iSup_congr_Prop (by simp) fun _ => ?_
    simp only [iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
  simp only [key]
  refine Measurable.iSup fun e => ?_
  exact (((hm _ _).sub_const 2).sqrt.ennreal_ofReal).max
    (((hm _ _).sub_const 2).sqrt.ennreal_ofReal)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma slice {E : Type*} [TopologicalSpace E] {F : X → Plane → E}
    (h : Continuous fun q : X × Plane => F q.1 q.2) (x : Plane) : Continuous fun b => F b x :=
  h.comp (continuous_id.prodMk continuous_const)

/-- All clauses, for fields which are continuous in a parameter, with uniform bounds. -/
private lemma measurable_all [FirstCountableTopology X] {e : X → Plane → Plane}
    {ρ k : X → Plane → ℝ} {C : ℝ} (hC : 0 < C) (he : ∀ x, Continuous fun b => e b x)
    (hρ : ∀ b, Continuous (ρ b)) (hk : ∀ b, Continuous (k b))
    (hρ' : ∀ x, Continuous fun b => ρ b x) (hk' : ∀ x, Continuous fun b => k b x)
    (hb : ∀ b x, C⁻¹ ≤ ρ b x ∧ ρ b x ≤ C ∧ |k b x| ≤ C) (r : ℝ) (z : Plane) {l : ℝ} (hl : 0 < l) :
    (∀ α : ℝ, Measurable fun b => holderNorm α z l (e b)) ∧
    (Measurable fun b => holderNorm (99 / 100) z r fun y => r • e b y) ∧
    (∀ p q : Plane, Measurable fun b => coarseForm (openSquare z l) (ρ b) (k b) p q) ∧
    ∀ σ : ℝ, (Measurable fun b => defect (openSquare z l) (ρ b) (k b) σ) ∧
      Measurable fun b => excess z l (ρ b) (k b) σ := by
  have hcoeff : ∀ (V : Set Plane) b, IsCoeff V (ρ b) (k b) := fun V b =>
    ⟨(hρ b).aestronglyMeasurable, (hk b).aestronglyMeasurable, C, hC, .of_forall (hb b)⟩
  have hform := measurable_coarseForm hC hρ hk hρ' hk' hb
  have hdef : ∀ (y : Plane) (t : ℝ), 0 < t → ∀ σ, Measurable fun b =>
      defect (openSquare y t) (ρ b) (k b) σ := fun y t ht =>
    measurable_defect ht (hcoeff _) (hform y t)
  refine ⟨fun α => measurable_holderNorm he α z l,
    measurable_holderNorm (fun x => (he x).const_smul r) _ z r, hform z l,
    fun σ => ⟨hdef z l hl σ, ?_⟩⟩
  exact Measurable.iSup fun i => Measurable.iSup fun K =>
    (hdef _ _ (by positivity) σ).const_mul _

end GaugeNorms

open GaugeNorms in
/-- `u.GAUGE.measurable`: the norms of the residual, the forms, the defects and the excesses are
measurable functions of the drift. -/
theorem Gauge.NormsMeasurable.proof_of (hM : Model.Continuous.Stmt) (hD : Gauge.Density.Stmt)
    (hR : Gauge.Residual.Stmt) : Gauge.NormsMeasurable.Stmt := by
  intro η r hη hr z l hl
  obtain ⟨c1, c2, c3, -⟩ := hM η r hη hr
  obtain ⟨C₁, hC₁, H₁⟩ := hD (η * r)
  obtain ⟨C₂, H₂⟩ := hR (η * r)
  have hC0 : 0 < max C₁ (C₂ * (η * r)) := by linarith [le_max_left C₁ (C₂ * (η * r))]
  exact measurable_all (X := Drift) (e := fun b => residual η b r) (ρ := fun b => density η b r)
    (k := fun b => stream η b r) hC0 (slice (F := fun b : Drift => residual η b r) c2)
    (fun b => (H₁ η r b hη hr le_rfl b.measurable_coe b.norm_value_le).1)
    (fun b => (H₂ η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2.2.1)
    (slice (F := fun b : Drift => density η b r) c1) (slice (F := fun b : Drift => stream η b r) c3)
    (fun b x => by
      have h1 := (H₁ η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2.1 x
      have h2 := (H₂ η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2.2.2.1 x
      exact ⟨(inv_anti₀ (by linarith) (le_max_left _ _)).trans h1.1,
        h1.2.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩) r z hl

end PlanarDrift
