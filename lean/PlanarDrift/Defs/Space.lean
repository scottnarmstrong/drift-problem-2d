module

public import PlanarDrift.Defs.Drift
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.CondDistrib

/-! The space of drifts (`x.model.space`, §1.1 and the convention §1.8).

A drift is a class of fields `b : ℝ² → ℝ²` with `|b| ≤ 1` almost everywhere. The drifts form a
closed subset of `L²((1+|x|)⁻³ dx)`, hence a Polish space. Two fields which are equal almost
everywhere are one drift. Every drift `b` is used as a function through its canonical representative
`b x`, the limit of the averages over small disks: it is measurable jointly in `(b, x)`, and
`|b x| ≤ 1` for every `x` (proofs: `PlanarDrift/Proofs/Model/SetupSpace.lean`).

The definitions with `Drift.ofField` are total. They are the objects of the paper if the field is
measurable and bounded by one, which holds for the cut-off to a measurable set, for shifts,
symmetries and dilations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

/-- The finite measure `(1+|x|)⁻³ dx`. The weight is polynomial, so that shifts are bounded. -/
noncomputable def driftWeight : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ))

instance : IsFiniteMeasure driftWeight :=
  isFiniteMeasure_withDensity_ofReal (integrable_one_add_norm (E := Plane) (μ := volume) (r := 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).2

theorem ae_driftWeight : ae driftWeight = ae volume := by
  have h : Measurable fun x : Plane => ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ)) := by fun_prop
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' h.aemeasurable (.of_forall fun x => ?_)).ae_le
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- The space `𝔅` of drifts: classes of fields with `|b| ≤ 1` almost everywhere, with the distance
of `L²((1+|x|)⁻³ dx)`. -/
structure Drift where
  /-- The class of the field. -/
  toLp : Lp Plane 2 driftWeight
  /-- `|b| ≤ 1` almost everywhere. -/
  ae_norm_le : ∀ᵐ x, ‖toLp x‖ ≤ 1

namespace Drift

theorem toLp_injective : Function.Injective toLp := fun ⟨_, _⟩ ⟨_, _⟩ h => by congr

noncomputable instance : MetricSpace Drift := MetricSpace.induced toLp toLp_injective inferInstance

/-- The Borel σ-algebra. -/
noncomputable instance : MeasurableSpace Drift := borel Drift

instance : BorelSpace Drift := ⟨rfl⟩

theorem isometry_toLp : Isometry toLp := fun _ _ => rfl

theorem isClosed_range_toLp : IsClosed (range toLp) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  choose v hv using hu
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  rw [ae_driftWeight] at hns
  refine ⟨⟨f, ?_⟩, rfl⟩
  filter_upwards [hns, ae_all_iff.2 fun n => (v n).ae_norm_le] with x hx hx2
  exact le_of_tendsto hx.norm (.of_forall fun i => by rw [← hv]; exact hx2 _)

instance : PolishSpace Drift := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact (Topology.IsClosedEmbedding.mk isometry_toLp.isEmbedding isClosed_range_toLp).polishSpace

noncomputable instance : Zero Drift where
  zero :=
    { toLp := 0
      ae_norm_le := by
        have h := Lp.coeFn_zero Plane 2 driftWeight
        rw [EventuallyEq, ae_driftWeight] at h
        exact h.mono fun x hx => by rw [hx]; simp }

instance : Nonempty Drift := ⟨0⟩

/-- The averages of a drift over the disks with radius `1/(n+1)`. -/
noncomputable def average (b : Drift) (x : Plane) (n : ℕ) : Plane :=
  ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b.toLp y

open Classical in
/-- The canonical representative of a drift: the limit of the averages over small disks, and zero
where they do not converge. -/
noncomputable def value (b : Drift) (x : Plane) : Plane :=
  if ∃ v, Tendsto (b.average x) atTop (𝓝 v) then limUnder atTop (b.average x) else 0

/-- A drift is used as a function through `Drift.value`. -/
noncomputable instance : CoeFun Drift fun _ => Plane → Plane := ⟨value⟩

theorem memLp_of_bound {f : Plane → Plane} (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x, ‖f x‖ ≤ 1) : MemLp f 2 driftWeight := by
  refine MemLp.of_bound (hf.mono_ac (withDensity_absolutelyContinuous _ _)) 1 ?_
  rwa [ae_driftWeight]

open Classical in
/-- The class of a field `f` which is measurable and bounded by one (zero for all other `f`). -/
noncomputable def ofField (f : Plane → Plane) : Drift :=
  if h : AEStronglyMeasurable f volume ∧ ∀ᵐ x, ‖f x‖ ≤ 1 then
    { toLp := (memLp_of_bound h.1 h.2).toLp f
      ae_norm_le := by
        have h1 := (memLp_of_bound h.1 h.2).coeFn_toLp
        rw [EventuallyEq, ae_driftWeight] at h1
        filter_upwards [h1, h.2] with x hx hx2
        rwa [hx] }
  else 0

/-- The drift `b 1_U`. -/
noncomputable def cut (U : Set Plane) (b : Drift) : Drift := ofField (U.indicator b)

/-- The drift `b(· + z)`. -/
noncomputable def shift (z : Plane) (b : Drift) : Drift := ofField fun x => b (x + z)

/-- The drift `Oᵗ b(O ·)`. -/
noncomputable def conj (O : Plane ≃ₗᵢ[ℝ] Plane) (b : Drift) : Drift :=
  ofField fun x => O.symm (b (O x))

/-- The drift `b(S ·)`. -/
noncomputable def dilate (S : ℝ) (b : Drift) : Drift := ofField fun x => b (S • x)

/-- The information of the drift in `U`: the σ-algebra generated by `b ↦ b 1_U`. -/
@[reducible] noncomputable def sigma (U : Set Plane) : MeasurableSpace Drift :=
  MeasurableSpace.comap (cut U) inferInstance

/-- The conditional law of the drift, given the drift in `U` (§11.2): `condLaw μ U (cut U b)`
is the conditional law for the realization `b`. It is determined for almost every `b`. -/
noncomputable def condLaw (μ : Measure Drift) [IsFiniteMeasure μ] (U : Set Plane) :
    Kernel Drift Drift :=
  condDistrib id (cut U) μ

end Drift

/-- The law on the space of drifts of a random drift `b` on a probability space `Ω`. -/
noncomputable def driftLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) : Measure Drift :=
  P.map fun ω => Drift.ofField (b ω)

/-- The hypotheses (P1)–(P4) of §1.1 for a probability measure on the space of drifts. If
`IsRandomDrift P b Q`, then `IsDriftLaw (driftLaw P b) Q` (`u.model.transfer`). -/
structure IsDriftLaw (μ : Measure Drift) (Q : ℝ) : Prop where
  /-- (P1) Stationarity under `ℤ²`. -/
  stationary : ∀ z : Fin 2 → ℤ, μ.map (Drift.shift (latticePoint z)) = μ
  /-- (P2) Finite range, for open sets at distance at least one. -/
  independent : ∀ U V : Set Plane, IsOpen U → IsOpen V → (∀ x ∈ U, ∀ y ∈ V, 1 ≤ dist x y) →
    Indep (Drift.sigma U) (Drift.sigma V) μ
  /-- (P3) Isotropy, for the symmetries `O` of `(-1,1)²`. -/
  isotropic : ∀ O : Plane ≃ₗᵢ[ℝ] Plane, O '' openSquare 0 2 = openSquare 0 2 →
    μ.map (Drift.conj O) = μ
  /-- (P4) The left side of (1.1) is `Q I`. -/
  covariance : ∀ i j, covIntegral μ (fun b x => b x) i j = if i = j then Q else 0
  /-- (P4) Nondegeneracy. -/
  nondegenerate : 0 < Q

end PlanarDrift
