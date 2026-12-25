module

public import PlanarDrift.Defs.FlowChain

/-! The distance `|h|` of a datum from the constants (`LocalSpace.osc`, §7.2) as a seminorm, for
the proofs of `Statements/Flow/Bonds.lean`. -/

public section

open Filter Topology

namespace PlanarDrift.FlowBonds

variable {l : ℝ}

theorem hasSum_congr' {ι X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {f g : ι → X} {a : X} (h : HasSum f a) (e : ∀ i, g i = f i) : HasSum g a := by
  rwa [funext e]

theorem osc_bdd (w : LocalSpace l) :
    BddBelow (Set.range fun c : ℝ => ‖w - c • LocalSpace.one l‖) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩

theorem osc_le (w : LocalSpace l) (c : ℝ) : w.osc ≤ ‖w - c • LocalSpace.one l‖ :=
  ciInf_le (osc_bdd w) c

theorem osc_nonneg (w : LocalSpace l) : 0 ≤ w.osc := Real.iInf_nonneg fun _ => norm_nonneg _

theorem osc_le_norm (w : LocalSpace l) : w.osc ≤ ‖w‖ := by simpa using osc_le w 0

theorem exists_osc_lt (w : LocalSpace l) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ‖w - c • LocalSpace.one l‖ < w.osc + ε :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

theorem osc_add_le (w v : LocalSpace l) : (w + v).osc ≤ w.osc + v.osc := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ := exists_osc_lt w (half_pos hε)
  obtain ⟨d, hd⟩ := exists_osc_lt v (half_pos hε)
  have h1 := osc_le (w + v) (c + d)
  have h2 : w + v - (c + d) • LocalSpace.one l =
      (w - c • LocalSpace.one l) + (v - d • LocalSpace.one l) := by module
  rw [h2] at h1
  linarith [norm_add_le (w - c • LocalSpace.one l) (v - d • LocalSpace.one l)]

theorem osc_smul_le (a : ℝ) (w : LocalSpace l) : (a • w).osc ≤ |a| * w.osc := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ := exists_osc_lt w (ε := ε / (|a| + 1)) (by positivity)
  have h1 := osc_le (a • w) (a * c)
  have h2 : a • w - (a * c) • LocalSpace.one l = a • (w - c • LocalSpace.one l) := by module
  rw [h2, norm_smul, Real.norm_eq_abs] at h1
  have h3 : |a| * (ε / (|a| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg a]
  nlinarith [mul_le_mul_of_nonneg_left hc.le (abs_nonneg a)]

theorem osc_neg (w : LocalSpace l) : (-w).osc = w.osc := by
  have h : ∀ v : LocalSpace l, (-v).osc ≤ v.osc := fun v => by simpa using osc_smul_le (-1) v
  exact le_antisymm (h w) (by simpa using h (-w))

theorem osc_sub_le (w v : LocalSpace l) : (w - v).osc ≤ w.osc + v.osc := by
  rw [sub_eq_add_neg]
  exact (osc_add_le _ _).trans_eq (by rw [osc_neg])

theorem osc_const (c : ℝ) : (c • LocalSpace.one l).osc = 0 :=
  le_antisymm (by simpa using osc_le (c • LocalSpace.one l) c) (osc_nonneg _)

theorem osc_add_const (w : LocalSpace l) (c : ℝ) : (w + c • LocalSpace.one l).osc = w.osc := by
  refine le_antisymm ((osc_add_le _ _).trans_eq (by rw [osc_const, add_zero])) ?_
  have h := osc_add_le (w + c • LocalSpace.one l) ((-c) • LocalSpace.one l)
  rw [osc_const, add_zero] at h
  convert h using 2
  module

theorem osc_zero : (0 : LocalSpace l).osc = 0 := by simpa using osc_const (l := l) 0

theorem osc_sum_le {ι : Type*} (s : Finset ι) (f : ι → LocalSpace l) :
    (∑ i ∈ s, f i).osc ≤ ∑ i ∈ s, (f i).osc := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osc_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (osc_add_le _ _).trans (by gcongr)

theorem continuous_osc : Continuous (LocalSpace.osc : LocalSpace l → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun w v => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have h1 := osc_add_le (w - v) v
  have h2 := osc_add_le (v - w) w
  have h3 := osc_le_norm (w - v)
  have h4 := osc_le_norm (v - w)
  rw [sub_add_cancel] at h1 h2
  rw [norm_sub_rev] at h4
  constructor <;> linarith

/-- A series of data: the distances from the constants add up. -/
theorem osc_hasSum_le {ι : Type*} {f : ι → LocalSpace l} {w : LocalSpace l} {b : ι → ℝ} {B : ℝ}
    (hf : HasSum f w) (hb : ∀ i, (f i).osc ≤ b i) (hB : HasSum b B) : w.osc ≤ B := by
  refine le_of_tendsto_of_tendsto' ((continuous_osc.tendsto w).comp hf) hB fun s => ?_
  exact (osc_sum_le s f).trans (Finset.sum_le_sum fun i _ => hb i)

/-- An operator which vanishes on the constants is bounded by the distance from the constants. -/
theorem norm_apply_le_osc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : LocalSpace l →L[ℝ] V) (h1 : T (LocalSpace.one l) = 0) (w : LocalSpace l) :
    ‖T w‖ ≤ ‖T‖ * w.osc := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ := exists_osc_lt w (ε := ε / (‖T‖ + 1)) (by positivity)
  have h2 : T w = T (w - c • LocalSpace.one l) := by simp [h1]
  have h3 : ‖T‖ * (ε / (‖T‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg T]
  rw [h2]
  nlinarith [T.le_opNorm (w - c • LocalSpace.one l),
    mul_le_mul_of_nonneg_left hc.le (norm_nonneg T)]

end PlanarDrift.FlowBonds
