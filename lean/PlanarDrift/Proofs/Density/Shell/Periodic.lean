module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import PlanarDrift.Proofs.Bg.Basic.Disk

/-! Integrals of bounded `ℤ²`-periodic functions against a smooth density, (9.16),
§9.3, for `Density.ShellWeight.Stmt` (iii). -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift

namespace DensShell

/-- The lattice as a group of translations. -/
private noncomputable def lat : AddSubgroup Plane :=
  (AddMonoidHom.mk' latticePoint fun a b => by
    ext i; simp [latticePoint] : (Fin 2 → ℤ) →+ Plane).range

private instance : Countable lat := by
  have : (lat : Set Plane).Countable := by
    have h : (lat : Set Plane) = range latticePoint := rfl
    rw [h]; exact countable_range _
  exact this.to_subtype

private lemma isFund (c : Plane) :
    IsAddFundamentalDomain lat ((fun x => x - c) ⁻¹' unitCell) (volume : Measure Plane) := by
  refine IsAddFundamentalDomain.mk' (BgMean.measurableSet_unitCell.preimage
    (measurable_id.sub_const c)).nullMeasurableSet fun x => ?_
  refine ⟨⟨latticePoint fun i => -⌊x i - c i⌋, ⟨_, rfl⟩⟩, ?_, ?_⟩
  · intro i
    change 0 ≤ (latticePoint (fun i => -⌊x i - c i⌋) + x - c) i ∧
      (latticePoint (fun i => -⌊x i - c i⌋) + x - c) i < 1
    simp only [latticePoint, PiLp.add_apply, PiLp.sub_apply, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x i - c i)], by linarith [Int.lt_floor_add_one (x i - c i)]⟩
  · rintro ⟨_, k, rfl⟩ hk
    refine Subtype.ext ?_
    change latticePoint k = latticePoint fun i => -⌊x i - c i⌋
    congr 1
    ext i
    have h := hk i
    change 0 ≤ (latticePoint k + x - c) i ∧ (latticePoint k + x - c) i < 1 at h
    simp only [latticePoint, PiLp.add_apply, PiLp.sub_apply] at h
    have : ⌊x i - c i⌋ = -k i := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
    rw [this, neg_neg]

/-- The integral of a periodic function over a translated cell. -/
lemma setIntegral_unitCell_add {φ : Plane → ℝ}
    (hper : ∀ (a : Plane) (z : Fin 2 → ℤ), φ (a + latticePoint z) = φ a) (c : Plane) :
    ∫ u in unitCell, φ (c + u) = ∫ u in unitCell, φ u := by
  have h0 := (isFund 0).setIntegral_eq (isFund c) (f := φ) (by
    rintro ⟨_, k, rfl⟩ x
    change φ (latticePoint k + x) = φ x
    rw [add_comm, hper])
  simp only [sub_zero, preimage_id'] at h0
  rw [h0]
  have h := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding φ ((fun x => x - c) ⁻¹' unitCell)
  rw [← h]
  congr 2
  ext x
  simp

/-- (9.16) for a Lipschitz function with support in a disk. -/
lemma abs_integral_periodic_le {ψ φ : Plane → ℝ} {L t M : ℝ} (hψ : Continuous ψ) (hL : 0 ≤ L)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) (hs : ∀ y, ψ y ≠ 0 → ‖y‖ < t) (h1 : ∫ y, ψ y = 1)
    (ht : 1 ≤ t) (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (hper : ∀ (a : Plane) (z : Fin 2 → ℤ), φ (a + latticePoint z) = φ a) :
    |(∫ a, ψ a * φ a) - ∫ a in unitCell, φ a| ≤ 18 * Real.pi * L * t ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t) fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    exact (hs y hy).le
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  have e1 : ∀ u : Plane, ∫ a, ψ (a + u) * φ (a + u) = ∫ a, ψ a * φ a := fun u =>
    integral_add_right_eq_self (fun a => ψ a * φ a) u
  have h2 : Integrable (fun p : Plane × Plane => ψ p.2 * φ (p.2 + p.1))
      ((volume.restrict unitCell).prod volume) := by
    refine (hψi.comp_snd (volume.restrict unitCell)).mul_bdd (c := M) ?_ ?_
    · exact (hφ.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
    · exact .of_forall fun p => hM _
  have e2 : ∫ u in unitCell, ∫ a, ψ a * φ (a + u) = ∫ a in unitCell, φ a := by
    rw [integral_integral_swap h2]
    simp only [integral_const_mul, setIntegral_unitCell_add hper, integral_mul_const, h1, one_mul]
  have hi : ∀ (c : Plane), Integrable (fun a => ψ (a + c) * φ (a + c)) := fun c => by
    refine Integrable.comp_add_right (f := fun a => ψ a * φ a) ?_ c
    exact hψi.mul_bdd (c := M) hφ.aestronglyMeasurable (.of_forall hM)
  have hi' : ∀ (c : Plane), Integrable (fun a => ψ a * φ (a + c)) := fun c =>
    hψi.mul_bdd (c := M) (hφ.comp (measurable_id.add_const c)).aestronglyMeasurable
      (.of_forall fun a => hM _)
  have hb : ∀ u ∈ unitCell, ‖(∫ a, ψ (a + u) * φ (a + u)) - ∫ a, ψ a * φ (a + u)‖ ≤
      18 * Real.pi * L * t ^ 2 * M := fun u hu => by
    have hu2 := BgMean.norm_le_of_mem_unitCell hu
    rw [← integral_sub (hi u) (hi' u)]
    have h3 : ∀ a ∉ ball (0 : Plane) (3 * t), ψ (a + u) * φ (a + u) - ψ a * φ (a + u) = 0 := by
      intro a ha
      rw [mem_ball, dist_zero_right, not_lt] at ha
      have h4 : ψ a = 0 := by
        by_contra h
        linarith [hs a h]
      have h5 : ψ (a + u) = 0 := by
        by_contra h
        have h6 := norm_sub_le (a + u) u
        rw [add_sub_cancel_right] at h6
        linarith [hs _ h]
      rw [h4, h5]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h3]
    refine (norm_setIntegral_le_of_norm_le_const (C := L * 2 * M) measure_ball_lt_top
      fun a _ => ?_).trans ?_
    · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h6 := hlip (a + u) a
      rw [add_sub_cancel_left] at h6
      have := hM (a + u)
      gcongr
      exact h6.trans (by gcongr)
    · rw [volume_real_ball _ (by linarith)]
      apply le_of_eq
      ring
  have e3 : (∫ a, ψ a * φ a) - ∫ a in unitCell, φ a =
      ∫ u in unitCell, ((∫ a, ψ (a + u) * φ (a + u)) - ∫ a, ψ a * φ (a + u)) := by
    simp only [e1]
    rw [integral_sub (integrable_const _) h2.integral_prod_left, e2]
    simp
  rw [e3, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top_of_subset subset_rfl ?_) hb).trans
    (le_of_eq ?_)
  · rw [← Measure.restrict_apply_univ]; simp
  · rw [BgMean.volume_real_unitCell, mul_one]

end DensShell

end PlanarDrift
