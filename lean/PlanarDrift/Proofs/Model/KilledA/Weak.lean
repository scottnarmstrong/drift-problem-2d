module

public import PlanarDrift.Proofs.Model.KilledA.Energy
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak limits in `H¹₀(V)`, for the limits of large rates and of increasing closed sets in the
targets `Killed.Solves` and `Killed.Adjoint` (choice 3 of). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux Spaces

variable {V : Set Plane} {u : Plane → ℝ}

/-! ### Weak limits -/

private theorem weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : ℕ → E} {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (y : E) (F : Filter ℕ), F.NeBot ∧ F ≤ atTop ∧ ‖y‖ ≤ M ∧ ∀ T : E →L[ℝ] ℝ,
      Tendsto (fun n => T (x n)) F (𝓝 (T y)) := by
  let D : E → WeakDual ℝ E := fun x => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E x)
  have hc := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 M
  obtain ⟨d, hdM, hd⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => D (x n)) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    refine Eventually.of_forall fun n => ?_
    simpa [D] using hM n)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual d), hyperfilter ℕ,
    inferInstance, Nat.hyperfilter_le_atTop, ?_, fun T => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    simpa using hdM
  have h1 : Tendsto (fun n => D (x n)) (hyperfilter ℕ) (𝓝 d) := hd
  have h2 := ((WeakDual.eval_continuous ((InnerProductSpace.toDual ℝ E).symm T)).tendsto d).comp h1
  have e : ∀ z : E, T z = ⟪z, (InnerProductSpace.toDual ℝ E).symm T⟫ := fun z => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [e]
  rw [InnerProductSpace.toDual_symm_apply]
  exact h2

private theorem ae_eq_of_weak {un : ℕ → Plane → ℝ} {v : Plane → ℝ} {F : Filter ℕ} [F.NeBot]
    (hF : F ≤ atTop) (hv : MemLp v 2 (volume.restrict V))
    (h : ∀ n, AEStronglyMeasurable (un n) (volume.restrict V))
    {G : Plane → ℝ} (hG : MemLp G 2 (volume.restrict V)) (hD : ∀ n x, |un n x| ≤ G x)
    (hae : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (u x)))
    (hT : ∀ w, MemLp w 2 (volume.restrict V) →
      Tendsto (fun n => ∫ x in V, un n x * w x) F (𝓝 (∫ x in V, v x * w x))) :
    v =ᵐ[volume.restrict V] u := by
  have hu : MemLp u 2 (volume.restrict V) := by
    refine hG.mono' (aestronglyMeasurable_of_tendsto_ae atTop h (.of_forall hae))
      (.of_forall fun x => ?_)
    exact le_of_tendsto (hae x).norm (.of_forall fun n => hD n x)
  have hwL : MemLp (fun x => v x - u x) 2 (volume.restrict V) := hv.sub hu
  have t2 : Tendsto (fun n => ∫ x in V, un n x * (v x - u x)) atTop
      (𝓝 (∫ x in V, u x * (v x - u x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => G x * |v x - u x|)
      (fun n => (h n).mul hwL.aestronglyMeasurable)
      (hG.integrable_mul hwL.norm) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => (hae x).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD n x) (norm_nonneg _)
  have e := tendsto_nhds_unique (hT _ hwL) (t2.mono_left hF)
  have i1 : Integrable (fun x => v x * (v x - u x)) (volume.restrict V) := hv.integrable_mul hwL
  have i2 : Integrable (fun x => u x * (v x - u x)) (volume.restrict V) := hu.integrable_mul hwL
  have e3 : ∫ x in V, (v x - u x) ^ 2 = 0 := by
    rw [← sub_eq_zero.2 e, ← integral_sub i1 i2]
    exact integral_congr_ae (.of_forall fun x => by ring)
  exact (ae_eq_zero_of_integral_sq hwL e3.le).mono fun x hx => sub_eq_zero.1 hx

private theorem weak_test₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P₁ : E →L[ℝ] Lp ℝ 2 (volume.restrict V)) {w : Plane → ℝ}
    (hw : MemLp w 2 (volume.restrict V)) :
    ∃ T : E →L[ℝ] ℝ, ∀ z, T z = ∫ x in V, P₁ z x * w x := by
  refine ⟨(innerSL ℝ (hw.toLp w)).comp P₁, fun z => ?_⟩
  change ⟪hw.toLp w, P₁ z⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]

private theorem weak_test₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P₂ : E →L[ℝ] Lp Plane 2 (volume.restrict V)) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict V)) :
    ∃ T : E →L[ℝ] ℝ, ∀ z, T z = ∫ x in V, ⟪P₂ z x, g x⟫ := by
  refine ⟨(innerSL ℝ (hg.toLp g)).comp P₂, fun z => ?_⟩
  change ⟪hg.toLp g, P₂ z⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, real_inner_comm]

private theorem weak_limit' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P₁ : E →L[ℝ] Lp ℝ 2 (volume.restrict V))
    (P₂ : E →L[ℝ] Lp Plane 2 (volume.restrict V))
    (hP : ∀ x, IsH10 V (P₁ x) (P₂ x))
    (hrep : ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH10 V u p →
      ∃ x, P₁ x =ᵐ[volume.restrict V] u ∧ P₂ x =ᵐ[volume.restrict V] p)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2)
    {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane} (h : ∀ n, IsH10 V (un n) (pn n)) {M : ℝ}
    (hM : ∀ n, (∫ x in V, un n x ^ 2) + ∫ x in V, ‖pn n x‖ ^ 2 ≤ M)
    {G : Plane → ℝ} (hG : MemLp G 2 (volume.restrict V)) (hD : ∀ n x, |un n x| ≤ G x)
    (hae : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (u x))) :
    ∃ (p : Plane → Plane) (F : Filter ℕ), F.NeBot ∧ F ≤ atTop ∧ IsH10 V u p ∧
      (∫ x in V, u x ^ 2) + ∫ x in V, ‖p x‖ ^ 2 ≤ M ∧ ∀ g, MemLp g 2 (volume.restrict V) →
        Tendsto (fun n => ∫ x in V, ⟪pn n x, g x⟫) F (𝓝 (∫ x in V, ⟪p x, g x⟫)) := by
  choose xs h1 h2 using fun n => hrep _ _ (h n)
  have hx : ∀ n, ‖xs n‖ ≤ √M := fun n => by
    refine Real.le_sqrt_of_sq_le ((hnorm _).trans_le (le_trans (le_of_eq ?_) (hM n)))
    have a := norm_toLp_sq (Lp.memLp (P₁ (xs n)))
    have b := norm_toLp_sq (Lp.memLp (P₂ (xs n)))
    rw [Lp.toLp_coeFn] at a b
    rw [a, b]
    congr 1
    · exact integral_congr_ae ((h1 n).mono fun z hz => by simp [hz])
    · exact integral_congr_ae ((h2 n).mono fun z hz => by simp only [hz])
  obtain ⟨y, F, hF, hF', hyM, hT⟩ := weak_limit hx
  have e1 : P₁ y =ᵐ[volume.restrict V] u := by
    refine ae_eq_of_weak hF' (Lp.memLp _) (fun n => (h n).memLp.aestronglyMeasurable) hG hD hae
      fun w hw => ?_
    obtain ⟨T, e⟩ := weak_test₁ P₁ hw
    have := hT T
    simp only [e] at this
    refine this.congr fun n => integral_congr_ae ((h1 n).mono fun z hz => ?_)
    simp only [hz]
  refine ⟨P₂ y, F, hF, hF', (hP y).congr_ae e1 .rfl, ?_, fun g hg => ?_⟩
  · have hM0 : 0 ≤ M := le_trans (add_nonneg (integral_nonneg fun x => sq_nonneg _)
      (integral_nonneg fun x => sq_nonneg _)) (hM 0)
    have a := norm_toLp_sq (Lp.memLp (P₁ y))
    have b := norm_toLp_sq (Lp.memLp (P₂ y))
    rw [Lp.toLp_coeFn] at a b
    have c := pow_le_pow_left₀ (norm_nonneg _) hyM 2
    rw [Real.sq_sqrt hM0, hnorm, a, b] at c
    refine le_trans (le_of_eq ?_) c
    congr 1
    exact integral_congr_ae (e1.mono fun z hz => by simp [hz])
  obtain ⟨T, e⟩ := weak_test₂ P₂ hg
  have := hT T
  simp only [e] at this
  refine this.congr fun n => integral_congr_ae ((h2 n).mono fun z hz => ?_)
  simp only [hz]

/-- Weak compactness in `H¹₀(V)`: a bounded sequence which converges at every point and is dominated
in `L²` has its limit in `H¹₀(V)`, and the gradients converge weakly along a filter. -/
theorem exists_weak_limit {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane}
    (h : ∀ n, IsH10 V (un n) (pn n)) {M : ℝ}
    (hM : ∀ n, (∫ x in V, un n x ^ 2) + ∫ x in V, ‖pn n x‖ ^ 2 ≤ M)
    {G : Plane → ℝ} (hG : MemLp G 2 (volume.restrict V)) (hD : ∀ n x, |un n x| ≤ G x)
    (hae : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (u x))) :
    ∃ (p : Plane → Plane) (F : Filter ℕ), F.NeBot ∧ F ≤ atTop ∧ IsH10 V u p ∧
      (∫ x in V, u x ^ 2) + ∫ x in V, ‖p x‖ ^ 2 ≤ M ∧ ∀ g, MemLp g 2 (volume.restrict V) →
        Tendsto (fun n => ∫ x in V, ⟪pn n x, g x⟫) F (𝓝 (∫ x in V, ⟪p x, g x⟫)) :=
  weak_limit' (H10Space.fst V) (H10Space.snd V) H10Space.isH10
    (fun _ _ h => ⟨H10Space.mk h, H10Space.coeFn_fst_mk h, H10Space.coeFn_snd_mk h⟩)
    H10Space.norm_sq h hM hG hD hae

end PlanarDrift.KilledAux
