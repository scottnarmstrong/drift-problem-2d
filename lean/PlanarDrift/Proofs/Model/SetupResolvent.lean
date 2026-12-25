module

public import PlanarDrift.Defs.Gauge
public import Mathlib.MeasureTheory.Integral.Gamma

/-! First properties of the kernels of `PlanarDrift/Defs/Resolvent.lean` and of the gauge (§1.4,
§3.1). They depend only on the class of the drift. Without a drift (`η = 0`) they are the
kernels of `(θ-Δ)⁻¹`, whose mass is `θ⁻¹`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

section Congr

variable {b b' : Plane → Plane}

theorem bornTerm_congr (h : b =ᵐ[volume] b') (η θ : ℝ) (n : ℕ) :
    bornTerm η b θ n = bornTerm η b' θ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [bornTerm, ih]
    congr 1
    exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

theorem observedDensity_congr (h : b =ᵐ[volume] b') (η θ m : ℝ) (K : Set Plane) :
    observedDensity η b θ m K = observedDensity η b' θ m K := by
  have h0 : bornDensity η b = bornDensity η b' := by
    funext θ x y
    simp only [bornDensity, bornTerm_congr h]
  have h1 (k : ℕ) : observedTerm η b θ m K k = observedTerm η b' θ m K k := by
    induction k with
    | zero => funext x y; simp only [observedTerm, h0]
    | succ k ih => funext x y; simp only [observedTerm, ih, h0]
  funext x y
  simp only [observedDensity, h1]

theorem greenDensity_congr (h : b =ᵐ[volume] b') (η θ : ℝ) :
    greenDensity η b θ = greenDensity η b' θ :=
  observedDensity_congr h _ _ _ _

theorem killedDensity_congr (h : b =ᵐ[volume] b') (U : Set Plane) (η θ : ℝ) :
    killedDensity U η b θ = killedDensity U η b' θ := by
  funext x y
  simp only [killedDensity, observedDensity_congr h]

theorem resolventLaw_congr (h : b =ᵐ[volume] b') (η r : ℝ) :
    resolventLaw η b r = resolventLaw η b' r := by
  funext x
  simp only [resolventLaw, green, greenDensity_congr h]

theorem killedLaw_congr (h : b =ᵐ[volume] b') (U : Set Plane) (η r : ℝ) :
    killedLaw U η b r = killedLaw U η b' r := by
  funext x
  simp only [killedLaw, killedGreen, killedDensity_congr h]

theorem density_congr (h : b =ᵐ[volume] b') (η r : ℝ) : density η b r = density η b' r := by
  funext y
  simp only [density, greenDensity_congr h]

theorem residual_congr (h : b =ᵐ[volume] b') (η r : ℝ) : residual η b r = residual η b' r := by
  funext x
  simp only [residual, density_congr h]
  exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

theorem stream_congr (h : b =ᵐ[volume] b') (η r : ℝ) : stream η b r = stream η b' r := by
  funext x
  simp only [stream, residual_congr h]

end Congr

section Order

/-! The order of the resolvents in open sets (`u.model.killed.order`) holds term by term. -/

variable {η θ m : ℝ} {b : Plane → Plane}

theorem observedDensity_mono {K K' : Set Plane} (h : K ⊆ K') (x y : Plane) :
    observedDensity η b θ m K x y ≤ observedDensity η b θ m K' x y := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [observedTerm]
    gcongr
    exact ih _

theorem innerSet_mono {U V : Set Plane} (h : U ⊆ V) (n : ℕ) : innerSet U n ⊆ innerSet V n :=
  fun _ hz w hw => hz w fun hwU => hw (h hwU)

/-- The kernel in `U` is at most the kernel in `V ⊇ U`, at every pair of points. -/
theorem killedDensity_mono {U V : Set Plane} (h : U ⊆ V) (x y : Plane) :
    killedDensity U η b θ x y ≤ killedDensity V η b θ x y :=
  iSup_mono fun n => iInf₂_mono fun _ _ => observedDensity_mono (innerSet_mono h n) x y

/-- The kernel in `U` is at most the kernel in the plane, at every pair of points, `θ > 0`. -/
theorem killedDensity_le_greenDensity (hθ : 0 < θ) (U : Set Plane) (x y : Plane) :
    killedDensity U η b θ x y ≤ greenDensity η b θ x y := by
  refine iSup_le fun n => (iInf₂_le 0 (by positivity)).trans ?_
  rw [Nat.cast_zero, add_zero]
  exact observedDensity_mono (subset_univ _) x y

theorem killedLaw_mono {U V : Set Plane} (h : U ⊆ V) (r : ℝ) (x : Plane) :
    killedLaw U η b r x ≤ killedLaw V η b r x := by
  have h1 : killedGreen U η b (r ^ 2)⁻¹ x ≤ killedGreen V η b (r ^ 2)⁻¹ x :=
    withDensity_mono (.of_forall fun y => killedDensity_mono h x y)
  exact Measure.le_iff'.2 fun s => mul_le_mul_right (h1 s) _

theorem killedLaw_le_resolventLaw (U : Set Plane) (r : ℝ) (x : Plane) :
    killedLaw U η b r x ≤ resolventLaw η b r x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [killedLaw, resolventLaw]
  have h1 : killedGreen U η b (r ^ 2)⁻¹ x ≤ green η b (r ^ 2)⁻¹ x :=
    withDensity_mono (.of_forall fun y => killedDensity_le_greenDensity (by positivity) U x y)
  exact Measure.le_iff'.2 fun s => mul_le_mul_right (h1 s) _

end Order

section NoDrift

/-- Without a drift the kernel is that of `(θ-Δ)⁻¹`. -/
theorem greenDensity_zero_left (b : Plane → Plane) (θ : ℝ) (x y : Plane) :
    greenDensity 0 b θ x y = ENNReal.ofReal (yukawa θ (x - y)) := by
  have h1 (n : ℕ) (hn : n ≠ 0) (θ : ℝ) (x y : Plane) : bornTerm 0 b θ n x y = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [bornTerm]
  have h2 (θ : ℝ) (x y : Plane) : bornDensity 0 b θ x y = ENNReal.ofReal (yukawa θ (x - y)) := by
    rw [bornDensity, tsum_eq_single 0 fun n hn => h1 n hn θ x y]
    rfl
  have h3 (k : ℕ) (hk : k ≠ 0) : observedTerm 0 b θ (16 * 0 ^ 2) univ k x y = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [observedTerm]
  rw [greenDensity, observedDensity, tsum_eq_single 0 h3, observedTerm, h2]
  norm_num

end NoDrift

end PlanarDrift
