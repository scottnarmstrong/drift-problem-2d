module

public import PlanarDrift.Proofs.Bg.SpacesNew.Local
public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Proofs.Good.AssemblyRatios
import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for (8.8) and (8.9), §8.5: functions in `H¹_loc(V)` which are
cut off are in `H¹₀(V)`, and statements which hold almost everywhere are local. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.RatiosA

variable {V : Set Plane}

/-- A property which holds almost everywhere in small squares holds almost everywhere. -/
theorem ae_of_squares (hV : IsOpen V) {P : Plane → Prop}
    (h : ∀ z l, closure (openSquare z l) ⊆ V → ∀ᵐ x ∂volume.restrict (openSquare z l), P x) :
    ∀ᵐ x ∂volume.restrict V, P x := by
  rw [ae_restrict_iff' hV.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxV : x ∈ V := by by_contra hn; exact hx fun h => absurd h hn
  obtain ⟨l, hl, hc⟩ := Hoelder.exists_closure_openSquare_subset hV hxV
  have h1 := h x l hc
  have hQ := Spaces.isOpen_openSquare x l
  rw [ae_restrict_iff' hQ.measurableSet, ae_iff] at h1
  refine ⟨_, inter_mem_nhdsWithin _ (hQ.mem_nhds (Hoelder.self_mem_openSquare x hl)), ?_⟩
  refine measure_mono_null (fun y hy => ?_) h1
  intro h2
  exact hy.1 fun _ => h2 hy.2

theorem isH10_sum {ι : Type*} (s : Finset ι) {u : ι → Plane → ℝ} {p : ι → Plane → Plane}
    (h : ∀ i ∈ s, IsH10 V (u i) (p i)) :
    IsH10 V (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsH10.zero
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1

/-- A function in `H¹_loc(V)` times a test function is in `H¹₀(V)`. -/
theorem isH10_cutoff (hV : IsOpen V) {f χ : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc V f p)
    (hχ : IsTest V χ) :
    IsH10 V (fun x => χ x * f x) (fun x => χ x • p x + f x • ∇ χ x) := by
  let ι := {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ V}
  let W : ι → Set Plane := fun q => openSquare q.1.1 q.1.2
  have hW : ∀ q, IsOpen (W q) := fun q => Spaces.isOpen_openSquare _ _
  obtain ⟨s, ψ, hψ, hsum⟩ := hχ.exists_sum (V := W) hW fun x hx => by
    obtain ⟨l, hl, hc⟩ := Hoelder.exists_closure_openSquare_subset hV hx
    exact mem_iUnion.2 ⟨⟨(x, l), hc⟩, Hoelder.self_mem_openSquare x hl⟩
  have h1 : ∀ i ∈ s, IsH10 V (fun x => ψ i x * f x)
      (fun x => ψ i x • p x + f x • ∇ (ψ i) x) := fun i _ => by
    have ht := (hψ i).mono inter_subset_right
    have h2 := (IsH1.mul_cutoff (hW i) (h _ _ i.2) ht).extend (hW i) hV
      (subset_closure.trans i.2)
    have e1 : (W i).indicator (fun x => ψ i x * f x) = fun x => ψ i x * f x :=
      indicator_eq_self.2 fun x hx => by
        by_contra hn; exact hx (by beta_reduce; rw [ht.eq_zero_of_notMem hn, zero_mul])
    have e2 : (W i).indicator (fun x => ψ i x • p x + f x • ∇ (ψ i) x) =
        fun x => ψ i x • p x + f x • ∇ (ψ i) x :=
      indicator_eq_self.2 fun x hx => by
        by_contra hn
        exact hx (by
          beta_reduce
          rw [ht.eq_zero_of_notMem hn, ht.gradient_eq_zero_of_notMem hn, zero_smul, smul_zero,
            add_zero])
    rwa [e1, e2] at h2
  have h3 := isH10_sum s h1
  have hg : ∀ x, ∇ χ x = ∑ i ∈ s, ∇ (ψ i) x := fun x => by
    have e : χ = fun x => ∑ i ∈ s, ψ i x := funext hsum
    rw [e, gradient, fderiv_fun_sum fun i _ => (hψ i).differentiable x, map_sum]
    rfl
  convert h3 using 2 with x x
  · rw [hsum x, Finset.sum_mul]
  · rw [hsum x, hg x, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]

end PlanarDrift.RatiosA
