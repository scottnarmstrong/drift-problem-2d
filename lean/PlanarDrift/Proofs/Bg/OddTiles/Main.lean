module

public import PlanarDrift.Statements.Sharp.Test
import PlanarDrift.Proofs.Bg.Triadic.Cells

/-! `Bg.OddTiles.Stmt` (§13.1 of the paper): the `(2m+1)²` tiles of side `h` with centres `h z`
partition the square of side `(2m+1) h`, up to a null set, and integrals over it are sums. -/

public section

open MeasureTheory Set

namespace PlanarDrift.OddTiles

/-- The subsquares of `Bg.Cells` for `N = 2m+1` are the tiles. -/
private lemma subCentre_eq (m : ℕ) (h : ℝ) (k : Fin 2 → Fin (2 * m + 1)) :
    subCentre 0 ((2 * m + 1) * h) (2 * m + 1) k =
      h • latticePoint (fun i => (k i : ℤ) - m) := by
  ext i
  have hN : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  simp only [subCentre, latticePoint, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma side_eq (m : ℕ) (h : ℝ) : (2 * m + 1) * h / ((2 * m + 1 : ℕ) : ℝ) = h := by
  have hN : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma exists_index {m : ℕ} {z : Fin 2 → ℤ} (hz : z ∈ tileBox m) :
    ∃ k : Fin 2 → Fin (2 * m + 1), z = fun i => (k i : ℤ) - m := by
  simp only [tileBox, Fintype.mem_piFinset, Finset.mem_Icc] at hz
  refine ⟨fun i => ⟨(z i + m).toNat, by have := hz i; omega⟩, funext fun i => ?_⟩
  have := hz i
  simp only
  omega

private lemma index_mem {m : ℕ} (k : Fin 2 → Fin (2 * m + 1)) :
    (fun i => (k i : ℤ) - m) ∈ tileBox m := by
  simp only [tileBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have := (k i).2
  omega

end PlanarDrift.OddTiles

namespace PlanarDrift

open OddTiles

/-- `Bg.OddTiles`: the tiles partition `□` (§13.1). -/
theorem Bg.OddTiles.proof : Bg.OddTiles.Stmt := by
  intro m h hh
  have hl : (0 : ℝ) < (2 * m + 1) * h := by positivity
  obtain ⟨hdis, hsub, hnull⟩ := (Bg.Cells.proof 0 _ hl).1 (2 * m + 1) (by omega)
  simp only [subCentre_eq, side_eq] at hdis hsub hnull
  have h1 : ∀ z ∈ tileBox m,
      openSquare (h • latticePoint z) h ⊆ openSquare 0 ((2 * m + 1) * h) ∧
        volume.real (openSquare (h • latticePoint z) h) = h ^ 2 := by
    intro z hz
    obtain ⟨k, rfl⟩ := exists_index hz
    exact hsub k
  have h2 : ∀ z z' : Fin 2 → ℤ, z ≠ z' →
      Disjoint (openSquare (h • latticePoint z) h) (openSquare (h • latticePoint z') h) := by
    intro z z' hzz
    refine Set.disjoint_left.2 fun x hx hx' => hzz (funext fun i => ?_)
    have a := abs_lt.1 (hx i)
    have b := abs_lt.1 (hx' i)
    simp only [latticePoint, PiLp.smul_apply, smul_eq_mul] at a b
    have c : h * ((z i : ℝ) - z' i) < h * 1 := by linarith [a.1, b.2]
    have d : h * ((z' i : ℝ) - z i) < h * 1 := by linarith [a.2, b.1]
    have c' : z i - z' i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left c hh.le
    have d' : z' i - z i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left d hh.le
    omega
  have h3 : volume (openSquare 0 ((2 * m + 1) * h) \
      ⋃ z ∈ tileBox m, openSquare (h • latticePoint z) h) = 0 := by
    refine measure_mono_null (sdiff_subset_sdiff_right ?_) hnull
    exact iUnion_subset fun k => subset_biUnion_of_mem
      (u := fun z => openSquare (h • latticePoint z) h) (index_mem k)
  refine ⟨h1, h2, h3, fun E _ _ f hf => ?_⟩
  have hae : (⋃ z ∈ tileBox m, openSquare (h • latticePoint z) h : Set Plane)
      =ᵐ[volume] openSquare 0 ((2 * m + 1) * h) :=
    (iUnion₂_subset fun z hz => (h1 z hz).1).eventuallySubset.antisymm (ae_le_set.2 h3)
  have hm : ∀ z : Fin 2 → ℤ, MeasurableSet (openSquare (h • latticePoint z) h) := by
    intro z
    have e : openSquare (h • latticePoint z) h =
        ⋂ i : Fin 2, {x : Plane | |x i - (h • latticePoint z) i| < h / 2} := by
      ext x
      simp [openSquare]
    rw [e]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt
      (by fun_prop : Continuous fun x : Plane => |x i - (h • latticePoint z) i|)
      continuous_const).measurableSet
  rw [← setIntegral_congr_set hae, integral_biUnion_finset (tileBox m) (fun z _ => hm z)
    (fun z _ z' _ hzz => h2 z z' hzz) fun z hz => hf.mono_set (h1 z hz).1]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hfin : volume (openSquare (h • latticePoint z) h) ≠ ⊤ := by
    intro htop
    have := (h1 z hz).2
    rw [measureReal_def, htop, ENNReal.toReal_top] at this
    exact (pow_pos hh 2).ne this
  have : Fact (volume (openSquare (h • latticePoint z) h) < ⊤) := ⟨hfin.lt_top⟩
  rw [← (h1 z hz).2, ← measureReal_restrict_apply_univ, measure_smul_average]

end PlanarDrift
