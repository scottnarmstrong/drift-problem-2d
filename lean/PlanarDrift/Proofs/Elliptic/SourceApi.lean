module

public import PlanarDrift.Proofs.Elliptic.CoeffMono
public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! The flux of a field with bounded coefficients, the energy, and the pairing of a functional on
`H¹₀(□)` with a function, by the definition of `sourceNorm` and `divNorm`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Norms

open Spaces

variable {z : Plane} {l : ℝ} {U : Set Plane} {ρ k : Plane → ℝ}

/-! ### Flux and energy -/

lemma memLp_mul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Plane → ℝ}
    {p : Plane → E} {M : ℝ} (ha : AEStronglyMeasurable a (volume.restrict U))
    (hM : ∀ᵐ x ∂volume.restrict U, |a x| ≤ M) (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (fun x => a x • p x) 2 (volume.restrict U) :=
  hp.of_le_mul (c := M) (ha.smul hp.aestronglyMeasurable) (hM.mono fun x hx => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma memLp_rot {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (fun x => rot (p x)) 2 (volume.restrict U) := by
  refine hp.of_le ?_ (.of_forall fun x => (norm_rot _).le)
  simp only [← rotL_apply]
  exact rotL.continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable

/-- The transposed field. -/
lemma _root_.PlanarDrift.IsCoeff.neg (hc : IsCoeff U ρ k) : IsCoeff U ρ (-k) where
  aestronglyMeasurable_rho := hc.aestronglyMeasurable_rho
  aestronglyMeasurable_k := hc.aestronglyMeasurable_k.neg
  bounds := by simpa using hc.bounds

/-- `Z² = ∫ 𝐚∇v · ∇v`. -/
lemma energyNorm_sq (hc : IsCoeff U ρ k) (p : Plane → Plane) :
    energyNorm U ρ p ^ 2 = ∫ x in U, ⟪flux ρ k p x, p x⟫ := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  simp only [DirichletAux.inner_flux_self]
  refine Real.sq_sqrt (integral_nonneg_of_ae (hb.mono fun x hx => ?_))
  have : 0 ≤ ρ x := (inv_nonneg.2 hM.le).trans hx.1
  simp only [Pi.zero_apply]; positivity

lemma energyNorm_nonneg (U : Set Plane) (ρ : Plane → ℝ) (p : Plane → Plane) :
    0 ≤ energyNorm U ρ p := Real.sqrt_nonneg _

/-! ### Functionals on `H¹₀(□)` -/

/-- The bound of a functional which is defined by `sourceNorm`, for all functions in `H¹₀(□)`. -/
theorem le_of_sourceNorm_le (hl : 0 < l) {s Y : ℝ} (hY : 0 ≤ Y)
    {L : (Plane → ℝ) → (Plane → Plane) → ℝ}
    (hL : ∀ (c : ℝ) φ r, L (c • φ) (c • r) = c * L φ r)
    (h : sourceNorm s z l L ≤ ENNReal.ofReal Y) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) : L φ r ≤ Y * (funNorm s z l φ r).toReal := by
  have key : ∀ t : ℝ, (funNorm s z l φ r).toReal < t → L φ r ≤ Y * t := fun t ht => by
    have ht0 : 0 < t := ENNReal.toReal_nonneg.trans_lt ht
    have h1 : funNorm s z l (t⁻¹ • φ) (t⁻¹ • r) ≤ 1 := by
      refine (funNorm_const_mul_le hl s t⁻¹ φ r).trans ?_
      rw [Real.enorm_eq_ofReal (inv_nonneg.2 ht0.le), ← ENNReal.ofReal_toReal
        (funNorm_ne_top hl s hφ.toIsH1), ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ ht0, mul_one]; exact ht.le
    have h2 : ENNReal.ofReal (L (t⁻¹ • φ) (t⁻¹ • r)) ≤ ENNReal.ofReal Y := by
      refine le_trans ?_ h
      rw [sourceNorm]
      exact le_iSup_of_le (t⁻¹ • φ) (le_iSup_of_le (t⁻¹ • r) (le_iSup_of_le (hφ.const_smul t⁻¹)
        (le_iSup_of_le h1 le_rfl)))
    rw [hL, ENNReal.ofReal_le_ofReal_iff hY, inv_mul_le_iff₀ ht0] at h2
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hY1 : 0 < Y + 1 := by linarith
  have h3 := key ((funNorm s z l φ r).toReal + ε / (Y + 1)) (by linarith [div_pos hε hY1])
  have h4 : Y * (ε / (Y + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hY1]; nlinarith
  linarith

/-- `∫ F · ∇φ ≤ Y ‖φ‖`, for a field with `divNorm ≤ Y`. -/
theorem le_of_divNorm_le (hl : 0 < l) {s Y : ℝ} (hY : 0 ≤ Y) {F : Plane → Plane}
    (h : divNorm s z l F ≤ ENNReal.ofReal Y) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) :
    ∫ x in openSquare z l, ⟪F x, r x⟫ ≤ Y * (funNorm s z l φ r).toReal := by
  refine le_of_sourceNorm_le hl hY (L := fun _ r => ∫ x in openSquare z l, ⟪F x, r x⟫)
    (fun c φ r => ?_) h hφ
  simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]

end PlanarDrift.Norms
