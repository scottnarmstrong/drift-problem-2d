module

public import PlanarDrift.Proofs.Elliptic.Coarse.Square
public import PlanarDrift.Proofs.Bg.SpacesNew.WeakPotential

/-! Targets `TK.PairExists` and `TK.PairIdentities` (Lemma 6.1, §6.2, and
(6.11), §6.2) of `Statements/Elliptic/Coarse.lean`. The pair consists of
`∇w = ½ ρ⁻¹ (𝐚F - G)` and `∇u = F - ∇w` for the minimizer `(F, G)` of (3.9) with the data
`(p, σp)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l σ : ℝ} {X : Pair}

/-- The rotated gradient of a test function is orthogonal to all gradients. -/
lemma isOrth_rot_test {φ : Plane → ℝ} (hφ : IsTest (openSquare z l) φ) :
    IsOrthGradients (openSquare z l) fun x => rot (∇ φ x) := by
  refine ⟨Spaces.memLp_rot (hφ.memLp_gradient 2 _), fun v q hv => ?_⟩
  have h := Bg.ConstantSkew.proof _ (Norms.isOpen_openSquare z l) _ _ _ _ hv hφ.isH10
  simp only [inner_rot_comm (∇ φ _)]
  rw [integral_neg, h, neg_zero]

/-- A field in `L²` which is orthogonal to `(∇H¹)^⊥` is a gradient, §6.2. -/
lemma exists_potential_of_orth (hl : 0 < l) {F : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict (openSquare z l)))
    (h : ∀ H, IsOrthGradients (openSquare z l) H → ∫ x in openSquare z l, ⟪F x, H x⟫ = 0) :
    ∃ u, IsH1 (openSquare z l) u F :=
  Bg.WeakPotential.proof z l hl F hF fun _ hφ => h _ (isOrth_rot_test hφ)

/-- The density of the form for the pair `(F, 𝐚F - 2ρ D)`, against a direction. -/
lemma den_pair {ρ k : Plane → ℝ} {x : Plane} (hx : ρ x ≠ 0) (F D : Plane → Plane) (Y : Pair)
    (X : Pair) (h1 : X.1 x = F x) (h2 : X.2 x = flux ρ k F x - (2 * ρ x) • D x) :
    den ρ k X Y x = ⟪X.2 x, Y.1 x⟫ + 2 * ⟪flux ρ (-k) D x, Y.1 x⟫ +
      (⟪F x, Y.2 x⟫ - 2 * ⟪D x, Y.2 x⟫) := by
  have e : X.2 x + k x • rot (X.1 x) = ρ x • (F x - (2 : ℝ) • D x) := by
    rw [h1, h2, flux, smul_sub, smul_smul, mul_comm (ρ x) 2]; abel
  rw [den, e, h1, h2, real_inner_smul_left, inv_mul_cancel_left₀ hx]
  simp only [flux, Pi.neg_apply, inner_sub_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, neg_mul]
  rw [inner_rot_comm (F x), inner_rot_comm (D x), real_inner_comm (F x) (rot (Y.1 x)),
    real_inner_comm (D x) (rot (Y.1 x))]
  ring

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf

/-- Lemma 6.1, existence, §6.2. -/
theorem TK.PairExists.proof : TK.PairExists.Stmt := by
  intro z l σ ρ k hl hσ hc p
  set V := openSquare z l with hV
  obtain ⟨X, hX⟩ := exists_isMin hl hc (p, σ • p)
  have hm := hX.mem
  obtain ⟨φ, hφ⟩ := hX.dir.1
  have hG := hX.dir.2
  set r := (X - cst (p, σ • p)).1 with hr
  set G := (X - cst (p, σ • p)).2 with hGd
  have e1 : ∀ x, X.1 x = p + r x := fun x => by simp [hr, cst]
  have e2 : ∀ x, X.2 x = σ • p + G x := fun x => by simp [hGd, cst]
  -- the field `∇w`
  set Dw : Plane → Plane := fun x => (1 / 2 : ℝ) • ((ρ x)⁻¹ • (flux ρ k X.1 x - X.2 x)) with hDw
  have mDw : MemLp Dw 2 (volume.restrict V) :=
    (memLp_inv_smul hc ((hc.memLp_flux hm.1).sub hm.2)).const_smul (1 / 2 : ℝ)
  have hF : IsH1 V (fun x => ⟪p, x⟫ + φ x) X.1 := by
    refine ((FluxDefect.isH1_affine z l p).add hφ.toIsH1).congr_ae (.of_forall fun x => rfl)
      (.of_forall fun x => ?_)
    rw [e1]; rfl
  have hx2 : ∀ᵐ x ∂volume.restrict V, X.2 x = flux ρ k X.1 x - (2 * ρ x) • Dw x := by
    filter_upwards [ae_pos hc] with x hx
    have : 2 * ρ x * (1 / 2 * (ρ x)⁻¹) = 1 := by field_simp
    simp only [hDw, smul_smul, this, one_smul, sub_sub_cancel]
  have hdual : ∀ H, IsOrthGradients V H → ∫ x in V, ⟪Dw x, H x⟫ = 0 := by
    intro H hH
    have h1 := hX.eqs (0, H) ⟨⟨0, IsH10.zero⟩, hH⟩
    have h2 : ∫ x in V, ⟪X.1 x, H x⟫ = 0 := by
      simp only [real_inner_comm (H _)]
      exact hH.2 _ _ hF
    have i1 := DirichletAux.integrable_inner hm.1 hH.1
    have i2 := (DirichletAux.integrable_inner mDw hH.1).const_mul 2
    rw [bil, integral_congr_ae (g := fun x => ⟪X.1 x, H x⟫ - 2 * ⟪Dw x, H x⟫),
      integral_sub i1 i2, h2, integral_const_mul] at h1
    · linarith
    · filter_upwards [ae_pos hc, hx2] with x hx hx'
      rw [den_pair hx.ne' X.1 Dw (0, H) X rfl hx']
      simp
  obtain ⟨w, hw⟩ := exists_potential_of_orth hl mDw hdual
  -- the equation of `w`
  have horth : ∀ φ' t, IsH10 V φ' t → ∫ x in V, ⟪X.2 x, t x⟫ = 0 := by
    intro φ' t ht
    have h3 := Bg.H10MeanGrad.proof _ (Norms.isOpen_openSquare z l)
      (Spaces.isBounded_openSquare z l) _ _ ht
    have i1 := DirichletAux.integrable_inner
      (memLp_const (σ • p) : MemLp (fun _ : Plane => σ • p) 2 (volume.restrict V)) ht.gradMemLp
    simp only [e2, inner_add_left]
    rw [integral_add i1 (DirichletAux.integrable_inner hG.1 ht.gradMemLp), hG.2 _ _ ht.toIsH1,
      integral_inner (ht.gradMemLp.integrable one_le_two), h3, inner_zero_right, add_zero]
  have hwsol : ∀ φ' t, IsH10 V φ' t → ∫ x in V, ⟪flux ρ (-k) Dw x, t x⟫ = 0 := by
    intro φ' t ht
    have h1 := hX.eqs (t, 0) ⟨⟨φ', ht⟩, isOrth_zero⟩
    have i1 := DirichletAux.integrable_inner hm.2 ht.gradMemLp
    have i2 := (DirichletAux.integrable_inner (hc.neg.memLp_flux mDw) ht.gradMemLp).const_mul 2
    rw [bil, integral_congr_ae (g := fun x => ⟪X.2 x, t x⟫ + 2 * ⟪flux ρ (-k) Dw x, t x⟫),
      integral_add i1 i2, horth _ _ ht, integral_const_mul] at h1
    · linarith
    · filter_upwards [ae_pos hc, hx2] with x hx hx'
      rw [den_pair hx.ne' X.1 Dw (t, 0) X rfl hx']
      simp
  -- the flux of `u`
  have hflux : ∀ᵐ x ∂volume.restrict V,
      flux ρ k (X.1 - Dw) x = X.2 x + flux ρ (-k) Dw x := by
    filter_upwards [hx2] with x hx
    rw [hx]
    simp only [flux, Pi.sub_apply, Pi.neg_apply, Spaces.rot_sub, smul_sub, neg_smul, two_mul,
      add_smul]
    abel
  refine ⟨fun x => ⟪p, x⟫ + φ x - w x, w, φ, X.1 - Dw, Dw, r, hF.sub hw, hw, hφ,
    .of_forall fun x => by ring, .of_forall fun x => ?_, fun ψ hψ => ?_, fun ψ hψ => ?_, ?_⟩
  · rw [Pi.sub_apply, sub_add_cancel, e1]
  · have i1 := DirichletAux.integrable_inner hm.2 hψ.isH10.gradMemLp
    have i2 := DirichletAux.integrable_inner (hc.neg.memLp_flux mDw) hψ.isH10.gradMemLp
    rw [integral_congr_ae (hflux.mono fun x hx => congrArg (fun a => ⟪a, ∇ ψ x⟫) hx)]
    simp only [inner_add_left]
    rw [integral_add i1 i2, horth _ _ hψ.isH10, hwsol _ _ hψ.isH10]
    simp
  · rw [hwsol _ _ hψ.isH10]
    simp
  · refine ⟨((hc.memLp_flux (hm.1.sub mDw)).sub (hc.neg.memLp_flux mDw)).sub (memLp_const _),
      fun v q hv => ?_⟩
    rw [← hG.2 v q hv]
    refine integral_congr_ae (hflux.mono fun x hx => ?_)
    simp only [hx, e2]
    congr 1
    abel

end PlanarDrift
