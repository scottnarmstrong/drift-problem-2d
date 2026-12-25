module

public import PlanarDrift.Proofs.Elliptic.Coarse.Exist
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic

/-! Targets `CG.Quadratic` (§3.3), `CG.Square` ((3.10), §3.3) and `CG.ExcessFinite`
(§3.3) of `Statements/Elliptic/Coarse.lean`, from the minimizers of (3.9). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l : ℝ} {X : Pair}

lemma vol_pos (z : Plane) (hl : 0 < l) : 0 < volume.real (openSquare z l) :=
  ENNReal.toReal_pos (Spaces.volume_openSquare_ne_zero _ hl) (Spaces.volume_openSquare_ne_top z l)

lemma orth_const {G : Plane → Plane} (h : IsOrthGradients (openSquare z l) G) (p : Plane) :
    ∫ x in openSquare z l, ⟪G x, p⟫ = 0 := h.2 _ _ (FluxDefect.isH1_affine z l p)

/-- The average of `F · G` over an admissible pair. -/
theorem integral_inner_pair {p q : Plane} (h : Dir (openSquare z l) (X - cst (p, q))) :
    ∫ x in openSquare z l, ⟪X.1 x, X.2 x⟫ = volume.real (openSquare z l) * ⟪p, q⟫ := by
  obtain ⟨⟨φ, hφ⟩, hG⟩ := h
  set r := (X - cst (p, q)).1 with hr
  set G := (X - cst (p, q)).2 with hG'
  have e1 : ∀ x, X.1 x = p + r x := fun x => by simp [hr, cst]
  have e2 : ∀ x, X.2 x = q + G x := fun x => by simp [hG', cst]
  have hmr := Bg.H10MeanGrad.proof _ (Norms.isOpen_openSquare z l)
    (Spaces.isBounded_openSquare z l) _ _ hφ
  have e : ∀ x, ⟪X.1 x, X.2 x⟫ = ⟪p, q⟫ + (⟪q, r x⟫ + (⟪G x, p⟫ + ⟪G x, r x⟫)) := fun x => by
    rw [e1, e2, inner_add_left, inner_add_right, inner_add_right, real_inner_comm q (r x),
      real_inner_comm (G x) p, real_inner_comm (G x) (r x)]
    ring
  have mp : MemLp (fun _ : Plane => p) 2 (volume.restrict (openSquare z l)) := memLp_const _
  have mq : MemLp (fun _ : Plane => q) 2 (volume.restrict (openSquare z l)) := memLp_const _
  have i1 := DirichletAux.integrable_inner mq hφ.gradMemLp
  have i2 := DirichletAux.integrable_inner hG.1 mp
  have i3 := DirichletAux.integrable_inner hG.1 hφ.gradMemLp
  have i4 : Integrable (fun x => ⟪G x, p⟫ + ⟪G x, r x⟫) (volume.restrict (openSquare z l)) :=
    i2.add i3
  have i5 : Integrable (fun x => ⟪q, r x⟫ + (⟪G x, p⟫ + ⟪G x, r x⟫))
    (volume.restrict (openSquare z l)) := i1.add i4
  simp only [e]
  rw [integral_add (integrable_const _) i5, integral_add i1 i4,
    integral_add i2 i3, orth_const hG, hG.2 _ _ hφ.toIsH1,
    integral_inner (hφ.gradMemLp.integrable one_le_two), hmr]
  simp

/-- The first form of the integrand, §3.3. -/
lemma den_flux (X : Pair) {x : Plane} (hx : 0 < ρ x) :
    (ρ x)⁻¹ * ‖X.2 x - flux ρ k X.1 x‖ ^ 2 = den ρ k X X x - 2 * ⟪X.1 x, X.2 x⟫ := by
  have e : X.2 x - flux ρ k X.1 x = (X.2 x + k x • rot (X.1 x)) - ρ x • X.1 x := by
    rw [flux]; abel
  rw [den_self, e, norm_sub_sq_real, norm_smul, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, inner_rot_self, real_inner_comm, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The second form of the integrand, §3.3. -/
lemma den_flux_neg (X : Pair) {x : Plane} (hx : 0 < ρ x) :
    (ρ x)⁻¹ * ‖X.2 x + flux ρ (-k) X.1 x‖ ^ 2 = den ρ k X X x + 2 * ⟪X.1 x, X.2 x⟫ := by
  have e : X.2 x + flux ρ (-k) X.1 x = (X.2 x + k x • rot (X.1 x)) + ρ x • X.1 x := by
    rw [flux, Pi.neg_apply, neg_smul]; abel
  rw [den_self, e, norm_add_sq_real, norm_smul, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, inner_rot_self, real_inner_comm, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- (3.10) for a pair: the two forms after integration. -/
theorem average_flux (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {p q : Plane}
    (h : Dir (openSquare z l) (X - cst (p, q))) :
    ⨍ x in openSquare z l, (ρ x)⁻¹ * ‖X.2 x - flux ρ k X.1 x‖ ^ 2 =
      (volume.real (openSquare z l))⁻¹ * bil (openSquare z l) ρ k X X - 2 * ⟪p, q⟫ ∧
    ⨍ x in openSquare z l, (ρ x)⁻¹ * ‖X.2 x + flux ρ (-k) X.1 x‖ ^ 2 =
      (volume.real (openSquare z l))⁻¹ * bil (openSquare z l) ρ k X X + 2 * ⟪p, q⟫ := by
  have hm : Mem (openSquare z l) X := by
    have := h.mem.add (mem_cst z l (p, q))
    rwa [sub_add_cancel] at this
  have hv := (vol_pos z hl).ne'
  have i1 := integrable_den hc hm hm
  have i2 := (DirichletAux.integrable_inner hm.1 hm.2).const_mul 2
  constructor
  · rw [setAverage_eq, smul_eq_mul,
      integral_congr_ae ((ae_pos hc).mono fun x hx => den_flux (k := k) X hx),
      integral_sub i1 i2, integral_const_mul, integral_inner_pair h, bil]
    field_simp
  · rw [setAverage_eq, smul_eq_mul,
      integral_congr_ae ((ae_pos hc).mono fun x hx => den_flux_neg (k := k) X hx),
      integral_add i1 i2, integral_const_mul, integral_inner_pair h, bil]
    field_simp

lemma average_nonneg (hc : IsCoeff (openSquare z l) ρ k) (F : Plane → Plane) :
    0 ≤ ⨍ x in openSquare z l, (ρ x)⁻¹ * ‖F x‖ ^ 2 := by
  rw [setAverage_eq]
  refine smul_nonneg (by positivity) (integral_nonneg_of_ae ((ae_pos hc).mono fun x hx => ?_))
  simp only [Pi.zero_apply]; positivity

/-- The upper bound of the form by the bounds of the coefficients. -/
lemma coarseForm_le_bound (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {M : ℝ} (hM : 0 < M)
    (hb : ∀ᵐ x ∂volume.restrict (openSquare z l), M⁻¹ ≤ ρ x ∧ ρ x ≤ M ∧ |k x| ≤ M) (p q : Plane) :
    coarseForm (openSquare z l) ρ k p q ≤ M * ‖p‖ ^ 2 + M * (‖q‖ + M * ‖p‖) ^ 2 := by
  refine (Coarse.coarseForm_le ((ae_pos hc).mono fun x hx => hx.le) k p q).trans ?_
  have hv := vol_pos z hl
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv]
  have i1 : Integrable (fun x => ρ x * ‖p‖ ^ 2 + (ρ x)⁻¹ * ‖q + k x • rot p‖ ^ 2)
      (volume.restrict (openSquare z l)) :=
    (integrable_den hc (mem_cst z l (p, q)) (mem_cst z l (p, q))).congr
      (.of_forall fun x => den_self _ x)
  refine (integral_mono_ae i1 (integrable_const (M * ‖p‖ ^ 2 + M * (‖q‖ + M * ‖p‖) ^ 2))
    (hb.mono fun x hx => ?_)).trans (le_of_eq ?_)
  · have h0 : 0 < ρ x := (inv_pos.2 hM).trans_le hx.1
    have h1 : (ρ x)⁻¹ ≤ M := inv_le_of_inv_le₀ hM hx.1
    have h2 : ‖q + k x • rot p‖ ≤ ‖q‖ + M * ‖p‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, norm_rot, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right hx.2.1 (sq_nonneg _))
      (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) hM.le)
  · simp

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf

/-- `u.CG.min`: the coarse-grained matrix is a symmetric matrix, §3.3. -/
theorem CG.Quadratic.proof : CG.Quadratic.Stmt := by
  intro z l ρ k hl hc
  choose M hM using fun v => exists_isMin hl hc v
  set V := openSquare z l
  have hadd : ∀ v v' w, bil V ρ k (M (v + v')) (M w) =
      bil V ρ k (M v) (M w) + bil V ρ k (M v') (M w) := fun v v' w => by
    have h := (hM v).add hc (hM v')
    rw [(hM w).bil_congr hc h.mem (hM _).dir h.dir, bil_add hc (hM v).mem (hM v').mem (hM w).mem]
  have hsmul : ∀ (c : ℝ) v w, bil V ρ k (M (c • v)) (M w) = c * bil V ρ k (M v) (M w) :=
    fun c v w => by
    have h := (hM v).smul c
    rw [(hM w).bil_congr hc h.mem (hM _).dir h.dir, bil_smul]
  refine ⟨LinearMap.mk₂ ℝ (fun v w => (volume.real V)⁻¹ * bil V ρ k (M v) (M w)) ?_ ?_ ?_ ?_,
    fun v w => ?_, fun p q => ?_⟩
  · intro v v' w; rw [hadd, mul_add]
  · intro c v w; rw [hsmul, smul_eq_mul]; ring
  · intro v w w'; rw [bil_symm, hadd, mul_add, bil_symm (M w), bil_symm (M w')]
  · intro c v w; rw [bil_symm, hsmul, smul_eq_mul, bil_symm (M w)]; ring
  · simp only [LinearMap.mk₂_apply, bil_symm (M v)]
  · rw [LinearMap.mk₂_apply]
    exact (hM (p, q)).coarseForm_eq hc

/-- (3.10), §3.3. -/
theorem CG.Square.proof : CG.Square.Stmt := by
  intro z l ρ k hl hc p q
  refine ⟨fun φ r G hφ hG => ?_, ?_⟩
  · have hd : Dir (openSquare z l) ((cst (p, q) + (r, G)) - cst (p, q)) := by
      rw [add_sub_cancel_left]
      exact ⟨⟨φ, hφ⟩, hG⟩
    obtain ⟨h1, h2⟩ := average_flux hl hc hd
    have h3 : ⨍ x in openSquare z l,
        (ρ x * ‖p + r x‖ ^ 2 + (ρ x)⁻¹ * ‖q + G x + k x • rot (p + r x)‖ ^ 2) =
        (volume.real (openSquare z l))⁻¹ *
          bil (openSquare z l) ρ k (cst (p, q) + (r, G)) (cst (p, q) + (r, G)) := by
      rw [setAverage_eq, smul_eq_mul, bil]
      simp only [den_self]
      rfl
    rw [h3]
    constructor
    · refine eq_add_of_sub_eq h1.symm
    · exact eq_sub_of_add_eq h2.symm
  · obtain ⟨X, hX⟩ := exists_isMin hl hc (p, q)
    obtain ⟨h1, h2⟩ := average_flux hl hc hX.dir
    rw [← hX.coarseForm_eq hc] at h1 h2
    have h3 := average_nonneg hc fun x => X.2 x - flux ρ k X.1 x
    have h4 := average_nonneg hc fun x => X.2 x + flux ρ (-k) X.1 x
    rcases abs_cases ⟪p, q⟫ with h | h <;> rw [h.1] <;> linarith

/-- The defect and the excess are finite. -/
theorem CG.ExcessFinite.proof : CG.ExcessFinite.Stmt := by
  intro z l σ ρ k hl hσ hc
  obtain ⟨M, hM, hb⟩ := hc.bounds
  set D : ℝ≥0∞ := ENNReal.ofReal √(M * ((√σ)⁻¹) ^ 2 + M * (√σ + M * (√σ)⁻¹) ^ 2) with hD
  have key : ∀ (z' : Plane) (l' : ℝ), 0 < l' → openSquare z' l' ⊆ openSquare z l →
      defect (openSquare z' l') ρ k σ ≤ D := by
    intro z' l' hl' hsub
    refine iSup_le fun e => iSup_le fun he => iSup_le fun t => iSup_le fun ht =>
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have h := coarseForm_le_bound hl' (hc.mono hsub) hM
      (ae_restrict_of_ae_restrict_of_subset hsub hb) ((√σ)⁻¹ • e) ((t * √σ) • e)
    have h1 : ‖(√σ)⁻¹ • e‖ = (√σ)⁻¹ := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(t * √σ) • e‖ = √σ := by
      have : |t| = 1 := by rcases ht with rfl | rfl <;> simp
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, this, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, h2] at h
    linarith
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (key z l hl subset_rfl),
    ne_top_of_le_ne_top (b := D) ENNReal.ofReal_ne_top (iSup_le fun i => iSup_le fun K => ?_)⟩
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  calc _ ≤ 1 * D := mul_le_mul' h1 (key _ _ (by positivity) (Norms.cell_subset hl i K))
    _ = D := one_mul _

end PlanarDrift
