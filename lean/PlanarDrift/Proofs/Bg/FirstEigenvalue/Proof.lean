module

public import PlanarDrift.Statements.Sharp.Main
public import PlanarDrift.Proofs.Bg.CompactNorm.Proof
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Spaces.Product

/-! The target `Bg.FirstEigenvalue` (§13.3) from the solution operator `T` of `-Δψ = F`
(`Bg.DirichletInverse`): `T` is nonnegative and, for `U` not empty, not zero; its norm is an
eigenvalue (`Bg.CompactNorm`), and `λ₁(U) = ‖T‖⁻¹`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace FirstEigenvalue

variable {U : Set Plane}

/-- A solution of `-Δψ = F` in `H¹₀(U)` satisfies `∫ |∇ψ|² = ∫ F ψ`. -/
lemma energy (hU : IsOpen U) {F ψ : Plane → ℝ} {p : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict U)) (hψ : IsH10 U ψ p)
    (eqn : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) :
    ∫ x in U, ‖p x‖ ^ 2 = ∫ x in U, F x * ψ x := by
  have hc : IsCoeff U (fun _ => 1) (fun _ => 0) :=
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos,
      Filter.Eventually.of_forall fun _ => by simp⟩
  have hflux : ∀ x, flux (fun _ => 1) (fun _ => 0) p x = p x := fun x => by simp [flux]
  have h := Bg.WeakSolH10.proof U (fun _ => 1) (fun _ => 0) 0 p F hU hc MemLp.zero hF
    hψ.gradMemLp (fun φ hφ => by simpa [flux] using eqn φ hφ) ψ p hψ
  simpa [hflux, real_inner_self_eq_norm_sq] using h

/-- The inner product of two real `L²` functions, the first one given by a representative. -/
lemma inner_toLp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : MemLp F 2 μ) (G : Lp ℝ 2 μ) : ⟪hF.toLp F, G⟫ = ∫ x, F x * G x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]
  exact mul_comm _ _

/-- What is used of the solution operator. -/
structure IsSolOp (U : Set Plane)
    (T : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U)) : Prop where
  solves : ∀ F : Lp ℝ 2 (volume.restrict U), ∃ p, IsH10 U (T F) p ∧
    ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x
  unique : ∀ (F : Lp ℝ 2 (volume.restrict U)) ψ p, IsH10 U ψ p →
    (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
    ψ =ᵐ[volume.restrict U] T F

variable {T : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U)}

/-- A solution with data given by a function is the image of its class. -/
lemma IsSolOp.eq_apply (hT : IsSolOp U T) {F ψ : Plane → ℝ} {p : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict U)) (hψ : IsH10 U ψ p)
    (eqn : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) :
    ψ =ᵐ[volume.restrict U] T (hF.toLp F) := by
  refine hT.unique _ ψ p hψ fun φ hφ => (eqn φ hφ).trans (integral_congr_ae ?_)
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

lemma IsSolOp.nonneg (hT : IsSolOp U T) (hU : IsOpen U) (F : Lp ℝ 2 (volume.restrict U)) :
    0 ≤ ⟪T F, F⟫ := by
  obtain ⟨p, hp, eqn⟩ := hT.solves F
  have h : ⟪F, T F⟫ = ∫ x in U, ‖p x‖ ^ 2 := by
    rw [energy hU (Lp.memLp F) hp eqn, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [real_inner_comm, h]
  exact integral_nonneg fun x => sq_nonneg _

lemma IsSolOp.ne_zero (hT : IsSolOp U T) (hU : IsOpen U) (hne : U.Nonempty) : T ≠ 0 := by
  intro h0
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨θ, hθ, hθ1⟩ :=
    Spaces.exists_isTest_one_nhds (isCompact_singleton (x := x₀)) hU (singleton_subset_iff.2 hx₀)
  have hθm : MemLp θ 2 (volume.restrict U) := hθ.memLp 2 _
  obtain ⟨p, hp, eqn⟩ := hT.solves (hθm.toLp θ)
  have hT0 : (T (hθm.toLp θ) : Plane → ℝ) =ᵐ[volume.restrict U] 0 := by
    rw [h0, _root_.zero_apply]
    exact Lp.coeFn_zero ℝ 2 _
  have hen : ∫ x in U, ‖p x‖ ^ 2 = 0 := by
    rw [energy hU (Lp.memLp _) hp eqn]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hT0] with x hx
    simp [hx]
  have hp0 : ∀ᵐ x ∂volume.restrict U, p x = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖p x‖)
      (hp.gradMemLp.integrable_norm_pow two_ne_zero)).1 hen
    filter_upwards [h] with x hx
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  have hsq : ∫ x in U, θ x ^ 2 = 0 := by
    have h1 : ∫ x in U, ⟪p x, ∇ θ x⟫ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hp0] with x hx
      simp [hx]
    rw [← h1, eqn θ hθ]
    refine integral_congr_ae ?_
    filter_upwards [hθm.coeFn_toLp] with x hx
    rw [hx, sq]
  have hθ0 : θ =ᵐ[volume.restrict U] 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (θ x))
      hθm.integrable_sq).1 hsq
    filter_upwards [h] with x hx
    exact pow_eq_zero_iff two_ne_zero |>.1 hx
  have heq : EqOn θ 0 U :=
    Measure.eqOn_open_of_ae_eq hθ0 hU hθ.contDiff.continuous.continuousOn continuousOn_const
  have h1 : θ x₀ = 1 := (hθ1 x₀ rfl).self_of_nhds
  rw [heq hx₀] at h1
  exact zero_ne_one h1

/-- An eigenvector of `T` with the eigenvalue `‖T‖` gives the eigenvalue `‖T‖⁻¹`. -/
lemma IsSolOp.isDirichletEigenvalue (hT : IsSolOp U T) (hT0 : T ≠ 0)
    {x : Lp ℝ 2 (volume.restrict U)} (hx : x ≠ 0) (hTx : T x = ‖T‖ • x) :
    IsDirichletEigenvalue U ‖T‖⁻¹ := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT0
  obtain ⟨p, hp, eqn⟩ := hT.solves x
  have hx' : x = ‖T‖⁻¹ • T x := by rw [hTx, inv_smul_smul₀ hn]
  refine ⟨T x, p, hp, fun h => ?_, fun φ hφ => ?_⟩
  · have h0 : T x = 0 := Lp.ext (h.trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact hx (hx'.trans ((congrArg _ h0).trans (smul_zero _)))
  · rw [eqn φ hφ, ← integral_const_mul]
    refine integral_congr_ae ?_
    have h := Lp.coeFn_smul ‖T‖⁻¹ (T x)
    rw [← hx'] at h
    filter_upwards [h] with y hy
    exact (congrArg (· * φ y) hy).trans (mul_assoc _ _ _)

/-- No eigenvalue is below `‖T‖⁻¹`. -/
lemma IsSolOp.inv_norm_le (hT : IsSolOp U T) (hU : IsOpen U) {m : ℝ}
    (hm : IsDirichletEigenvalue U m) : ‖T‖⁻¹ ≤ m := by
  obtain ⟨u, p, hu, hu0, eqn⟩ := hm
  set v := hu.memLp.toLp u with hv
  have hv0 : v ≠ 0 := fun h => by
    refine hu0 (hu.memLp.coeFn_toLp.symm.trans ?_)
    rw [← hv, h]
    exact Lp.coeFn_zero ℝ 2 _
  have hmu : MemLp (fun x => m * u x) 2 (volume.restrict U) := hu.memLp.const_mul m
  have heq : v = m • T v := by
    have h := hT.eq_apply hmu hu fun φ hφ => by
      rw [eqn φ hφ, ← integral_const_mul]
      simp only [mul_assoc]
    have h' : hmu.toLp (fun x => m * u x) = m • v := hu.memLp.toLp_const_smul m
    rw [h', map_smul] at h
    exact Lp.ext (hu.memLp.coeFn_toLp.trans h)
  have hm0 : m ≠ 0 := fun h => hv0 (by rw [heq, h, zero_smul])
  have hpos : 0 < m := by
    refine lt_of_le_of_ne ?_ hm0.symm
    have h1 := hT.nonneg hU v
    have h2 : ⟪v, v⟫ = m * ⟪T v, v⟫ := by
      nth_rewrite 1 [heq]
      exact real_inner_smul_left _ _ _
    have h3 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv0
    rw [h2] at h3
    exact (pos_of_mul_pos_left h3 h1).le
  have hle : ‖v‖ ≤ (m * ‖T‖) * ‖v‖ := by
    rw [mul_assoc]
    exact ((congrArg norm heq).trans (norm_smul_of_nonneg hpos.le _)).trans_le
      (mul_le_mul_of_nonneg_left (T.le_opNorm v) hpos.le)
  have h1 : 1 ≤ m * ‖T‖ := le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hv0)
  have hn : 0 < ‖T‖ :=
    (norm_nonneg T).lt_of_ne fun h => by rw [← h, mul_zero] at h1; linarith
  rwa [inv_le_iff_one_le_mul₀ hn]

/-- `‖T‖⁻¹ ‖ψ‖ ≤ ‖F‖` for a solution of `-Δψ = F`. -/
lemma IsSolOp.bound (hT : IsSolOp U T) (hn : 0 < ‖T‖) {F ψ : Plane → ℝ} {p : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict U)) (hψ : IsH10 U ψ p)
    (eqn : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) :
    ENNReal.ofReal ‖T‖⁻¹ * eLpNorm ψ 2 (volume.restrict U) ≤
      eLpNorm F 2 (volume.restrict U) := by
  have h : ‖T‖⁻¹ * ‖T (hF.toLp F)‖ ≤ ‖hF.toLp F‖ := by
    rw [inv_mul_le_iff₀ hn]
    exact T.le_opNorm _
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hn.le), ofReal_norm, ofReal_norm, Lp.enorm_def,
    Lp.enorm_def] at h'
  rwa [eLpNorm_congr_ae (hT.eq_apply hF hψ eqn), ← eLpNorm_congr_ae hF.coeFn_toLp]

end FirstEigenvalue

/-- The first eigenvalue of a bounded Lipschitz domain which is not empty exists and is positive,
and it bounds the solutions of `-Δψ = F`. -/
theorem Bg.FirstEigenvalue.proof_of (h : Bg.DirichletInverse.Stmt) : Bg.FirstEigenvalue.Stmt := by
  intro U hL hne
  obtain ⟨T, hc, hsym, hsol⟩ := h U hL.isOpen hL.isBounded
  have hT : FirstEigenvalue.IsSolOp U T :=
    ⟨fun F => (hsol F).1, fun F => (hsol F).2⟩
  have hT0 : T ≠ 0 := hT.ne_zero hL.isOpen hne
  have hn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  obtain ⟨x, hx, hTx⟩ := Bg.CompactNorm.proof _ T hc hsym (hT.nonneg hL.isOpen) hT0
  refine ⟨‖T‖⁻¹, inv_pos.2 hn, ⟨hT.isDirichletEigenvalue hT0 hx hTx,
    fun m hm => hT.inv_norm_le hL.isOpen hm⟩, fun F ψ p hF hψ eqn => hT.bound hn hF hψ eqn⟩

end PlanarDrift
