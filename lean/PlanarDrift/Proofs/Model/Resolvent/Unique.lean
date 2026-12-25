module

public import PlanarDrift.Proofs.Model.Resolvent.UniqueMain
public import PlanarDrift.Proofs.Bg.Products.Mul
import PlanarDrift.Proofs.Model.Gauge.Weights
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Target `Resolvent.Unique` (`u.model.energy`). A solution `w` of `(r⁻²+𝓛*)w = 0` is paired with
`v = P_r f` for a test function `f`; `v` decays with its gradient by `Resolvent.Solves`, so that the
terms with the derivatives of the cutoff vanish in the limit. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η r θ : ℝ} {b : Plane → Plane}

/-- The pairing of a solution of the adjoint equation with a solution of the equation, with a
cutoff. The gradient of `w` is removed by an integration by parts. -/
theorem adjoint_pairing (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {U : Set Plane} (hU : IsOpen U)
    {f v w χ : Plane → ℝ} {p q : Plane → Plane} (hw : IsH1 U w p) (hv : IsH1 U v q)
    (hf : MemLp f 2 (volume.restrict U)) (hχ : IsTest U χ)
    (ew : IsWeakAdjointSol U η b θ 0 w p) (ev : IsWeakDriftSol U η b θ f v q) :
    ∫ x in U, f x * (χ x * w x) = ∫ x in U, (w x * (2 * ⟪q x, ∇ χ x⟫ + v x * Δ χ x) -
      η * w x * v x * ⟪b x, ∇ χ x⟫) := by
  have h1 := hv.mul_cutoff hU hχ
  have h2 := hw.mul_cutoff hU hχ
  have hχi : ∀ i : Fin 2, IsTest U fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) := fun i =>
    hχ.fderiv_apply _
  have h3 := fun i => hv.mul_cutoff hU (hχi i)
  have mb : MemLp (fun x => (η * w x) • b x) 2 (volume.restrict U) := by
    refine (hw.memLp.const_mul η).of_le ((hw.memLp.const_mul η).aestronglyMeasurable.smul
      hb.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)
  have mF : MemLp (fun x => p x + (η * w x) • b x) 2 (volume.restrict U) := hw.gradMemLp.add mb
  have mh := hw.memLp.const_mul θ
  have mk : MemLp (fun x => η * ⟪b x, q x⟫ + θ * v x) 2 (volume.restrict U) :=
    ((memLp_drift hb hb1 hv.gradMemLp).const_mul η).add (hv.memLp.const_mul θ)
  have k1 := DirichletAux.eq_of_isTest (g := 0) (q := 0) mF MemLp.zero mh MemLp.zero
    (fun φ hφ => (ew φ hφ).trans
      (by simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero])) h1
  have k2 := DirichletAux.eq_of_isTest (g := 0) hv.gradMemLp MemLp.zero mk hf
    (fun φ hφ => (ev φ hφ).trans
      (by simp only [Pi.zero_apply, inner_zero_left, sub_zero])) h2
  have k3 := fun i => Bg.H1Parts.proof U hU w _ p _ hw (h3 i) i
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at k1 k2
  have i1 := (DirichletAux.integrable_inner mF h1.gradMemLp).add (mh.integrable_mul h1.memLp)
  have i2 := (DirichletAux.integrable_inner hv.gradMemLp h2.gradMemLp).add
    (mk.integrable_mul h2.memLp)
  have i3 := fun i => hw.memLp.integrable_mul (LocalSpace.memLp_coord (h3 i).gradMemLp i)
  have i4 := fun i => (LocalSpace.memLp_coord hw.gradMemLp i).integrable_mul (h3 i).memLp
  let I1 : Plane → ℝ := fun x => ⟪p x + (η * w x) • b x, χ x • q x + v x • ∇ χ x⟫ +
    θ * w x * (χ x * v x)
  let I2 : Plane → ℝ := fun x => ⟪q x, χ x • p x + w x • ∇ χ x⟫ +
    (η * ⟪b x, q x⟫ + θ * v x) * (χ x * w x)
  let I3 : Fin 2 → Plane → ℝ := fun i x => w x *
    (fderiv ℝ χ x (EuclideanSpace.single i 1) • q x +
      v x • ∇ (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1)) x) i
  let I4 : Fin 2 → Plane → ℝ := fun i x => p x i *
    (fderiv ℝ χ x (EuclideanSpace.single i 1) * v x)
  have j1 : Integrable I1 (volume.restrict U) := i1
  have j2 : Integrable I2 (volume.restrict U) := i2
  have j3 : ∀ i, Integrable (I3 i) (volume.restrict U) := i3
  have j4 : ∀ i, Integrable (I4 i) (volume.restrict U) := i4
  have j21 : Integrable (fun x => I2 x - I1 x) (volume.restrict U) := j2.sub j1
  have j34 : ∀ i, Integrable (fun x => I3 i x + I4 i x) (volume.restrict U) := fun i =>
    (j3 i).add (j4 i)
  have j5 : Integrable (fun x => (I3 0 x + I4 0 x) + (I3 1 x + I4 1 x)) (volume.restrict U) :=
    (j34 0).add (j34 1)
  have e : ∀ x, w x * (2 * ⟪q x, ∇ χ x⟫ + v x * Δ χ x) - η * w x * v x * ⟪b x, ∇ χ x⟫ =
      (I2 x - I1 x) + ((I3 0 x + I4 0 x) + (I3 1 x + I4 1 x)) := by
    intro x
    have d : ∀ i : Fin 2, ∇ (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1)) x i =
        fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      intro i
      rw [Spaces.gradient_apply, fderiv_clm_apply ((hχ.contDiff.fderiv_right
        (m := 1) (by norm_cast)).differentiable one_ne_zero x) (differentiableAt_const _)]
      simp
    have s : ∀ u : Plane, ⟪u, ∇ χ x⟫ = u 0 * fderiv ℝ χ x (EuclideanSpace.single 0 1) +
        u 1 * fderiv ℝ χ x (EuclideanSpace.single 1 1) := fun u => by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply, RCLike.inner_apply,
        conj_trivial]
      ring
    simp only [I1, I2, I3, I4, PiLp.add_apply, PiLp.smul_apply, d, smul_eq_mul,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, s,
      Basic.laplacian_eq_sum, Fin.sum_univ_two, real_inner_comm (p x) (q x)]
    ring
  simp only [e]
  rw [integral_add j21 j5, integral_sub j2 j1, integral_add (j34 0) (j34 1),
    integral_add (j3 0) (j4 0), integral_add (j3 1) (j4 1), k3 0, k3 1, k1, k2]
  ring

/-- `P_r f` decays with its gradient, for a test function `f`. -/
theorem exists_decay {C c₁ : ℝ} (hr : 0 < r) (hc : 0 < c₁)
    (hS : ∀ (f : Plane → ℝ) (z : Plane) (B : ℝ),
      AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B * Real.exp (c₁ * ‖x - z‖ / r)) →
      ∀ x, |resolventMean η b r f x| ≤ C * B * Real.exp (c₁ * ‖x - z‖ / r) ∧
        ‖∇ (resolventMean η b r f) x‖ ≤ C / r * B * Real.exp (c₁ * ‖x - z‖ / r))
    {f : Plane → ℝ} (hf : IsTest univ f) (z : Plane) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      |resolventMean η b r f x| ≤ K * Real.exp (-(c₁ / r * ‖x - z‖)) ∧
      ‖∇ (resolventMean η b r f) x‖ ≤ K * Real.exp (-(c₁ / r * ‖x - z‖)) := by
  obtain ⟨R, hR, hfR⟩ := hf.exists_square
  obtain ⟨F, hF⟩ := hf.compact.exists_bound_of_continuous hf.contDiff.continuous
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  set M := R + ‖z‖ with hM
  set N := F * Real.exp (c₁ / r * M) with hN
  have hN0 : 0 ≤ N := by positivity
  have key : ∀ x, |resolventMean η b r f x| ≤ C * (N * Real.exp (-(c₁ / r * ‖x - z‖))) ∧
      ‖∇ (resolventMean η b r f) x‖ ≤ C / r * (N * Real.exp (-(c₁ / r * ‖x - z‖))) := by
    intro x
    have h := hS f x (N * Real.exp (-(c₁ / r * ‖x - z‖)))
      hf.contDiff.continuous.aestronglyMeasurable
      (.of_forall fun y => ?_) x
    · simpa using h
    · by_cases hy : y ∈ openSquare 0 R
      · refine (hF y).trans ?_
        have h1 := Basic.norm_sub_le_of_mem hy
        rw [sub_zero] at h1
        have h2 : ‖x - z‖ ≤ ‖y - x‖ + M := by
          calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
            _ ≤ ‖y - x‖ + (‖y‖ + ‖z‖) := by
                rw [norm_sub_rev x y]; gcongr; exact norm_sub_le y z
            _ ≤ _ := by rw [hM]; gcongr
        rw [hN, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine le_mul_of_one_le_right hF0 (Real.one_le_exp ?_)
        have h3 : 0 ≤ c₁ / r * (‖y - x‖ + M - ‖x - z‖) :=
          mul_nonneg (by positivity) (by linarith)
        calc (0 : ℝ) ≤ c₁ / r * (‖y - x‖ + M - ‖x - z‖) := h3
          _ = _ := by ring
      · rw [hfR.eq_zero_of_notMem hy, abs_zero]
        positivity
  refine ⟨(|C| + |C / r|) * N, by positivity, fun x => ⟨(key x).1.trans ?_, (key x).2.trans ?_⟩⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))) hN0) (Real.exp_pos _).le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hN0) (Real.exp_pos _).le

/-- Uniqueness for `(r⁻²+𝓛*)w = 0`. -/
theorem exists_unique_adjoint (A : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η →
    0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ (w : Plane → ℝ) (p : Plane → Plane) (z : Plane) (B : ℝ), IsH1Loc univ w p →
    (∀ᵐ x, |w x| ≤ B * Real.exp (c * ‖x - z‖ / r)) →
    IsWeakAdjointSol univ η b (r ^ 2)⁻¹ 0 w p → w =ᵐ[volume] 0 := by
  obtain ⟨C, c₁, hc₁, hS⟩ := Resolvent.Solves.proof A
  obtain ⟨Ck, hCk⟩ := Bg.Cutoff.proof
  refine ⟨c₁ / 2, by positivity, fun η r b hη hr hA hb hb1 w p z B hw hwB ew => ?_⟩
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hwB.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  set κ := c₁ / 2 / r with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : c₁ / r = 2 * κ := by rw [hκ]; ring
  have e1 : ∀ x : Plane, c₁ / 2 * ‖x - z‖ / r = κ * ‖x - z‖ := fun x => by rw [hκ]; ring
  simp only [e1] at hwB
  have hwm := aestronglyMeasurable_of_isH1Loc hw
  have hloc : LocallyIntegrable w volume := by
    have hc : Continuous fun x : Plane => B * Real.exp (κ * ‖x - z‖) := by fun_prop
    exact hc.locallyIntegrable.mono hwm (hwB.mono fun x hx => hx.trans (le_abs_self _))
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun f hf1 hf2 => ?_
  have hf : IsTest univ f := ⟨hf1, hf2, subset_univ _⟩
  obtain ⟨K, hK, hKv⟩ := exists_decay hr hc₁ (fun f z B hf hB x =>
    (hS η r b hη hr hA hb hb1 f z B hf hB).2.2.1 x) hf z
  obtain ⟨F, hF⟩ := hf.compact.exists_bound_of_continuous hf.contDiff.continuous
  have hF' : ∀ᵐ x, |f x| ≤ F * Real.exp (c₁ * ‖x - z‖ / r) := .of_forall fun x =>
    (hF x).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hF 0))
      (Real.one_le_exp (by positivity)))
  obtain ⟨-, v1, -, v3⟩ := hS η r b hη hr hA hb hb1 f z F
    hf.contDiff.continuous.aestronglyMeasurable hF'
  set v := resolventMean η b r f with hv
  have hvH := isH1Loc_of_contDiff v1
  have hgv : Continuous (∇ v) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (v1.continuous_fderiv one_ne_zero)
  choose χ χ1 χ2 χ3 χ4 using fun n : ℕ =>
    hCk z n ((n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith)
  have g1 : ∀ n x, ‖∇ (χ n) x‖ ≤ Ck 1 := fun n x => by
    have := χ4 n 1 x
    rwa [← Basic.norm_gradient_eq_iteratedFDeriv, add_sub_cancel_left, one_pow, div_one] at this
  have g2 : ∀ n x, |Δ (χ n) x| ≤ 2 * Ck 2 := fun n x => by
    have := χ4 n 2 x
    rw [add_sub_cancel_left, one_pow, div_one] at this
    exact (Kernels.norm_laplacian_le (χ n) x).trans (mul_le_mul_of_nonneg_left this zero_le_two)
  have hC1 : 0 ≤ Ck 1 := (norm_nonneg _).trans (g1 0 0)
  have hC2 : 0 ≤ 2 * Ck 2 := (abs_nonneg _).trans (g2 0 0)
  have near : ∀ x, ∀ᶠ n in atTop, χ n x = 1 ∧ ∇ (χ n) x = 0 ∧ Δ (χ n) x = 0 := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖x - z‖)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hx : x ∈ openSquare z n := fun i => by
      have h1 := PiLp.norm_apply_le (x - z) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [h1, h2, hm]
    have h1 : χ n =ᶠ[𝓝 x] fun _ => 1 :=
      ((Spaces.isOpen_openSquare z n).eventually_mem hx).mono fun y hy =>
        χ3 n y fun i => (hy i).le
    refine ⟨h1.self_of_nhds, ?_, ?_⟩
    · rw [gradient, h1.fderiv_eq, fderiv_fun_const]
      exact LinearIsometryEquiv.map_zero _
    · rw [(InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds,
        InnerProductSpace.laplacian_const]
      rfl
  set T : ℕ → Plane → ℝ := fun n x => w x * (2 * ⟪∇ v x, ∇ (χ n) x⟫ + v x * Δ (χ n) x) -
    η * w x * v x * ⟪b x, ∇ (χ n) x⟫ with hT
  have pair : ∀ n, ∫ x, (r ^ 2)⁻¹ * f x * (χ n x * w x) = ∫ x, T n x := by
    intro n
    have hU := Spaces.isOpen_openSquare z ((n : ℝ) + 1)
    have hz : ∀ x, x ∉ openSquare z ((n : ℝ) + 1) → χ n x = 0 ∧ ∇ (χ n) x = 0 ∧ Δ (χ n) x = 0 := by
      intro x hx
      have h1 : x ∉ tsupport (χ n) := fun h => hx ((χ1 n).support h)
      refine ⟨(χ1 n).eq_zero_of_notMem hx, (χ1 n).gradient_eq_zero_of_notMem hx, ?_⟩
      have h2 : χ n =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h1
      rw [(InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds,
        InnerProductSpace.laplacian_const]
      rfl
    have h := adjoint_pairing hb hb1 hU (isH1_square hw z _) (isH1_square hvH z _)
      ((hf.memLp 2 _).const_mul (r ^ 2)⁻¹) (χ1 n) (fun φ hφ => ?_) (weak_restrict v3)
    · rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [(hz x hx).1]; ring,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [(hz x hx).2.1, (hz x hx).2.2]; simp] at h
    · have h1 := ew φ (hφ.mono (subset_univ _))
      rw [setIntegral_univ, setIntegral_univ] at h1
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ.eq_zero_of_notMem hx, mul_zero]]
  have exp_mul : ∀ x : Plane, Real.exp (κ * ‖x - z‖) * Real.exp (-(c₁ / r * ‖x - z‖)) =
      Real.exp (-(κ * ‖x - z‖)) := fun x => by
    rw [← Real.exp_add, hκ2]; congr 1; ring
  have hexp : Integrable fun x : Plane => Real.exp (-(κ * ‖x - z‖)) :=
    (GaugeLemmas.integrable_exp hκ0).comp_sub_right z
  have L1 : Tendsto (fun n => ∫ x, T n x) atTop (𝓝 (∫ _ : Plane, (0 : ℝ))) := by
    set D := B * K * (2 * Ck 1 + 2 * Ck 2 + η * Ck 1) with hD
    refine tendsto_integral_of_dominated_convergence
      (fun x => D * Real.exp (-(κ * ‖x - z‖))) (fun n => ?_) (hexp.const_mul D) (fun n => ?_)
      (.of_forall fun x => ?_)
    · have h1 := (χ1 n).continuous_gradient
      have h2 : Continuous (Δ (χ n)) := Basic.continuous_laplacian (χ1 n).contDiff
      have h3 := v1.continuous
      have h4 : Measurable fun x => ⟪b x, ∇ (χ n) x⟫ := hb.inner h1.measurable
      exact (hwm.mul (((hgv.inner h1).const_mul 2).add (h3.mul h2)).aestronglyMeasurable).sub
        (((hwm.const_mul η).mul h3.aestronglyMeasurable).mul h4.aestronglyMeasurable)
    · filter_upwards [hwB] with x hx
      obtain ⟨k1, k2⟩ := hKv x
      set E := Real.exp (-(c₁ / r * ‖x - z‖)) with hE
      have hKE : 0 ≤ K * E := mul_nonneg hK (Real.exp_pos _).le
      have hBe : 0 ≤ B * Real.exp (κ * ‖x - z‖) := mul_nonneg hB (Real.exp_pos _).le
      have a1 : |⟪∇ v x, ∇ (χ n) x⟫| ≤ K * E * Ck 1 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul k2 (g1 n x) (norm_nonneg _) hKE)
      have a2 : |⟪b x, ∇ (χ n) x⟫| ≤ Ck 1 := (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hb1 x)).trans (g1 n x))
      have a3 : |2 * ⟪∇ v x, ∇ (χ n) x⟫ + v x * Δ (χ n) x| ≤
          2 * (K * E * Ck 1) + K * E * (2 * Ck 2) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        exact add_le_add (mul_le_mul_of_nonneg_left a1 zero_le_two)
          (mul_le_mul k1 (g2 n x) (abs_nonneg _) hKE)
      rw [Real.norm_eq_abs]
      calc |T n x| ≤ |w x * (2 * ⟪∇ v x, ∇ (χ n) x⟫ + v x * Δ (χ n) x)| +
            |η * w x * v x * ⟪b x, ∇ (χ n) x⟫| := abs_sub _ _
        _ = |w x| * |2 * ⟪∇ v x, ∇ (χ n) x⟫ + v x * Δ (χ n) x| +
            η * |w x| * |v x| * |⟪b x, ∇ (χ n) x⟫| := by
            simp only [abs_mul, abs_of_nonneg hη]
        _ ≤ (B * Real.exp (κ * ‖x - z‖)) * (2 * (K * E * Ck 1) + K * E * (2 * Ck 2)) +
            η * (B * Real.exp (κ * ‖x - z‖)) * (K * E) * Ck 1 :=
            add_le_add (mul_le_mul hx a3 (abs_nonneg _) hBe) (mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left hx hη) k1 (abs_nonneg _) (mul_nonneg hη hBe)) a2
              (abs_nonneg _) (mul_nonneg (mul_nonneg hη hBe) hKE))
        _ = D * (Real.exp (κ * ‖x - z‖) * E) := by rw [hD]; ring
        _ = _ := by rw [hE, exp_mul]
    · refine tendsto_const_nhds.congr' ((near x).mono fun n hn => ?_)
      simp only [hT, hn.2.1, hn.2.2]
      simp
  have L2 : Tendsto (fun n => ∫ x, (r ^ 2)⁻¹ * f x * (χ n x * w x)) atTop
      (𝓝 (∫ x, (r ^ 2)⁻¹ * f x * w x)) := by
    have hfw : Integrable fun x => (r ^ 2)⁻¹ * f x * w x := by
      simpa only [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
        (hf.contDiff.continuous.const_mul (r ^ 2)⁻¹) hf.compact.mul_left
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(r ^ 2)⁻¹ * f x * w x‖) (fun n => ?_) hfw.norm (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · exact (hf.contDiff.continuous.const_mul (r ^ 2)⁻¹).aestronglyMeasurable.mul
        ((χ1 n).contDiff.continuous.aestronglyMeasurable.mul hwm)
    · rw [norm_mul, norm_mul (_ * _) (w x), norm_mul (χ n x)]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
      rw [Real.norm_of_nonneg (χ2 n x).1]
      exact (χ2 n x).2
    · refine tendsto_const_nhds.congr' ((near x).mono fun n hn => ?_)
      simp only [hn.1, one_mul]
  have h0 := tendsto_nhds_unique (L2.congr pair) L1
  rw [integral_zero] at h0
  simp only [mul_assoc] at h0
  rw [integral_const_mul] at h0
  simpa only [smul_eq_mul] using (mul_eq_zero.1 h0).resolve_left (by positivity)

end Res

/-- `u.model.energy`, `u.model.res.one`. -/
theorem Resolvent.Unique.proof : Resolvent.Unique.Stmt := by
  intro A
  obtain ⟨c₁, hc₁, h1⟩ := Res.exists_unique_drift A
  obtain ⟨c₂, hc₂, h2⟩ := Res.exists_unique_adjoint A
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun η r b hη hr hA hb hb1 u p z B hu huB h => ?_⟩
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := huB.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  have mono : ∀ c, min c₁ c₂ ≤ c → ∀ᵐ x, |u x| ≤ B * Real.exp (c * ‖x - z‖ / r) := fun c hc =>
    huB.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) hr.le)) hB)
  rcases h with h | h
  · exact h1 η r b hη hr hA hb hb1 u p z B hu (mono _ (min_le_left _ _)) h
  · exact h2 η r b hη hr hA hb hb1 u p z B hu (mono _ (min_le_right _ _)) h

end PlanarDrift
