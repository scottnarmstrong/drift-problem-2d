module

public import PlanarDrift.Proofs.Elliptic.CoeffMono
public import PlanarDrift.Proofs.Good.Exit.GaugeProduct

/-! Targets `Good.GaugePrimal` and `Good.GaugeAdjoint`: the identities (6.1), §6.1,
§6.4, §8.3, for weak solutions. Both are local, so they are proved in squares whose closure lies
in the open set. In such a square all functions are square integrable, and the residual is bounded.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

variable {U : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}

/-- Integrable in the squares whose closure lies in `U`. -/
@[expose] def LocInt {E : Type*} [NormedAddCommGroup E] (U : Set Plane) (A : Plane → E) : Prop :=
  ∀ z l, closure (openSquare z l) ⊆ U → IntegrableOn A (openSquare z l)

theorem LocInt.of_memLp {E : Type*} [NormedAddCommGroup E] {A : Plane → E}
    (h : ∀ z l, closure (openSquare z l) ⊆ U → MemLp A 2 (volume.restrict (openSquare z l))) :
    LocInt U A := fun z l hz =>
  have := isFiniteMeasure_openSquare z l
  (h z l hz).integrable (by norm_num)

theorem drift_form_iff (hU : IsOpen U) {A : Plane → Plane} {a f φ : Plane → ℝ} (hA : LocInt U A)
    (ha : LocInt U a) (hf : LocInt U f) (hφ : IsTest U φ) :
    ∫ x in U, (⟪A x, ∇ φ x⟫ + a x * φ x) = ∫ x in U, f x * φ x ↔
      ∫ x in U, (⟪A x, ∇ φ x⟫ + (a x - f x) * φ x) = 0 := by
  have i1 := (weak_local hU hA ha).1 φ hφ
  have i2 := (weak_local hU (A := fun _ => 0) (fun _ _ _ => integrableOn_zero) hf).1 φ hφ
  simp only [inner_zero_left, zero_add] at i2
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.congr_left (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only
  ring

theorem weakSol_form_iff (hU : IsOpen U) {F g : Plane → Plane} {q φ : Plane → ℝ}
    (hF : LocInt U F) (hg : LocInt U g) (hq : LocInt U q) (hφ : IsTest U φ) :
    ∫ x in U, ⟪F x, ∇ φ x⟫ = ∫ x in U, (q x * φ x - ⟪g x, ∇ φ x⟫) ↔
      ∫ x in U, (⟪F x + g x, ∇ φ x⟫ + -q x * φ x) = 0 := by
  have i1 := (weak_local hU (a := fun _ => 0) hF (fun _ _ _ => integrableOn_zero)).1 φ hφ
  have i2 := (weak_local hU (A := fun x => -g x) (fun z l hz => (hg z l hz).neg) hq).1 φ hφ
  simp only [zero_mul, add_zero] at i1
  have e2 : (fun x => ⟪-g x, ∇ φ x⟫ + q x * φ x) = fun x => q x * φ x - ⟪g x, ∇ φ x⟫ := by
    funext x
    rw [inner_neg_left]
    ring
  rw [e2] at i2
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.congr_left (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [inner_add_left]
  ring

/-- The equation in `U` in the squares of `U`. -/
theorem forall_test_iff (hU : IsOpen U) {A A' : Plane → Plane} {a a' : Plane → ℝ}
    (hA : LocInt U A) (ha : LocInt U a) (hA' : LocInt U A') (ha' : LocInt U a')
    (h : ∀ z l, closure (openSquare z l) ⊆ U →
      ((∀ φ, IsTest (openSquare z l) φ →
          ∫ x in openSquare z l, (⟪A x, ∇ φ x⟫ + a x * φ x) = 0) ↔
        ∀ φ, IsTest (openSquare z l) φ →
          ∫ x in openSquare z l, (⟪A' x, ∇ φ x⟫ + a' x * φ x) = 0)) :
    (∀ φ, IsTest U φ → ∫ x in U, (⟪A x, ∇ φ x⟫ + a x * φ x) = 0) ↔
      ∀ φ, IsTest U φ → ∫ x in U, (⟪A' x, ∇ φ x⟫ + a' x * φ x) = 0 := by
  rw [(weak_local hU hA ha).2, (weak_local hU hA' ha').2]
  exact forall₂_congr fun z l => forall_congr' (h z l)

/-- The residual is bounded in a square whose closure lies in `U`. -/
theorem memLp_residual_square (h : IsLocalGauge U r β ρ k e) {z : Plane} {l : ℝ}
    (hz : closure (openSquare z l) ⊆ U) : MemLp e ∞ (volume.restrict (openSquare z l)) := by
  obtain ⟨K, hK⟩ := (isBounded_openSquare z l).isCompact_closure.exists_bound_of_continuousOn
    (h.contDiffOn.continuousOn.mono hz)
  have hQ := (isOpen_openSquare z l).measurableSet
  exact memLp_top_of_bound
    ((h.contDiffOn.continuousOn.mono (subset_closure.trans hz)).aestronglyMeasurable hQ) K
    ((ae_restrict_mem hQ).mono fun x hx => hK x (subset_closure hx))

theorem memLp_inner_top {V : Set Plane} {e p : Plane → Plane}
    (he : MemLp e ∞ (volume.restrict V)) (hp : MemLp p 2 (volume.restrict V)) :
    MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict V) := by
  have h1 : MemLp (fun x => ‖e x‖ * ‖p x‖) 2 (volume.restrict V) :=
    he.norm.fun_mul (r := 2) hp.norm
  exact h1.mono' (he.aestronglyMeasurable.inner hp.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (𝕜 := ℝ) _ _)

/-! ### The first identity -/

/-- The equation `𝓛u = f`, tested with `ρψ`, is the gauged equation, tested with `ψ`. -/
theorem primal_identity {V : Set Plane} (hV : IsOpen V) (hc : IsCoeff V ρ k)
    {Dρ Dk : Plane → Plane} (hk : IsH1 V k Dk)
    (hcur : ∀ᵐ x ∂volume.restrict V, ρ x • β x = e x - Dρ x - rot (Dk x))
    (he : MemLp e ∞ (volume.restrict V)) {u f ψ : Plane → ℝ} {p s : Plane → Plane}
    (hu : IsH1 V u p) (hf : MemLp f 2 (volume.restrict V)) (hψ : IsH10 V ψ s) {K : ℝ}
    (hK : ∀ᵐ x ∂volume.restrict V, |ψ x| ≤ K) :
    ∫ x in V, (⟪p x, ρ x • s x + ψ x • Dρ x⟫ + (⟪β x, p x⟫ - f x) * (ρ x * ψ x)) =
      ∫ x in V, (⟪flux ρ k p x, s x⟫ + (⟪e x, p x⟫ - ρ x * f x) * ψ x) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have mψ : MemLp ψ ∞ (volume.restrict V) := memLp_top_of_bound hψ.memLp.aestronglyMeasurable K hK
  have hkψ := h10Mul V hV ψ k s Dk M hψ hk (hb.mono fun x hx => hx.2.2)
    (mψ.smul (r := 2) hk.gradMemLp)
  have hsk := IsH10.integral_inner_rot hu hkψ
  have i1 : Integrable (fun x => ⟪rot (p x), ψ x • Dk x + k x • s x⟫) (volume.restrict V) :=
    integrable_inner (memLp_rot hu.gradMemLp) hkψ.gradMemLp
  have m1 : MemLp (fun x => ⟪e x, p x⟫ - ρ x * f x) 2 (volume.restrict V) :=
    (memLp_inner_top he hu.gradMemLp).sub ((memLp_rho hc).fun_mul (r := 2) hf)
  have i2 : Integrable (fun x => ⟪flux ρ k p x, s x⟫ + (⟪e x, p x⟫ - ρ x * f x) * ψ x)
      (volume.restrict V) :=
    (integrable_inner (hc.memLp_flux hu.gradMemLp) hψ.gradMemLp).add (m1.integrable_mul hψ.memLp)
  rw [← add_zero (∫ x in V, (⟪flux ρ k p x, s x⟫ + _)), ← hsk, ← integral_add i2 i1]
  refine integral_congr_ae (hcur.mono fun x hx => ?_)
  have h1 : ⟪ρ x • β x, p x⟫ = ⟪e x - Dρ x - rot (Dk x), p x⟫ := by rw [hx]
  simp only [inner_sub_left, real_inner_smul_left, inner_rot_comm (Dk x)] at h1
  simp only [flux, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (Dρ x) (p x)]
  linear_combination ψ x * h1

/-! ### The second identity -/

/-- `∫ J∇(uv)·∇φ = 0` for two functions in `H¹(V)` and a test function; the gradient of the product
is only integrable. -/
theorem integral_rot_mul_test {V : Set Plane} (hV : IsOpen V) {u v φ : Plane → ℝ}
    {p q : Plane → Plane} (hu : IsH1 V u p) (hv : IsH1 V v q) (hφ : IsTest V φ) :
    ∫ x in V, ⟪rot (u x • q x + v x • p x), ∇ φ x⟫ = 0 := by
  have t := fun i : Fin 2 => hφ.fderiv_apply (EuclideanSpace.single i (1 : ℝ))
  have key := (h1Mul V hV u v p q hu hv).1
  have k0 := key _ (t 1) 0
  have k1 := key _ (t 0) 1
  have hi : ∀ i j : Fin 2, Integrable (fun x => (u x * q x i + v x * p x i) *
      fderiv ℝ φ x (EuclideanSpace.single j 1)) (volume.restrict V) := fun i j => by
    have a1 : Integrable (fun x => u x * q x i + v x * p x i) (volume.restrict V) :=
      (hu.memLp.integrable_mul (memLp_apply hv.gradMemLp i)).add
        (hv.memLp.integrable_mul (memLp_apply hu.gradMemLp i))
    obtain ⟨C, hC⟩ := (t j).compact.exists_bound_of_continuous (t j).continuous
    exact a1.mul_bdd (t j).continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have e : ∫ x in V, ⟪rot (u x • q x + v x • p x), ∇ φ x⟫ =
      (∫ x in V, (u x * q x 0 + v x * p x 0) * fderiv ℝ φ x (EuclideanSpace.single 1 1)) -
        ∫ x in V, (u x * q x 1 + v x * p x 1) * fderiv ℝ φ x (EuclideanSpace.single 0 1) := by
    rw [← integral_sub (hi 0 1) (hi 1 0)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply]
  simp only [hφ.fderiv_fderiv_comm _ (EuclideanSpace.single 0 (1 : ℝ))] at k1
  rw [e, ← neg_injective.eq_iff, neg_sub, neg_zero]
  linarith

/-- The gradient of a product of two functions in `H¹(V)` which is itself in `H¹(V)`. -/
theorem grad_mul_ae {V : Set Plane} (hV : IsOpen V) {u v w : Plane → ℝ} {p q P : Plane → Plane}
    (hu : IsH1 V u p) (hv : IsH1 V v q) (hw : IsH1 V w P)
    (h : ∀ᵐ x ∂volume.restrict V, w x = u x * v x) :
    ∀ᵐ x ∂volume.restrict V, P x = u x • q x + v x • p x := by
  have H : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict V, P x i = u x * q x i + v x * p x i := by
    intro i
    have a1 : LocallyIntegrable (fun x => P x i) (volume.restrict V) :=
      (memLp_apply hw.gradMemLp i).locallyIntegrable one_le_two
    have a2 : Integrable (fun x => u x * q x i + v x * p x i) (volume.restrict V) :=
      (hu.memLp.integrable_mul (memLp_apply hv.gradMemLp i)).add
        (hv.memLp.integrable_mul (memLp_apply hu.gradMemLp i))
    have h0 := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict (a1.sub a2.locallyIntegrable))
      fun g hg hgc hgs => by
        have hgt : IsTest V g := ⟨hg, hgc, hgs⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun x hx => by
          rw [hgt.eq_zero_of_notMem hx, zero_smul]]
        obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hgt.continuous
        have b1 : Integrable (fun x => P x i * g x) (volume.restrict V) :=
          (memLp_apply hw.gradMemLp i).integrable_mul (hgt.memLp 2 _)
        have b2 := a2.mul_bdd (g := g) hgt.continuous.aestronglyMeasurable
          (Eventually.of_forall hC)
        have e1 : ∫ x in V, w x * fderiv ℝ g x (EuclideanSpace.single i 1) =
            ∫ x in V, u x * v x * fderiv ℝ g x (EuclideanSpace.single i 1) :=
          integral_congr_ae (h.mono fun x hx => by simp only [hx])
        have e2 : ∫ x in V, P x i * g x = ∫ x in V, (u x * q x i + v x * p x i) * g x := by
          have := (hw.weakGrad g hgt i).symm.trans
            (e1.trans ((h1Mul V hV u v p q hu hv).1 g hgt i))
          exact neg_injective this
        calc _ = ∫ x in V, (P x i * g x - (u x * q x i + v x * p x i) * g x) := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              simp only [smul_eq_mul, Pi.sub_apply]
              ring
          _ = 0 := by rw [integral_sub b1 b2, e2, sub_self]
    filter_upwards [(ae_restrict_iff' hV.measurableSet).2 h0] with x hx
    exact sub_eq_zero.1 hx
  filter_upwards [H 0, H 1] with x h0 h1
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · exact h0
  · exact h1

end GoodExit

open GoodExit Spaces DirichletAux in
/-- (6.1), the first identity, for weak solutions, §6.1. -/
theorem Good.GaugePrimal.proof : Good.GaugePrimal.Stmt := by
  intro U η b ρ k e r hU hb hb1 hr h u f p hu hf
  have hβ : ∀ V, AEStronglyMeasurable (fun y => η • b y) (volume.restrict V) := fun V =>
    (hb.const_smul η).aestronglyMeasurable
  have hB : ∀ x, ‖η • b x‖ ≤ |η| := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb1 x)
  obtain ⟨Dρ, Dk, hρ, hk, hcur⟩ := h.current
  have hsub : ∀ {z l}, closure (openSquare z l) ⊆ U → openSquare z l ⊆ U := fun hz =>
    subset_closure.trans hz
  have hfQ : ∀ z l, closure (openSquare z l) ⊆ U →
      MemLp f 2 (volume.restrict (openSquare z l)) := fun z l hz =>
    hf.mono_measure (Measure.restrict_mono (hsub hz) le_rfl)
  have hβT : ∀ V, MemLp (fun y => η • b y) ∞ (volume.restrict V) := fun V =>
    memLp_top_of_bound (hβ V) _ (Eventually.of_forall hB)
  -- integrability in squares
  have a1 : LocInt U p := .of_memLp fun z l hz => (hu z l hz).gradMemLp
  have m2 : ∀ z l, closure (openSquare z l) ⊆ U →
      MemLp (fun x => η * ⟪b x, p x⟫ + 0 * u x) 2 (volume.restrict (openSquare z l)) :=
    fun z l hz => by
      simpa only [real_inner_smul_left, zero_mul, add_zero] using
        memLp_inner_top (hβT _) (hu z l hz).gradMemLp
  have a2 : LocInt U fun x => η * ⟪b x, p x⟫ + 0 * u x := .of_memLp m2
  have a3 : LocInt U f := .of_memLp hfQ
  have a4 : LocInt U (flux ρ k p) := .of_memLp fun z l hz =>
    (h.isCoeff.mono (hsub hz)).memLp_flux (hu z l hz).gradMemLp
  have m5 : ∀ z l, closure (openSquare z l) ⊆ U →
      MemLp (fun x => ρ x * f x - ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) :=
    fun z l hz => ((memLp_rho (h.isCoeff.mono (hsub hz))).fun_mul (r := 2) (hfQ z l hz)).sub
      (memLp_inner_top (memLp_residual_square h hz) (hu z l hz).gradMemLp)
  have a5 : LocInt U fun x => ρ x * f x - ⟪e x, p x⟫ := .of_memLp m5
  have a6 : LocInt U (fun _ => (0 : Plane)) := fun _ _ _ => integrableOn_zero
  have c1 : IsWeakDriftSol U η b 0 f u p ↔ ∀ φ, IsTest U φ →
      ∫ x in U, (⟪p x, ∇ φ x⟫ + ((η * ⟪b x, p x⟫ + 0 * u x) - f x) * φ x) = 0 :=
    forall₂_congr fun φ hφ => drift_form_iff hU a1 a2 a3 hφ
  have c2 : IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) p ↔ ∀ φ, IsTest U φ →
      ∫ x in U, (⟪flux ρ k p x + 0, ∇ φ x⟫ + -(ρ x * f x - ⟪e x, p x⟫) * φ x) = 0 :=
    forall₂_congr fun φ hφ => weakSol_form_iff hU a4 a6 a5 hφ
  rw [c1, c2]
  refine forall_test_iff hU a1 (fun z l hz => (a2 z l hz).sub (a3 z l hz))
    (fun z l hz => (a4 z l hz).add (a6 z l hz)) (fun z l hz => (a5 z l hz).neg) fun z l hz => ?_
  -- in a square
  have hQ := isOpen_openSquare z l
  have hρQ := hρ.mono hQ (hsub hz)
  have hcQ := h.isCoeff.mono (hsub hz)
  obtain ⟨M, hM, hbd⟩ := hcQ.bounds
  have hpos : ∀ᵐ x ∂volume.restrict (openSquare z l), ρ x ≠ 0 :=
    hbd.mono fun x hx => ((inv_pos.2 hM).trans_le hx.1).ne'
  have id := fun (ψ : Plane → ℝ) (s : Plane → Plane) (K : ℝ)
      (hψ : IsH10 (openSquare z l) ψ s) hK =>
    primal_identity (β := fun y => η • b y) (e := e) hQ hcQ (hk.mono hQ (hsub hz))
      (ae_restrict_of_ae_restrict_of_subset (hsub hz) hcur) (memLp_residual_square h hz)
      (hu z l hz) (hfQ z l hz) (K := K) hψ hK
  have bdt : ∀ φ, IsTest (openSquare z l) φ → ∃ K, ∀ x, |φ x| ≤ K := fun φ hφ =>
    hφ.compact.exists_bound_of_continuous hφ.continuous
  constructor
  · intro H φ hφ
    obtain ⟨K, hK⟩ := bdt φ hφ
    have hw : IsH10 (openSquare z l) (fun x => ρ x * φ x) (fun x => ρ x • ∇ φ x + φ x • Dρ x) :=
      (IsH1.mul_cutoff hQ hρQ hφ).congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        (Eventually.of_forall fun x => add_comm _ _)
    have h1 := eq_of_isTest (hu z l hz).gradMemLp (MemLp.zero (ε := Plane))
      ((m2 z l hz).sub (hfQ z l hz)) (MemLp.zero (ε := ℝ)) (fun φ hφ => by simpa using H φ hφ) hw
    have h2 := id φ (∇ φ) K hφ.isH10 (Eventually.of_forall hK)
    simp only [real_inner_smul_left] at h2
    simp only [zero_mul, add_zero, Pi.sub_apply, Pi.zero_apply, inner_zero_left, sub_self,
      integral_zero] at h1
    rw [h1] at h2
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_zero]
    ring
  · intro H φ hφ
    obtain ⟨K, hK⟩ := bdt φ hφ
    have m0 : MemLp (fun x => φ x • Dρ x) 2 (volume.restrict (openSquare z l)) :=
      (hφ.memLp ∞ _).smul (r := 2) hρQ.gradMemLp
    have hψ := (h1Div _ hQ φ ρ (∇ φ) Dρ M⁻¹ (inv_pos.2 hM) hρQ (hbd.mono fun x hx => hx.1)
      m0).2 hφ.isH10
    have hψK : ∀ᵐ x ∂volume.restrict (openSquare z l), |φ x / ρ x| ≤ K * M := by
      filter_upwards [hbd] with x hx
      have h0 : 0 < ρ x := (inv_pos.2 hM).trans_le hx.1
      rw [abs_div, abs_of_pos h0, div_eq_mul_inv]
      exact mul_le_mul (hK x) (inv_le_of_inv_le₀ hM hx.1) (inv_pos.2 h0).le
        ((abs_nonneg _).trans (hK x))
    have h1 := eq_of_isTest (hcQ.memLp_flux (hu z l hz).gradMemLp) (MemLp.zero (ε := Plane))
      (m5 z l hz).neg (MemLp.zero (ε := ℝ)) (fun φ hφ => by simpa using H φ hφ) hψ
    have h2 := id _ _ (K * M) hψ hψK
    simp only [Pi.neg_apply, Pi.zero_apply, inner_zero_left, sub_self, zero_mul,
      integral_zero, neg_sub] at h1
    rw [h1] at h2
    refine Eq.trans ?_ h2
    refine integral_congr_ae (hpos.mono fun x hx => ?_)
    have e1 : ρ x * (φ x / ρ x) = φ x := by field_simp
    have e2 : ρ x • ((ρ x)⁻¹ • ∇ φ x - (φ x / ρ x ^ 2) • Dρ x) + (φ x / ρ x) • Dρ x = ∇ φ x := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx, one_smul]
      have : ρ x * (φ x / ρ x ^ 2) = φ x / ρ x := by field_simp
      rw [this, sub_add_cancel]
    simp only [e1, e2, real_inner_smul_left, zero_mul, add_zero]

open GoodExit Spaces DirichletAux in
/-- (6.1), the second identity, for weak solutions with a mass, §6.1, §8.3. -/
theorem Good.GaugeAdjoint.proof : Good.GaugeAdjoint.Stmt := by
  intro U η b ρ k e r hU hb hb1 hr h θ w ζ f P p hw hζ hwζ hf
  have hβ : ∀ V, MemLp (fun y => η • b y) ∞ (volume.restrict V) := fun V =>
    memLp_top_of_bound (hb.const_smul η).aestronglyMeasurable |η| (Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb1 x))
  obtain ⟨Dρ, Dk, hρ, hk, hcur⟩ := h.current
  have hsub : ∀ {z l}, closure (openSquare z l) ⊆ U → openSquare z l ⊆ U := fun hz =>
    subset_closure.trans hz
  -- integrability in squares
  have a1 : LocInt U fun x => P x + (η * w x) • b x := .of_memLp fun z l hz => by
    have h1 : MemLp (fun x => w x • (η • b x)) 2 (volume.restrict (openSquare z l)) :=
      (hw z l hz).memLp.smul (r := 2) (hβ _)
    refine (hw z l hz).gradMemLp.add (h1.congr_norm ?_ (Eventually.of_forall fun x => ?_))
    · exact ((hw z l hz).memLp.aestronglyMeasurable.const_mul η).smul hb.aestronglyMeasurable
    · rw [smul_smul, mul_comm]
  have a2 : LocInt U fun x => θ * w x := .of_memLp fun z l hz => (hw z l hz).memLp.const_mul θ
  have a3 : LocInt U f := .of_memLp fun z l hz =>
    hf.mono_measure (Measure.restrict_mono (hsub hz) le_rfl)
  have a4 : LocInt U (flux ρ (-k) p) := .of_memLp fun z l hz => by
    have hc := h.isCoeff.mono (hsub hz)
    exact ((memLp_rho hc).smul (r := 2) (hζ z l hz).gradMemLp).sub
      ((memLp_k hc).neg.smul (r := 2) (memLp_rot (hζ z l hz).gradMemLp))
  have a5 : LocInt U fun x => ζ x • e x + (0 : Plane → Plane) x := .of_memLp fun z l hz => by
    simp only [Pi.zero_apply, add_zero]
    exact (hζ z l hz).memLp.smul (r := 2) (memLp_residual_square h hz)
  have a6 : LocInt U fun x => f x - θ * (ρ x * ζ x) := fun z l hz =>
    (a3 z l hz).sub ((LocInt.of_memLp (U := U) fun z l hz =>
      ((memLp_rho (h.isCoeff.mono (hsub hz))).fun_mul (r := 2) (hζ z l hz).memLp).const_mul θ) z l
        hz)
  have c1 : IsWeakAdjointSol U η b θ f w P ↔ ∀ φ, IsTest U φ →
      ∫ x in U, (⟪P x + (η * w x) • b x, ∇ φ x⟫ + (θ * w x - f x) * φ x) = 0 :=
    forall₂_congr fun φ hφ => drift_form_iff hU a1 a2 a3 hφ
  have c2 : IsQuotientSol U ρ k e θ 0 f ζ p ↔ ∀ φ, IsTest U φ →
      ∫ x in U, (⟪flux ρ (-k) p x + (ζ x • e x + (0 : Plane → Plane) x), ∇ φ x⟫ +
        -(f x - θ * (ρ x * ζ x)) * φ x) = 0 :=
    forall₂_congr fun φ hφ => weakSol_form_iff hU a4 a5 a6 hφ
  rw [c1, c2]
  refine forall_test_iff hU a1 (fun z l hz => (a2 z l hz).sub (a3 z l hz))
    (fun z l hz => (a4 z l hz).add (a5 z l hz)) (fun z l hz => (a6 z l hz).neg) fun z l hz =>
      forall₂_congr fun φ hφ => ?_
  -- in a square, for one test function
  have hQ := isOpen_openSquare z l
  have hkQ := hk.mono hQ (hsub hz)
  have hwQ := ae_restrict_of_ae_restrict_of_subset (hsub hz) hwζ
  have hgrad := grad_mul_ae hQ (hρ.mono hQ (hsub hz)) (hζ z l hz) (hw z l hz) hwQ
  have hsk := integral_rot_mul_test hQ hkQ (hζ z l hz) hφ
  have i1 : Integrable (fun x => ⟪rot (k x • p x + ζ x • Dk x), ∇ φ x⟫)
      (volume.restrict (openSquare z l)) := by
    have b1 : Integrable (fun x => k x • p x + ζ x • Dk x) (volume.restrict (openSquare z l)) := by
      have := isFiniteMeasure_openSquare z l
      have b2 : MemLp (fun x => k x • p x) 2 (volume.restrict (openSquare z l)) :=
        (memLp_k (h.isCoeff.mono (hsub hz))).smul (r := 2) (hζ z l hz).gradMemLp
      exact (b2.integrable (by norm_num)).add
        (memLp_one_iff_integrable.1 ((hζ z l hz).memLp.smul (r := 1) hkQ.gradMemLp))
    have b3 := integrable_test (a := fun _ => 0) (rotL.integrable_comp b1) (integrable_zero _ _ _)
      hφ
    simpa only [zero_mul, add_zero, rotL_apply] using b3
  have i2 : Integrable (fun x => ⟪P x + (η * w x) • b x, ∇ φ x⟫ + (θ * w x - f x) * φ x)
      (volume.restrict (openSquare z l)) :=
    integrable_test ((a1 z l hz)) ((a2 z l hz).sub (a3 z l hz)) hφ
  have e1 : ∫ x in openSquare z l, (⟪flux ρ (-k) p x + (ζ x • e x + (0 : Plane → Plane) x), ∇ φ x⟫ +
        -(f x - θ * (ρ x * ζ x)) * φ x) =
      ∫ x in openSquare z l, ((⟪P x + (η * w x) • b x, ∇ φ x⟫ + (θ * w x - f x) * φ x) +
        ⟪rot (k x • p x + ζ x • Dk x), ∇ φ x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [hwQ, hgrad, ae_restrict_of_ae_restrict_of_subset (hsub hz) hcur]
      with x h1 h2 h3
    have h4 : ⟪ρ x • η • b x, ∇ φ x⟫ = ⟪e x - Dρ x - rot (Dk x), ∇ φ x⟫ := by rw [h3]
    simp only [inner_sub_left, real_inner_smul_left] at h4
    simp only [h1, h2, flux, rot_add, rot_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left, Pi.neg_apply, Pi.zero_apply, inner_zero_left]
    linear_combination -ζ x * h4
  rw [e1, integral_add i2 i1, hsk, add_zero]

end PlanarDrift
