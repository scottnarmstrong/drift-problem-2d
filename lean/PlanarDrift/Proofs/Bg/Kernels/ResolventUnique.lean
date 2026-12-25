module

public import PlanarDrift.Statements.Bg.Resolvents
public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay

/-! `Bg.ResolventUnique` and `Bg.ResolventUniqueField` (§11.1), both by duality: the equation
of the adjoint operator is solved for a test function on the right side by convolutions with the
kernels, the solution decays faster than the given function grows, and it is approximated by test
functions. No mollification of the given function is needed. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-- The convolution solves the equation of the resolvent. -/
theorem kconv_equation {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) {f : Plane → ℝ}
    (hf : UDecay c fun _ : Unit => f) (x : Plane) :
    θ * kconv θ f x - lap (kconv θ f) x = f x := by
  have b := hf.bddSmooth hc ()
  have b1 (i : Fin 2) := (hf.pd i).bddSmooth hc ()
  have b2 (i : Fin 2) := ((hf.pd i).pd i).bddSmooth hc ()
  have e (i : Fin 2) : pd i (pd i (kconv θ f)) x = kconv θ (pd i (pd i f)) x := by
    rw [funext (pd_kconv hθ b i), pd_kconv hθ (b1 i)]
  have key := kconv_apply hθ b x
  have e2 : kconv θ (fun y => θ * f y - lap f y) x =
      θ * kconv θ f x - (kconv θ (pd 0 (pd 0 f)) x + kconv θ (pd 1 (pd 1 f)) x) := by
    unfold kconv
    rw [← integral_const_mul, ← integral_add (integrable_kconv hθ (b2 0) x)
      (integrable_kconv hθ (b2 1) x)]
    refine Eq.trans ?_ (integral_sub ((integrable_kconv hθ b x).const_mul θ)
      ((integrable_kconv hθ (b2 0) x).add (integrable_kconv hθ (b2 1) x)))
    congr 1; ext z; simp only [lap]; ring
  rw [← key, e2, ← e, ← e]
  rfl

theorem lap_kconv_eq {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) {f : Plane → ℝ}
    (hf : UDecay c fun _ : Unit => f) (x : Plane) :
    lap (kconv θ f) x = θ * kconv θ f x - f x := by
  linarith [kconv_equation hθ hc hf x]

/-! ### Fields -/

/-- The field with the given components. -/
noncomputable def mkField (a b : Plane → ℝ) (x : Plane) : Plane := WithLp.toLp 2 ![a x, b x]

theorem contDiff_mkField {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) : ContDiff ℝ (⊤ : ℕ∞) (mkField a b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [mkField] using ha
  · simpa [mkField] using hb

theorem hasCompactSupport_mkField {a b : Plane → ℝ} (ha : HasCompactSupport a)
    (hb : HasCompactSupport b) : HasCompactSupport (mkField a b) := by
  refine HasCompactSupport.intro (ha.isCompact.union hb.isCompact) fun x hx => ?_
  have h1 : a x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl h)
  have h2 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)
  ext i
  fin_cases i <;> simp [mkField, h1, h2]

/-- The operator of §11.1 in components. -/
theorem inner_operator {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (σ : ℝ) (w x : Plane) :
    ⟪w, mkField a b x - Δ (mkField a b) x - (σ - 1) • ∇ (divergence (mkField a b)) x⟫ =
      w 0 * (a x - lap a x - (σ - 1) * pd 0 (fun y => pd 0 a y + pd 1 b y) x) +
      w 1 * (b x - lap b x - (σ - 1) * pd 1 (fun y => pd 0 a y + pd 1 b y) x) := by
  have hF := contDiff_mkField ha hb
  have p (i : Fin 2) : ContDiffAt ℝ 2 (mkField a b) x :=
    (hF.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)).contDiffAt
  have c0 : (fun y => mkField a b y 0) = a := by funext y; simp [mkField]
  have c1 : (fun y => mkField a b y 1) = b := by funext y; simp [mkField]
  have hL (i : Fin 2) : Δ (mkField a b) x i = Δ (fun y => mkField a b y i) x :=
    ((p i).laplacian_CLM_comp_left (l := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ))).symm
  have hd (i : Fin 2) (y v : Plane) :
      fderiv ℝ (mkField a b) y v i = fderiv ℝ (fun y => mkField a b y i) y v := by
    have h := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h).symm
  have hdiv : divergence (mkField a b) = fun y => pd 0 a y + pd 1 b y := by
    funext y
    unfold divergence pd
    rw [hd, hd, c0, c1]
  rw [hdiv, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, hL, laplacian_eq_lap ha, laplacian_eq_lap hb,
    Spaces.gradient_apply, smul_eq_mul, congrFun c0, congrFun c1]
  simp [pd, mul_comm]

/-- The solution of the adjoint equation for the operator of §11.1, with exponential decay. -/
theorem exists_field_solution {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) {f g : Plane → ℝ}
    (hf : UDecay (3 / 10) fun _ : Unit => f) (hg : UDecay (3 / 10) fun _ : Unit => g) :
    ∃ a b : Plane → ℝ, UDecay (3 / 10) (fun _ : Unit => a) ∧ UDecay (3 / 10) (fun _ : Unit => b) ∧
      (∀ x, a x - lap a x - (σ - 1) * pd 0 (fun y => pd 0 a y + pd 1 b y) x = f x) ∧
      ∀ x, b x - lap b x - (σ - 1) * pd 1 (fun y => pd 0 a y + pd 1 b y) x = g x := by
  have hσ : 0 < σ := by linarith
  have hθ : 0 < σ⁻¹ := by positivity
  have c0 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have hcθ : (3 / 10 : ℝ) < √σ⁻¹ / 2 := by
    have h3 : (1 / 2 : ℝ) ≤ σ⁻¹ := by
      rw [one_div]; exact inv_anti₀ hσ h2
    have : (3 / 5 : ℝ) < √σ⁻¹ := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have hc1 : (3 / 10 : ℝ) < √1 / 2 := by rw [Real.sqrt_one]; norm_num
  have dG : UDecay (3 / 10) fun _ : Unit => fun x => pd 0 f x + pd 1 g x := (hf.pd 0).add (hg.pd 1)
  set G := fun x => pd 0 f x + pd 1 g x with hG
  have dD0 : UDecay (3 / 10) fun _ : Unit => kconv σ⁻¹ G := dG.kconv hθ c0 hcθ
  have dD : UDecay (3 / 10) fun _ : Unit => fun x => σ⁻¹ * kconv σ⁻¹ G x := dD0.const_mul σ⁻¹
  set D := fun x => σ⁻¹ * kconv σ⁻¹ G x with hD
  have dA (i : Fin 2) : UDecay (3 / 10) fun _ : Unit => fun x => (σ - 1) * pd i D x :=
    (dD.pd i).const_mul (σ - 1)
  have da0 : UDecay (3 / 10) fun _ : Unit => fun x => f x + (σ - 1) * pd 0 D x := hf.add (dA 0)
  have db0 : UDecay (3 / 10) fun _ : Unit => fun x => g x + (σ - 1) * pd 1 D x := hg.add (dA 1)
  have da := da0.kconv one_pos c0 hc1
  have db := db0.kconv one_pos c0 hc1
  have lapD : ∀ x, σ * lap D x = D x - G x := by
    intro x
    have e : lap D x = σ⁻¹ * lap (kconv σ⁻¹ G) x := by
      have q (i : Fin 2) : pd i (pd i D) x = σ⁻¹ * pd i (pd i (kconv σ⁻¹ G)) x := by
        rw [show pd i D = fun y => σ⁻¹ * pd i (kconv σ⁻¹ G) y from
          funext fun y => pd_const_mul (dD0.contDiff ()) σ⁻¹ i y]
        exact pd_const_mul ((dD0.pd i).contDiff ()) σ⁻¹ i x
      simp only [lap, q]; ring
    rw [e, lap_kconv_eq hθ c0 dG]
    simp only [hD]
    field_simp
  have hdiv : ∀ x, pd 0 (kconv 1 fun x => f x + (σ - 1) * pd 0 D x) x +
      pd 1 (kconv 1 fun x => g x + (σ - 1) * pd 1 D x) x = D x := by
    intro x
    rw [pd_kconv one_pos (da0.bddSmooth c0 ()), pd_kconv one_pos (db0.bddSmooth c0 ()),
      ← kconv_add one_pos ((da0.pd 0).bddSmooth c0 ()) ((db0.pd 1).bddSmooth c0 ()),
      ← kconv_apply one_pos (dD.bddSmooth c0 ()) x]
    congr 1
    funext y
    rw [pd_add (hf.contDiff ()) ((dA 0).contDiff ()), pd_add (hg.contDiff ()) ((dA 1).contDiff ()),
      pd_const_mul ((dD.pd 0).contDiff ()), pd_const_mul ((dD.pd 1).contDiff ())]
    have h5 := lapD y
    simp only [lap, hG] at h5 ⊢
    linarith
  refine ⟨_, _, da, db, fun x => ?_, fun x => ?_⟩
  · rw [funext hdiv, lap_kconv_eq one_pos c0 da0]
    ring
  · rw [funext hdiv, lap_kconv_eq one_pos c0 db0]
    ring

end Kernels

open Kernels

theorem Bg.ResolventUnique.proof : Bg.ResolventUnique.Stmt := by
  intro σ B u hσ hm hu h
  have hθ : 0 < σ⁻¹ := by positivity
  have hs : 0 < √σ⁻¹ := by positivity
  have hu' : ∀ᵐ x, |u x| ≤ B * Real.exp (√σ⁻¹ / 4 * ‖x‖) := by
    refine hu.mono fun x hx => hx.trans_eq ?_
    rw [Real.sqrt_inv]; congr 2; field_simp
  have c0 : 0 ≤ 3 * √σ⁻¹ / 8 := by positivity
  have hc : 3 * √σ⁻¹ / 8 < √σ⁻¹ / 2 := by linarith
  refine ae_eq_zero_of_test hm hu' fun f hf hfc => ?_
  have df := uDecay_of_compact hf hfc (3 * √σ⁻¹ / 8)
  obtain ⟨φ, h1, h2, h3⟩ := exists_approx (df.kconv hθ c0 hc)
  have t := (tendsto_integral_mul (by linarith) hm hu' (h2.add (h2.lap.const_mul (-σ)))
    (h3.add (h3.lap.const_mul (-σ)))).2
  have e : ∀ k, ∫ x, u x * (φ k x + -σ * lap (φ k) x) = 0 := fun k => by
    rw [← h (φ k) ⟨h2.contDiff k, h1 k, subset_univ _⟩]
    simp_rw [laplacian_eq_lap (h2.contDiff k)]
    congr 1; ext x; ring
  simp_rw [e] at t
  have t' := tendsto_nhds_unique t tendsto_const_nhds
  have e2 : ∀ x, u x * (kconv σ⁻¹ f x + -σ * lap (kconv σ⁻¹ f) x) = σ * (u x * f x) := by
    intro x
    rw [lap_kconv_eq hθ c0 df]
    field_simp
    ring
  simp_rw [e2] at t'
  rw [integral_const_mul] at t'
  exact (mul_eq_zero.1 t').resolve_left hσ.ne'

theorem Bg.ResolventUniqueField.proof : Bg.ResolventUniqueField.Stmt := by
  intro σ B u h1 h2 hm hu h
  have hmi (i : Fin 2) : AEStronglyMeasurable (fun x => u x i) volume :=
    (by fun_prop : Continuous fun y : Plane => y i).comp_aestronglyMeasurable hm
  have hui (i : Fin 2) : ∀ᵐ x, |u x i| ≤ B * Real.exp (1 / 8 * ‖x‖) := hu.mono fun x hx =>
    ((PiLp.norm_apply_le (u x) i).trans hx).trans_eq (by congr 2; ring)
  have key : ∀ f g : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → (∫ x, u x 0 * f x) + ∫ x, u x 1 * g x = 0 := by
    intro f g hf hfc hg hgc
    obtain ⟨a, b, da, db, ea, eb⟩ := exists_field_solution h1 h2
      (uDecay_of_compact hf hfc (3 / 10)) (uDecay_of_compact hg hgc (3 / 10))
    obtain ⟨φ, p1, p2, p3⟩ := exists_approx da
    obtain ⟨ψ, q1, q2, q3⟩ := exists_approx db
    have dv := (p2.pd 0).add (q2.pd 1)
    have ev := (p3.pd 0).add (q3.pd 1)
    have t0 := tendsto_integral_mul (by norm_num) (hmi 0) (hui 0)
      ((p2.add (p2.lap.const_mul (-1))).add ((dv.pd 0).const_mul (-(σ - 1))))
      ((p3.add (p3.lap.const_mul (-1))).add ((ev.pd 0).const_mul (-(σ - 1))))
    have t1 := tendsto_integral_mul (by norm_num) (hmi 1) (hui 1)
      ((q2.add (q2.lap.const_mul (-1))).add ((dv.pd 1).const_mul (-(σ - 1))))
      ((q3.add (q3.lap.const_mul (-1))).add ((ev.pd 1).const_mul (-(σ - 1))))
    have t := t0.2.add t1.2
    have e : ∀ k, (∫ x, u x 0 * (φ k x + -1 * lap (φ k) x +
          -(σ - 1) * pd 0 (fun y => pd 0 (φ k) y + pd 1 (ψ k) y) x)) +
        ∫ x, u x 1 * (ψ k x + -1 * lap (ψ k) x +
          -(σ - 1) * pd 1 (fun y => pd 0 (φ k) y + pd 1 (ψ k) y) x) = 0 := fun k => by
      rw [← integral_add (t0.1 k) (t1.1 k), ← h (mkField (φ k) (ψ k))
        (contDiff_mkField (p2.contDiff k) (q2.contDiff k))
        (hasCompactSupport_mkField (p1 k) (q1 k))]
      congr 1; ext x
      rw [inner_operator (p2.contDiff k) (q2.contDiff k)]
      ring
    simp_rw [e] at t
    have t' := tendsto_nhds_unique t tendsto_const_nhds
    rw [← t']
    congr 2
    · ext x; rw [← ea]; ring
    · ext x; rw [← eb]; ring
  have z0 := ae_eq_zero_of_test (hmi 0) (hui 0) fun f hf hfc => by
    simpa using key f 0 hf hfc contDiff_const HasCompactSupport.zero
  have z1 := ae_eq_zero_of_test (hmi 1) (hui 1) fun f hf hfc => by
    simpa using key 0 f contDiff_const HasCompactSupport.zero hf hfc
  filter_upwards [z0, z1] with x h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

end PlanarDrift
