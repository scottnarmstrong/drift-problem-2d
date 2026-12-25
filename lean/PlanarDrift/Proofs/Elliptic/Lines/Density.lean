module

public import PlanarDrift.Statements.Elliptic.Equations
public import PlanarDrift.Proofs.Elliptic.Lines.Local
public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff

/-! Target `TK.Density`, (6.2), §6.1. The integration by parts for the divergence and
the curl of a field of class `C¹`, tested with functions in `H¹₀` of a square. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Lines

variable {U : Set Plane} {e : Plane → Plane}

lemma fderiv_component {x v : Plane} (h : DifferentiableAt ℝ e x) (i : Fin 2) :
    fderiv ℝ (fun y => e y i) x v = fderiv ℝ e x v i := by
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := e x)).comp x h.hasFDerivAt
  exact congrArg (fun L => L v) h1.fderiv

/-- The components of a field of class `C¹` are in `H¹` of the squares with closure in the set. -/
lemma isH1_component (hU : IsOpen U) (he : ContDiffOn ℝ 1 e U) {z : Plane} {l : ℝ}
    (hQ : closure (openSquare z l) ⊆ U) (i : Fin 2) :
    IsH1 (openSquare z l) (fun x => e x i) (∇ fun x => e x i) := by
  have hi : ContDiffOn ℝ 1 (fun x => e x i) U := (contDiffOn_piLp 2).1 he i
  have hg : ContinuousOn (∇ fun x => e x i) U :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
      (hi.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact Bg.H1OfContDiff.proof _ (Spaces.isOpen_openSquare z l) _
    (hi.mono (subset_closure.trans hQ)) ((L2Loc.of_continuousOn hi.continuousOn).square hQ)
    ((L2Loc.of_continuousOn hg).square hQ)

lemma isH10_integrable {V : Set Plane} {a b : Plane → ℝ} (ha : MemLp a 2 (volume.restrict V))
    (hb : MemLp b 2 (volume.restrict V)) : Integrable (fun x => a x * b x) (volume.restrict V) :=
  MemLp.integrable_mul (p := 2) (q := 2) ha hb

/-- Integration by parts for `∇·e` and `curl e` against a function `w ∈ H¹₀` of a square. -/
theorem integral_div_curl (hU : IsOpen U) (he : ContDiffOn ℝ 1 e U) {z : Plane} {l : ℝ}
    (hQ : closure (openSquare z l) ⊆ U) {w : Plane → ℝ} {r : Plane → Plane}
    (hw : IsH10 (openSquare z l) w r) :
    (Integrable (fun x => divergence e x * w x) (volume.restrict (openSquare z l)) ∧
      Integrable (fun x => curl e x * w x) (volume.restrict (openSquare z l))) ∧
    ∫ x in openSquare z l, divergence e x * w x = -∫ x in openSquare z l, ⟪e x, r x⟫ ∧
    ∫ x in openSquare z l, curl e x * w x = ∫ x in openSquare z l, ⟪rot (e x), r x⟫ := by
  have hO := Spaces.isOpen_openSquare z l
  have h := isH1_component hU he hQ
  have hp : ∀ i j : Fin 2, Integrable (fun x => (∇ fun y => e y i) x j * w x)
      (volume.restrict (openSquare z l)) := fun i j =>
    isH10_integrable (Spaces.memLp_apply (h i).gradMemLp j) hw.memLp
  have hr : ∀ i j : Fin 2, Integrable (fun x => e x i * r x j)
      (volume.restrict (openSquare z l)) := fun i j =>
    isH10_integrable (h i).memLp (Spaces.memLp_apply hw.gradMemLp j)
  have hb := fun i j => Bg.H1Parts.proof _ hO _ _ _ _ (h i) hw j
  have hd : ∀ x ∈ openSquare z l, ∀ i j : Fin 2, (∇ fun y => e y i) x j =
      fderiv ℝ e x (EuclideanSpace.single j 1) i := fun x hx i j => by
    have hx' := hQ (subset_closure hx)
    rw [Spaces.gradient_apply, fderiv_component
      ((he.contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)]
  have e1 : ∀ x ∈ openSquare z l, divergence e x * w x =
      (∇ fun y => e y 0) x 0 * w x + (∇ fun y => e y 1) x 1 * w x := fun x hx => by
    rw [hd x hx, hd x hx, divergence, add_mul]
  have e2 : ∀ x ∈ openSquare z l, curl e x * w x =
      (∇ fun y => e y 1) x 0 * w x - (∇ fun y => e y 0) x 1 * w x := fun x hx => by
    rw [hd x hx, hd x hx, curl, sub_mul]
  refine ⟨⟨((hp 0 0).add (hp 1 1)).congr ?_, ((hp 1 0).sub (hp 0 1)).congr ?_⟩, ?_, ?_⟩
  · exact (ae_restrict_mem hO.measurableSet).mono fun x hx => (e1 x hx).symm
  · exact (ae_restrict_mem hO.measurableSet).mono fun x hx => (e2 x hx).symm
  · rw [setIntegral_congr_fun hO.measurableSet e1, integral_add (hp 0 0) (hp 1 1)]
    have : ∀ x, ⟪e x, r x⟫ = e x 0 * r x 0 + e x 1 * r x 1 := fun x => by
      simp [PiLp.inner_apply, mul_comm]
    simp only [this]
    rw [integral_add (hr 0 0) (hr 1 1), hb 0 0, hb 1 1]
    ring
  · rw [setIntegral_congr_fun hO.measurableSet e2, integral_sub (hp 1 0) (hp 0 1)]
    simp only [Spaces.inner_rot]
    rw [integral_sub (hr 0 1) (hr 1 0), hb 0 1, hb 1 0]
    ring

lemma l2Loc_flux {ρ k : Plane → ℝ} (hc : IsCoeff U ρ k) {p : Plane → Plane} (hp : L2Loc U p) :
    L2Loc U (flux ρ k p) := fun K hK hKU => (hc.mono hKU).memLp_flux (hp K hK hKU)

lemma l2Loc_rho_mul {ρ k : Plane → ℝ} (hc : IsCoeff U ρ k) {v : Plane → ℝ} (hv : L2Loc U v) :
    L2Loc U fun x => ρ x * v x := by
  intro K hK hKU
  obtain ⟨M, hM, hb⟩ := (hc.mono hKU).bounds
  refine Norms.memLp_mul_of_bound (hc.mono hKU).aestronglyMeasurable_rho (M := M) ?_ (hv K hK hKU)
  filter_upwards [hb] with x hx
  exact abs_le.2 ⟨by linarith [inv_pos.2 hM, hx.1], hx.2.1⟩

lemma isLocalGauge_mono {V : Set Plane} {r : ℝ} {β : Plane → Plane} {ρ k : Plane → ℝ}
    (hV : IsOpen V) (hVU : V ⊆ U) (h : IsLocalGauge U r β ρ k e) : IsLocalGauge V r β ρ k e where
  isCoeff := h.isCoeff.mono hVU
  contDiffOn := h.contDiffOn.mono hVU
  divergence_eq := fun x hx => h.divergence_eq x (hVU hx)
  curl_eq := fun x hx => h.curl_eq x (hVU hx)
  current := by
    obtain ⟨p, q, hp, hq, h1⟩ := h.current
    exact ⟨p, q, hp.mono hV hVU, hq.mono hV hVU, ae_restrict_of_ae_restrict_of_subset hVU h1⟩

end Lines

open Lines

theorem TK.Density.proof : TK.Density.Stmt := by
  intro U r β e ρ k hU hg v p hv φ hφ
  have hec := hg.contDiffOn.continuousOn
  obtain ⟨hv2, hp2⟩ := hv.l2Loc hU
  have hρv := l2Loc_rho_mul hg.isCoeff hv2
  have hve := hv2.smul_continuousOn hec
  have hep := hp2.inner_continuousOn hec
  have key : WeakEq U (fun x => ρ x * v x - v x + r ^ 2 * ⟪e x, p x⟫)
      (fun x => r ^ 2 • v x • e x) := by
    refine WeakEq.of_squares hU ((hρv.sub hv2).add (hep.const_mul _)) (hve.const_smul _) ?_
    intro z l _ hQ χ hχ
    have hw := Bg.H1Cutoff.proof _ (Spaces.isOpen_openSquare z l) _ _ _ (hv z l hQ) hχ
    obtain ⟨⟨i1, -⟩, h1, -⟩ := integral_div_curl hU hg.contDiffOn hQ hw
    have i2 : Integrable (fun x => ⟪e x, χ x • p x + v x • ∇ χ x⟫)
        (volume.restrict (openSquare z l)) :=
      Norms.integrable_inner ((L2Loc.of_continuousOn hec).square hQ) hw.gradMemLp
    rw [setIntegral_congr_fun (g := fun x => r ^ 2 * (divergence e x * (χ x * v x)) +
      r ^ 2 * ⟪e x, χ x • p x + v x • ∇ χ x⟫) (Spaces.isOpen_openSquare z l).measurableSet,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h1]
    · ring
    · intro x hx
      have h2 := hg.divergence_eq x (hQ (subset_closure hx))
      simp only [inner_add_right, inner_smul_right, inner_smul_left, conj_trivial]
      linear_combination (-(χ x * v x)) * h2
  have h0 := key φ hφ
  have j1 := integrable_test hρv hφ
  have j2 := integrable_test hv2 hφ
  have j3 := (integrable_grad_test hve hφ).const_mul (r ^ 2)
  have j4 := (integrable_test hep hφ).const_mul (r ^ 2)
  rw [← sub_eq_zero, ← integral_sub j1 ((j2.sub (j3.add j4)).congr (.of_forall fun x => ?_)), ← h0]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_smul_left, conj_trivial]
    ring
  · simp only [Pi.sub_apply, Pi.add_apply, inner_smul_left, conj_trivial]
    ring

end PlanarDrift
