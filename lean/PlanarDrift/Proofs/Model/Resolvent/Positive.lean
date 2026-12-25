module

public import PlanarDrift.Proofs.Model.Resolvent.BornOp
public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Mean.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The weak equation of `bornOp h`, and its sign: a bounded solution of `(Λ+𝓛)v = h ≥ 0` of class
`C¹` in the plane is nonnegative, if the length is the base length (§5.1). The negative part
satisfies an inequality of Caccioppoli, which is used twice. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η Λ : ℝ} {b : Plane → Plane} {H : ℝ} {h : Plane → ℝ}

theorem integrable_bdd_mul_test {q φ : Plane → ℝ} {Q : ℝ} (hq : IsBdd Q q) (hφ : IsTest univ φ) :
    Integrable fun x => q x * φ x :=
  (hφ.continuous.integrable_of_hasCompactSupport hφ.compact).bdd_mul (c := Q)
    hq.meas.aestronglyMeasurable (.of_forall hq.le)

theorem _root_.PlanarDrift.IsTest.integrable_inner_gradient {φ : Plane → ℝ} (hφ : IsTest univ φ)
    {F : Plane → Plane} (hF : Continuous F) : Integrable fun x => ⟪F x, ∇ φ x⟫ := by
  refine (hF.inner hφ.continuous_gradient).integrable_of_hasCompactSupport ?_
  exact hφ.hasCompactSupport_gradient.mono fun x hx => by
    contrapose! hx
    simp only [Function.notMem_support] at hx ⊢
    rw [hx, inner_zero_right]

/-- The weak equation of `v = A q`. -/
theorem weak_of_conv (hΛ : 0 < Λ) {q f : Plane → ℝ} {Q B θ : ℝ} (hq : IsBdd Q q) (hf : IsBdd B f)
    (e : ∀ x, q x = f x - η * ⟪b x, ∇ (conv Λ q) x⟫ + (Λ - θ) * conv Λ q x) :
    IsWeakDriftSol univ η b θ f (conv Λ q) (∇ (conv Λ q)) := by
  intro φ hφ
  have h1 := Kernels.yukawa_conv_weak hΛ hq.meas.aestronglyMeasurable (.of_forall hq.le) hφ
  have hc := contDiff_conv hΛ hq
  have hg : Continuous (∇ (conv Λ q)) := gradient_conv hΛ hq ▸ continuous_gconv hΛ hq
  have i1 : Integrable fun x => Λ * (conv Λ q x * φ x) + ⟪∇ (conv Λ q) x, ∇ φ x⟫ :=
    (((hc.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hφ.compact.mul_left).const_mul Λ).add (hφ.integrable_inner_gradient hg)
  have i2 := integrable_bdd_mul_test hq hφ
  have i3 := integrable_bdd_mul_test hf hφ
  rw [setIntegral_univ, setIntegral_univ]
  have h2 : ∀ x, ⟪∇ (conv Λ q) x, ∇ φ x⟫ + (η * ⟪b x, ∇ (conv Λ q) x⟫ + θ * conv Λ q x) * φ x =
      Λ * (conv Λ q x * φ x) + ⟪∇ (conv Λ q) x, ∇ φ x⟫ - (q x * φ x - f x * φ x) := fun x => by
    rw [e x]; ring
  simp_rw [h2]
  have i4 : Integrable fun x => q x * φ x - f x * φ x := i2.sub i3
  rw [integral_sub i1 i4, integral_sub i2 i3]
  change (∫ x, Λ * ((∫ y, yukawa Λ (x - y) * q y) * φ x) +
    ⟪∇ (fun x => ∫ y, yukawa Λ (x - y) * q y) x, ∇ φ x⟫) - _ = _
  rw [h1]
  ring

theorem weak_restrict {U : Set Plane} {θ : ℝ} {f u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakDriftSol univ η b θ f u p) : IsWeakDriftSol U η b θ f u p := by
  intro φ hφ
  have h1 := h φ (hφ.mono (subset_univ U))
  rw [setIntegral_univ, setIntegral_univ] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, mul_zero], h1]

theorem memLp_of_bound {E : Type*} [NormedAddCommGroup E] {U : Set Plane}
    (hU : Bornology.IsBounded U) {f : Plane → E} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (p : ℝ≥0∞) : MemLp f p (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.measure_lt_top⟩
  exact MemLp.of_bound hf.restrict C (.of_forall hC)

theorem pointwise_caccioppoli (hB : IsBase η Λ b) (x p g : Plane) (χ v : ℝ) :
    ⟪p, (χ * χ) • (if 0 < -v then -p else 0) + max (-v) 0 • (χ • g + χ • g)⟫ +
      (η * ⟪b x, p⟫ + Λ * v) * (χ * χ * max (-v) 0) ≤
      2 * ‖g‖ ^ 2 * max (-v) 0 ^ 2 - Λ / 2 * (χ ^ 2 * max (-v) 0 ^ 2) := by
  rcases lt_or_ge 0 (-v) with hv | hv
  · obtain ⟨m, rfl⟩ : ∃ m, v = -m := ⟨-v, (neg_neg v).symm⟩
    rw [neg_neg] at hv ⊢
    rw [ite_eq_left hv, max_eq_left hv.le]
    simp only [inner_add_right, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have h1 : ⟪p, g⟫ ≤ ‖p‖ * ‖g‖ := real_inner_le_norm p g
    have h1' : -(‖p‖ * ‖g‖) ≤ ⟪p, g⟫ := neg_le_of_abs_le (abs_real_inner_le_norm p g)
    have h2 : |⟪b x, p⟫| ≤ ‖p‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hB.norm_le x))
    have h3 : (χ * m) * ⟪p, g⟫ ≤ |χ * m| * (‖p‖ * ‖g‖) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p g) (abs_nonneg _))
    have h4 : χ ^ 2 * m * (η * ⟪b x, p⟫) ≤ χ ^ 2 * m * (η * ‖p‖) := by
      have := hB.eta_nonneg
      gcongr
      exact (le_abs_self _).trans h2
    have h5 : |χ * m| = |χ| * m := by rw [abs_mul, abs_of_pos hv]
    rw [h5] at h3
    have h6 : 2 * (|χ| * m * (‖p‖ * ‖g‖)) ≤ χ ^ 2 * ‖p‖ ^ 2 / 2 + 2 * ‖g‖ ^ 2 * m ^ 2 := by
      nlinarith [sq_nonneg (|χ| * ‖p‖ - 2 * (‖g‖ * m)), sq_abs χ]
    have h7 : χ ^ 2 * m * (η * ‖p‖) ≤ χ ^ 2 * (‖p‖ ^ 2 / 2 + Λ / 32 * m ^ 2) := by
      rw [mul_assoc]
      gcongr
      nlinarith [sq_nonneg (‖p‖ - η * m), hB.small, sq_nonneg m]
    have h8 : 0 ≤ Λ * (χ ^ 2 * m ^ 2) := mul_nonneg hB.pos.le (by positivity)
    nlinarith
  · rw [ite_eq_right hv.not_gt, max_eq_right hv]
    simp

theorem neg_part_step (hB : IsBase η Λ b) (hh : IsBdd H h) (h0 : ∀ x, 0 ≤ h x) {v : Plane → ℝ}
    {V P : ℝ} (hv : ContDiff ℝ 1 v) (hV : ∀ x, |v x| ≤ V) (hP : ∀ x, ‖∇ v x‖ ≤ P)
    (hw : IsWeakDriftSol univ η b Λ h v (∇ v)) {U S : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hS : MeasurableSet S) (hSU : S ⊆ U) {χ : Plane → ℝ} {D : ℝ}
    (hχ : IsTest U χ) (hχ1 : ∀ x ∈ S, χ x = 1) (hD : ∀ x, ‖∇ χ x‖ ≤ D) :
    ∫ x in S, max (-v x) 0 ^ 2 ≤ 4 * D ^ 2 / Λ * ∫ x in U, max (-v x) 0 ^ 2 := by
  have hvc := hv.continuous
  have hgc : Continuous (∇ v) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hv.continuous_fderiv one_ne_zero)
  have mv : MemLp v 2 (volume.restrict U) := memLp_of_bound hUb hvc.aestronglyMeasurable hV 2
  have mg : MemLp (∇ v) 2 (volume.restrict U) :=
    memLp_of_bound hUb hgc.aestronglyMeasurable hP 2
  have hv1 : IsH1 U v (∇ v) := Bg.H1OfContDiff.proof U hU v hv.contDiffOn mv mg
  have hχ2 : IsTest U fun x => χ x * χ x := hχ.smooth_mul hχ.contDiff
  have hT := (hv1.neg.posPart hU).mul_cutoff hU hχ2
  have mb : MemLp (fun x => η * ⟪b x, ∇ v x⟫ + Λ * v x) 2 (volume.restrict U) := by
    refine memLp_of_bound hUb (C := η * P + Λ * V)
      (((hB.meas.inner hgc.measurable).const_mul η).add
        (hvc.measurable.const_mul Λ)).aestronglyMeasurable (fun x => ?_) 2
    have h1 := hB.eta_nonneg
    have h2 := hB.pos
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2.le]
    gcongr
    · exact (norm_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hB.norm_le x)).trans (hP x))
    · exact hV x
  have mh : MemLp h 2 (volume.restrict U) :=
    memLp_of_bound hUb hh.meas.aestronglyMeasurable hh.le 2
  have key := DirichletAux.eq_of_isTest (g := 0) mg MemLp.zero mb mh
    (fun φ hφ => by simpa using weak_restrict hw φ hφ) hT
  have hm : Continuous fun x => max (-v x) 0 := hvc.neg.max continuous_const
  have im : Integrable (fun x => max (-v x) 0 ^ 2) (volume.restrict U) :=
    ((hm.pow 2).continuousOn.integrableOn_compact hUb.isCompact_closure).mono_set subset_closure
  have im2 : Integrable (fun x => χ x ^ 2 * max (-v x) 0 ^ 2) (volume.restrict U) :=
    (((hχ.continuous.pow 2).mul (hm.pow 2)).continuousOn.integrableOn_compact
      hUb.isCompact_closure).mono_set subset_closure
  have hrhs : 0 ≤ ∫ x in U, (h x * (χ x * χ x * max ((-v) x) 0) -
      ⟪(0 : Plane → Plane) x, (χ x * χ x) • {x | 0 < (-v) x}.indicator (-∇ v) x +
        max ((-v) x) 0 • ∇ (fun x => χ x * χ x) x⟫) := by
    refine integral_nonneg fun x => ?_
    simp only [Pi.zero_apply, inner_zero_left, sub_zero]
    exact mul_nonneg (h0 x) (mul_nonneg (mul_self_nonneg _) (le_max_right _ _))
  rw [← key] at hrhs
  have hle : ∫ x in U, (⟪∇ v x, (χ x * χ x) • {x | 0 < (-v) x}.indicator (-∇ v) x +
        max ((-v) x) 0 • ∇ (fun x => χ x * χ x) x⟫ +
      (η * ⟪b x, ∇ v x⟫ + Λ * v x) * (χ x * χ x * max ((-v) x) 0)) ≤
      ∫ x in U, (2 * D ^ 2 * max (-v x) 0 ^ 2 - Λ / 2 * (χ x ^ 2 * max (-v x) 0 ^ 2)) := by
    refine integral_mono ((DirichletAux.integrable_inner mg hT.gradMemLp).add
      (mb.integrable_mul hT.memLp)) ((im.const_mul _).sub (im2.const_mul _)) fun x => ?_
    have h1 := pointwise_caccioppoli hB x (∇ v x) (∇ χ x) (χ x) (v x)
    have h2 : ∇ (fun x => χ x * χ x) x = χ x • ∇ χ x + χ x • ∇ χ x :=
      Spaces.gradient_mul (hχ.differentiable x) (hχ.differentiable x)
    simp only [h2, Set.indicator_apply, mem_ofPred_eq, Pi.neg_apply]
    refine h1.trans ?_
    gcongr
    exact hD x
  have h3 := hrhs.trans hle
  rw [integral_sub (im.const_mul _) (im2.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  have h4 : ∫ x in S, max (-v x) 0 ^ 2 ≤ ∫ x in U, χ x ^ 2 * max (-v x) 0 ^ 2 := by
    calc _ = ∫ x in S, χ x ^ 2 * max (-v x) 0 ^ 2 :=
          setIntegral_congr_fun hS fun x hx => by simp [hχ1 x hx]
      _ ≤ _ := setIntegral_mono_set im2 (.of_forall fun x => by positivity)
          (.of_forall hSU)
  have hp := hB.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  nlinarith

theorem setIntegral_openSquare_le {f : Plane → ℝ} {V : ℝ} (hV : ∀ x, |f x| ≤ V) {l : ℝ}
    (hl : 0 ≤ l) : ∫ x in openSquare 0 l, f x ≤ V * l ^ 2 := by
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := V)
    (Spaces.volume_openSquare_ne_top (0 : Plane) l).lt_top fun x _ => hV x
  rw [Hoelder.volume_real_openSquare 0 hl] at h
  exact (le_abs_self _).trans h

theorem nonneg_of_weak (hB : IsBase η Λ b) (hh : IsBdd H h) (h0 : ∀ x, 0 ≤ h x) {v : Plane → ℝ}
    {V P : ℝ} (hv : ContDiff ℝ 1 v) (hV : ∀ x, |v x| ≤ V) (hP : ∀ x, ‖∇ v x‖ ≤ P)
    (hw : IsWeakDriftSol univ η b Λ h v (∇ v)) (x : Plane) : 0 ≤ v x := by
  obtain ⟨C, hC⟩ := Bg.Cutoff.proof
  set J : ℝ → ℝ := fun R => ∫ x in openSquare 0 R, max (-v x) 0 ^ 2 with hJ
  have hΛ := hB.pos
  have hm : Continuous fun x => max (-v x) 0 := hv.continuous.neg.max continuous_const
  have hJ0 : ∀ R, 0 ≤ J R := fun R => integral_nonneg fun x => by positivity
  have step : ∀ R, 0 < R → J R ≤ 4 * (C 1 / R) ^ 2 / Λ * J (2 * R) := by
    intro R hR
    obtain ⟨χ, h1, -, h3, h4⟩ := hC 0 R (2 * R) hR.le (by linarith)
    refine neg_part_step hB hh h0 hv hV hP hw (Spaces.isOpen_openSquare 0 _)
      (Spaces.isBounded_openSquare 0 _) (Spaces.isOpen_openSquare 0 _).measurableSet
      (fun x hx i => (hx i).trans (by linarith)) h1
      (fun x hx => h3 x fun i => (hx i).le) fun x => ?_
    have := h4 1 x
    rwa [← Basic.norm_gradient_eq_iteratedFDeriv, pow_one, two_mul, add_sub_cancel_right] at this
  have hbd : ∀ R, 0 < R → J (2 * R) ≤ V ^ 2 * (2 * R) ^ 2 := fun R hR => by
    refine setIntegral_openSquare_le (fun x => ?_) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    have h1 := abs_le.1 (hV x)
    have : max (-v x) 0 ≤ V := max_le (by linarith) ((abs_nonneg _).trans (hV x))
    gcongr
  set K := 4 * C 1 ^ 2 / Λ with hK
  have hK0 : 0 ≤ K := by positivity
  have e1 : ∀ R, 0 < R → 4 * (C 1 / R) ^ 2 / Λ = K / R ^ 2 := fun R hR => by
    rw [hK]; field_simp
  have b1 : ∀ R, 0 < R → J R ≤ 4 * K * V ^ 2 := fun R hR => by
    refine (step R hR).trans ?_
    rw [e1 R hR]
    refine (mul_le_mul_of_nonneg_left (hbd R hR) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have b2 : ∀ R, 0 < R → J R ≤ K * (4 * K * V ^ 2) / R ^ 2 := fun R hR => by
    refine (step R hR).trans ?_
    rw [e1 R hR, div_mul_eq_mul_div]
    gcongr
    exact b1 _ (by positivity)
  have mono : ∀ R R', R ≤ R' → J R ≤ J R' := fun R R' hRR => by
    refine setIntegral_mono_set ?_ (.of_forall fun x => by positivity)
      (.of_forall fun x hx i => (hx i).trans_le (by linarith))
    exact ((hm.pow 2).continuousOn.integrableOn_compact
      (Spaces.isBounded_openSquare 0 R').isCompact_closure).mono_set subset_closure
  have hz : ∀ R, J R = 0 := fun R => by
    refine le_antisymm ?_ (hJ0 R)
    have ht : Tendsto (fun R' : ℝ => K * (4 * K * V ^ 2) / R' ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with R' h1 h2
    exact (mono R R' h1).trans (b2 R' h2)
  by_contra! hx
  obtain ⟨R, -, hR⟩ := Spaces.exists_subset_openSquare (Bornology.isBounded_singleton (x := x))
  have hpos : 0 < J R := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => by positivity) ?_).2 ?_
    · exact ((hm.pow 2).continuousOn.integrableOn_compact
        (Spaces.isBounded_openSquare 0 R).isCompact_closure).mono_set subset_closure
    · refine IsOpen.measure_pos _ (((hm.pow 2).isOpen_support).inter
        (Spaces.isOpen_openSquare 0 R)) ⟨x, ?_, hR rfl⟩
      have : 0 < max (-v x) 0 := lt_max_of_lt_left (by linarith)
      exact (pow_pos this 2).ne'
  exact hpos.ne' (hz R)

theorem bornOp_facts (hB : IsBase η Λ b) (hh : IsBdd H h) :
    ContDiff ℝ 1 (bornOp η b Λ h) ∧ (∀ x, |bornOp η b Λ h x| ≤ 2 * H / Λ) ∧
      (∀ x, ‖∇ (bornOp η b Λ h) x‖ ≤ 2 * H * (Real.pi / 2 / √Λ)) ∧
      IsWeakDriftSol univ η b Λ h (bornOp η b Λ h) (∇ (bornOp η b Λ h)) := by
  have hs := isBdd_source hB hh
  rw [bornOp_eq hB hh]
  refine ⟨contDiff_conv hB.pos hs, abs_conv_le hB.pos hs, fun x => ?_,
    weak_of_conv hB.pos hs hh fun x => ?_⟩
  · rw [gradient_conv hB.pos hs]
    exact norm_gconv_le hB.pos hs x
  · rw [gradient_conv hB.pos hs, sub_self, zero_mul, add_zero, source_eq hB hh x, stepOp,
      sub_eq_add_neg]

theorem bornOp_nonneg (hB : IsBase η Λ b) (hh : IsBdd H h) (h0 : ∀ x, 0 ≤ h x) (x : Plane) :
    0 ≤ bornOp η b Λ h x := by
  obtain ⟨h1, h2, h3, h4⟩ := bornOp_facts hB hh
  exact nonneg_of_weak hB hh h0 h1 h2 h3 h4 x

theorem bornKer_nonneg_ae (hB : IsBase η Λ b) (x : Plane) : ∀ᵐ y, 0 ≤ bornKer η b Λ x y := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (integrable_bornKer hB x) fun s hs _ => ?_
  have h1 : IsBdd 1 (s.indicator fun _ => (1 : ℝ)) := by
    refine ⟨measurable_const.indicator hs, fun x => ?_⟩
    by_cases hx : x ∈ s <;> simp [hx]
  have h2 := bornOp_nonneg hB h1 (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y) x
  rw [← integral_indicator hs]
  refine h2.trans_eq (integral_congr_ae (.of_forall fun y => ?_))
  by_cases hy : y ∈ s <;> simp [hy]

end PlanarDrift.Res
