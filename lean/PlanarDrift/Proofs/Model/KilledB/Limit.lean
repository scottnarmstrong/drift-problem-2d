module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Bg.Harnack.Main
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Limits in `L²_loc` of weak solutions of `(θ+𝓛)u = 0` are weak solutions, for `Killed.Difference`
(§7.1, §9.1, §11.4). With a cutoff `χ` the function `χu` solves a Dirichlet problem with the
right side `f + ∇·g`, `f = u (Δχ + η b·∇χ)`, `g = -2u∇χ`, which does not contain the gradient of
`u`. So the bound of `Killed.Data` gives the convergence of the gradients. The gradients in small
squares are glued together: they agree almost everywhere, for countably many squares. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.KilledB

variable {U W : Set Plane} {η θ : ℝ} {b : Plane → Plane}

/-- The scalar part of the right side for `χu`. -/
private noncomputable def cutF (η : ℝ) (b : Plane → Plane) (χ u : Plane → ℝ) (x : Plane) : ℝ :=
  u x * (Δ χ x + η * ⟪b x, ∇ χ x⟫)

/-- The field in the right side for `χu`. -/
private noncomputable def cutG (χ u : Plane → ℝ) (x : Plane) : Plane := (-2 * u x) • ∇ χ x

private theorem exists_cut_bound (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {χ : Plane → ℝ}
    (hχ : IsTest W χ) : ∃ K : ℝ, ∀ u : Plane → ℝ, MemLp u 2 (volume.restrict W) →
      (MemLp (cutF η b χ u) 2 (volume.restrict W) ∧
        eLpNorm (cutF η b χ u) 2 (volume.restrict W) ≤
          ENNReal.ofReal K * eLpNorm u 2 (volume.restrict W)) ∧
      MemLp (cutG χ u) 2 (volume.restrict W) ∧
        eLpNorm (cutG χ u) 2 (volume.restrict W) ≤
          ENNReal.ofReal K * eLpNorm u 2 (volume.restrict W) := by
  obtain ⟨K1, hK1⟩ := hχ.hasCompactSupport_gradient.exists_bound_of_continuous
    hχ.continuous_gradient
  obtain ⟨K2, hK2⟩ := (hχ.compact.mono' fun x hx => by_contra fun h => hx
    (laplacian_eq_zero_off hχ h) : HasCompactSupport (Δ χ)).exists_bound_of_continuous
    (continuous_laplacian_test hχ)
  have hK0 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  have hK0' : 0 ≤ K2 := (norm_nonneg _).trans (hK2 0)
  refine ⟨K2 + |η| * K1 + 2 * K1, fun u hu => ?_⟩
  have m1 : AEStronglyMeasurable (cutF η b χ u) (volume.restrict W) :=
    hu.aestronglyMeasurable.mul ((continuous_laplacian_test hχ).aestronglyMeasurable.add
      ((hb.aestronglyMeasurable.inner hχ.continuous_gradient.aestronglyMeasurable).const_mul η))
  have m2 : AEStronglyMeasurable (cutG χ u) (volume.restrict W) :=
    (hu.aestronglyMeasurable.const_mul (-2)).smul hχ.continuous_gradient.aestronglyMeasurable
  have b1 : ∀ x, ‖cutF η b χ u x‖ ≤ (K2 + |η| * K1 + 2 * K1) * ‖u x‖ := fun x => by
    rw [cutF, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    have h1 : ‖η * ⟪b x, ∇ χ x⟫‖ ≤ |η| * K1 := by
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb1 x)).trans (hK1 x)
    linarith [hK2 x]
  have b2 : ∀ x, ‖cutG χ u x‖ ≤ (K2 + |η| * K1 + 2 * K1) * ‖u x‖ := fun x => by
    rw [cutG, norm_smul, norm_mul, norm_neg, Real.norm_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (hK1 x) (norm_nonneg (u x))
    have h2 : 0 ≤ (K2 + |η| * K1) * ‖u x‖ := by positivity
    linarith
  exact ⟨⟨hu.of_le_mul m1 (Eventually.of_forall b1),
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul m1 (Eventually.of_forall b1) 2⟩,
    hu.of_le_mul m2 (Eventually.of_forall b2),
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul m2 (Eventually.of_forall b2) 2⟩

private theorem isDataSol_cut (hW : IsOpen W) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {u χ : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 W u p) (he : IsWeakDriftSol W η b θ 0 u p)
    (hχ : IsTest W χ) : IsDataSol W 0 η θ b (cutF η b χ u) (cutG χ u) 0 0
      (fun x => χ x * u x) (fun x => χ x • p x + u x • ∇ χ x) := by
  have h10 := Bg.H1Cutoff.proof W hW u p χ hu hχ
  refine ⟨h10.toIsH1, by simpa using h10, fun φ hφ => ?_⟩
  have h1 := he _ (hφ.smooth_mul hχ.contDiff)
  have h2 := integral_inner_gradient hu hχ hφ.contDiff
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h1
  have i1 := integrableOn_lhs (η := η) (θ := θ) hW hb hb1 (isH1Loc_of_isH1 hu)
    (hφ.smooth_mul hχ.contDiff)
  have i2 : IntegrableOn (fun x => φ x * ⟪p x, ∇ χ x⟫) W := by
    have h4 : MemLp (fun x => φ x • ∇ χ x) 2 (volume.restrict W) :=
      (hφ.continuous.smul hχ.continuous_gradient).memLp_of_hasCompactSupport
        hφ.compact.smul_right
    refine (DirichletAux.integrable_inner hu.gradMemLp h4).congr
        (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right]
  have i3 : IntegrableOn (fun x => u x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x)) W := by
    have h4 : MemLp (fun x => ⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x) 2 (volume.restrict W) := by
      refine Continuous.memLp_of_hasCompactSupport ((hφ.continuous_gradient.inner
        hχ.continuous_gradient).add (hφ.continuous.mul (continuous_laplacian_test hχ))) ?_
      refine hφ.compact.mono' fun x hx => by_contra fun h => hx ?_
      simp only [gradient_eq_zero_off h, image_eq_zero_of_notMem_tsupport h, inner_zero_left,
        zero_mul, add_zero]
    exact hu.memLp.integrable_mul h4
  have e : ∫ x in W, ((⟪p x, ∇ (fun x => χ x * φ x) x⟫ +
      (η * ⟪b x, p x⟫ + θ * u x) * (χ x * φ x)) - φ x * ⟪p x, ∇ χ x⟫ -
      u x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x)) = 0 := by
    have e1 := integral_sub (i1.sub i2) i3
    have e2 := integral_sub i1 i2
    simp only [Pi.sub_apply] at e1
    rw [e1, e2, h1, h2]
    ring
  rw [← sub_eq_zero, ← integral_sub]
  · refine Eq.trans ?_ e
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cutF, cutG, Spaces.gradient_mul (hχ.differentiable x) (hφ.differentiable x),
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, zero_mul,
      zero_smul, add_zero, real_inner_comm (∇ φ x) (∇ χ x)]
    ring
  · refine (integrableOn_lhs (η := η) (θ := θ) hW hb hb1 (isH1Loc_of_isH1 h10.toIsH1) hφ).congr
      (Eventually.of_forall fun x => ?_)
    simp only [zero_mul, zero_smul, add_zero]
  · obtain ⟨K, hK⟩ := exists_cut_bound (η := η) hb hb1 hχ
    obtain ⟨⟨m1, -⟩, m2, -⟩ := hK u hu.memLp
    exact (m1.integrable_mul (hφ.memLp 2 _)).sub
        (DirichletAux.integrable_inner m2 (hφ.memLp_gradient 2 _))

private theorem isDataSol_sub (hW : IsOpen W) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {f f' u u' : Plane → ℝ} {g g' p p' : Plane → Plane} (hf : MemLp f 2 (volume.restrict W))
    (hf' : MemLp f' 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W))
    (hg' : MemLp g' 2 (volume.restrict W)) (h : IsDataSol W 0 η θ b f g 0 0 u p)
    (h' : IsDataSol W 0 η θ b f' g' 0 0 u' p') :
    IsDataSol W 0 η θ b (fun x => f x - f' x) (fun x => g x - g' x) 0 0
      (fun x => u x - u' x) (fun x => p x - p' x) := by
  have h1 : IsH1 W (fun x => u x - u' x) (fun x => p x - p' x) := h.isH1.sub h'.isH1
  have b1 : IsH10 W u p := by simpa using h.boundary
  have b2 : IsH10 W u' p' := by simpa using h'.boundary
  refine ⟨h1, ?_, fun φ hφ => ?_⟩
  · have h3 : IsH10 W (fun x => u x - u' x) (fun x => p x - p' x) := b1.sub b2
    simpa using h3
  have i : ∀ {v : Plane → ℝ} {q : Plane → Plane}, IsH1 W v q → Integrable (fun x =>
      ⟪q x + (0 * v x) • b x, ∇ φ x⟫ + (η * ⟪b x, q x⟫ + θ * v x) * φ x) (volume.restrict W) :=
    fun hv => (integrableOn_lhs (η := η) (θ := θ) hW hb hb1 (isH1Loc_of_isH1 hv) hφ).congr
      (Eventually.of_forall fun x => by simp only [zero_mul, zero_smul, add_zero])
  have j : ∀ {v : Plane → ℝ} {q : Plane → Plane}, MemLp v 2 (volume.restrict W) →
      MemLp q 2 (volume.restrict W) →
      Integrable (fun x => v x * φ x - ⟪q x, ∇ φ x⟫) (volume.restrict W) := fun hv hq =>
    (hv.integrable_mul (hφ.memLp 2 _)).sub
        (DirichletAux.integrable_inner hq (hφ.memLp_gradient 2 _))
  have e1 := integral_sub (i h.isH1) (i h'.isH1)
  have e2 := integral_sub (j hf hg) (j hf' hg')
  rw [h.eqn φ hφ, h'.eqn φ hφ, ← e2] at e1
  refine Eq.trans ?_ (e1.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [zero_mul, zero_smul, add_zero, inner_sub_left, inner_sub_right]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring

/-- In a set whose closure is in `U` the limit is a solution. -/
private theorem exists_local (hD : Killed.Data.Stmt) (hU : IsOpen U) (hθ : 0 ≤ θ)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {hs : ℕ → Plane → ℝ} {ps : ℕ → Plane → Plane}
    {h : Plane → ℝ} (h1 : ∀ n, IsH1Loc U (hs n) (ps n))
    (h2 : ∀ n, IsWeakDriftSol U η b θ 0 (hs n) (ps n))
    (hlim : ∀ W, IsOpen W → Bornology.IsBounded W → closure W ⊆ U →
      Tendsto (fun n => eLpNorm (fun x => hs n x - h x) 2 (volume.restrict W)) atTop (𝓝 0))
    {Q : Set Plane} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (hQU : closure Q ⊆ U) :
    ∃ q, IsH1 Q h q ∧ IsWeakDriftSol Q η b θ 0 h q := by
  obtain ⟨W, hW, hQW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure
    hQb.isCompact_closure hU hQU
  have hWb : Bornology.IsBounded W := hWc.isBounded.subset subset_closure
  obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds hQb.isCompact_closure hW hQW
  have hn : ∀ n, IsH1 W (hs n) (ps n) := fun n =>
    HarnackProof.isH1_of_isH1Loc hU hW hWb hWU (h1 n)
  have hl := hlim W hW hWb hWU
  have hh : MemLp h 2 (volume.restrict W) := by
    obtain ⟨n, hn'⟩ := (hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h3 : MemLp (fun x => hs n x - h x) 2 (volume.restrict W) := hn'
    have h4 : MemLp (fun x => hs n x - (hs n x - h x)) 2 (volume.restrict W) :=
      (hn n).memLp.sub h3
    simpa only [sub_sub_cancel] using h4
  obtain ⟨K, hK⟩ := exists_cut_bound (η := η) hb hb1 hχ
  obtain ⟨⟨C, hC⟩, -⟩ := hD W 0 η θ hW hWb hθ (Or.inl rfl)
  obtain ⟨w, pw, hw, -, -⟩ := hC b hb hb1 (cutF η b χ h) (cutG χ h) 0 0 (hK h hh).1.1
    (hK h hh).2.1 IsH1.zero
  have key : ∀ n, eLpNorm (fun x => χ x * hs n x - w x) 2 (volume.restrict W) ≤
      ENNReal.ofReal C * (2 * ENNReal.ofReal K) *
        eLpNorm (fun x => hs n x - h x) 2 (volume.restrict W) := fun n => by
    have hd : MemLp (fun x => hs n x - h x) 2 (volume.restrict W) := (hn n).memLp.sub hh
    have s1 := isDataSol_cut hW hb hb1 (hn n) (weakSol_mono (subset_closure.trans hWU) (h2 n)) hχ
    have s2 := isDataSol_sub hW hb hb1 (hK _ (hn n).memLp).1.1 (hK h hh).1.1
      (hK _ (hn n).memLp).2.1 (hK h hh).2.1 s1 hw
    have e1 : (fun x => cutF η b χ (hs n) x - cutF η b χ h x) =
        cutF η b χ fun x => hs n x - h x := by
      funext x; simp only [cutF]; ring
    have e2 : (fun x => cutG χ (hs n) x - cutG χ h x) = cutG χ fun x => hs n x - h x := by
      funext x; simp only [cutG]; rw [← sub_smul]; ring_nf
    rw [e1, e2] at s2
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hK _ hd
    obtain ⟨u, p, -, hbd, huniq⟩ := hC b hb hb1 _ _ 0 0 k1 k3 IsH1.zero
    rw [eLpNorm_congr_ae (huniq _ _ s2).1]
    refine (le_self_add.trans hbd).trans ?_
    rw [mul_assoc]
    gcongr
    simp only [h1Norm, eLpNorm_zero, add_zero]
    calc _ ≤ _ := add_le_add k2 k4
      _ = _ := by ring
  have hlw : Tendsto (fun n => eLpNorm (fun x => χ x * hs n x - w x) 2 (volume.restrict W))
      atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * (2 * ENNReal.ofReal K)) hl
      (Or.inr (by finiteness))
    rw [mul_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) key
  obtain ⟨M, hM⟩ := hχ.compact.exists_bound_of_continuous hχ.continuous
  have hlh : Tendsto (fun n => eLpNorm (fun x => χ x * hs n x - χ x * h x) 2
      (volume.restrict W)) atTop (𝓝 0) := by
    refine Spaces.tendsto_eLpNorm_of_norm_le M (fun n => ?_) (fun n x => ?_) hl
    · exact (hχ.continuous.aestronglyMeasurable.mul (hn n).memLp.aestronglyMeasurable).sub
        (hχ.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hwm : ∀ {v : Plane → ℝ}, MemLp v 2 (volume.restrict W) →
      AEStronglyMeasurable (fun x => χ x * v x) (volume.restrict W) := fun hv =>
    hχ.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hwh : w =ᵐ[volume.restrict W] fun x => χ x * h x := by
    have h3 : eLpNorm (fun x => χ x * h x - w x) 2 (volume.restrict W) = 0 := by
      refine le_antisymm (ge_of_tendsto' (by simpa using hlw.add hlh) fun n => ?_) zero_le
      have e : (fun x => χ x * h x - w x) =
          (fun x => χ x * hs n x - w x) - fun x => χ x * hs n x - χ x * h x := by
        funext x; simp only [Pi.sub_apply]; ring
      rw [e]
      exact eLpNorm_sub_le one_le_two
    have h4 := (eLpNorm_eq_zero_iff two_ne_zero).1 h3
    exact h4.mono fun x hx => (sub_eq_zero.1 hx).symm
  have hsub : Q ⊆ W := subset_closure.trans hQW
  have hone : ∀ᵐ x ∂volume.restrict Q, x ∈ Q := ae_restrict_mem hQ.measurableSet
  have hwQ : w =ᵐ[volume.restrict Q] h := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwh, hone] with x hx hxQ
    rw [hx, (hχ1 x (subset_closure hxQ)).self_of_nhds, one_mul]
  refine ⟨pw, (hw.isH1.mono hQ hsub).congr_ae hwQ (EventuallyEq.refl _ _), fun φ hφ => ?_⟩
  have h3 := hw.eqn φ (hφ.mono hsub)
  have h4 : ∫ x in W, (cutF η b χ h x * φ x - ⟪cutG χ h x, ∇ φ x⟫) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    by_cases hx : x ∈ Q
    · have h5 := hχ1 x (subset_closure hx)
      rw [cutF, cutG, h5.gradient_eq, (InnerProductSpace.laplacian_congr_nhds h5).self_of_nhds,
        gradient, fderiv_fun_const, laplacian_eq_sum_test contDiff_const]
      simp
    · rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx, mul_zero, inner_zero_right,
        sub_zero]
  rw [h4, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hW.measurableSet hsub
    fun x hx => by
      rw [hφ.eq_zero_of_notMem hx.2, hφ.gradient_eq_zero_of_notMem hx.2, mul_zero,
        inner_zero_right, zero_add]] at h3
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [← h3]
  refine integral_congr_ae (hwQ.mono fun x hx => ?_)
  simp only [zero_mul, zero_smul, add_zero, hx]

/-! ### Gluing -/

/-- Weak gradients in the squares of an open set come from one field. -/
theorem exists_isH1Loc (hU : IsOpen U) {h : Plane → ℝ}
    (H : ∀ (z : Plane) (l : ℝ), closure (openSquare z l) ⊆ U → ∃ q, IsH1 (openSquare z l) h q) :
    ∃ p, IsH1Loc U h p := by
  choose! l hl0 hl using fun x (hx : x ∈ U) => Hoelder.exists_closure_openSquare_subset hU hx
  have hV : ∀ x : U, IsOpen (openSquare (x : Plane) (l x)) := fun x => Spaces.isOpen_openSquare _ _
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable _ hV
  choose q hq using fun x : U => H x (l x) (hl x x.2)
  classical
  refine ⟨fun y => if hy : ∃ i ∈ T, y ∈ openSquare (i : Plane) (l i) then q hy.choose y else 0,
    fun z m hz => ?_⟩
  obtain ⟨q', hq'⟩ := H z m hz
  have hQ := Spaces.isOpen_openSquare z m
  refine hq'.congr_ae (EventuallyEq.refl _ _) ?_
  have h1 : ∀ᵐ y, ∀ i ∈ T, y ∈ openSquare z m ∩ openSquare (i : Plane) (l i) → q i y = q' y := by
    rw [ae_ball_iff hT]
    intro i _
    have ho := hQ.inter (hV i)
    exact (ae_restrict_iff' ho.measurableSet).1 (IsH1.grad_unique ho
      ((hq i).mono ho inter_subset_right) (hq'.mono ho inter_subset_left))
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hQ.measurableSet] with y hy hyQ
  have h2 : y ∈ ⋃ i ∈ T, openSquare (i : Plane) (l i) := by
    rw [hTU]
    have hyU := hz (subset_closure hyQ)
    exact mem_iUnion.2 ⟨⟨y, hyU⟩, fun i => by simpa using hl0 y hyU⟩
  have h3 : ∃ i ∈ T, y ∈ openSquare (i : Plane) (l i) := by simpa only [mem_iUnion, exists_prop]
    using h2
  rw [dite_eq_left h3]
  exact (hy _ h3.choose_spec.1 ⟨hyQ, h3.choose_spec.2⟩).symm

/-- A limit in `L²_loc` of weak solutions of `(θ+𝓛)u = 0` is a weak solution. -/
theorem exists_weakSol_of_tendsto (hD : Killed.Data.Stmt) (hU : IsOpen U) (hθ : 0 ≤ θ)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {hs : ℕ → Plane → ℝ} {ps : ℕ → Plane → Plane}
    {h : Plane → ℝ} (h1 : ∀ n, IsH1Loc U (hs n) (ps n))
    (h2 : ∀ n, IsWeakDriftSol U η b θ 0 (hs n) (ps n))
    (hlim : ∀ W, IsOpen W → Bornology.IsBounded W → closure W ⊆ U →
      Tendsto (fun n => eLpNorm (fun x => hs n x - h x) 2 (volume.restrict W)) atTop (𝓝 0)) :
    ∃ p, IsH1Loc U h p ∧ IsWeakDriftSol U η b θ 0 h p := by
  have H : ∀ (z : Plane) (l : ℝ), closure (openSquare z l) ⊆ U →
      ∃ q, IsH1 (openSquare z l) h q ∧ IsWeakDriftSol (openSquare z l) η b θ 0 h q :=
    fun z l hz => exists_local hD hU hθ hb hb1 h1 h2 hlim (Spaces.isOpen_openSquare z l)
      (Spaces.isBounded_openSquare z l) hz
  obtain ⟨p, hp⟩ := exists_isH1Loc hU fun z l hz => (H z l hz).imp fun _ h => h.1
  refine ⟨p, hp, fun φ hφ => ?_⟩
  choose! l hl0 hl using fun x (hx : x ∈ U) => Hoelder.exists_closure_openSquare_subset hU hx
  obtain ⟨s, ψ, hψ, hsum⟩ := hφ.exists_sum (V := fun x : U => openSquare (x : Plane) (l x))
    (fun x => Spaces.isOpen_openSquare _ _)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, fun i => by simpa using hl0 x hx⟩
  have hψU : ∀ j, IsTest U (ψ j) := fun j => (hψ j).mono inter_subset_left
  have hψV : ∀ j : U, IsTest (openSquare (j : Plane) (l j)) (ψ j) :=
    fun j => (hψ j).mono inter_subset_right
  have hg : ∀ x, ∇ φ x = ∑ j ∈ s, ∇ (ψ j) x := fun x => by
    ext i
    rw [Spaces.gradient_apply, show φ = fun x => ∑ j ∈ s, ψ j x from funext hsum,
      fderiv_fun_sum fun j _ => (hψU j).differentiable x]
    simp [Spaces.gradient_apply]
  have key : ∀ j : U,
      ∫ x in U, (⟪p x, ∇ (ψ j) x⟫ + (η * ⟪b x, p x⟫ + θ * h x) * ψ j x) = 0 := fun j => by
    have hjU : openSquare (j : Plane) (l j) ⊆ U := subset_closure.trans (hl j j.2)
    obtain ⟨q, hq1, hq2⟩ := H j (l j) (hl j j.2)
    have h3 := hq2 (ψ j) (hψV j)
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h3
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hjU fun x hx => by
      rw [(hψV j).eq_zero_of_notMem hx.2, (hψV j).gradient_eq_zero_of_notMem hx.2, mul_zero,
        inner_zero_right, zero_add], ← h3]
    refine integral_congr_ae ((IsH1.grad_unique (Spaces.isOpen_openSquare _ _)
      (hp j (l j) (hl j j.2)) hq1).mono fun x hx => ?_)
    simp only [hx]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  simp only [hg, hsum, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun j _ => integrableOn_lhs hU hb hb1 hp (hψU j)]
  exact Finset.sum_eq_zero fun j _ => key j

end PlanarDrift.KilledB
