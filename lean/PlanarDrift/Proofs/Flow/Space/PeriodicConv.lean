module

public import PlanarDrift.Proofs.Bg.Harmonic.PeriodicOp
public import PlanarDrift.Proofs.Bg.Kernels.YukawaMass
public import PlanarDrift.Proofs.Bg.SpacesNew.Shift
public import PlanarDrift.Proofs.Model.Resolvent.Base

/-! For `Flow.Torus` (`b.s7.torus`, §7.3): convolutions of integrable kernels with periodic
functions in `L²` of a period. Young's inequality on the period, the resolvent identity, and the
contraction of `(1-Δ)⁻¹` on the functions with mean zero. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowSpace

/-! ### The lattice -/

/-- The lattice as a group of translations. -/
private noncomputable def lat : AddSubgroup Plane :=
  (AddMonoidHom.mk' latticePoint fun a b => by
    ext i; simp [latticePoint] : (Fin 2 → ℤ) →+ Plane).range

private instance : Countable lat := by
  have : (lat : Set Plane).Countable := by
    have h : (lat : Set Plane) = range latticePoint := rfl
    rw [h]; exact countable_range _
  exact this.to_subtype

private theorem isFund : IsAddFundamentalDomain lat unitCell (volume : Measure Plane) := by
  refine IsAddFundamentalDomain.mk' BgMean.measurableSet_unitCell.nullMeasurableSet fun x => ?_
  refine ⟨⟨latticePoint fun i => -⌊x i⌋, ⟨_, rfl⟩⟩, ?_, ?_⟩
  · intro i
    change 0 ≤ (latticePoint (fun i => -⌊x i⌋) + x) i ∧ (latticePoint (fun i => -⌊x i⌋) + x) i < 1
    simp only [latticePoint, PiLp.add_apply, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  · rintro ⟨_, k, rfl⟩ hk
    refine Subtype.ext ?_
    change latticePoint k = latticePoint fun i => -⌊x i⌋
    congr 1
    funext i
    have h1 : 0 ≤ (latticePoint k + x) i ∧ (latticePoint k + x) i < 1 := hk i
    simp only [latticePoint, PiLp.add_apply] at h1
    have h2 : ⌊x i⌋ = -k i := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h1.1, h1.2]
    rw [h2, neg_neg]

/-- Periodic functions. -/
@[expose] def IsPer {E : Type*} (f : Plane → E) : Prop :=
  ∀ x (k : Fin 2 → ℤ), f (x + latticePoint k) = f x

theorem lintegral_translate {g : Plane → ℝ≥0∞} (hg : IsPer g) (a : Plane) :
    ∫⁻ x in unitCell, g (x + a) = ∫⁻ x in unitCell, g x := by
  have h2 := isFund.setLIntegral_eq (isFund.vadd_of_comm a) g (by
    rintro ⟨_, k, rfl⟩ x
    change g (latticePoint k + x) = g x
    rw [add_comm]; exact hg x k)
  rw [h2, ← image_vadd]
  have h3 := (measurePreserving_add_left volume a).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding g unitCell
  refine Eq.trans ?_ h3
  exact lintegral_congr fun x => by rw [add_comm]

theorem integral_translate {f : Plane → ℝ} (hf : IsPer f) (a : Plane) :
    ∫ x in unitCell, f (x + a) = ∫ x in unitCell, f x := by
  have h2 := isFund.setIntegral_eq (isFund.vadd_of_comm a) (f := f) (by
    rintro ⟨_, k, rfl⟩ x
    change f (latticePoint k + x) = f x
    rw [add_comm]; exact hf x k)
  rw [h2, ← image_vadd]
  have h3 := (measurePreserving_add_left volume a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding f unitCell
  refine Eq.trans ?_ h3.symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  change f (x + a) = f (a + x)
  rw [add_comm]

/-- A periodic property which holds almost everywhere in the cell holds almost everywhere. -/
theorem ae_of_ae_cell {P : Plane → Prop} (hP : ∀ x (k : Fin 2 → ℤ), P (x + latticePoint k) ↔ P x)
    (h : ∀ᵐ x ∂volume.restrict unitCell, P x) : ∀ᵐ x, P x := by
  refine isFund.measure_zero_of_invariant {x | ¬P x} ?_ ?_
  · rintro ⟨_, k, rfl⟩
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change ¬P (-latticePoint k + x) ↔ ¬P x
    have h1 := hP (-latticePoint k + x) k
    rw [neg_add_cancel_comm] at h1
    rw [h1]
  · rw [ae_iff] at h
    rwa [← Measure.restrict_apply₀' BgMean.measurableSet_unitCell.nullMeasurableSet]

/-! ### Young's inequality -/

/-- The inequality of Cauchy and Schwarz with the weight `m`. -/
theorem sq_lintegral_mul_le {m g : Plane → ℝ≥0∞} (hm : Measurable m) (hg : Measurable g) :
    (∫⁻ y, m y * g y) ^ 2 ≤ (∫⁻ y, m y) * ∫⁻ y, m y * g y ^ 2 := by
  have hs : ∀ t : ℝ≥0∞, t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hs2 : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hs3 : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ 2 = t := fun t => by rw [pow_two, hs]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun y => m y ^ (1 / 2 : ℝ)) (g := fun y => m y ^ (1 / 2 : ℝ) * g y)
    (hm.pow_const _).aemeasurable ((hm.pow_const _).mul hg).aemeasurable
  simp only [Pi.mul_apply, ← mul_assoc, hs, hs2] at h2
  calc _ ≤ _ := pow_le_pow_left' h2 2
    _ = _ := by
      rw [mul_pow, hs3, hs3]
      congr 1
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs2]
      norm_cast

/-- The convolution of positive functions. -/
@[expose] noncomputable def lcv (n g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ := ∫⁻ y, n (x - y) * g y

theorem lcv_eq (n g : Plane → ℝ≥0∞) (x : Plane) : lcv n g x = ∫⁻ z, n z * g (x - z) := by
  rw [lcv, ← lintegral_sub_left_eq_self _ x]
  simp only [sub_sub_cancel]

theorem measurable_lcv {n g : Plane → ℝ≥0∞} (hn : Measurable n) (hg : Measurable g) :
    Measurable (lcv n g) :=
  Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => n (p.1 - p.2) * g p.2)
    ((hn.comp measurable_sub).mul (hg.comp measurable_snd))

theorem isPer_lcv (n : Plane → ℝ≥0∞) {g : Plane → ℝ≥0∞} (hg : IsPer g) : IsPer (lcv n g) :=
  fun x k => by
    rw [lcv_eq, lcv_eq]
    exact lintegral_congr fun y => by rw [add_sub_right_comm, hg]

theorem lintegral_lcv_sq_le {n g : Plane → ℝ≥0∞} (hn : Measurable n) (hg : Measurable g)
    (hp : IsPer g) :
    ∫⁻ x in unitCell, lcv n g x ^ 2 ≤ (∫⁻ z, n z) ^ 2 * ∫⁻ x in unitCell, g x ^ 2 := by
  have hm : Measurable fun p : Plane × Plane => n p.2 * g (p.1 - p.2) ^ 2 :=
    (hn.comp measurable_snd).mul ((hg.comp measurable_sub).pow_const _)
  calc _ ≤ ∫⁻ x in unitCell, (∫⁻ z, n z) * ∫⁻ z, n z * g (x - z) ^ 2 := by
        refine lintegral_mono fun x => ?_
        rw [lcv_eq]
        exact sq_lintegral_mul_le hn (hg.comp (measurable_const.sub measurable_id))
    _ = (∫⁻ z, n z) * ∫⁻ x in unitCell, ∫⁻ z, n z * g (x - z) ^ 2 :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hm)
    _ = (∫⁻ z, n z) * ∫⁻ z, ∫⁻ x in unitCell, n z * g (x - z) ^ 2 := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ z, n z) * ∫⁻ z, n z * ∫⁻ x in unitCell, g x ^ 2 := by
        congr 1
        refine lintegral_congr fun z => ?_
        have hgz : Measurable fun x => g (x - z) ^ 2 :=
          (hg.comp (measurable_id.sub_const z)).pow_const _
        rw [lintegral_const_mul _ hgz]
        congr 1
        have h := lintegral_translate (g := fun x => g x ^ 2)
          (fun x k => by simp only [hp x k]) (-z)
        simpa only [← sub_eq_add_neg] using h
    _ = _ := by rw [lintegral_mul_const _ hn, pow_two, mul_assoc]

theorem ae_lcv_lt_top {n g : Plane → ℝ≥0∞} (hn : Measurable n) (hg : Measurable g)
    (hp : IsPer g) (h1 : ∫⁻ z, n z ≠ ∞) (h2 : ∫⁻ x in unitCell, g x ^ 2 ≠ ∞) :
    ∀ᵐ x, lcv n g x < ∞ := by
  refine ae_of_ae_cell (fun x k => by rw [isPer_lcv n hp x k]) ?_
  have h := ae_lt_top ((measurable_lcv hn hg).pow_const 2) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top h1) h2) (lintegral_lcv_sq_le hn hg hp))
  filter_upwards [h] with x hx
  exact lt_top_iff_ne_top.2 fun h0 => by simp [h0] at hx

/-! ### Convolutions -/

/-- Measurable periodic functions in `L²` of a period. -/
structure PerL2 (f : Plane → ℝ) : Prop where
  meas : Measurable f
  per : IsPer f
  fin : eLpNorm f 2 (volume.restrict unitCell) ≠ ∞

variable {f g : Plane → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of `L²` of a period. -/
@[expose] noncomputable def cellNorm (f : Plane → E) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict unitCell)

theorem PerL2.memLp (h : PerL2 f) : MemLp f 2 (volume.restrict unitCell) :=
  h.fin.lt_top

theorem PerL2.lintegral_sq_ne_top (h : PerL2 f) : ∫⁻ x in unitCell, ‖f x‖ₑ ^ 2 ≠ ∞ := by
  rw [← Spaces.eLpNorm_two_sq h.meas.aestronglyMeasurable]
  exact ENNReal.pow_ne_top h.fin

/-- The convolution of the kernel `K` with `f`. -/
@[expose] noncomputable def cv (K : Plane → E) (f : Plane → ℝ) (x : Plane) : E :=
  ∫ y, f y • K (x - y)

theorem cv_eq (K : Plane → E) (f : Plane → ℝ) (x : Plane) :
    cv K f x = ∫ z, f (x - z) • K z := by
  rw [cv, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

theorem isPer_cv (K : Plane → E) (h : IsPer f) : IsPer (cv K f) := fun x k => by
  rw [cv_eq, cv_eq]
  exact integral_congr_ae (.of_forall fun y => by simp only [add_sub_right_comm, h _ k])

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_cv {K : Plane → E} (hK : Measurable K) (hf : Measurable f) :
    Measurable (cv K f) := by
  have h : StronglyMeasurable fun p : Plane × Plane => f p.2 • K (p.1 - p.2) :=
    ((hf.comp measurable_snd).smul (hK.comp measurable_sub)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem enorm_cv_le (K : Plane → E) (f : Plane → ℝ) (x : Plane) :
    ‖cv K f x‖ₑ ≤ lcv (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [enorm_smul, mul_comm]

theorem cellNorm_cv_le {K : Plane → E} (hK : Measurable K) (h : PerL2 f) :
    cellNorm (cv K f) ≤ (∫⁻ z, ‖K z‖ₑ) * cellNorm f := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rw [cellNorm, cellNorm, mul_pow,
    Spaces.eLpNorm_two_sq (measurable_cv hK h.meas).aestronglyMeasurable,
    Spaces.eLpNorm_two_sq h.meas.aestronglyMeasurable]
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_lcv_sq_le hK.enorm h.meas.enorm
    fun x k => by rw [h.per x k])
  exact pow_le_pow_left' (enorm_cv_le K f x) 2

theorem ae_integrable_cv {K : Plane → E} (hK : Measurable K) (hKi : Integrable K) (h : PerL2 f) :
    ∀ᵐ x, Integrable fun y => f y • K (x - y) := by
  filter_upwards [ae_lcv_lt_top hK.enorm h.meas.enorm (fun x k => by rw [h.per x k])
    hKi.hasFiniteIntegral.ne h.lintegral_sq_ne_top] with x hx
  refine ⟨((h.meas.smul (hK.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) hx
  rw [enorm_smul, mul_comm]

theorem PerL2.cv {K : Plane → ℝ} (hK : Measurable K) (hKi : Integrable K) (h : PerL2 f) :
    PerL2 (cv K f) :=
  ⟨measurable_cv hK h.meas, isPer_cv K h.per, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hKi.hasFiniteIntegral.ne h.fin) (cellNorm_cv_le hK h)⟩

theorem PerL2.add (h : PerL2 f) (h' : PerL2 g) : PerL2 (fun x => f x + g x) :=
  ⟨h.meas.add h'.meas, fun x k => by simp only [h.per x k, h'.per x k],
    (h.memLp.add h'.memLp).eLpNorm_ne_top⟩

theorem PerL2.const_mul (h : PerL2 f) (c : ℝ) : PerL2 (fun x => c * f x) :=
  ⟨h.meas.const_mul c, fun x k => by simp only [h.per x k],
    (h.memLp.const_mul c).eLpNorm_ne_top⟩

theorem perL2_const (c : ℝ) : PerL2 fun _ => c :=
  ⟨measurable_const, fun _ _ => rfl, (memLp_const c).eLpNorm_ne_top⟩

theorem PerL2.integrableOn (h : PerL2 f) : Integrable f (volume.restrict unitCell) :=
  h.memLp.integrable one_le_two

/-- The mean of the convolution. -/
theorem integral_cv {K : Plane → ℝ} (hK : Measurable K) (hKi : Integrable K) (h : PerL2 f) :
    ∫ x in unitCell, cv K f x = (∫ z, K z) * ∫ x in unitCell, f x := by
  have hm : Measurable fun p : Plane × Plane => f (p.1 - p.2) • K p.2 :=
    (h.meas.comp measurable_sub).smul (hK.comp measurable_snd)
  have hi : Integrable (fun p : Plane × Plane => f (p.1 - p.2) • K p.2)
      ((volume.restrict unitCell).prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    have hle : ∫⁻ x in unitCell, lcv (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x ≤
        (∫⁻ x in unitCell, lcv (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x ^ 2) + 1 := by
      calc _ ≤ ∫⁻ x in unitCell, (lcv (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x ^ 2 + 1) := by
            refine lintegral_mono fun x => ?_
            generalize lcv (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x = t
            rcases le_total t 1 with ht | ht
            · exact ht.trans le_add_self
            · exact (le_self_pow₀ ht two_ne_zero).trans le_self_add
        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) hle) (ENNReal.add_lt_top.2
      ⟨lt_of_le_of_lt (lintegral_lcv_sq_le hK.enorm h.meas.enorm fun x k => by rw [h.per x k])
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top hKi.hasFiniteIntegral.ne)
          h.lintegral_sq_ne_top).lt_top, ENNReal.one_lt_top⟩)
    refine lintegral_congr fun x => ?_
    rw [lcv_eq]
    exact lintegral_congr fun z => by rw [enorm_smul, mul_comm]
  simp only [cv_eq]
  rw [integral_integral_swap hi, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e := integral_translate h.per (-z)
  simp only [← sub_eq_add_neg] at e
  simp only [smul_eq_mul]
  rw [integral_mul_const, e, mul_comm]

theorem ae_cv_add {K : Plane → E} (hK : Measurable K) (hKi : Integrable K) (h : PerL2 f)
    (h' : PerL2 g) (c : ℝ) : cv K (fun x => f x + c * g x) =ᵐ[volume]
      fun x => cv K f x + c • cv K g x := by
  filter_upwards [ae_integrable_cv hK hKi h, ae_integrable_cv hK hKi h'] with x h1 h2
  rw [cv, cv, cv, ← integral_smul, ← integral_add h1 (h2.fun_smul c)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [add_smul, mul_smul]

/-! ### The kernels -/

theorem measurable_gradient (u : Plane → ℝ) : Measurable (∇ u) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ u)

/-- The resolvent identity for the convolutions. -/
theorem cv_resolvent {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : PerL2 f) :
    cv (yukawa t) f =ᵐ[volume] cv (yukawa s) (fun x => f x + (s - t) * cv (yukawa t) f x) := by
  have ms := Res.measurable_yukawa s
  have mt := Res.measurable_yukawa t
  have is := Kernels.integrable_yukawa hs
  have it := Kernels.integrable_yukawa ht
  have hT := h.cv mt it
  refine EventuallyEq.trans ?_ (ae_cv_add ms is h hT (s - t)).symm
  -- absolute convergence of the double integral
  have hg2 := lintegral_lcv_sq_le mt.enorm h.meas.enorm fun x k => by rw [h.per x k]
  have hfin := ae_lcv_lt_top ms.enorm (measurable_lcv mt.enorm h.meas.enorm)
    (isPer_lcv _ fun x k => by rw [h.per x k]) is.hasFiniteIntegral.ne
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top it.hasFiniteIntegral.ne)
      h.lintegral_sq_ne_top) hg2)
  filter_upwards [ae_integrable_cv ms is h, ae_integrable_cv mt it h, hfin] with x h1 h2 h3
  have hm : Measurable fun p : Plane × Plane =>
      yukawa s (x - p.1) * (f p.2 * yukawa t (p.1 - p.2)) :=
    (ms.comp (measurable_const.sub measurable_fst)).mul
      ((h.meas.comp measurable_snd).mul (mt.comp measurable_sub))
  have hi : Integrable (fun p : Plane × Plane =>
      yukawa s (x - p.1) * (f p.2 * yukawa t (p.1 - p.2))) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun w => ?_) h3
    have hw : Measurable fun y => ‖yukawa t (w - y)‖ₑ * ‖f y‖ₑ :=
      (mt.enorm.comp (measurable_const.sub measurable_id)).mul h.meas.enorm
    rw [lcv, ← lintegral_const_mul _ hw]
    refine lintegral_congr fun y => ?_
    rw [enorm_mul, enorm_mul, mul_comm ‖f y‖ₑ]
  have e1 : cv (yukawa s) (cv (yukawa t) f) x =
      ∫ y, f y * ∫ z, yukawa t (x - y - z) * yukawa s z := by
    have e2 : cv (yukawa s) (cv (yukawa t) f) x =
        ∫ w, ∫ y, yukawa s (x - w) * (f y * yukawa t (w - y)) := by
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [cv, smul_eq_mul]
      rw [mul_comm, ← integral_const_mul]
    rw [e2, integral_integral_swap hi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [sub_sub_cancel, sub_right_comm]
    ring
  rw [e1, smul_eq_mul, ← integral_const_mul, cv, cv, ← sub_eq_iff_eq_add', ← integral_sub h2 h1]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume x] with y hy
  have h4 := Kernels.yukawa_sub_yukawa ht hs (sub_ne_zero.2 (Ne.symm hy))
  simp only [smul_eq_mul]
  rw [← mul_sub, h4]
  ring

/-! ### The contraction -/

/-- `(1-Δ)⁻¹` is a contraction on the functions with mean zero. -/
theorem exists_contraction : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ f : Plane → ℝ, PerL2 f →
    ∫ x in unitCell, f x = 0 →
      cellNorm (cv (yukawa 1) f) ≤ ENNReal.ofReal (1 - c) * cellNorm f := by
  obtain ⟨c, hc, hc2, hlow⟩ := Harmonic.exists_lower_bound
  refine ⟨c, hc, hc2, fun f h h0 => ?_⟩
  set S : Set Plane := (fun z => -z) ⁻¹' unitCell with hS
  have hSm : MeasurableSet S := BgMean.measurableSet_unitCell.preimage measurable_neg
  have hSv : volume S = 1 := by
    rw [hS, (Measure.measurePreserving_neg volume).measure_preimage
      BgMean.measurableSet_unitCell.nullMeasurableSet, ← Measure.restrict_apply_univ]
    exact measure_univ
  set I : Plane → ℝ := S.indicator fun _ => c with hI
  have hIm : Measurable I := measurable_const.indicator hSm
  have hIi : Integrable I := (integrable_indicator_iff hSm).2 (integrableOn_const (by simp [hSv]))
  have m1 := Res.measurable_yukawa 1
  have i1 := Kernels.integrable_yukawa one_pos
  -- the constant kernel gives zero
  have hz (x : Plane) : cv I f x = 0 := by
    have e1 : cv I f x = ∫ y, unitCell.indicator (fun y => f (y + x) * c) y := by
      rw [cv, ← integral_add_right_eq_self _ x]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have e2 : x - (y + x) = -y := by abel
      simp only [e2, hI, smul_eq_mul]
      by_cases hy : y ∈ unitCell
      · rw [indicator_of_mem hy, indicator_of_mem (by simpa [hS] using hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (by simpa [hS] using hy), mul_zero]
    rw [e1, integral_indicator BgMean.measurableSet_unitCell, integral_mul_const,
      integral_translate h.per, h0, zero_mul]
  have e : cv (yukawa 1) f =ᵐ[volume] cv (fun z => yukawa 1 z - I z) f := by
    filter_upwards [ae_integrable_cv m1 i1 h, ae_integrable_cv hIm hIi h] with x h1 h2
    rw [← sub_zero (cv (yukawa 1) f x), ← hz x, cv, cv, cv, ← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul, mul_sub]
  have hpos : ∀ᵐ z, 0 ≤ yukawa 1 z - I z := by
    filter_upwards [Kernels.ae_ne_zero] with z hz0
    by_cases hzS : z ∈ S
    · rw [hI, indicator_of_mem hzS]
      refine sub_nonneg.2 (hlow z ?_ hz0)
      have := BgMean.norm_le_of_mem_unitCell (x := -z) hzS
      rw [norm_neg] at this
      linarith
    · rw [hI, indicator_of_notMem hzS, sub_zero]
      exact Kernels.yukawa_nonneg 1 z
  have hmass : ∫⁻ z, ‖yukawa 1 z - I z‖ₑ = ENNReal.ofReal (1 - c) := by
    have e3 : ∫ z, (yukawa 1 z - I z) = 1 - c := by
      rw [integral_sub i1 hIi, Kernels.integral_yukawa one_pos, hI, integral_indicator hSm,
        setIntegral_const, measureReal_def, hSv]
      simp
    have i3 : Integrable fun z => yukawa 1 z - I z := i1.sub hIi
    rw [← e3, ofReal_integral_eq_lintegral_ofReal i3 hpos]
    exact lintegral_congr_ae (hpos.mono fun z hz => Real.enorm_of_nonneg hz)
  rw [cellNorm, eLpNorm_congr_ae (ae_restrict_of_ae e), ← hmass]
  exact cellNorm_cv_le (m1.sub hIm) h

/-- The operators `(t-Δ)⁻¹`, `0 < t ≤ 2`, are bounded on the functions with mean zero, uniformly
in `t`. -/
theorem exists_uniform_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) (f : Plane → ℝ), 0 < t → t ≤ 2 →
    PerL2 f → ∫ x in unitCell, f x = 0 →
      cellNorm (cv (yukawa t) f) ≤ ENNReal.ofReal C * cellNorm f := by
  obtain ⟨c, hc, hc2, H⟩ := exists_contraction
  have hc1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 (by linarith)
  refine ⟨c⁻¹, hc1, fun t f ht _ h h0 => ?_⟩
  have mt := Res.measurable_yukawa t
  have it := Kernels.integrable_yukawa ht
  rcases le_total 1 t with h1 | h1
  · refine (cellNorm_cv_le mt h).trans ?_
    rw [Res.lintegral_yukawa ht]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((inv_le_one_of_one_le₀ h1).trans hc1)) _
  · have hT := h.cv mt it
    have hT0 : ∫ x in unitCell, cv (yukawa t) f x = 0 := by
      rw [integral_cv mt it h, h0, mul_zero]
    have hW := h.add (hT.const_mul (1 - t))
    have hW0 : ∫ x in unitCell, (f x + (1 - t) * cv (yukawa t) f x) = 0 := by
      rw [integral_add h.integrableOn (hT.const_mul (1 - t)).integrableOn, integral_const_mul, h0,
        hT0, mul_zero, add_zero]
    have h2 := H _ hW hW0
    rw [cellNorm, ← eLpNorm_congr_ae (ae_restrict_of_ae (cv_resolvent one_pos ht h))] at h2
    have h3 : cellNorm (fun x => f x + (1 - t) * cv (yukawa t) f x) ≤
        cellNorm f + cellNorm (cv (yukawa t) f) := by
      refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
      refine (eLpNorm_const_smul_le (c := 1 - t)).trans ?_
      refine mul_le_of_le_one_left zero_le ?_
      rw [Real.enorm_of_nonneg (by linarith)]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    have hA := h.fin
    have hB := hT.fin
    replace h2 : cellNorm (cv (yukawa t) f) ≤
        ENNReal.ofReal (1 - c) * (cellNorm f + cellNorm (cv (yukawa t) f)) := h2.trans (by gcongr)
    change cellNorm f ≠ ∞ at hA
    change cellNorm (cv (yukawa t) f) ≠ ∞ at hB
    generalize cellNorm (cv (yukawa t) f) = b at *
    generalize cellNorm f = a at *
    lift a to NNReal using hA
    lift b to NNReal using hB
    rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by linarith) (NNReal.coe_nonneg _)), NNReal.coe_add] at h2
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    nlinarith [NNReal.coe_nonneg a, NNReal.coe_nonneg b]

end PlanarDrift.FlowSpace
