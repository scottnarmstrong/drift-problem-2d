module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Model.SetupExchange
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Averages over the unit cell of covariances of linear functionals of random fields whose
covariances are periodic: the first part of Step 2 of the proof of Lemma 9.2, §9.1, in
physical variables. If `Γ(w) = ∫_{[0,1)²} cov[X(y), Y(y+w)] dy`, then the average over the
translations `t ∈ [0,1)²` of `cov[∫ X g(·-t), ∫ Y h(·-t)]` is `∫∫ g(p) h(q) Γ(q-p) dp dq`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace PlanarDrift.DensOctave

/-- The integral of a periodic function over a translated unit cell. -/
lemma setIntegral_unitCell_add {m : Plane → ℝ} (hm : ∀ k : Fin 2 → ℤ, ∀ x,
    m (x + latticePoint k) = m x) (a : Plane) :
    ∫ t in unitCell, m (t + a) = ∫ t in unitCell, m t := by
  let G : AddSubgroup Plane := AddMonoidHom.range (AddMonoidHom.mk' latticePoint fun k l => by
    ext i; simp [latticePoint])
  have hG (g : G) : ∃ k, latticePoint k = g := g.2
  have hc : Countable G := by
    refine Function.Surjective.countable (α := Fin 2 → ℤ)
      (f := fun k => ⟨latticePoint k, k, rfl⟩) ?_
    rintro ⟨-, k, rfl⟩
    exact ⟨k, rfl⟩
  have mem (g : G) (k : Fin 2 → ℤ) (hk : latticePoint k = g) (x : Plane) :
      g +ᵥ x ∈ unitCell ↔ ∀ i, ⌊x i⌋ = -k i := by
    have e (i : Fin 2) : ((g : Plane) + x) i = x i + k i := by
      rw [← hk, add_comm]; simp [latticePoint]
    rw [AddSubgroup.vadd_def, vadd_eq_add]
    refine forall_congr' fun i => ?_
    rw [e, Int.floor_eq_iff, Int.cast_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 : IsAddFundamentalDomain G unitCell (volume : Measure Plane) := by
    refine IsAddFundamentalDomain.mk' BgMean.measurableSet_unitCell.nullMeasurableSet fun x => ?_
    refine ⟨⟨latticePoint fun i => -⌊x i⌋, _, rfl⟩, ?_, fun g hg => ?_⟩
    · refine (mem _ (fun i => -⌊x i⌋) rfl x).2 fun i => by simp
    · obtain ⟨k, hk⟩ := hG g
      have h2 := (mem g k hk x).1 hg
      refine Subtype.ext ?_
      rw [← hk]
      congr 1
      funext i
      have := h2 i
      omega
  have hinv : ∀ (g : G) (x : Plane), m (g +ᵥ x) = m x := by
    intro g x
    obtain ⟨k, hk⟩ := hG g
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hk, add_comm, hm]
  have h2 : IsAddFundamentalDomain G ((fun t => t + a) '' unitCell) (volume : Measure Plane) := by
    have := h1.vadd_of_comm a
    have e : a +ᵥ unitCell = (fun t => t + a) '' unitCell := by
      ext x; simp only [mem_vadd_set, mem_image, vadd_eq_add, add_comm]
    rwa [e] at this
  rw [← (h2.setIntegral_eq h1 hinv)]
  exact ((measurePreserving_add_right volume a).setIntegral_image_emb
    (MeasurableEquiv.addRight a).measurableEmbedding m unitCell).symm

section fields

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Plane → ℝ} {M : ℝ}

/-- The averaged covariance of two fields, the numbers of (1.1) before the last integration. -/
@[expose] noncomputable def avgCov (μ : Measure Ω) (X Y : Ω → Plane → ℝ) (w : Plane) : ℝ :=
  ∫ y in unitCell, cov[fun ω => X ω y, fun ω => Y ω (y + w); μ]

lemma measurable_cov (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y)) :
    Measurable fun q : Plane × Plane => cov[fun ω => X ω q.1, fun ω => Y ω q.2; μ] := by
  have h1 {Z : Ω → Plane → ℝ} (h : Measurable (Function.uncurry Z)) :
      Measurable fun x => ∫ ω, Z ω x ∂μ :=
    (h.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  have h2 : Measurable fun p : Ω × Plane × Plane =>
      (X p.1 p.2.1 - ∫ ω, X ω p.2.1 ∂μ) * (Y p.1 p.2.2 - ∫ ω, Y ω p.2.2 ∂μ) :=
    ((hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      ((h1 hX).comp (measurable_fst.comp measurable_snd))).mul
      ((hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
      ((h1 hY).comp (measurable_snd.comp measurable_snd)))
  exact (h2.stronglyMeasurable.integral_prod_left (μ := μ)).measurable

lemma abs_cov_le_sq {U V : Ω → ℝ} (hU : ∀ ω, |U ω| ≤ M) (hV : ∀ ω, |V ω| ≤ M) :
    |cov[U, V; μ]| ≤ (2 * M) ^ 2 := by
  have h1 {W : Ω → ℝ} (hW : ∀ ω, |W ω| ≤ M) (ω : Ω) : |W ω - ∫ ω', W ω' ∂μ| ≤ 2 * M := by
    have h2 : |∫ ω', W ω' ∂μ| ≤ M := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := W) (.of_forall hW)
      rwa [probReal_univ, mul_one] at this
    exact (abs_sub _ _).trans (by linarith [hW ω])
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (U ω - ∫ ω', U ω' ∂μ) * (V ω - ∫ ω', V ω' ∂μ)) (C := (2 * M) ^ 2)
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (h1 hU ω) (h1 hV ω) (abs_nonneg _) ((abs_nonneg _).trans (h1 hU ω)))
  rwa [probReal_univ, mul_one] at h

lemma measurable_avgCov (hX : Measurable (Function.uncurry X))
    (hY : Measurable (Function.uncurry Y)) : Measurable (avgCov μ X Y) := by
  have h : Measurable fun q : Plane × Plane => cov[fun ω => X ω q.2, fun ω => Y ω (q.2 + q.1); μ] :=
    (measurable_cov (μ := μ) hX hY).comp
      (measurable_snd.prodMk (measurable_snd.add measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict unitCell)).measurable

omit [IsProbabilityMeasure μ] in
lemma abs_avgCov_le {A : ℝ} {w : Plane}
    (h : ∀ y, |cov[fun ω => X ω y, fun ω => Y ω (y + w); μ]| ≤ A) : |avgCov μ X Y w| ≤ A := by
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure Plane).restrict unitCell)
    (f := fun y => cov[fun ω => X ω y, fun ω => Y ω (y + w); μ]) (.of_forall h)
  rwa [probReal_univ, mul_one] at this

omit [IsProbabilityMeasure μ] in
/-- The average of `cov[X(p+t), Y(q+t)]`. -/
lemma integral_cov_add (hs : ∀ (k : Fin 2 → ℤ) p q,
    cov[fun ω => X ω (p + latticePoint k), fun ω => Y ω (q + latticePoint k); μ] =
      cov[fun ω => X ω p, fun ω => Y ω q; μ]) (p q : Plane) :
    ∫ t in unitCell, cov[fun ω => X ω (p + t), fun ω => Y ω (q + t); μ] =
      avgCov μ X Y (q - p) := by
  have h := setIntegral_unitCell_add
    (m := fun y => cov[fun ω => X ω y, fun ω => Y ω (y + (q - p)); μ]) (fun k y => by
      have := hs k y (y + (q - p))
      rw [← this]
      congr 3
      funext ω
      congr 1
      abel) p
  rw [avgCov, ← h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  congr 2
  · funext ω; rw [add_comm]
  · funext ω
    congr 1
    abel

variable {g h : Plane → ℝ}

/-- The covariance of `∫ X g(·-t)` and `∫ Y h(·-t)`. -/
lemma cov_pairing (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y))
    (hXM : ∀ ω x, |X ω x| ≤ M) (hYM : ∀ ω x, |Y ω x| ≤ M) (hg : Measurable g) (hh : Measurable h)
    (hgi : Integrable g) (hhi : Integrable h) (t : Plane) :
    cov[fun ω => ∫ p, X ω p * g (p - t), fun ω => ∫ q, Y ω q * h (q - t); μ] =
      ∫ r : Plane × Plane, g r.1 * h r.2 *
        cov[fun ω => X ω (r.1 + t), fun ω => Y ω (r.2 + t); μ] := by
  have bd {Z : Ω → Plane → ℝ} (hZ : ∀ ω x, |Z ω x| ≤ M) (f : Plane → ℝ) (ω : Ω) :
      ∫⁻ p, ‖Z ω p * f (p - t)‖ₑ ≤ ENNReal.ofReal M * ∫⁻ p, ‖f p‖ₑ := by
    calc _ ≤ ∫⁻ p, ENNReal.ofReal M * ‖f (p - t)‖ₑ := lintegral_mono fun p => by
          rw [enorm_mul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hZ ω p)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun p => ‖f p‖ₑ) t]
  have hA : ENNReal.ofReal M * ((∫⁻ p, ‖g p‖ₑ) + ∫⁻ p, ‖h p‖ₑ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hgi.2.ne, hhi.2.ne⟩)
  rw [cov_integral (ν := (volume : Measure Plane)) (κ := (volume : Measure Plane))
    (X := fun ω p => X ω p * g (p - t)) (Y := fun ω p => Y ω p * h (p - t))
    (hX.mul (hg.comp (measurable_snd.sub_const t))) (hY.mul (hh.comp (measurable_snd.sub_const t)))
    hA (fun ω => (bd hXM g ω).trans (by gcongr; exact le_self_add))
    fun ω => (bd hYM h ω).trans (by gcongr; exact le_add_self)]
  rw [← integral_add_right_eq_self _ ((t, t) : Plane × Plane)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
  rw [covariance_mul_const_left, covariance_mul_const_right]
  ring

/-- The average over the unit cell of the covariance of two linear functionals. -/
lemma integral_cov_pairing (hX : Measurable (Function.uncurry X))
    (hY : Measurable (Function.uncurry Y)) (hXM : ∀ ω x, |X ω x| ≤ M) (hYM : ∀ ω x, |Y ω x| ≤ M)
    (hs : ∀ (k : Fin 2 → ℤ) p q,
      cov[fun ω => X ω (p + latticePoint k), fun ω => Y ω (q + latticePoint k); μ] =
        cov[fun ω => X ω p, fun ω => Y ω q; μ])
    (hg : Measurable g) (hh : Measurable h) (hgi : Integrable g) (hhi : Integrable h) :
    ∫ t in unitCell, cov[fun ω => ∫ p, X ω p * g (p - t), fun ω => ∫ q, Y ω q * h (q - t); μ] =
      ∫ r : Plane × Plane, g r.1 * h r.2 * avgCov μ X Y (r.2 - r.1) := by
  simp only [cov_pairing hX hY hXM hYM hg hh hgi hhi]
  have hm : Measurable fun q : Plane × Plane × Plane =>
      cov[fun ω => X ω (q.2.1 + q.1), fun ω => Y ω (q.2.2 + q.1); μ] :=
    (measurable_cov (μ := μ) hX hY).comp (((measurable_fst.comp measurable_snd).add
      measurable_fst).prodMk ((measurable_snd.comp measurable_snd).add measurable_fst))
  have hi : Integrable (fun q : Plane × Plane × Plane => g q.2.1 * h q.2.2 *
      cov[fun ω => X ω (q.2.1 + q.1), fun ω => Y ω (q.2.2 + q.1); μ])
      ((volume.restrict unitCell).prod volume) := by
    have h1 : Integrable (fun q : Plane × Plane × Plane => g q.2.1 * h q.2.2)
        ((volume.restrict unitCell).prod volume) := (hgi.mul_prod hhi).comp_snd _
    exact h1.mul_bdd (c := (2 * M) ^ 2) hm.aestronglyMeasurable
      (.of_forall fun q => abs_cov_le_sq (fun ω => hXM ω _) fun ω => hYM ω _)
  rw [integral_integral_swap (f := fun t (r : Plane × Plane) => g r.1 * h r.2 *
      cov[fun ω => X ω (r.1 + t), fun ω => Y ω (r.2 + t); μ]) hi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only
  rw [integral_const_mul, integral_cov_add hs]

end fields

end PlanarDrift.DensOctave
