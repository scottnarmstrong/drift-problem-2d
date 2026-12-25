module

public import PlanarDrift.Proofs.Good.Dirichlet.DualSol
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The two kinds of fields in the pairing over the Whitney squares, in the proof of Proposition 4.6
(§8.2): `NB U G α` says that `G` is bounded by `α` in the norms of order `-1/10`
of the Whitney squares, `PB U Ψ β` that `Ψ` is bounded by `β` in those of order `1/10`. The
integral of `G · Ψ` is `NB.pairing`; then the fields which occur in the proof. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WDir

variable {U V : Set Plane}

/-- The square with centre `y` and side `l` is a Whitney square of `U`. -/
structure IsWh (U : Set Plane) (y : Plane) (l : ℝ) : Prop where
  pos : 0 < l
  sub : openSquare y (4 * l) ⊆ U
  dist : ∀ x ∈ openSquare y (2 * l), l ≤ infDist x Uᶜ ∧ infDist x Uᶜ ≤ 8 * l

lemma IsWh.sub_two {y : Plane} {l : ℝ} (h : IsWh U y l) : openSquare y (2 * l) ⊆ U :=
  (Hoelder.openSquare_mono y (by linarith [h.pos])).trans h.sub

lemma IsWh.sub_self {y : Plane} {l : ℝ} (h : IsWh U y l) :
    openSquare y l ⊆ openSquare y (2 * l) := Hoelder.openSquare_mono y (by linarith [h.pos])

lemma IsWh.sub_one {y : Plane} {l : ℝ} (h : IsWh U y l) : openSquare y l ⊆ U :=
  h.sub_self.trans h.sub_two

/-- Bounds in the norms of order `-1/10`. -/
structure NB (U : Set Plane) (G : Plane → Plane) (α : Plane → ℝ≥0∞) : Prop where
  memLp : MemLp G 2 (volume.restrict U)
  aem : AEMeasurable α (volume.restrict U)
  bound : ∀ y l, IsWh U y l → ENNReal.ofReal l * negNorm (1 / 10) y l G ≤
    ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) * l2 (openSquare y (2 * l)) α

/-- Bounds in the norms of order `1/10`. -/
structure PB (U : Set Plane) (Ψ : Plane → Plane) (β : Plane → ℝ≥0∞) : Prop where
  memLp : MemLp Ψ 2 (volume.restrict U)
  aem : AEMeasurable β (volume.restrict U)
  bound : ∀ y l, IsWh U y l → ENNReal.ofReal l * posNorm (1 / 10) y l Ψ ≤
    l2 (openSquare y (2 * l)) β

/-- The sum over the Whitney squares. -/
lemma exists_pairing : ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U →
    ∀ G Ψ α β, NB U G α → PB U Ψ β →
    ENNReal.ofReal |∫ x in U, ⟪G x, Ψ x⟫| ≤
      ENNReal.ofReal C * l2 U α * l2 U (fun x => wt U x * β x) := by
  obtain ⟨C, hC, h⟩ := Good.WhitneyPairing.proof
  refine ⟨C, hC, fun U hU hb G Ψ α β hG hΨ => ?_⟩
  rw [l2_wt]
  exact h U hU hb G Ψ α β hG.memLp hΨ.memLp hG.aem hΨ.aem fun y l hl h1 h2 =>
    ⟨hG.bound y l ⟨hl, h1, h2⟩, hΨ.bound y l ⟨hl, h1, h2⟩⟩

lemma l2_add_two (V : Set Plane) (a b : Plane → ℝ≥0∞) :
    l2 V a + l2 V b ≤ l2 V (fun x => 2 * (a x + b x)) := by
  rw [l2_const_mul (by simp), two_mul]
  exact add_le_add (l2_mono_ae (.of_forall fun _ => le_self_add))
    (l2_mono_ae (.of_forall fun _ => le_add_self))

lemma one_le_side {y : Plane} {l : ℝ} (hU : U ⊆ openSquare 0 1) (h : IsWh U y l) :
    1 ≤ ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) := by
  have h1 : l ≤ 1 := by
    have h2 : y ∈ openSquare y (2 * l) := fun i => by simpa using h.pos
    exact (h.dist y h2).1.trans (infDist_le_one hU (h.sub_two h2))
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.pos h1 (by norm_num))

lemma NB.of_memLp (hU : U ⊆ openSquare 0 1) {G : Plane → Plane}
    (hG : MemLp G 2 (volume.restrict U)) : NB U G (fun x => ‖G x‖ₑ) where
  memLp := hG
  aem := hG.aestronglyMeasurable.enorm
  bound y l h := by
    have hG' := hG.mono_measure (Measure.restrict_mono_set volume h.sub_one)
    calc _ ≤ ENNReal.ofReal l * avgNorm 2 y l G :=
          mul_le_mul' le_rfl (Norms.negNorm_le_avgNorm h.pos _ hG')
      _ = l2 (openSquare y l) (fun x => ‖G x‖ₑ) := mul_avgNorm h.pos hG'.aestronglyMeasurable
      _ ≤ l2 (openSquare y (2 * l)) (fun x => ‖G x‖ₑ) := l2_mono_set h.sub_self _
      _ ≤ _ := le_mul_of_one_le_left' (one_le_side hU h)

lemma NB.sub {G G' : Plane → Plane} {α α' : Plane → ℝ≥0∞} (h : NB U G α) (h' : NB U G' α') :
    NB U (fun x => G x - G' x) (fun x => 2 * (α x + α' x)) where
  memLp := h.memLp.sub h'.memLp
  aem := (h.aem.add h'.aem).const_mul 2
  bound y l hW := by
    have hm := Measure.restrict_mono_set volume hW.sub_one
    refine (mul_le_mul' le_rfl (Norms.negNorm_sub_le _ (h.memLp.mono_measure hm)
      (h'.memLp.mono_measure hm))).trans ?_
    rw [mul_add]
    refine (add_le_add (h.bound y l hW) (h'.bound y l hW)).trans ?_
    rw [← mul_add]
    exact mul_le_mul' le_rfl (l2_add_two _ _ _)

lemma NB.congr_ae {G G' : Plane → Plane} {α : Plane → ℝ≥0∞} (h : NB U G α)
    (hG : G =ᵐ[volume.restrict U] G') : NB U G' α where
  memLp := h.memLp.ae_eq hG
  aem := h.aem
  bound y l hW := by
    rw [← Norms.negNorm_congr _ (ae_mono (Measure.restrict_mono_set volume hW.sub_one) hG)]
    exact h.bound y l hW

/-- A factor `ℓ` pays for the weight. -/
lemma side_mul_le {y : Plane} {l : ℝ} (h : IsWh U y l) (b : Plane → ℝ≥0∞) :
    ENNReal.ofReal l * l2 (openSquare y (2 * l)) b ≤
      l2 (openSquare y (2 * l)) (fun x => ds U x * b x) := by
  rw [← l2_const_mul ENNReal.ofReal_ne_top]
  exact l2_mono (Norms.isOpen_openSquare _ _).measurableSet fun x hx =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (h.dist x hx).1) le_rfl

lemma side_rpow_mul_le {y : Plane} {l : ℝ} (h : IsWh U y l) (b : Plane → ℝ≥0∞) :
    ENNReal.ofReal l * (ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) * l2 (openSquare y (2 * l)) b) ≤
      l2 (openSquare y (2 * l)) (fun x => ds U x * (8 * wt U x * b x)) := by
  refine le_trans (mul_le_mul' le_rfl ?_) (side_mul_le h _)
  rw [← l2_const_mul ENNReal.ofReal_ne_top]
  exact l2_mono (Norms.isOpen_openSquare _ _).measurableSet fun x hx =>
    mul_le_mul' (rpow_side_le h.pos (h.dist x hx).1 (h.dist x hx).2) le_rfl

lemma l2_wt_ds (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) (b : Plane → ℝ≥0∞) :
    l2 U (fun x => wt U x * (ds U x * b x)) ≤ l2 U b :=
  l2_mono hUo.measurableSet fun x hx => by
    rw [← mul_assoc]; exact mul_le_of_le_one_left' (wt_mul_ds_le hUo hU hx)

lemma l2_wt_ds_wt (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) (b : Plane → ℝ≥0∞) :
    l2 U (fun x => wt U x * (ds U x * (8 * wt U x * b x))) ≤ 8 * l2 U b := by
  rw [← l2_const_mul (by simp)]
  refine l2_mono hUo.measurableSet fun x hx => ?_
  calc _ = ds U x * wt U x ^ 2 * (8 * b x) := by ring
    _ ≤ _ := mul_le_of_le_one_left' (ds_mul_wt_sq_le hUo hU hx)

/-- A field is of the second kind if its local norms are bounded by two functions. -/
lemma PB.mk_two {Ψ : Plane → Plane} {a b : Plane → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hΨ : MemLp Ψ 2 (volume.restrict U)) (ha : AEMeasurable a (volume.restrict U))
    (hb : AEMeasurable b (volume.restrict U))
    (h : ∀ y l, IsWh U y l → ENNReal.ofReal l * posNorm (1 / 10) y l Ψ ≤
      c * (l2 (openSquare y (2 * l)) a + l2 (openSquare y (2 * l)) b)) :
    ∃ β, PB U Ψ β ∧ l2 U (fun x => wt U x * β x) ≤
      2 * c * (l2 U (fun x => wt U x * a x) + l2 U (fun x => wt U x * b x)) := by
  have hw := (measurable_wt U).aemeasurable (μ := volume.restrict U)
  refine ⟨fun x => c * (2 * (a x + b x)), ⟨hΨ, ((ha.add hb).const_mul 2).const_mul c,
    fun y l hW => ?_⟩, ?_⟩
  · rw [l2_const_mul hc]
    exact (h y l hW).trans (mul_le_mul' le_rfl (l2_add_two _ _ _))
  · refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (l2_add_le (hw.mul ha) (hw.mul hb)))
    rw [← l2_const_mul (ENNReal.mul_ne_top (by simp) hc)]
    congr 1
    funext x
    ring

lemma l2_enorm_apply_le (V : Set Plane) (a : Plane → ℝ≥0∞) (f : Plane → Plane) (i : Fin 2) :
    l2 V (fun x => a x * ‖f x i‖ₑ) ≤ l2 V (fun x => a x * ‖f x‖ₑ) :=
  l2_mono_ae (.of_forall fun x => mul_le_mul' le_rfl
    (enorm_le_iff_norm_le.2 (PiLp.norm_apply_le (f x) i)))

/-- The gradient of `h ∈ H²(U)`. -/
lemma exists_pb_h2 (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ h ph H, IsH2 U h ph H → ∃ β, PB U ph β ∧
      l2 U (fun x => wt U x * β x) ≤ ENNReal.ofReal C * h2Norm U h ph H := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_weight_h1 hL hU
  obtain ⟨C₂, hC₂, h2⟩ := exists_pos_field
  refine ⟨4 * C₂ * (2 * C₁ + 1), by positivity, fun h ph H hh => ?_⟩
  have hm : ∀ i, AEMeasurable (fun x => ‖H i x‖ₑ) (volume.restrict U) := fun i =>
    (hh.grad i).gradMemLp.aestronglyMeasurable.enorm
  have hw := (measurable_wt U).aemeasurable (μ := volume.restrict U)
  have hpm := hh.isH1.gradMemLp.aestronglyMeasurable
  obtain ⟨β, hβ, hβ2⟩ := PB.mk_two (U := U) (Ψ := ph) (a := fun x => ‖ph x‖ₑ)
    (b := fun x => ds U x * (2 * (‖H 0 x‖ₑ + ‖H 1 x‖ₑ))) (c := ENNReal.ofReal C₂)
    ENNReal.ofReal_ne_top hh.isH1.gradMemLp hpm.enorm
    ((measurable_ds U).aemeasurable.mul (((hm 0).add (hm 1)).const_mul 2)) fun y l hW => by
      refine (h2 y l hW.pos ph H fun i => IsH1.mono (Norms.isOpen_openSquare _ _) hW.sub_one
        (hh.grad i)).trans ?_
      refine mul_le_mul' le_rfl (add_le_add (l2_mono_set hW.sub_self _) ?_)
      refine le_trans (mul_le_mul' le_rfl ?_) (side_mul_le hW _)
      exact (add_le_add (l2_mono_set hW.sub_self _) (l2_mono_set hW.sub_self _)).trans
        (l2_add_two _ _ _)
  refine ⟨β, hβ, hβ2.trans ?_⟩
  set F := l2 U (fun x => ‖ph x‖ₑ) with hF
  set H0 := l2 U (fun x => ‖H 0 x‖ₑ) with hH0
  set H1 := l2 U (fun x => ‖H 1 x‖ₑ) with hH1
  have e1 : l2 U (fun x => wt U x * ‖ph x‖ₑ) ≤
      ENNReal.ofReal C₁ * (F + H0) + ENNReal.ofReal C₁ * (F + H1) := by
    have hcomp : ∀ i, l2 U (fun x => wt U x * ‖ph x i‖ₑ) ≤ ENNReal.ofReal C₁ *
        (F + l2 U (fun x => ‖H i x‖ₑ)) := fun i => by
      refine (h1 _ _ (hh.grad i)).trans (mul_le_mul' le_rfl (add_le_add ?_ le_rfl))
      simpa using l2_enorm_apply_le U (fun _ => 1) ph i
    have hmi : ∀ i, AEMeasurable (fun x => wt U x * ‖ph x i‖ₑ) (volume.restrict U) := fun i =>
      hw.mul (hh.grad i).memLp.aestronglyMeasurable.enorm
    refine le_trans ?_ ((l2_add_le (hmi 0) (hmi 1)).trans (add_le_add (hcomp 0) (hcomp 1)))
    refine l2_mono_ae (.of_forall fun x => ?_)
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (NormsPf.norm_le_components _)
  have e2 : l2 U (fun x => wt U x * (ds U x * (2 * (‖H 0 x‖ₑ + ‖H 1 x‖ₑ)))) ≤ 2 * (H0 + H1) := by
    refine (l2_wt_ds hL.isOpen hU _).trans ?_
    rw [l2_const_mul (by simp)]
    exact mul_le_mul' le_rfl (l2_add_le (hm 0) (hm 1))
  have e3 : F + (H0 + H1) ≤ h2Norm U h ph H := by
    rw [h2Norm, h1Norm, Fin.sum_univ_two, eLpNorm_eq_l2 hpm,
      eLpNorm_eq_l2 (hh.grad 0).gradMemLp.aestronglyMeasurable,
      eLpNorm_eq_l2 (hh.grad 1).gradMemLp.aestronglyMeasurable]
    exact add_le_add le_add_self le_rfl
  calc _ ≤ 2 * ENNReal.ofReal C₂ * ((ENNReal.ofReal C₁ * (F + H0) + ENNReal.ofReal C₁ * (F + H1)) +
          2 * (H0 + H1)) := mul_le_mul' le_rfl (add_le_add e1 e2)
    _ ≤ 2 * ENNReal.ofReal C₂ * (2 * (2 * ENNReal.ofReal C₁ + 1) * (F + (H0 + H1))) := by
        refine mul_le_mul' le_rfl ?_
        calc _ = 2 * ENNReal.ofReal C₁ * F + ENNReal.ofReal C₁ * (H0 + H1) +
              2 * (H0 + H1) := by ring
          _ ≤ (2 * ENNReal.ofReal C₁ * F + ENNReal.ofReal C₁ * (H0 + H1) + 2 * (H0 + H1)) +
              (2 * ENNReal.ofReal C₁ * F + 2 * F + 3 * (ENNReal.ofReal C₁ * (H0 + H1))) :=
              le_self_add
          _ = _ := by ring
    _ ≤ 2 * ENNReal.ofReal C₂ * (2 * (2 * ENNReal.ofReal C₁ + 1) * h2Norm U h ph H) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl e3)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        ring

end PlanarDrift.WDir
