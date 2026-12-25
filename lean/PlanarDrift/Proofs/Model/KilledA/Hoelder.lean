module

public import PlanarDrift.Statements.Bg.Regularity
public import PlanarDrift.Proofs.Model.KilledA.Sum
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! A Hölder bound inside the set for the solutions with the mass `θ + m 1_{ℝ²∖K}`, which does not
depend on `m`: `Bg.DriftHolder` in the interior of `K`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

/-- The bound for solutions in the square with side `l`. -/
@[expose] noncomputable def holderBound (θ X G l : ℝ) : ℝ :=
  l⁻¹ * √X + l * √(2 * G + 2 * θ ^ 2 * X)

/-- An estimate which holds for all solutions, and which passes to limits at every point. -/
@[expose] def HolderOn (C a H θ X G : ℝ) (V : Set Plane) (u : Plane → ℝ) : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → H * l ≤ 1 → closure (openSquare z l) ⊆ V →
    ∀ x ∈ openSquare z (l / 2), ∀ y ∈ openSquare z (l / 2), |u x| ≤ C * holderBound θ X G l ∧
      |u x - u y| ≤ C * holderBound θ X G l * (‖x - y‖ / l) ^ a

theorem HolderOn.mono {C a H θ X G : ℝ} {V V' : Set Plane} {u : Plane → ℝ}
    (h : HolderOn C a H θ X G V u) (hV : V' ⊆ V) : HolderOn C a H θ X G V' u :=
  fun z l hl hHl hzl => h z l hl hHl (hzl.trans hV)

theorem HolderOn.mono_data {C a H θ X G G' : ℝ} {V : Set Plane} {u : Plane → ℝ} (hC : 0 ≤ C)
    (hG : G ≤ G') (h : HolderOn C a H θ X G V u) : HolderOn C a H θ X G' V u := by
  intro z l hl hHl hzl x hx y hy
  have h1 : holderBound θ X G l ≤ holderBound θ X G' l := by
    unfold holderBound
    gcongr
  have h2 := h z l hl hHl hzl x hx y hy
  exact ⟨h2.1.trans (mul_le_mul_of_nonneg_left h1 hC), h2.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (by positivity))⟩

theorem HolderOn.of_tendsto {C a H θ X G : ℝ} {V : Set Plane} {un : ℕ → Plane → ℝ}
    {u : Plane → ℝ} (h : ∀ᶠ n in atTop, HolderOn C a H θ X G V (un n))
    (hu : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (u x))) : HolderOn C a H θ X G V u :=
  fun z l hl hHl hzl x hx y hy =>
    ⟨le_of_tendsto (hu x).abs (h.mono fun _ h => (h z l hl hHl hzl x hx y hy).1),
      le_of_tendsto ((hu x).sub (hu y)).abs (h.mono fun _ h => (h z l hl hHl hzl x hx y hy).2)⟩

theorem openSquare_subset_ball (z : Plane) {l : ℝ} (hl : 0 < l) :
    closure (openSquare z l) ⊆ Metric.closedBall z l := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_iff_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨hl.le, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 := hx 0
  have h1 := hx 1
  have e0 := sq_lt_sq' (by linarith [(abs_lt.1 h0).1]) (abs_lt.1 h0).2
  have e1 := sq_lt_sq' (by linarith [(abs_lt.1 h1).1]) (abs_lt.1 h1).2
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Small squares around a point of an open set. -/
theorem exists_square {V : Set Plane} (hV : IsOpen V) {x : Plane} (hx : x ∈ V) {H : ℝ}
    (hH : 0 ≤ H) : ∃ l, 0 < l ∧ H * l ≤ 1 ∧ closure (openSquare x l) ⊆ V := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hV x hx
  refine ⟨min (r / 2) (1 / (H + 1)), by positivity, ?_, ?_⟩
  · calc H * min (r / 2) (1 / (H + 1)) ≤ H * (1 / (H + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hH
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
  · refine (openSquare_subset_ball x (by positivity)).trans
      ((Metric.closedBall_subset_ball ?_).trans h)
    exact (min_le_left _ _).trans_lt (by linarith)

/-- The estimate gives continuity. -/
theorem HolderOn.continuousOn {C a H θ X G : ℝ} {V : Set Plane} {u : Plane → ℝ} (hV : IsOpen V)
    (ha : 0 < a) (hH : 0 ≤ H) (h : HolderOn C a H θ X G V u) : ContinuousOn u V := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨l, hl, hHl, hxl⟩ := exists_square hV hx hH
  have hn : openSquare x (l / 2) ∈ 𝓝 x :=
    (Spaces.isOpen_openSquare x (l / 2)).mem_nhds (Hoelder.self_mem_openSquare x (half_pos hl))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun y => norm_nonneg _)
    (g := fun y => C * holderBound θ X G l * (‖y - x‖ / l) ^ a) ?_ ?_
  · filter_upwards [hn] with y hy
    exact (h x l hl hHl hxl y hy x (Hoelder.self_mem_openSquare x (half_pos hl))).2
  · have : Continuous fun y => C * holderBound θ X G l * (‖y - x‖ / l) ^ a :=
      continuous_const.mul (((continuous_id.sub continuous_const).norm.div_const l).rpow_const
        fun _ => .inr ha.le)
    have h0 := this.tendsto x
    simpa [Real.zero_rpow ha.ne'] using h0

theorem exists_holderOn (hD : Bg.DriftHolder.Stmt) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ {α β H θ m X : ℝ} {b : Plane → Plane} {K V : Set Plane} {g u : Plane → ℝ}
      {p : Plane → Plane}, IsOpen V → V ⊆ K → |α| ≤ H → |β| ≤ H → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → MemLp g 2 volume → IsH10 univ u p →
      Eqn univ α β b (mass θ m K) g 0 u p → Continuous u → ∫ x, u x ^ 2 ≤ X →
      HolderOn C a H θ X (∫ x, g x ^ 2) V u := by
  obtain ⟨a, C, ha, -, h⟩ := hD 1
  refine ⟨a, |C|, ha, abs_nonneg C, ?_⟩
  intro α β H θ m X b K V g u p hV hVK hα hβ hb hb1 hg hu heq hc hX
  have hum : MemLp u 2 volume := by simpa using hu.memLp
  have hf : MemLp (fun x => g x - θ * u x) 2 volume := hg.sub (hum.const_mul θ)
  have bd : ∀ {c : ℝ}, |c| ≤ H → ∀ x, ‖c • b x‖ ≤ H := fun hc x => by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb1 x)).trans hc
  have hVu := hV.measurableSet
  obtain ⟨v, hv, hvu, hv2⟩ := h V (fun x => α • b x) (fun x => β • b x) p u
    (fun x => g x - θ * u x) H hV (hb.const_smul α).aestronglyMeasurable
    (hb.const_smul β).aestronglyMeasurable (.of_forall fun x => ⟨bd hα x, bd hβ x⟩)
    (fun z l _ => hu.toIsH1.mono (Spaces.isOpen_openSquare z l) (subset_univ _))
    (fun z l _ => hf.restrict _) (fun φ hφ => by
      have hφ' : IsTest univ φ := hφ.mono (subset_univ _)
      have e := heq φ hφ'
      simp only [Measure.restrict_univ, Pi.zero_apply, inner_zero_left, sub_zero] at e
      have i1 := integrable_eqn (α := α) (β := β) (μ := fun _ => (0 : ℝ)) hu.memLp hu.gradMemLp
        hb hb1 measurable_const (M := 0) (by simp) hφ'
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, mul_zero]]
      have i2 : Integrable fun x => θ * u x * φ x :=
        (hum.const_mul θ).integrable_mul (hφ.memLp 2 _)
      have i3 : Integrable fun x => g x * φ x := hg.integrable_mul (hφ.memLp 2 _)
      have e2 : ∫ x, (g x - θ * u x) * φ x = (∫ x, g x * φ x) - ∫ x, θ * u x * φ x := by
        rw [← integral_sub i3 i2]
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [Measure.restrict_univ] at i1
      rw [e2, ← e, eq_sub_iff_add_eq]
      have i1' : Integrable fun x => ⟪p x + u x • α • b x, ∇ φ x⟫ + ⟪β • b x, p x⟫ * φ x := by
        refine i1.congr (.of_forall fun x => ?_)
        simp only [zero_mul, add_zero, real_inner_smul_left, smul_smul, mul_comm (u x)]
      rw [← integral_add i1' i2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [real_inner_smul_left, smul_smul, mul_comm (u x) α]
      by_cases hx : x ∈ V
      · simp only [mass, mem_compl_iff, hVK hx, not_true, not_false_eq_true,
          indicator_of_notMem, add_zero]
        ring
      · rw [hφ.eq_zero_of_notMem hx]
        ring)
  have huv : EqOn u v V := Measure.eqOn_open_of_ae_eq hvu.symm hV hc.continuousOn hv
  intro z l hl hHl hzl x hx y hy
  have hsub : openSquare z (l / 2) ⊆ V := fun w hw => hzl (subset_closure fun i =>
    (hw i).trans_le (by linarith))
  have key := hv2 z l _ hl hzl hHl rfl x hx y hy
  rw [← huv (hsub hx), ← huv (hsub hy)] at key
  set N := l⁻¹ * √(∫ x in openSquare z l, u x ^ 2) +
    l * √(∫ x in openSquare z l, (g x - θ * u x) ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  have i1 := hum.integrable_sq
  have i2 := hg.integrable_sq
  have hNle : N ≤ holderBound θ X (∫ x, g x ^ 2) l := by
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hl.le)
    · exact (setIntegral_le_integral i1 (.of_forall fun x => sq_nonneg _)).trans hX
    · refine (setIntegral_le_integral hf.integrable_sq (.of_forall fun x => sq_nonneg _)).trans ?_
      calc ∫ x, (g x - θ * u x) ^ 2 ≤ ∫ x, (2 * g x ^ 2 + 2 * θ ^ 2 * u x ^ 2) := by
            refine integral_mono hf.integrable_sq ((i2.const_mul 2).add (i1.const_mul _))
              fun x => ?_
            simp only
            nlinarith [sq_nonneg (g x + θ * u x)]
        _ = 2 * (∫ x, g x ^ 2) + 2 * θ ^ 2 * ∫ x, u x ^ 2 := by
            rw [integral_add (i2.const_mul 2) (i1.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ _ := by gcongr
  have hCN : C * N ≤ |C| * holderBound θ X (∫ x, g x ^ 2) l :=
    mul_le_mul (le_abs_self C) hNle hN0 (abs_nonneg C)
  exact ⟨key.1.trans hCN, key.2.trans (mul_le_mul_of_nonneg_right hCN (by positivity))⟩

end PlanarDrift.KilledAux
