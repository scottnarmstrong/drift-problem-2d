module

public import PlanarDrift.Statements.Bg.ProbSums
import PlanarDrift.Proofs.Bg.Sums.Classes
import Mathlib.Probability.Moments.Basic

/-! Target `Bg.ColoredBernstein.Stmt`: Bernstein's inequality with classes, node `b.bernstein`,
used at §11.4 of the paper. The classes and Fatou's lemma are in `Classes.lean`. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace PlanarDrift

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exponential moment of a bounded variable about its mean, with the variance. -/
private theorem mgf_centered_le {X : Ω → ℝ} (hX : AEMeasurable X P) {M θ : ℝ}
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ M) (hθ : |θ| * (2 * M) ≤ 1) :
    mgf (fun ω => X ω - ∫ ω', X ω' ∂P) P θ ≤ Real.exp (θ ^ 2 * Var[X; P]) := by
  set m := ∫ ω', X ω' ∂P with hm
  have hmM : |m| ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := X) (C := M) hb
    simpa [hm] using h
  have hbY : ∀ᵐ ω ∂P, |X ω - m| ≤ 2 * M := by
    filter_upwards [hb] with ω h
    exact (abs_sub _ _).trans (by linarith)
  have hXint : Integrable X P :=
    Integrable.of_bound hX.aestronglyMeasurable M hb
  have i1 : Integrable (fun ω => X ω - m) P := hXint.sub (integrable_const _)
  have i2 : Integrable (fun ω => (X ω - m) ^ 2) P :=
    Integrable.of_bound ((hX.sub_const m).pow_const 2).aestronglyMeasurable ((2 * M) ^ 2) <| by
      filter_upwards [hbY] with ω h
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h0 : ∫ ω, (X ω - m) ∂P = 0 := by
    rw [integral_sub hXint (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hm, sub_self]
  have hle : ∀ᵐ ω ∂P, Real.exp (θ * (X ω - m)) ≤
      1 + θ * (X ω - m) + θ ^ 2 * (X ω - m) ^ 2 := by
    filter_upwards [hbY] with ω h
    have h1 : |θ * (X ω - m)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hθ
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := (abs_le.1 h2).2
    nlinarith
  have i3 : Integrable (fun ω => 1 + θ * (X ω - m) + θ ^ 2 * (X ω - m) ^ 2) P :=
    ((integrable_const _).add (i1.const_mul θ)).add (i2.const_mul _)
  have hvar : Var[X; P] = ∫ ω, (X ω - m) ^ 2 ∂P := by
    rw [variance_eq_integral hX]
  calc mgf (fun ω => X ω - m) P θ
      ≤ ∫ ω, (1 + θ * (X ω - m) + θ ^ 2 * (X ω - m) ^ 2) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) i3 hle
    _ = 1 + θ ^ 2 * Var[X; P] := by
        have e1 : ∫ ω, (1 + θ * (X ω - m) + θ ^ 2 * (X ω - m) ^ 2) ∂P =
            (∫ ω, (1 + θ * (X ω - m)) ∂P) + ∫ ω, θ ^ 2 * (X ω - m) ^ 2 ∂P :=
          integral_add ((integrable_const (1 : ℝ)).add (i1.const_mul θ)) (i2.const_mul _)
        have e2 : ∫ ω, (1 + θ * (X ω - m)) ∂P = (∫ _, (1 : ℝ) ∂P) + ∫ ω, θ * (X ω - m) ∂P :=
          integral_add (integrable_const (1 : ℝ)) (i1.const_mul θ)
        rw [e1, e2, integral_const_mul, integral_const_mul, h0, hvar]
        simp
    _ ≤ Real.exp (θ ^ 2 * Var[X; P]) := by
        linarith [Real.add_one_le_exp (θ ^ 2 * Var[X; P])]

/-- The tail of the sum of the members of one class in a finite set. -/
private theorem bernstein_class (X : ι → Ω → ℝ) (s : Finset ι)
    (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P) {M V : ℝ} (hM : 0 < M) (hV0 : 0 < V)
    (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) (hV : ∑ i ∈ s, Var[X i; P] ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (4 * M)))) := by
  set Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂P with hY
  set Z : Ω → ℝ := fun ω => ∑ i ∈ s, Y i ω with hZ
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i => (hX i).sub_const _
  have hZm : AEMeasurable Z P := Finset.aemeasurable_fun_sum s fun i _ => hYm i
  have hind' : iIndepFun Y P :=
    hind.comp (fun i x => x - ∫ ω', X i ω' ∂P) fun i => measurable_id.sub_const _
  have hYb : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ 2 * M := by
    intro i
    have hmM : |∫ ω', X i ω' ∂P| ≤ M := by
      have h := norm_integral_le_of_norm_le_const (μ := P) (f := X i) (C := M) (hB i)
      simpa using h
    filter_upwards [hB i] with ω h
    exact (abs_sub _ _).trans (by linarith)
  have hZb : ∀ᵐ ω ∂P, |Z ω| ≤ ∑ _i ∈ s, 2 * M := by
    filter_upwards [(eventually_all_finset s).2 fun i _ => hYb i] with ω h
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  have hint : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * Z ω)) P := by
    intro r
    refine integrable_exp_mul_of_mem_Icc (a := -∑ _i ∈ s, 2 * M) (b := ∑ _i ∈ s, 2 * M) hZm ?_
    filter_upwards [hZb] with ω h
    exact abs_le.1 h
  have hmgf : ∀ r : ℝ, |r| * (2 * M) ≤ 1 → mgf Z P r ≤ Real.exp (r ^ 2 * V) := by
    intro r hr
    have h := hind'.mgf_sum₀ (t := r) hYm s
    have hZs : Z = ∑ i ∈ s, Y i := by
      funext ω
      rw [Finset.sum_apply]
    rw [hZs, h]
    calc ∏ i ∈ s, mgf (Y i) P r ≤ ∏ i ∈ s, Real.exp (r ^ 2 * Var[X i; P]) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg)
            fun i _ => mgf_centered_le (hX i) (hB i) hr
      _ = Real.exp (r ^ 2 * ∑ i ∈ s, Var[X i; P]) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (r ^ 2 * V) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hV (sq_nonneg _))
  set θ := min (t / (2 * V)) (1 / (2 * M)) with hθ
  have hθ0 : 0 ≤ θ := le_min (by positivity) (by positivity)
  have hθM : θ * (2 * M) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hexp : -θ * t + θ ^ 2 * V ≤ -min (t ^ 2 / (4 * V)) (t / (4 * M)) := by
    rcases le_total (t / (2 * V)) (1 / (2 * M)) with h | h
    · have e : θ = t / (2 * V) := min_eq_left h
      have e' : -θ * t + θ ^ 2 * V = -(t ^ 2 / (4 * V)) := by
        rw [e]
        field_simp
        ring
      rw [e']
      exact neg_le_neg (min_le_left _ _)
    · have e : θ = 1 / (2 * M) := min_eq_right h
      have h1 : θ * V ≤ t / 2 := by
        have h2 : θ ≤ t / (2 * V) := e ▸ h
        have h3 := (le_div_iff₀ (show (0 : ℝ) < 2 * V by positivity)).1 h2
        linarith
      have h4 : θ ^ 2 * V ≤ θ * t / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hθ0
        nlinarith
      have e' : θ * t / 2 = t / (4 * M) := by
        rw [e]
        ring
      have := min_le_right (t ^ 2 / (4 * V)) (t / (4 * M))
      linarith
  have hfin : Real.exp (-θ * t) * Real.exp (θ ^ 2 * V) ≤
      Real.exp (-min (t ^ 2 / (4 * V)) (t / (4 * M))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hexp
  have h₁ : P.real {ω | t ≤ Z ω} ≤ Real.exp (-min (t ^ 2 / (4 * V)) (t / (4 * M))) := by
    refine (measure_ge_le_exp_mul_mgf t hθ0 (hint θ)).trans (le_trans ?_ hfin)
    refine mul_le_mul_of_nonneg_left (hmgf θ ?_) (Real.exp_pos _).le
    rwa [abs_of_nonneg hθ0]
  have h₂ : P.real {ω | t ≤ -Z ω} ≤ Real.exp (-min (t ^ 2 / (4 * V)) (t / (4 * M))) := by
    have hint' : Integrable (fun ω => Real.exp (θ * (-Z) ω)) P := by
      simpa only [Pi.neg_apply, mul_neg, neg_mul] using hint (-θ)
    refine (measure_ge_le_exp_mul_mgf (X := -Z) t hθ0 hint').trans (le_trans ?_ hfin)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [mgf_neg]
    have h := hmgf (-θ) (by rwa [abs_neg, abs_of_nonneg hθ0])
    rwa [neg_sq] at h
  exact BgSums.measure_abs_gt_le_two Z h₁ h₂

/-- `b.bernstein`, §11.4. -/
theorem Bg.ColoredBernstein.proof : Bg.ColoredBernstein.Stmt := by
  intro Ω ι κ _ _ _ _ P _ color X S M V hX hind hB hV hS u hu
  classical
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  set E := min (u ^ 2 / (4 * Fintype.card κ ^ 2 * V)) (u / (4 * Fintype.card κ * M)) with hE
  by_cases htriv : E ≤ 0
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
    have h2 : 1 ≤ Real.exp (-E) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h2
  have hV0 : 0 < V := by
    by_contra h
    refine htriv ((min_le_left _ _).trans (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
  have hM : 0 < M := by
    by_contra h
    refine htriv ((min_le_right _ _).trans (div_nonpos_of_nonneg_of_nonpos hu ?_))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
  refine BgSums.measure_abs_gt_le_of_hasSum hS fun s => ?_
  refine (BgSums.measure_abs_sum_le_of_classes color s
    (fun i ω => X i ω - ∫ ω', X i ω' ∂P)
    (R := 2 * Real.exp (-E)) fun c => ?_).trans_eq (by congr 1; ring)
  have hVc : ∑ i ∈ s.subtype (fun i => color i = c), Var[X i; P] ≤ V := by
    rw [Finset.sum_subtype_eq_sum_filter (fun i => Var[X i; P])]
    exact hV _
  have h := bernstein_class (P := P) (fun i : {i // color i = c} => X i)
    (s.subtype fun i => color i = c) (fun i => hX i) (hind c) hM hV0 (fun i => hB i)
    hVc (div_nonneg hu hn.le)
  have e1 : (u / Fintype.card κ) ^ 2 / (4 * V) = u ^ 2 / (4 * Fintype.card κ ^ 2 * V) := by
    rw [div_pow, div_div]
    ring
  have e2 : u / Fintype.card κ / (4 * M) = u / (4 * Fintype.card κ * M) := by
    rw [div_div]
    ring
  rwa [e1, e2, ← hE] at h

end PlanarDrift

end
