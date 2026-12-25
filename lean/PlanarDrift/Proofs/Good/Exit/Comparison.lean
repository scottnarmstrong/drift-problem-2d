module

public import PlanarDrift.Proofs.Good.Exit.NonnegTest
public import PlanarDrift.Statements.Good.Comparison

/-! Targets `Good.Comparison` (Lemma 8.6, §8.3) and `Good.QuotientComparison` (§8.3,
§8.4): the maximum principle for `θ+𝓛*`.

The proof does not use the solution `v` of the dual problem. Let `T = S(w₋/ε)` with a smooth step
`S`. The equation tested with `T` gives `∫|∇T|² ≤ C |{0 < w₋ ≤ ε}|`, which tends to zero with `ε`;
by Poincaré's inequality so does `|{w₋ ≥ ε}| ≤ ∫T²`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

/-- The pointwise inequality for the test function `S(w₋/ε)`; `d` is `S'(w₋/ε)`. -/
private theorem step_pointwise {c K D ε d w x P : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hε : 0 < ε) (hd0 : 0 ≤ d) (hdD : d ≤ D) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hw : |w| ≤ ε) (hx : c * P ^ 2 - K * |w| * P ≤ x) :
    c * ε / (2 * D) * (d / ε * P) ^ 2 - D * K ^ 2 * ε / (2 * c) ≤ d / ε * x := by
  have h1 : c * P ^ 2 - K * ε * P ≤ x := by
    have : K * |w| * P ≤ K * ε * P := by gcongr
    linarith
  have h2 : c / 2 * P ^ 2 - K ^ 2 * ε ^ 2 / (2 * c) ≤ x := by
    refine le_trans ?_ h1
    rw [← sub_nonneg]
    have : c * P ^ 2 - K * ε * P - (c / 2 * P ^ 2 - K ^ 2 * ε ^ 2 / (2 * c)) =
        (c * P - K * ε) ^ 2 / (2 * c) := by field_simp; ring
    rw [this]
    positivity
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hd0 hε.le)
  refine le_trans ?_ h3
  have h4 : c * ε / (2 * D) * (d / ε * P) ^ 2 ≤ d / ε * (c / 2 * P ^ 2) := by
    have e1 : c * ε / (2 * D) * (d / ε * P) ^ 2 = d / D * (d / ε * (c / 2 * P ^ 2)) := by
      field_simp
    rw [e1]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hD).2 hdD)
  have h5 : d / ε * (K ^ 2 * ε ^ 2 / (2 * c)) ≤ D * K ^ 2 * ε / (2 * c) := by
    have e1 : d / ε * (K ^ 2 * ε ^ 2 / (2 * c)) = d * (K ^ 2 * ε / (2 * c)) := by field_simp
    rw [e1, show D * K ^ 2 * ε / (2 * c) = D * (K ^ 2 * ε / (2 * c)) by ring]
    gcongr
  rw [mul_sub]
  linarith

/-- Poincaré's inequality in a bounded open set. -/
theorem exists_poincare_bounded {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Plane → ℝ) (s : Plane → Plane), IsH10 Ω T s →
      ∫ x in Ω, T x ^ 2 ≤ C * ∫ x in Ω, ‖s x‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hsub⟩ := exists_subset_openSquare hb
  exact ⟨C * l ^ 2, by positivity, fun T s hT => (h 0 l hl T s).1 Ω hΩ hsub hT⟩

/-- A supersolution whose negative part vanishes on the boundary is not negative. The flux `F` and
the term `a` of order zero satisfy `F·∇w ≥ c|∇w|² - K|w||∇w|`, and `a ≤ 0` where `w < 0`. -/
theorem nonneg_of_flux {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w a : Plane → ℝ} {p F : Plane → Plane} {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hw : IsH1 Ω w p)
    (hF : MemLp F 2 (volume.restrict Ω)) (ha : MemLp a 2 (volume.restrict Ω))
    (H : ∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Ω, (⟪F x, ∇ φ x⟫ + a x * φ x))
    (h1 : ∀ᵐ x ∂volume.restrict Ω, c * ‖p x‖ ^ 2 - K * |w x| * ‖p x‖ ≤ ⟪F x, p x⟫)
    (h2 : ∀ᵐ x ∂volume.restrict Ω, w x < 0 → a x ≤ 0)
    (hn : ∃ r, IsH10 Ω (fun x => max (-w x) 0) r) : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ w x := by
  obtain ⟨r, hr⟩ := hn
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨C, hC, hP⟩ := exists_poincare_bounded hΩ hb
  obtain ⟨S, S', D, hD, hS, hS', hSd, hS01, hS0, hS1, hSD, hSs⟩ := exists_step
  set μ := volume.restrict Ω with hμ
  have hrp : r =ᵐ[μ] {x | 0 < -w x}.indicator (-p) := hr.toIsH1.grad_unique hΩ (hw.neg.posPart hΩ)
  have hwm : AEMeasurable w μ := hw.memLp.aestronglyMeasurable.aemeasurable
  have hA : ∀ ε : ℝ, NullMeasurableSet {x | 0 < -w x ∧ -w x ≤ ε} μ := fun ε =>
    (nullMeasurableSet_lt aemeasurable_const hwm.neg).inter
      (nullMeasurableSet_le hwm.neg aemeasurable_const)
  -- the test with `S(w₋/ε)`
  have main : ∀ ε : ℝ, 0 < ε →
      μ.real {x | ε ≤ -w x} ≤ C * (D * K / c) ^ 2 * μ.real {x | 0 < -w x ∧ -w x ≤ ε} := by
    intro ε hε
    have hGd : ∀ t, HasDerivAt (fun t => S (t / ε)) (S' (t / ε) / ε) t ∧ |S' (t / ε) / ε| ≤ D / ε :=
      fun t => by
        refine ⟨?_, ?_⟩
        · have := (hSd (t / ε)).comp t ((hasDerivAt_id t).div_const ε)
          refine this.congr_deriv ?_
          ring
        · rw [abs_of_nonneg (div_nonneg (hSD _).1 hε.le)]
          exact div_le_div_of_nonneg_right (hSD _).2 hε.le
    have hG : ContDiff ℝ (⊤ : ℕ∞) fun t => S (t / ε) := hS.comp (contDiff_id.div_const ε)
    have hG' : Continuous fun t => S' (t / ε) / ε := by fun_prop
    have hG0 : S (0 / ε) = 0 := by rw [zero_div]; exact hS0 0 le_rfl
    have hT := (exists_nonneg_tests hr hG hG' hGd hG0 fun t => (hS01 _).1).1
    have key := weak_comp_nonneg hF ha H hr hG hG' hGd hG0 fun t => (hS01 _).1
    have i1 : Integrable (fun x => ‖(S' (max (-w x) 0 / ε) / ε) • r x‖ ^ 2) μ :=
      hT.gradMemLp.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun x => {x | 0 < -w x ∧ -w x ≤ ε}.indicator (fun _ => (1 : ℝ)) x) μ :=
      (integrable_const 1).indicator₀ (hA ε)
    have i3 : Integrable (fun x => ⟪F x, (S' (max (-w x) 0 / ε) / ε) • r x⟫ +
        a x * S (max (-w x) 0 / ε)) μ :=
      (integrable_inner hF hT.gradMemLp).add (ha.integrable_mul hT.memLp)
    have hpt : ∀ᵐ x ∂μ, ⟪F x, (S' (max (-w x) 0 / ε) / ε) • r x⟫ + a x * S (max (-w x) 0 / ε) ≤
        D * K ^ 2 * ε / (2 * c) * {x | 0 < -w x ∧ -w x ≤ ε}.indicator (fun _ => (1 : ℝ)) x -
          c * ε / (2 * D) * ‖(S' (max (-w x) 0 / ε) / ε) • r x‖ ^ 2 := by
      filter_upwards [h1, h2, hrp] with x hx1 hx2 hx3
      by_cases hwx : 0 < -w x
      · have e1 : r x = -p x := by rw [hx3, indicator_of_mem (by exact hwx)]; rfl
        have e2 : max (-w x) 0 = -w x := max_eq_left hwx.le
        have a1 : a x * S (-w x / ε) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hx2 (by linarith)) (hS01 _).1
        rw [e1, e2, inner_smul_right, inner_neg_right, norm_smul, norm_neg,
          Real.norm_of_nonneg (div_nonneg (hSD _).1 hε.le)]
        by_cases hd : S' (-w x / ε) = 0
        · have : 0 ≤ D * K ^ 2 * ε / (2 * c) *
              {x | 0 < -w x ∧ -w x ≤ ε}.indicator (fun _ => (1 : ℝ)) x :=
            mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
          rw [hd]
          simp only [zero_div, zero_mul]
          linarith
        · have h3 := (hSs _ hd).2
          rw [div_le_one hε] at h3
          have h4 : |w x| ≤ ε := by rwa [abs_of_neg (by linarith)]
          have h5 := step_pointwise hc hD hε (hSD (-w x / ε)).1 (hSD _).2 (norm_nonneg (p x)) hK
            h4 hx1
          rw [indicator_of_mem (by exact ⟨hwx, h3⟩)]
          linarith
      · have e1 : r x = 0 := by rw [hx3, indicator_of_notMem (by exact hwx)]
        have e2 : max (-w x) 0 = 0 := max_eq_right (not_lt.1 hwx)
        rw [e1, e2, hG0, indicator_of_notMem (by exact fun h => hwx h.1)]
        simp
    have h3 := key.trans (integral_mono_ae i3 ((i2.const_mul _).sub (i1.const_mul _)) hpt)
    simp only [Pi.sub_apply] at h3
    rw [integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator₀ (hA ε), setIntegral_const, smul_eq_mul, mul_one] at h3
    have h4 : ∫ x, ‖(S' (max (-w x) 0 / ε) / ε) • r x‖ ^ 2 ∂μ ≤
        (D * K / c) ^ 2 * μ.real {x | 0 < -w x ∧ -w x ≤ ε} := by
      have h5 : 0 < c * ε / (2 * D) := by positivity
      refine le_of_mul_le_mul_left ?_ h5
      have e : c * ε / (2 * D) * ((D * K / c) ^ 2 * μ.real {x | 0 < -w x ∧ -w x ≤ ε}) =
          D * K ^ 2 * ε / (2 * c) * μ.real {x | 0 < -w x ∧ -w x ≤ ε} := by
        field_simp
      rw [e]
      linarith
    have h5 := (hP _ _ hT).trans (mul_le_mul_of_nonneg_left h4 hC.le)
    have hB : NullMeasurableSet {x | ε ≤ -w x} μ := nullMeasurableSet_le aemeasurable_const hwm.neg
    have h6 : μ.real {x | ε ≤ -w x} ≤ ∫ x, S (max (-w x) 0 / ε) ^ 2 ∂μ := by
      rw [← mul_one (μ.real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator₀ hB]
      refine integral_mono ((integrable_const 1).indicator₀ hB) hT.memLp.integrable_sq fun x => ?_
      by_cases hx : ε ≤ -w x
      · rw [indicator_of_mem (by exact hx)]
        have : 1 ≤ max (-w x) 0 / ε := (one_le_div hε).2 (hx.trans (le_max_left _ _))
        simp only [hS1 _ this, one_pow, le_refl]
      · rw [indicator_of_notMem (by exact hx)]
        positivity
    rw [mul_assoc]
    exact h6.trans h5
  -- the limit
  have hlim : Tendsto (fun n : ℕ => μ.real {x | 0 < -w x ∧ -w x ≤ 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => μ {x | 0 < -w x ∧ -w x ≤ 1 / ((n : ℝ) + 1)}) atTop
        (𝓝 (μ (⋂ n : ℕ, {x | 0 < -w x ∧ -w x ≤ 1 / ((n : ℝ) + 1)}))) := by
      refine tendsto_measure_iInter_atTop (fun n => hA _)
        (fun m n hmn x hx => ⟨hx.1, hx.2.trans ?_⟩)
        ⟨0, measure_ne_top _ _⟩
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h4 : (⋂ n : ℕ, {x | 0 < -w x ∧ -w x ≤ 1 / ((n : ℝ) + 1)}) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx 0).1
      exact absurd (hx n).2 (not_le.2 hn)
    rw [h4, measure_empty] at h3
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    rwa [ENNReal.toReal_zero] at h5
  have hzero : ∀ m : ℕ, μ {x | 1 / ((m : ℝ) + 1) ≤ -w x} = 0 := by
    intro m
    have h3 : μ.real {x | 1 / ((m : ℝ) + 1) ≤ -w x} ≤ 0 := by
      have h4 := hlim.const_mul (C * (D * K / c) ^ 2)
      rw [mul_zero] at h4
      refine ge_of_tendsto h4 ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      refine le_trans ?_ (main _ Nat.one_div_pos_of_nat)
      refine measureReal_mono fun x hx => (show _ ≤ _ from le_trans ?_ (mem_ofPred_eq ▸ hx))
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h4 := le_antisymm h3 measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h4
  have h3 : ∀ᵐ x ∂μ, ∀ m : ℕ, ¬1 / ((m : ℝ) + 1) ≤ -w x := ae_all_iff.2 fun m => by
    rw [ae_iff]
    simpa using hzero m
  filter_upwards [h3] with x hx
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -w x by linarith)
  exact hx n hn.le

end GoodExit

open GoodExit DirichletAux in
/-- Lemma 8.6, §8.3. -/
theorem Good.Comparison.proof : Good.Comparison.Stmt := by
  intro Ω η b θ hΩ hb hη hbm hb1 hθ w p hw H hn
  have m1 : MemLp (fun x => (η * w x) • b x) 2 (volume.restrict Ω) := by
    refine (hw.memLp.const_mul η).of_le_mul (c := 1)
      ((hw.memLp.aestronglyMeasurable.const_mul η).smul hbm.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)
  refine nonneg_of_flux hΩ hb one_pos hη.le hw (hw.gradMemLp.add m1) (hw.memLp.const_mul θ) H
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x hx => ?_) hn
  · have h1 : |⟪b x, p x⟫| ≤ ‖p x‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
    have h2 : |η * w x * ⟪b x, p x⟫| ≤ η * |w x| * ‖p x‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hη]
      gcongr
    simp only [Pi.add_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(abs_le.1 h2).1]
  · exact mul_nonpos_of_nonneg_of_nonpos hθ hx.le

open GoodExit DirichletAux Spaces in
/-- Lemma 8.6 for the quotient, §8.3, §8.4. -/
theorem Good.QuotientComparison.proof : Good.QuotientComparison.Stmt := by
  intro Ω η b ρ k e r θ hΩ hb hη hbm hb1 hr hg he hθ ζ p hζ H hn
  have hc := hg.isCoeff
  obtain ⟨M, hM, hbd⟩ := hc.bounds
  have m1 : MemLp (flux ρ (-k) p) 2 (volume.restrict Ω) :=
    ((memLp_rho hc).smul (r := 2) hζ.gradMemLp).sub
      ((memLp_k hc).neg.smul (r := 2) (memLp_rot hζ.gradMemLp))
  have m2 : MemLp (fun x => ζ x • e x) 2 (volume.restrict Ω) := hζ.memLp.smul (r := 2) he
  have m3 : MemLp (fun x => ρ x * ζ x) 2 (volume.restrict Ω) :=
    (memLp_rho hc).fun_mul (r := 2) hζ.memLp
  have hE : ∀ᵐ x ∂volume.restrict Ω, ‖e x‖ ≤ (eLpNorm e ∞ (volume.restrict Ω)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := e) (μ := volume.restrict Ω)] with x hx
    rw [← toReal_enorm]
    rw [← eLpNorm_exponent_top he.aestronglyMeasurable] at hx
    exact ENNReal.toReal_mono he.eLpNorm_ne_top hx
  refine nonneg_of_flux (K := (eLpNorm e ∞ (volume.restrict Ω)).toReal) hΩ hb (inv_pos.2 hM)
    ENNReal.toReal_nonneg hζ (m1.add m2)
    (m3.const_mul θ) H ?_ ?_ hn
  · filter_upwards [hbd, hE] with x hx hex
    have h1 : |ζ x * ⟪e x, p x⟫| ≤
        (eLpNorm e ∞ (volume.restrict Ω)).toReal * |ζ x| * ‖p x‖ := by
      rw [abs_mul, mul_comm _ |ζ x|, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hex (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hx.1 (sq_nonneg ‖p x‖)
    simp only [Pi.add_apply, inner_add_left, inner_flux_self, real_inner_smul_left]
    linarith [(abs_le.1 h1).1]
  · filter_upwards [hbd] with x hx h0
    exact mul_nonpos_of_nonneg_of_nonpos hθ
      (mul_nonpos_of_nonneg_of_nonpos ((inv_pos.2 hM).le.trans hx.1) h0.le)

end PlanarDrift
