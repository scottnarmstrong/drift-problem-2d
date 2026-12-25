module

public import PlanarDrift.Proofs.Bg.Hoelder.SobolevW11
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Proofs.Good.Exit.NonnegTest
public import PlanarDrift.Statements.Good.Comparison

/-! Target `Good.MaxPrinciple` (§8.3, §10.1): the maximum principle for `θ+𝓛`, by the
truncations `T = (u₋ - m)₊`. The equation gives `∫|∇T|² ≤ K ∫ |∇T| T`, and Sobolev's inequality of
`W^{1,1}` in `L²` gives `∫|∇T|² ≤ K C |{u₋ > m, ∇u ≠ 0}|^{1/2} ∫|∇T|²`. So `u₋ ≤ m` as soon as the
set `{u₋ > m, ∇u ≠ 0}` is small. It is small for `m` close to the essential supremum of `u₋`, since
`∇u = 0` almost everywhere on a level set. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

theorem sqrt_integral_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} {f : Plane → E} (hf : MemLp f 2 μ) :
    √(∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  rw [← norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]

/-- The inequality of Cauchy and Schwarz. -/
theorem integral_mul_le_sqrt {μ : Measure Plane} {f g : Plane → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h1 := real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have h2 : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
    rw [a, b]
    simp [mul_comm]
  have e1 := sqrt_integral_sq_eq hf
  have e2 := sqrt_integral_sq_eq hg
  simp only [Real.norm_eq_abs, sq_abs] at e1 e2
  rw [Lp.norm_toLp, Lp.norm_toLp, ← e1, ← e2, h2] at h1
  exact h1

/-- Sobolev's inequality of `W^{1,1}` in `L²`, with integrals. -/
theorem exists_sobolev : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set Plane)
    (T : Plane → ℝ) (s : Plane → Plane), IsOpen Ω → IsFiniteMeasure (volume.restrict Ω) →
    IsH10 Ω T s → √(∫ x in Ω, T x ^ 2) ≤ C * ∫ x in Ω, ‖s x‖ := by
  obtain ⟨C, hC⟩ := Bg.SobolevW11.proof
  refine ⟨max C 1, by positivity, fun Ω T s hΩ _ hT => ?_⟩
  have h1 := hC Ω T s hΩ hT
  have i1 : Integrable s (volume.restrict Ω) := hT.gradMemLp.integrable one_le_two
  have m1 : MemLp s 1 (volume.restrict Ω) := memLp_one_iff_integrable.2 i1
  have e1 := sqrt_integral_sq_eq hT.memLp
  simp only [Real.norm_eq_abs, sq_abs] at e1
  have e2 : (eLpNorm s 1 (volume.restrict Ω)).toReal = ∫ x in Ω, ‖s x‖ := by
    rw [eLpNorm_one_eq_lintegral_enorm i1.aestronglyMeasurable,
      integral_norm_eq_lintegral_enorm i1.aestronglyMeasurable]
  rw [e1, ← e2]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top m1.eLpNorm_ne_top) h1
  rw [ENNReal.toReal_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  rcases le_total 0 C with h | h
  · rw [ENNReal.toReal_ofReal h]; exact le_max_left _ _
  · rw [ENNReal.ofReal_of_nonpos h]; exact le_trans (by simp) (le_max_right C 1)

/-- The truncation `(v-m)₊` of a function `v ≥ 0` in `H¹₀`, for `m ≥ 0`. -/
theorem isH10_truncate {Ω : Set Plane} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {v : Plane → ℝ} {r : Plane → Plane} (hv : IsH10 Ω v r) (h0 : ∀ x, 0 ≤ v x) {m : ℝ}
    (hm : 0 ≤ m) : IsH10 Ω (fun x => max (v x - m) 0) ({x | m < v x}.indicator r) := by
  have h1 : IsH1 Ω (fun x => v x - m) r := by
    have h := hv.toIsH1.sub (IsH1.const m)
    rwa [sub_zero] at h
  have h2 := h1.posPart hΩ
  simp only [sub_pos] at h2
  exact Bg.H10Sandwich.proof Ω hΩ _ _ _ _ h2 hv (Eventually.of_forall fun x =>
    ⟨le_max_right _ _, max_le (by linarith) (h0 x)⟩)

/-- The integral of `|s|` for a field which vanishes outside a set. -/
theorem integral_norm_le_sqrt {μ : Measure Plane} [IsFiniteMeasure μ] {s : Plane → Plane}
    (hs : MemLp s 2 μ) {N : Set Plane} (hN : NullMeasurableSet N μ) (h : ∀ x ∉ N, s x = 0) :
    ∫ x, ‖s x‖ ∂μ ≤ √(∫ x, ‖s x‖ ^ 2 ∂μ) * √(μ.real N) := by
  have m1 : MemLp (N.indicator fun _ => (1 : ℝ)) 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator₀ hN) 1 (Eventually.of_forall fun x => by
      by_cases hx : x ∈ N <;> simp [hx])
  have h1 := integral_mul_le_sqrt hs.norm m1
  have e1 : ∀ x, ‖s x‖ * N.indicator (fun _ => (1 : ℝ)) x = ‖s x‖ := fun x => by
    by_cases hx : x ∈ N
    · rw [indicator_of_mem hx, mul_one]
    · rw [h x hx]; simp
  have e2 : ∀ x, N.indicator (fun _ => (1 : ℝ)) x ^ 2 = N.indicator (fun _ => (1 : ℝ)) x :=
    fun x => by by_cases hx : x ∈ N <;> simp [hx]
  simp only [e1, e2, integral_indicator₀ hN, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1

/-- A supersolution of an equation without divergence form terms whose negative part vanishes on the
boundary is not negative; `α` contains the drift and the mass. -/
theorem nonneg_of_drift {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u α : Plane → ℝ} {p : Plane → Plane} {K : ℝ} (hK : 0 ≤ K)
    (hu : IsH1 Ω u p) (hα : MemLp α 2 (volume.restrict Ω))
    (H : ∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Ω, (⟪p x, ∇ φ x⟫ + α x * φ x))
    (h2 : ∀ᵐ x ∂volume.restrict Ω, u x < 0 → α x ≤ K * ‖p x‖)
    (hn : ∃ r, IsH10 Ω (fun x => max (-u x) 0) r) : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x := by
  obtain ⟨r, hr⟩ := hn
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨C, hC, hSob⟩ := exists_sobolev
  set μ := volume.restrict Ω with hμ
  set v : Plane → ℝ := fun x => max (-u x) 0 with hv
  have hv0 : ∀ x, 0 ≤ v x := fun x => le_max_right _ _
  have hrp : r =ᵐ[μ] {x | 0 < -u x}.indicator (-p) := hr.toIsH1.grad_unique hΩ (hu.neg.posPart hΩ)
  have hvm : AEMeasurable v μ := hr.memLp.aestronglyMeasurable.aemeasurable
  have hrm : AEMeasurable r μ := hr.gradMemLp.aestronglyMeasurable.aemeasurable
  have hN : ∀ m : ℝ, NullMeasurableSet {x | m < v x ∧ r x ≠ 0} μ := fun m =>
    (nullMeasurableSet_lt aemeasurable_const hvm).inter
      (hrm.nullMeasurable (measurableSet_singleton 0).compl)
  -- if the set `{v > m, ∇v ≠ 0}` is small, then `v ≤ m`
  have small : ∀ m : ℝ, 0 ≤ m → K * C * √(μ.real {x | m < v x ∧ r x ≠ 0}) < 1 →
      ∀ᵐ x ∂μ, v x ≤ m := by
    intro m hm hlt
    have hT := isH10_truncate hΩ hr hv0 hm
    set s := {x | m < v x}.indicator r with hs
    have key := weak_nonneg hΩ hu.gradMemLp hα H hT (Eventually.of_forall fun x => le_max_right _ _)
    have i1 : Integrable (fun x => ‖s x‖ ^ 2) μ := hT.gradMemLp.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun x => ‖s x‖ * max (v x - m) 0) μ :=
      hT.gradMemLp.norm.integrable_mul hT.memLp
    have i3 : Integrable (fun x => ⟪p x, s x⟫ + α x * max (v x - m) 0) μ :=
      (integrable_inner hu.gradMemLp hT.gradMemLp).add (hα.integrable_mul hT.memLp)
    have hpt : ∀ᵐ x ∂μ, ⟪p x, s x⟫ + α x * max (v x - m) 0 ≤
        K * (‖s x‖ * max (v x - m) 0) - ‖s x‖ ^ 2 := by
      filter_upwards [h2, hrp] with x hx1 hx2
      by_cases hx : m < v x
      · have h3 : 0 < -u x := by
          by_contra h
          rw [hv] at hx
          simp only [max_eq_right (not_lt.1 h)] at hx
          linarith
        have e1 : s x = -p x := by
          rw [hs, indicator_of_mem (by exact hx), hx2, indicator_of_mem (by exact h3)]
          rfl
        have h4 := mul_le_mul_of_nonneg_right (hx1 (by linarith)) (le_max_right (v x - m) 0)
        rw [e1, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
        linarith
      · have e1 : s x = 0 := by rw [hs, indicator_of_notMem (by exact hx)]
        have e2 : max (v x - m) 0 = 0 := max_eq_right (by linarith)
        rw [e1, e2]
        simp
    have h3 := key.trans (integral_mono_ae i3 ((i2.const_mul K).sub i1) hpt)
    simp only [Pi.sub_apply] at h3
    rw [integral_sub (i2.const_mul K) i1, integral_const_mul] at h3
    set X := ∫ x, ‖s x‖ ^ 2 ∂μ with hX
    have hX0 : 0 ≤ X := integral_nonneg fun x => sq_nonneg _
    have h4 := integral_mul_le_sqrt hT.gradMemLp.norm hT.memLp
    have h5 := hSob Ω _ _ hΩ hfin hT
    have h6 := integral_norm_le_sqrt hT.gradMemLp (hN m) fun x hx => by
      by_cases h : m < v x
      · rw [hs, indicator_of_mem (by exact h)]
        by_contra h'
        exact hx ⟨h, h'⟩
      · rw [hs, indicator_of_notMem (by exact h)]
    set g := √(μ.real {x | m < v x ∧ r x ≠ 0})
    have h7 : X ≤ K * C * g * X := by
      calc X ≤ K * ∫ x, ‖s x‖ * max (v x - m) 0 ∂μ := by linarith
        _ ≤ K * (√X * (C * (√X * g))) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) hK
            exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 hC.le))
              (Real.sqrt_nonneg _)
        _ = K * C * g * (√X * √X) := by ring
        _ = K * C * g * X := by rw [Real.mul_self_sqrt hX0]
    have h8 : X = 0 := by
      by_contra h
      have : 0 < X := lt_of_le_of_ne hX0 (Ne.symm h)
      nlinarith
    have h9 : √(∫ x, max (v x - m) 0 ^ 2 ∂μ) ≤ 0 := by
      refine h5.trans ((mul_le_mul_of_nonneg_left h6 hC.le).trans (le_of_eq ?_))
      rw [← hX, h8, Real.sqrt_zero, zero_mul, mul_zero]
    have h10 : ∫ x, max (v x - m) 0 ^ 2 ∂μ = 0 :=
      le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm h9 (Real.sqrt_nonneg _)))
        (integral_nonneg fun x => sq_nonneg _)
    have h11 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hT.memLp.integrable_sq).1 h10
    filter_upwards [h11] with x hx
    have h12 : max (v x - m) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
    linarith [le_max_left (v x - m) 0]
  -- the smallness from a decreasing sequence of sets with a null intersection
  have lim : ∀ ms : ℕ → ℝ, Monotone ms → (∀ n, 0 ≤ ms n) →
      μ (⋂ n, {x | ms n < v x ∧ r x ≠ 0}) = 0 → ∃ n, ∀ᵐ x ∂μ, v x ≤ ms n := by
    intro ms hmono h0 hnull
    have h3 : Tendsto (fun n => μ {x | ms n < v x ∧ r x ≠ 0}) atTop
        (𝓝 (μ (⋂ n, {x | ms n < v x ∧ r x ≠ 0}))) :=
      tendsto_measure_iInter_atTop (fun n => hN _)
        (fun a b hab x hx => ⟨(hmono hab).trans_lt hx.1, hx.2⟩) ⟨0, measure_ne_top _ _⟩
    rw [hnull] at h3
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    rw [ENNReal.toReal_zero] at h4
    have h5 := ((Real.continuous_sqrt.tendsto 0).comp h4).const_mul (K * C)
    rw [Real.sqrt_zero, mul_zero] at h5
    obtain ⟨n, hn⟩ := (h5.eventually (gt_mem_nhds one_pos)).exists
    exact ⟨n, small _ (h0 n) hn⟩
  -- the essential supremum
  set M := {m : ℝ | 0 ≤ m ∧ ∀ᵐ x ∂μ, v x ≤ m} with hM
  have hMne : M.Nonempty := by
    obtain ⟨n, hn⟩ := lim (fun n => n) (fun a b h => Nat.cast_le.2 h) (fun n => n.cast_nonneg) <| by
      rw [show (⋂ n : ℕ, {x | (n : ℝ) < v x ∧ r x ≠ 0}) = ∅ from
        eq_empty_of_forall_notMem fun x hx => by
          rw [mem_iInter] at hx
          obtain ⟨n, hn⟩ := exists_nat_ge (v x)
          exact absurd (hx n).1 (not_lt.2 hn), measure_empty]
    exact ⟨n, n.cast_nonneg, hn⟩
  have hMb : BddBelow M := ⟨0, fun m hm => hm.1⟩
  have hs0 : 0 ≤ sInf M := le_csInf hMne fun m hm => hm.1
  have hsM : ∀ᵐ x ∂μ, v x ≤ sInf M := by
    have h3 : ∀ n : ℕ, ∀ᵐ x ∂μ, v x ≤ sInf M + 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨m, hm, hlt⟩ := exists_lt_of_csInf_lt hMne
        (lt_add_of_pos_right (sInf M) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
      exact hm.2.mono fun x hx => hx.trans hlt.le
    filter_upwards [ae_all_iff.2 h3] with x hx
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hx n).trans (by linarith)
  have hs : sInf M = 0 := by
    by_contra hne
    have hpos : 0 < sInf M := lt_of_le_of_ne hs0 (Ne.symm hne)
    have hlev : ∀ᵐ x ∂μ, v x - sInf M = 0 → r x = 0 := by
      have h := hr.toIsH1.sub (IsH1.const (sInf M))
      rw [sub_zero] at h
      exact h.grad_eq_zero_of_eq_zero hΩ
    have hcalc : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨n, hn⟩ := lim (fun n => sInf M * (1 - 1 / ((n : ℝ) + 1)))
      (fun a b h => mul_le_mul_of_nonneg_left (sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) _) hs0)
      (fun n => mul_nonneg hs0 (sub_nonneg.2 (hcalc n))) <| by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hlev, hsM] with x hx1 hx2 hx
        rw [mem_iInter] at hx
        refine (hx 0).2 (hx1 (sub_eq_zero.2 (le_antisymm hx2 ?_)))
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hpos)
        have h3 := (hx n).1
        rw [lt_div_iff₀ hpos] at hn
        nlinarith
    have h3 : sInf M ≤ sInf M * (1 - 1 / ((n : ℝ) + 1)) :=
      csInf_le hMb ⟨mul_nonneg hs0 (sub_nonneg.2 (hcalc n)), hn⟩
    have h4 : 0 < sInf M * (1 / ((n : ℝ) + 1)) := mul_pos hpos Nat.one_div_pos_of_nat
    linarith
  rw [hs] at hsM
  filter_upwards [hsM] with x hx
  linarith [le_max_left (-u x) 0]

end GoodExit

open GoodExit DirichletAux in
/-- The maximum principle for `θ+𝓛`, §8.3, §10.1, §10.1. -/
theorem Good.MaxPrinciple.proof : Good.MaxPrinciple.Stmt := by
  intro Ω η b θ hΩ hb hη hbm hb1 hθ u p hu H hn
  have hle : ∀ x, |⟪b x, p x⟫| ≤ ‖p x‖ := fun x => (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
  have m1 : MemLp (fun x => ⟪b x, p x⟫) 2 (volume.restrict Ω) :=
    hu.gradMemLp.norm.mono' (hbm.aestronglyMeasurable.inner hu.gradMemLp.aestronglyMeasurable)
      (Eventually.of_forall hle)
  refine nonneg_of_drift hΩ hb hη.le hu ((m1.const_mul η).add (hu.memLp.const_mul θ)) H
    (Eventually.of_forall fun x hx => ?_) hn
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hle x)) hη.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos hθ hx.le
  simp only [Pi.add_apply]
  linarith

end PlanarDrift
