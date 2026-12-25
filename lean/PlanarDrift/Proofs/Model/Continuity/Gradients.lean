module

import PlanarDrift.Proofs.Bg.Hoelder.Caccioppoli
import PlanarDrift.Proofs.Bg.Hoelder.Cut
import PlanarDrift.Proofs.Bg.Hoelder.DriftEnergy
import PlanarDrift.Proofs.Bg.SpacesNew.Shift
import PlanarDrift.Proofs.Model.Continuity.Apriori
import PlanarDrift.Proofs.Model.Continuity.Modulus
import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Limit
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import PlanarDrift.Proofs.Bg.Spaces.Local
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Limits of solutions of `𝓛* w = 0` for varying drifts, for `Model.PositiveCompact`
(`u.model.compact`, §4.3, §9.2). If `wₙ → w₀` locally uniformly and `bₙ → b` almost
everywhere, then `wₙ - wₘ` solves the equation for `bₙ` with the right side
`∇·(η wₘ (bₙ - bₘ))`, so by the inequality of Caccioppoli the gradients converge in `L²_loc`;
no weak limits are needed. The gradients in small squares are glued together as in
`Proofs/Model/KilledB/Limit.lean`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

variable {V : Set Plane} {η : ℝ}

/-- Convergence in `L²` is a local property. -/
private theorem tendsto_compact {ι : Type*} {l : Filter ι} {F : ι → Plane → Plane}
    (hF : ∀ i, ∀ K, IsCompact K → K ⊆ V → AEStronglyMeasurable (F i) (volume.restrict K))
    (h : ∀ x ∈ V, ∃ S ∈ 𝓝 x, Tendsto (fun i => ∫⁻ y in S, ‖F i y‖ₑ ^ 2) l (𝓝 0)) {K : Set Plane}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    Tendsto (fun i => eLpNorm (F i) 2 (volume.restrict K)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫⁻ y in K, ‖F i y‖ₑ ^ 2) l (𝓝 0) := by
    refine hK.induction_on (p := fun S => Tendsto (fun i => ∫⁻ y in S, ‖F i y‖ₑ ^ 2) l (𝓝 0))
      (by simpa using tendsto_const_nhds) (fun S T hST hT => ?_)
      (fun S T hS hT => ?_) fun x hx => ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
        fun _ => lintegral_mono_set hST
    · have h2 := hS.add hT
      rw [add_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun _ => lintegral_union_le _ _ _
    · obtain ⟨S, hS, h2⟩ := h x (hKV hx)
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, h2⟩
  have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun i => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hF i K hK hKV)]
  simp

/-- The equation in a square. -/
private theorem linEq_square {b : Plane → Plane} {w : Plane → ℝ} {p : Plane → Plane} {z : Plane}
    {l : ℝ} (hV : IsOpen V) (hl : closure (openSquare z l) ⊆ V) (h : IsAdjointSol η b V w p) :
    LinEq (openSquare z l) η 0 0 b 0 0 w p := fun φ hφ => by
  have hs : openSquare z l ⊆ V := subset_closure.trans hl
  have h1 := h.eqn φ (hφ.mono hs)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hs fun x hx => by
    rw [hφ.gradient_eq_zero_of_notMem hx.2, inner_zero_right]] at h1
  simpa only [zero_mul, zero_add, add_zero, Pi.zero_apply, inner_zero_left, sub_zero,
    integral_zero] using h1

variable {bs : ℕ → Plane → Plane} {b : Plane → Plane} {w : ℕ → Plane → ℝ}
  {p : ℕ → Plane → Plane} {w₀ : Plane → ℝ}

/-- The gradients are a Cauchy sequence in `L²` of a small square. -/
private theorem cauchy_square (hV : IsOpen V) (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => bs n x) atTop (𝓝 (b x)))
    (hw : ∀ n, IsAdjointSol η (bs n) V (w n) (p n)) (hwl : ∀ x ∈ V,
      Tendsto (fun n => w n x) atTop (𝓝 (w₀ x))) (hbd : ∀ K, IsCompact K → K ⊆ V →
      ∃ C : ℝ, ∀ n, ∀ x ∈ K, |w n x| ≤ C) {x : Plane} (hx : x ∈ V) :
    ∃ S ∈ 𝓝 x, Tendsto (fun N : ℕ × ℕ => ∫⁻ y in S, ‖p N.1 y - p N.2 y‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨l, hl, -, hlV⟩ := exists_square hV hx
  obtain ⟨C, hC⟩ := hbd _ (Spaces.isBounded_openSquare x l).isCompact_closure hlV
  set Q := openSquare x l with hQ
  have hQo : IsOpen Q := Spaces.isOpen_openSquare x l
  have hQV : Q ⊆ V := subset_closure.trans hlV
  have hfin : IsFiniteMeasure (volume.restrict Q) := Spaces.isFiniteMeasure_openSquare x l
  obtain ⟨K, hK, hcut⟩ := Hoelder.exists_cutoff
  obtain ⟨ζ, z1, z2, z3, -, z5⟩ := hcut x (l / 2) l (by positivity) (by linarith)
  refine ⟨openSquare x (l / 2), (Spaces.isOpen_openSquare _ _).mem_nhds fun i => by simpa using hl,
    ?_⟩
  have hH (n : ℕ) : IsH1 Q (w n) (p n) := (hw n).h1Loc x l hlV
  have hCw (n : ℕ) (y : Plane) (hy : y ∈ Q) : |w n y| ≤ C := hC n y (subset_closure hy)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 x (subset_closure fun i => by simpa using hl))
  set g : ℕ × ℕ → Plane → Plane := fun N y => (η * (w N.1 y - w N.2 y)) • bs N.1 y +
    (η * w N.2 y) • (bs N.1 y - bs N.2 y) with hg
  have hgm (N : ℕ × ℕ) : AEStronglyMeasurable (g N) (volume.restrict Q) :=
    (((((hH N.1).memLp.aestronglyMeasurable.sub (hH N.2).memLp.aestronglyMeasurable).const_mul
      η).smul (hbs N.1).1.aestronglyMeasurable)).add
      (((hH N.2).memLp.aestronglyMeasurable.const_mul η).smul
        ((hbs N.1).1.sub (hbs N.2).1).aestronglyMeasurable)
  have hd (N : ℕ × ℕ) (y : Plane) (hy : y ∈ Q) : |w N.1 y - w N.2 y| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hCw N.1 y hy, hCw N.2 y hy])
  have hgb (N : ℕ × ℕ) (y : Plane) (hy : y ∈ Q) : ‖g N y‖ ≤ 4 * |η| * C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 : ‖bs N.1 y - bs N.2 y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [(hbs N.1).2 y, (hbs N.2).2 y])
    calc _ ≤ |η| * (2 * C) * 1 + |η| * C * 2 := by
          gcongr
          · exact hd N y hy
          · exact (hbs N.1).2 y
          · exact hCw N.2 y hy
      _ = _ := by ring
  have hmem : ∀ᵐ y ∂volume.restrict Q, y ∈ Q := ae_restrict_mem hQo.measurableSet
  have hg2 (N : ℕ × ℕ) : MemLp (g N) 2 (volume.restrict Q) :=
    MemLp.of_bound (hgm N) _ (hmem.mono (hgb N))
  -- Caccioppoli
  have key (N : ℕ × ℕ) : ∫ y in Q, ζ y ^ 2 * ‖p N.1 y - p N.2 y‖ ^ 2 ≤
      ∫ y in Q, (34 * ((w N.1 y - w N.2 y) ^ 2 * ‖∇ ζ y‖ ^ 2) + 4 * ‖g N y‖ ^ 2) := by
    have h1 := LinEq.diff (hbs N.1).1 (hbs N.1).2 (hbs N.2).1 (hbs N.2).2 (hH N.1) (hH N.2)
      (linEq_square hV hlV (hw N.1)) (linEq_square hV hlV (hw N.2))
    have h2 : IsWeakSol Q (fun _ => 1) (fun _ => 0) (g N) 0 (fun y => p N.1 y - p N.2 y) := by
      intro φ hφ
      have h3 := h1 φ hφ
      rw [Hoelder.flux_one]
      have i1 := DirichletAux.integrable_inner ((hH N.1).gradMemLp.sub (hH N.2).gradMemLp)
        (hφ.memLp_gradient 2 (volume.restrict Q))
      have m1 : MemLp (fun y => (η * (w N.1 y - w N.2 y)) • bs N.1 y) 2 (volume.restrict Q) := by
        have := (memLp_flux' (hbs N.1).1 (hbs N.1).2 ((hH N.1).memLp.sub (hH N.2).memLp)
          (MemLp.zero (ε := Plane)) η)
        simpa using this
      have i2 := DirichletAux.integrable_inner m1 (hφ.memLp_gradient 2 (volume.restrict Q))
      have i3 := DirichletAux.integrable_inner (hg2 N) (hφ.memLp_gradient 2 (volume.restrict Q))
      simp only [zero_mul, add_zero, neg_zero, zero_sub, inner_add_left] at h3
      have e1 := integral_add i1 i2
      have e2 : ∫ y in Q, -⟪(η * w N.2 y) • (bs N.1 y - bs N.2 y), ∇ φ y⟫ =
          (∫ y in Q, ⟪(η * (w N.1 y - w N.2 y)) • bs N.1 y, ∇ φ y⟫) -
            ∫ y in Q, ⟪g N y, ∇ φ y⟫ := by
        rw [← integral_sub i2 i3]
        exact integral_congr_ae (.of_forall fun y => by simp only [hg, inner_add_left]; ring)
      rw [e2] at h3
      have e3 : ∫ y in Q, ((0 : Plane → ℝ) y * φ y - ⟪g N y, ∇ φ y⟫) =
          -∫ y in Q, ⟪g N y, ∇ φ y⟫ := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun y => by simp)
      rw [e3]
      simp only [Pi.sub_apply] at e1
      linarith
    have h4 := Hoelder.caccioppoli (lam := 1) one_pos le_rfl hQo (Hoelder.isCoeff_one Q)
      (.of_forall fun y => by simp) ((hH N.1).sub (hH N.2)) (hg2 N) (MemLp.zero (ε := ℝ)) h2 z1 z2 0
    simp only [Pi.sub_apply, sub_zero, inv_one, one_pow, mul_one, Pi.zero_apply, zero_mul,
      integral_zero, mul_zero, add_zero] at h4
    have j1 : Integrable (fun y => (w N.1 y - w N.2 y) ^ 2 * ‖∇ ζ y‖ ^ 2) (volume.restrict Q) := by
      have h5 : MemLp (fun y => (w N.1 y - w N.2 y) * ‖∇ ζ y‖) 2 (volume.restrict Q) := by
        have h6 := Hoelder.memLp_smul_grad ((hH N.1).sub (hH N.2)) z1 0
        simpa [norm_smul] using (memLp_norm_iff (h6.aestronglyMeasurable)).2 h6 |>.of_le
          (g := fun y => ‖(w N.1 y - w N.2 y - 0) • ∇ ζ y‖) (f := fun y =>
            (w N.1 y - w N.2 y) * ‖∇ ζ y‖)
          (((hH N.1).memLp.sub (hH N.2).memLp).aestronglyMeasurable.mul
            z1.continuous_gradient.norm.aestronglyMeasurable)
          (.of_forall fun y => by simp [norm_smul])
      simpa only [mul_pow] using h5.integrable_sq
    rw [integral_add (j1.const_mul _) ((integrable_norm_sq (hg2 N)).const_mul _),
      integral_const_mul, integral_const_mul]
    exact h4
  -- the right side tends to zero
  have hrhs : Tendsto (fun N : ℕ × ℕ => ∫ y in Q, (34 * ((w N.1 y - w N.2 y) ^ 2 * ‖∇ ζ y‖ ^ 2) +
      4 * ‖g N y‖ ^ 2)) atTop (𝓝 0) := by
    have h0 : ∫ _ in Q, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 34 * ((2 * C) ^ 2 * (K / (l - l / 2)) ^ 2) + 4 * (4 * |η| * C) ^ 2)
      (.of_forall fun N => ?_) (.of_forall fun N => hmem.mono fun y hy => ?_)
      (integrable_const _) ?_
    · exact ((((((hH N.1).memLp.sub (hH N.2).memLp).aestronglyMeasurable.pow 2).mul
        (z1.continuous_gradient.norm.pow 2).aestronglyMeasurable)).const_mul _).add
          (((hgm N).norm.pow 2).const_mul _)
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs (w N.1 y - w N.2 y)]
      gcongr
      · exact hd N y hy
      · exact z5 y
      · exact hgb N y hy
    · filter_upwards [hmem, ae_restrict_of_ae_restrict_of_subset hQV hlim] with y hy hb
      have t1 : Tendsto (fun N : ℕ × ℕ => w N.1 y - w N.2 y) atTop (𝓝 0) := by
        simpa using ((hwl y (hQV hy)).comp hfst).sub ((hwl y (hQV hy)).comp hsnd)
      have t2 : Tendsto (fun N : ℕ × ℕ => bs N.1 y - bs N.2 y) atTop (𝓝 0) := by
        simpa using (hb.comp hfst).sub (hb.comp hsnd)
      have t3 : Tendsto (fun N => g N y) atTop (𝓝 0) := by
        have t4 := ((t1.const_mul η).smul (hb.comp hfst)).add
          ((((hwl y (hQV hy)).comp hsnd).const_mul η).smul t2)
        simpa using t4
      simpa using ((t1.pow 2).mul_const (‖∇ ζ y‖ ^ 2) |>.const_mul 34).add
        ((t3.norm.pow 2).const_mul 4)
  have hz := ENNReal.tendsto_ofReal (squeeze_zero (fun N => integral_nonneg fun y => by positivity)
    key hrhs)
  rw [ENNReal.ofReal_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le)
    fun N => ?_
  have j2 : Integrable (fun y => ζ y ^ 2 * ‖p N.1 y - p N.2 y‖ ^ 2) (volume.restrict Q) := by
    have h5 := Hoelder.memLp_cut_smul ((hH N.1).sub (hH N.2)) z1 z2
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      using integrable_norm_sq h5
  beta_reduce
  rw [ofReal_integral_eq_lintegral_ofReal j2 (.of_forall fun y => by positivity)]
  have hsub : openSquare x (l / 2) ⊆ Q := fun y hy i => (hy i).trans (by linarith)
  calc _ = ∫⁻ y in openSquare x (l / 2),
        ENNReal.ofReal (ζ y ^ 2 * ‖p N.1 y - p N.2 y‖ ^ 2) := by
        refine setLIntegral_congr_fun (Spaces.isOpen_openSquare _ _).measurableSet fun y hy => ?_
        beta_reduce
        rw [z3 y fun i => by have := hy i; linarith, one_pow, one_mul,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := lintegral_mono_set hsub

/-- The limit is a solution: the gradients and the fluxes converge in `L²_loc`. -/
theorem exists_limit (hV : IsOpen V) (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => bs n x) atTop (𝓝 (b x)))
    (hw : ∀ n, IsAdjointSol η (bs n) V (w n) (p n)) (hwl : ∀ x ∈ V,
      Tendsto (fun n => w n x) atTop (𝓝 (w₀ x))) (hw₀ : ContinuousOn w₀ V)
    (hbd : ∀ K, IsCompact K → K ⊆ V → ∃ C : ℝ, ∀ n, ∀ x ∈ K, |w n x| ≤ C) :
    ∃ p₀, IsH1Loc V w₀ p₀ ∧ ∀ Φ : Plane → Plane, Continuous Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ V → Tendsto (fun n => ∫ x in V, ⟪p n x + (η * w n x) • bs n x, Φ x⟫) atTop
        (𝓝 (∫ x in V, ⟪p₀ x + (η * w₀ x) • b x, Φ x⟫)) := by
  have hpK (n : ℕ) {K : Set Plane} (hK : IsCompact K) (hKV : K ⊆ V) :=
    KilledB.memLp_of_isH1Loc hV (hw n).h1Loc hK hKV
  have hw0m {K : Set Plane} (hK : IsCompact K) (hKV : K ⊆ V) :
      AEStronglyMeasurable w₀ (volume.restrict K) :=
    (hw₀.mono hKV).aestronglyMeasurable hK.measurableSet
  have hw0b {K : Set Plane} (hKV : K ⊆ V) {C : ℝ} (hC : ∀ n, ∀ x ∈ K, |w n x| ≤ C) (x : Plane)
      (hx : x ∈ K) : |w₀ x| ≤ C :=
    le_of_tendsto (hwl x (hKV hx)).abs (.of_forall fun n => hC n x hx)
  -- convergence of the functions
  have hwL {K : Set Plane} (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp w₀ 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => w n x - w₀ x) 2 (volume.restrict K)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbd K hK hKV
    have hfin : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have hmem : ∀ᵐ y ∂volume.restrict K, y ∈ K := ae_restrict_mem hK.measurableSet
    have h0 : MemLp w₀ 2 (volume.restrict K) :=
      MemLp.of_bound (hw0m hK hKV) C (hmem.mono (hw0b hKV hC))
    refine ⟨h0, (tendsto_eLpNorm_iff fun n => (hpK n hK hKV).1.sub h0).2 ?_⟩
    have h1 := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
      (F := fun n x => ‖w n x - w₀ x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (2 * C) ^ 2)
      (fun n => ((hpK n hK hKV).1.sub h0).aestronglyMeasurable.norm.pow 2) (integrable_const _)
      (fun n => hmem.mono fun x hx => by
        rw [norm_pow, norm_norm]
        gcongr
        exact (norm_sub_le _ _).trans (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hC n x hx, hw0b hKV hC x hx]))
      (hmem.mono fun x hx => by
        simpa using ((hwl x (hKV hx)).sub_const (w₀ x)).norm.pow 2)
    simpa using h1
  -- the limit of the gradients in a compact set
  have hex {K : Set Plane} (hK : IsCompact K) (hKV : K ⊆ V) : ∃ q, MemLp q 2 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => p n x - q x) 2 (volume.restrict K)) atTop (𝓝 0) := by
    have h1 := tendsto_compact (F := fun (N : ℕ × ℕ) x => p N.1 x - p N.2 x)
      (fun N K hK hKV => ((hpK N.1 hK hKV).2.sub (hpK N.2 hK hKV).2).aestronglyMeasurable)
      (fun x hx => cauchy_square hV hbs hlim hw hwl hbd hx) hK hKV
    let f : ℕ → Lp Plane 2 (volume.restrict K) := fun n => (hpK n hK hKV).2.toLp (p n)
    have hf : CauchySeq f := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rw [ENNReal.toReal_zero] at h2
      refine h2.congr fun N => ?_
      rw [dist_edist, Lp.edist_toLp_toLp]
      rfl
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hf
    refine ⟨q, Lp.memLp q, ?_⟩
    have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hq
    refine h3.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hpK n hK hKV).2.coeFn_toLp] with x hx
    simp only [Pi.sub_apply, f, hx]
  have hsq (z : Plane) (l : ℝ) (hl : closure (openSquare z l) ⊆ V) :
      ∃ q, IsH1 (openSquare z l) w₀ q ∧ Tendsto (fun n =>
        eLpNorm (fun x => p n x - q x) 2 (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
    have hK := (Spaces.isBounded_openSquare z l).isCompact_closure
    have hle := Measure.restrict_mono (subset_closure (s := openSquare z l)) (le_refl volume)
    obtain ⟨q, q1, q2⟩ := hex hK hl
    obtain ⟨u1, u2⟩ := hwL hK hl
    have t (F : ℕ → Plane → Plane) (h : Tendsto (fun n =>
        eLpNorm (F n) 2 (volume.restrict (closure (openSquare z l)))) atTop (𝓝 0)) :
        Tendsto (fun n => eLpNorm (F n) 2 (volume.restrict (openSquare z l))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ hle
    refine ⟨q, IsH1.of_tendsto (fun n => (hw n).h1Loc z l hl) (u1.mono_measure hle)
      (q1.mono_measure hle) ?_ (t _ q2), t _ q2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u2 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle
  obtain ⟨p₀, hp₀⟩ := KilledB.exists_isH1Loc hV
    fun z l hl => (hsq z l hl).imp fun _ h => h.1
  refine ⟨p₀, hp₀, fun Φ hΦ hΦc hΦV => ?_⟩
  set K := tsupport Φ with hKd
  have hK : IsCompact K := hΦc
  have hred (F : Plane → Plane) : ∫ x in V, ⟪F x, Φ x⟫ = ∫ x in K, ⟪F x, Φ x⟫ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hΦV fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx.2, inner_zero_right]
  simp only [hred]
  have hfin : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmem : ∀ᵐ y ∂volume.restrict K, y ∈ K := ae_restrict_mem hK.measurableSet
  have hΦ2 : MemLp Φ 2 (volume.restrict K) := (hΦ.memLp_of_hasCompactSupport hΦc).restrict K
  have hgr : Tendsto (fun n => eLpNorm (fun x => p n x - p₀ x) 2 (volume.restrict K)) atTop
      (𝓝 0) := by
    refine tendsto_compact (V := V) (fun n K hK hKV => ((hpK n hK hKV).2.sub
      (KilledB.memLp_of_isH1Loc hV hp₀ hK hKV).2).aestronglyMeasurable) (fun x hx => ?_) hK hΦV
    obtain ⟨l, hl, -, hlV⟩ := exists_square hV hx
    refine ⟨openSquare x l, (Spaces.isOpen_openSquare _ _).mem_nhds fun i => by simpa using hl, ?_⟩
    obtain ⟨q, q1, q2⟩ := hsq x l hlV
    have h1 := ((ENNReal.continuous_pow 2).tendsto 0).comp q2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun n => ?_
    rw [Function.comp_apply]
    have h2 := IsH1.grad_unique (Spaces.isOpen_openSquare x l) q1 (hp₀ x l hlV)
    rw [eLpNorm_congr_ae (g := fun y => p n y - p₀ y) (h2.mono fun y hy => by simp only [hy]),
      Spaces.eLpNorm_two_sq (f := fun y => p n y - p₀ y) (((hw n).h1Loc x l hlV).gradMemLp.sub
        (hp₀ x l hlV).gradMemLp).aestronglyMeasurable]
    rfl
  obtain ⟨C, hC⟩ := hbd K hK hΦV
  have hC0 {x : Plane} (hx : x ∈ K) : 0 ≤ C := (abs_nonneg _).trans (hC 0 x hx)
  have hb1 : ∀ᵐ x ∂volume.restrict K, Tendsto (fun n => bs n x) atTop (𝓝 (b x)) :=
    ae_restrict_of_ae_restrict_of_subset hΦV hlim
  have hbm : AEStronglyMeasurable b (volume.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hbs n).1.aestronglyMeasurable) hb1
  have hbb : ∀ᵐ x ∂volume.restrict K, ‖b x‖ ≤ 1 := hb1.mono fun x hx =>
    le_of_tendsto hx.norm (.of_forall fun n => (hbs n).2 x)
  have m1 (n : ℕ) : MemLp (fun x => (η * w n x) • bs n x) 2 (volume.restrict K) := by
    refine MemLp.of_bound (((hpK n hK hΦV).1.aestronglyMeasurable.const_mul η).smul
      (hbs n).1.aestronglyMeasurable) (|η| * C) (hmem.mono fun x hx => ?_)
    rw [norm_smul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) ((hbs n).2 x)).trans
      (mul_le_mul_of_nonneg_left (hC n x hx) (abs_nonneg _))
  have m2 : MemLp (fun x => (η * w₀ x) • b x) 2 (volume.restrict K) := by
    refine MemLp.of_bound (((hw0m hK hΦV).const_mul η).smul hbm) (|η| * C) ?_
    filter_upwards [hmem, hbb] with x hx hbx
    rw [norm_smul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hbx).trans
      (mul_le_mul_of_nonneg_left (hw0b hΦV hC x hx) (abs_nonneg _))
  have hp0 : MemLp p₀ 2 (volume.restrict K) := (KilledB.memLp_of_isH1Loc hV hp₀ hK hΦV).2
  have t1 := Hoelder.tendsto_integral_inner (fun n => (hpK n hK hΦV).2) hp0 hΦ2 hgr
  have t2 : Tendsto (fun n => ∫ x in K, ⟪(η * w n x) • bs n x, Φ x⟫) atTop
      (𝓝 (∫ x in K, ⟪(η * w₀ x) • b x, Φ x⟫)) := by
    obtain ⟨B, hB⟩ := hΦc.exists_bound_of_continuous hΦ
    refine tendsto_integral_of_dominated_convergence (fun _ => |η| * C * B)
      (fun n => (m1 n).aestronglyMeasurable.inner hΦ.aestronglyMeasurable) (integrable_const _)
      (fun n => hmem.mono fun x hx => ?_) ?_
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, norm_mul]
      have h1 : ‖η‖ * ‖w n x‖ * ‖bs n x‖ ≤ |η| * C :=
        (mul_le_of_le_one_right (by positivity) ((hbs n).2 x)).trans
          (mul_le_mul_of_nonneg_left (hC n x hx) (abs_nonneg _))
      have := hC0 hx
      exact mul_le_mul h1 (hB x) (norm_nonneg _) (by positivity)
    · filter_upwards [hmem, hb1] with x hx hbx
      exact (((hwl x (hΦV hx)).const_mul η).smul hbx).inner tendsto_const_nhds
  have e (q : Plane → Plane) (r : Plane → Plane) (hq : MemLp q 2 (volume.restrict K))
      (hr : MemLp r 2 (volume.restrict K)) : ∫ x in K, ⟪q x + r x, Φ x⟫ =
        (∫ x in K, ⟪Φ x, q x⟫) + ∫ x in K, ⟪r x, Φ x⟫ := by
    rw [← integral_add (DirichletAux.integrable_inner hΦ2 hq)
        (DirichletAux.integrable_inner hr hΦ2)]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [inner_add_left, real_inner_comm (q x)])
  rw [e _ _ hp0 m2]
  exact (t1.add t2).congr fun n => (e _ _ (hpK n hK hΦV).2 (m1 n)).symm

end PlanarDrift.ModelCont
