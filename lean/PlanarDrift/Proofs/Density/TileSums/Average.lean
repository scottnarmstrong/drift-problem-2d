module

public import Mathlib.MeasureTheory.Function.Floor
public import PlanarDrift.Proofs.Bg.Sums.Moments
public import PlanarDrift.Proofs.Density.TileSums.Basic
public import PlanarDrift.Statements.Density.Neighbors
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Density.TileAverage.Stmt` (Lemma 9.5, second part, §9.2, proof §9.2):
the moments of an average of centered local terms. The plane is divided into half-open squares of
side `4Fh + 1`, in four classes. No use is made of the bounded support of `ν`. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarDrift

namespace DensTiles

/-! ### Moments of an average over a set -/

lemma ofReal_pow_two_mul (x : ℝ) (p : ℕ) : ENNReal.ofReal (x ^ (2 * p)) = ‖x‖ₑ ^ (2 * p) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, pow_mul, pow_mul,
    sq_abs]

/-- Jensen's inequality for the integral over a set of finite measure, for the power `n`. -/
lemma enorm_integral_pow_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ}
    (hf : AEStronglyMeasurable f ν) (n : ℕ) (hn : 1 ≤ n) :
    ‖∫ y, f y ∂ν‖ₑ ^ n ≤ ν univ ^ (n - 1) * ∫⁻ y, ‖f y‖ₑ ^ n ∂ν := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (p := 1) (q := n) one_pos
    (by exact_mod_cast hn) hf
  simp only [eLpNorm', ENNReal.rpow_one, one_div, inv_one, ENNReal.rpow_natCast] at h
  have h2 := pow_le_pow_left' ((enorm_integral_le_lintegral_enorm f).trans h) n
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hn0.ne', ENNReal.rpow_one, mul_comm, sub_mul, one_mul,
    inv_mul_cancel₀ hn0.ne', ← ENNReal.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]

lemma lintegral_average_pow_le {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [SFinite P] {ν : Measure Y} [SFinite ν] {f : Y × Ω → ℝ} (hf : Measurable f)
    (n : ℕ) (hn : 1 ≤ n) {M : ℝ≥0∞} (hM : ∀ y, ∫⁻ ω, ‖f (y, ω)‖ₑ ^ n ∂P ≤ M) :
    ∫⁻ ω, ‖∫ y, f (y, ω) ∂ν‖ₑ ^ n ∂P ≤ ν univ ^ n * M := by
  have hm : Measurable fun q : Ω × Y => ‖f (q.2, q.1)‖ₑ ^ n :=
    ((hf.comp measurable_swap).enorm).pow_const n
  calc _ ≤ ∫⁻ ω, ν univ ^ (n - 1) * ∫⁻ y, ‖f (y, ω)‖ₑ ^ n ∂ν ∂P :=
        lintegral_mono fun ω => enorm_integral_pow_le
          (hf.comp measurable_prodMk_right).aestronglyMeasurable n hn
    _ = ν univ ^ (n - 1) * ∫⁻ y, ∫⁻ ω, ‖f (y, ω)‖ₑ ^ n ∂P ∂ν := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right',
          lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ ν univ ^ (n - 1) * (M * ν univ) := by
        gcongr
        exact (lintegral_mono hM).trans (by rw [lintegral_const])
    _ = _ := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; ring

/-! ### The squares -/

/-- The index of the half-open square of side `S` which contains `x`. -/
noncomputable def cellIndex (S : ℝ) (x : Plane) : Fin 2 → ℤ := fun i => ⌊x i / S⌋

lemma measurable_cellIndex (S : ℝ) : Measurable (cellIndex S) :=
  Measurable.of_eval fun i => Int.measurable_floor.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.div_const S)

lemma cellIndex_spec {S : ℝ} (hS : 0 < S) {x : Plane} {j : Fin 2 → ℤ} (h : cellIndex S x = j)
    (i : Fin 2) : S * j i ≤ x i ∧ x i < S * j i + S := by
  have h1 : ⌊x i / S⌋ = j i := congrFun h i
  have h2 := Int.floor_le (x i / S)
  have h3 := Int.lt_floor_add_one (x i / S)
  rw [h1, le_div_iff₀ hS] at h2
  rw [h1, div_lt_iff₀ hS] at h3
  constructor <;> linarith

/-- The neighborhood of a square which determines its contribution. -/
def halo (S t : ℝ) (j : Fin 2 → ℤ) : Set Plane :=
  {x | ∀ i, S * j i - t < x i ∧ x i < S * j i + S + t}

lemma isOpen_halo (S t : ℝ) (j : Fin 2 → ℤ) : IsOpen (halo S t j) := by
  have : halo S t j = ⋂ i : Fin 2, {x : Plane | S * j i - t < x i ∧ x i < S * j i + S + t} := by
    ext x
    simp [halo]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous fun x : Plane => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

lemma ball_subset_halo {S t : ℝ} (hS : 0 < S) {x : Plane} {j : Fin 2 → ℤ}
    (h : cellIndex S x = j) : ball x t ⊆ halo S t j := by
  intro y hy i
  have h1 := cellIndex_spec hS h i
  have h2 : |y i - x i| < t := by
    rw [mem_ball, dist_eq_norm] at hy
    exact (Hoelder.abs_apply_le_norm (y - x) i).trans_lt hy
  rw [abs_lt] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The four classes. -/
def parity (j : Fin 2 → ℤ) : Fin 2 → Bool := fun i => decide (j i % 2 = 0)

lemma halo_sep {S t : ℝ} (hS : 0 < S) (hSt : 2 * t + 1 ≤ S) {j j' : Fin 2 → ℤ}
    (hc : parity j = parity j') (hne : j ≠ j') {x y : Plane} (hx : x ∈ halo S t j)
    (hy : y ∈ halo S t j') : 1 ≤ dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h1 : j i % 2 = 0 ↔ j' i % 2 = 0 := by simpa [parity] using congrFun hc i
  have h2 : j i + 2 ≤ j' i ∨ j' i + 2 ≤ j i := by omega
  rw [dist_eq_norm]
  refine le_trans ?_ (Hoelder.abs_apply_le_norm (x - y) i)
  rw [PiLp.sub_apply]
  have hxi := hx i
  have hyi := hy i
  rcases h2 with h | h
  · have h' : ((j i : ℤ) : ℝ) + 2 ≤ j' i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hS.le
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [hxi.2, hyi.1]
  · have h' : ((j' i : ℤ) : ℝ) + 2 ≤ j i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hS.le
    refine le_trans ?_ (le_abs_self _)
    linarith [hyi.2, hxi.1]

end DensTiles

open DensTiles in
/-- Lemma 9.5, second part, §9.2. -/
theorem Density.TileAverage.proof_of (hL : Density.LocalTerm.Stmt)
    (hM : Density.TileMoment.Stmt) : Density.TileAverage.Stmt := by
  intro C₀
  obtain ⟨α₀, hα₀, hM⟩ := hM C₀
  refine ⟨α₀, hα₀, fun p hp => ?_⟩
  obtain ⟨CM, hM⟩ := hM p
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ((2 * p : ℕ) : ℝ≥0∞) := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by rw [hq]; exact_mod_cast (by omega : 2 ≤ 2 * p)
  have hqt : q ≠ ∞ := by rw [hq]; exact ENNReal.natCast_ne_top _
  have hqr : q.toReal = ((2 * p : ℕ) : ℝ) := by rw [hq, ENNReal.toReal_natCast]
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hq2).ne'
  have h2p : 1 ≤ 2 * p := by omega
  have hp0 : 2 * p ≠ 0 := by omega
  obtain ⟨C₁, hC₁⟩ := Bg.ColoredMoments.proof q hq2 hqt
  refine ⟨((C₁ : ℝ) * 4) ^ (2 * p) * CM, fun μ _ Q hμ η F h hη hη1 hF hh hN ν _ m _ hm hν => ?_⟩
  have hh0 : 0 < h := by linarith
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = 4 * F * h + 1 := ⟨_, rfl⟩
  have hS : 0 < S := by rw [hSdef]; positivity
  -- the local terms
  set f : Plane × Drift → ℝ := fun q => localTerm η q.2 F h q.1 with hf
  have hfm : Measurable f := (hL.2.2.2 η F h hη hF hh0).2
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞, M = ENNReal.ofReal (CM * (1 + Real.log h) ^ (2 * p)) := ⟨_, rfl⟩
  have hfM : ∀ a, ∫⁻ b, ‖f (a, b)‖ₑ ^ (2 * p) ∂μ ≤ M := fun a => by
    rw [hMdef]
    refine le_trans (le_of_eq (lintegral_congr fun b => ?_)) (hM μ Q hμ η F h a hη hη1 hF hh hN)
    exact (ofReal_pow_two_mul _ _).symm
  have hint : Integrable f (ν.prod μ) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    have h1 : ∀ x : ℝ≥0∞, x ≤ 1 + x ^ (2 * p) := fun x => by
      rcases le_total x 1 with hx | hx
      · exact hx.trans le_self_add
      · exact (le_self_pow₀ hx (by omega)).trans le_add_self
    rw [HasFiniteIntegral, lintegral_prod _ hfm.enorm.aemeasurable]
    calc _ ≤ ∫⁻ _, (1 + M) ∂ν := by
          refine lintegral_mono fun a => (lintegral_mono fun b => h1 _).trans ?_
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          gcongr
          exact hfM a
      _ < ∞ := by
          rw [lintegral_const, measure_univ, mul_one, hMdef]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  -- the contributions of the squares
  set U : (Fin 2 → ℤ) → Set Plane := fun j => cellIndex S ⁻¹' {j} with hU
  have hUm : ∀ j, MeasurableSet (U j) := fun j =>
    measurable_cellIndex S (measurableSet_singleton j)
  have hUd : Pairwise (Function.onFun Disjoint U) := fun j j' hj =>
    Disjoint.preimage _ (disjoint_singleton.2 hj)
  have hUu : ⋃ j, U j = univ := by
    ext x
    simp [hU]
  set X : (Fin 2 → ℤ) → Drift → ℝ := fun j b => ∫ a in U j, f (a, b) ∂ν with hX
  have hXm : ∀ j, Measurable (X j) := fun j =>
    (StronglyMeasurable.integral_prod_left' (μ := ν.restrict (U j))
      hfm.stronglyMeasurable).measurable
  have hXcut : ∀ j b, X j (Drift.cut (halo S (2 * F * h) j) b) = X j b := fun j b => by
    refine setIntegral_congr_fun (hUm j) fun a ha => ?_
    exact apply_cut isOpen_ball.measurableSet (isOpen_halo _ _ _).measurableSet
      (ball_subset_halo hS ha) ((hL.2.2.2 η F h hη hF hh0).1 a) b
  have hind : ∀ c, iIndepFun (fun j : {j // parity j = c} => X j) μ := fun c =>
    (Drift.Independent.proof μ Q hμ {j // parity j = c} (fun j => halo S (2 * F * h) j)
      (fun j => isOpen_halo _ _ _) fun j j' hne x hx y hy =>
        halo_sep hS (by rw [hSdef]; linarith) (j.2.trans j'.2.symm)
          (fun h => hne (Subtype.ext h)) hx hy).2 (fun _ => ℝ) (fun j => X j) (fun j => hXm j)
      fun j b => hXcut j b
  have hsum : ∀ᵐ b ∂μ, HasSum (fun j => X j b - ∫ b', X j b' ∂μ)
      (∫ a, (f (a, b) - ∫ b', f (a, b') ∂μ) ∂ν) := by
    filter_upwards [hint.prod_left_ae] with b hb
    have h1 : Integrable (fun a => ∫ b', f (a, b') ∂μ) ν := hint.integral_prod_left
    have h2 := hasSum_integral_iUnion (f := fun a => f (a, b) - ∫ b', f (a, b') ∂μ) (μ := ν)
      hUm hUd (hb.sub h1).integrableOn
    rw [hUu, setIntegral_univ] at h2
    refine h2.congr_fun fun j => ?_
    rw [integral_sub hb.integrableOn h1.integrableOn]
    congr 1
    refine integral_integral_swap (f := fun (b' : Drift) a => f (a, b')) ?_
    exact (hint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).swap
  have hmain := hC₁ Drift (Fin 2 → ℤ) (Fin 2 → Bool) μ parity X _
    (fun j => (hXm j).aemeasurable) hind hsum
  -- the norms
  have hnorm : ∀ g : Drift → ℝ, Measurable g →
      eLpNorm g q μ ^ (2 * p) = ∫⁻ b, ‖g b‖ₑ ^ (2 * p) ∂μ := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hg.aestronglyMeasurable, hqr,
      ← ENNReal.rpow_mul_natCast,
      one_div, inv_mul_cancel₀ (by exact_mod_cast (by omega : 2 * p ≠ 0)), ENNReal.rpow_one]
    simp only [ENNReal.rpow_natCast]
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0∞, T ^ (2 * p) = M :=
    ⟨M ^ ((2 * p : ℕ) : ℝ)⁻¹, ENNReal.rpow_inv_natCast_pow hp0 _⟩
  have hXn : ∀ j, eLpNorm (X j) q μ ≤ ν (U j) * T := fun j => by
    have h1 := lintegral_average_pow_le (P := μ) (ν := ν.restrict (U j)) hfm (2 * p) h2p hfM
    rw [Measure.restrict_apply_univ, ← hT, ← mul_pow] at h1
    exact (ENNReal.pow_le_pow_left_iff hp0).1 ((hnorm _ (hXm j)).trans_le h1)
  have hUν : ∀ j, ν (U j) ≤ ENNReal.ofReal m := fun j => by
    refine (measure_mono ?_).trans (hν (WithLp.toLp 2 fun i => S * j i + S / 2))
    intro x hx i
    have h1 := cellIndex_spec hS hx i
    rw [abs_le, ← hSdef]
    constructor <;> linarith [h1.1, h1.2]
  have hsq : ∑' j, eLpNorm (X j) q μ ^ 2 ≤ T ^ 2 * ENNReal.ofReal m := by
    calc _ ≤ ∑' j, T ^ 2 * ENNReal.ofReal m * ν (U j) := by
          refine ENNReal.tsum_le_tsum fun j => (pow_le_pow_left' (hXn j) 2).trans ?_
          calc (ν (U j) * T) ^ 2 = T ^ 2 * ν (U j) * ν (U j) := by ring
            _ ≤ _ := by gcongr; exact hUν j
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hUd hUm, hUu, measure_univ, mul_one]
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ≥0∞) = 4 := by simp
  calc _ = eLpNorm (fun b => ∫ a, (f (a, b) - ∫ b', f (a, b') ∂μ) ∂ν) q μ ^ (2 * p) := by
        have hfs := hfm.stronglyMeasurable
        rw [hnorm _ (StronglyMeasurable.integral_prod_left' (μ := ν) (f := fun q : Plane × Drift =>
          f q - ∫ b', f (q.1, b') ∂μ)
          (hfs.sub (hfs.integral_prod_right'.comp_measurable measurable_fst))).measurable]
        exact lintegral_congr fun b => ofReal_pow_two_mul _ _
    _ ≤ (C₁ * 4 * (T ^ 2 * ENNReal.ofReal m) ^ (1 / 2 : ℝ)) ^ (2 * p) := by
        refine pow_le_pow_left' (hmain.trans ?_) _
        rw [hcard]
        gcongr
    _ = (C₁ * 4) ^ (2 * p) * (M * ENNReal.ofReal m ^ p) := by
        rw [mul_pow, pow_mul ((T ^ 2 * ENNReal.ofReal m) ^ (1 / 2 : ℝ)), ← ENNReal.rpow_natCast
          ((T ^ 2 * ENNReal.ofReal m) ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
        norm_num
        rw [mul_pow (T ^ 2), ← pow_mul, hT]
    _ = _ := by
        have h1 : (0 : ℝ) ≤ ((1 + Real.log h) ^ 2 * m) ^ p := by positivity
        rw [ENNReal.ofReal_mul' h1, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal, hMdef, mul_pow ((1 + Real.log h) ^ 2), ← pow_mul,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + Real.log h) ^ (2 * p)),
          ENNReal.ofReal_mul' (by positivity : 0 ≤ (1 + Real.log h) ^ (2 * p)),
          ENNReal.ofReal_pow hm]
        norm_num
        ring

end PlanarDrift
