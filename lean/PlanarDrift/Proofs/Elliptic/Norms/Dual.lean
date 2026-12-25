module

public import PlanarDrift.Proofs.Bg.SquareH2.Main
public import PlanarDrift.Proofs.Elliptic.Norms.Components
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Solutions
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `TK.NormsDual` (Lemma 6.3 (ii), (6.15)), §6.3, proof §6.3: the map `Ψ ↦ ∇w`, `-σ Δw + α w =
∇·Ψ`, is bounded for `P_s`,
uniformly in `α ≥ 0`. For a field `D` which is constant on the cells of generation `n` the distance
of `∇w` from its averages of generation `j` is at most `C min(1, 3^{-(j-n)/2}) ‖D‖`, by a cut-off
of `D` and the bound in `H²`; then Schur's test. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace NormsPf

open NormsGrid

variable {z : Plane} {l σ α : ℝ}

/-- From `L²` integrals to the normalized norms. -/
lemma avgNorm_le_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (hl : 0 < l)
    {f : Plane → E} {g : Plane → F} (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ x in openSquare z l, ‖f x‖ ^ 2 ≤ c ^ 2 * ∫ x in openSquare z l, ‖g x‖ ^ 2) :
    avgNorm 2 z l f ≤ ENNReal.ofReal c * avgNorm 2 z l g := by
  rw [Hoelder.setIntegral_eq_sq_mul hl, Hoelder.setIntegral_eq_sq_mul hl fun x => ‖g x‖ ^ 2,
    ← toReal_avgNorm_sq hl hf, ← toReal_avgNorm_sq hl hg, mul_left_comm] at h
  have h1 := le_of_mul_le_mul_left h (by positivity)
  rw [← mul_pow] at h1
  have h2 := le_of_sq_le_sq h1 (mul_nonneg hc ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_toReal (avgNorm_ne_top hl hf), ← ENNReal.ofReal_toReal
    (avgNorm_ne_top hl hg), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h2

/-- The solution with a test field: `‖∇w - (∇w)_j‖ ≤ C 3^{-j} l ‖∇Φ‖`, by the bound in `H²`. -/
lemma smooth_decay (hM : Bg.MultiscalePoincare.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l σ α : ℝ), 0 < l → 1 / 2 ≤ σ → 0 ≤ α → ∀ φ₀ φ₁ : Plane → ℝ,
      IsTest (openSquare z l) φ₀ → IsTest (openSquare z l) φ₁ → ∀ w r,
      IsSol z l σ α (field φ₀ φ₁) 0 w r → ∀ j : ℕ,
      avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
        ENNReal.ofReal (C * l * 3 ^ (-(j : ℝ))) *
          (avgNorm 2 z l (∇ φ₀) + avgNorm 2 z l (∇ φ₁)) := by
  obtain ⟨C₁, hC₁, hP⟩ := poincare_cells hM
  obtain ⟨C₂, hH⟩ := Bg.SquareH2.proof
  set c : ℝ := √|C₂| with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨2 * C₁ * (c * 4 + 1), by positivity, ?_⟩
  intro z l σ α hl hσ hα φ₀ φ₁ h0 h1 w r hw j
  have hσ0 : 0 < σ := by linarith
  set D : Plane → ℝ := fun x => ∇ φ₀ x 0 + ∇ φ₁ x 1 with hD
  have hDm : MemLp D 2 (volume.restrict (openSquare z l)) := memLp_div h0 h1
  have hwm := hw.isH10.memLp
  have hrm := hw.isH10.gradMemLp
  -- the equation with a right side in `L²`
  have hsol : ∀ φ ρ, IsH10 (openSquare z l) φ ρ →
      σ * (∫ x in openSquare z l, ⟪r x, ρ x⟫) + α * ∫ x in openSquare z l, w x * φ x =
        ∫ x in openSquare z l, D x * φ x := by
    intro φ ρ hφ
    have e := hw.sol φ ρ hφ
    have e2 := integral_inner_field hφ.toIsH1 h0 h1
    simp only [real_inner_comm (field _ _ _) (ρ _), mul_comm (φ _)] at e2
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at e
    rw [e, e2, neg_neg]
  -- `α ‖w‖ ≤ ‖D‖`
  have hαw : α * (avgNorm 2 z l w).toReal ≤ (avgNorm 2 z l D).toReal := by
    have e := hsol w r hw.isH10
    have e1 : 0 ≤ ∫ x in openSquare z l, ⟪r x, r x⟫ :=
      integral_nonneg fun x => real_inner_self_nonneg
    have e2 : ∫ x in openSquare z l, w x * w x = l ^ 2 * (avgNorm 2 z l w).toReal ^ 2 := by
      rw [toReal_avgNorm_sq hl hwm, ← Hoelder.setIntegral_eq_sq_mul hl]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have e3 := (le_abs_self _).trans (average_inner_le hl hwm hDm)
    simp only [RCLike.inner_apply, conj_trivial] at e3
    rw [e2, Hoelder.setIntegral_eq_sq_mul hl fun x => D x * w x] at e
    set a := (avgNorm 2 z l w).toReal
    set b := (avgNorm 2 z l D).toReal
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have e4 : l ^ 2 * (α * a ^ 2) ≤ l ^ 2 * (a * b) := by
      have := mul_le_mul_of_nonneg_left e3 (sq_nonneg l)
      nlinarith [mul_nonneg hσ0.le e1]
    have e5 := le_of_mul_le_mul_left e4 (by positivity)
    rcases ha0.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hb0
    · exact le_of_mul_le_mul_right (by linarith) h
  set F : Plane → ℝ := fun x => σ⁻¹ • (D x - α • w x) with hF
  have hFm : MemLp F 2 (volume.restrict (openSquare z l)) :=
    (hDm.sub (hwm.const_smul α)).const_smul σ⁻¹
  have hFn : avgNorm 2 z l F ≤ 4 * avgNorm 2 z l D := by
    have e1 : ENNReal.ofReal α * avgNorm 2 z l w ≤ avgNorm 2 z l D := by
      rw [← ENNReal.ofReal_toReal (avgNorm_ne_top hl hwm), ← ENNReal.ofReal_toReal
        (avgNorm_ne_top hl hDm), ← ENNReal.ofReal_mul hα]
      exact ENNReal.ofReal_le_ofReal hαw
    have e2 : ENNReal.ofReal σ⁻¹ ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) ?_)
      linarith
    rw [hF, Norms.avgNorm_const_smul 2 σ⁻¹, Real.enorm_eq_ofReal (by positivity)]
    refine (mul_le_mul' e2 (avgNorm_sub_le D fun x => α • w x)).trans ?_
    rw [Norms.avgNorm_const_smul 2 α, Real.enorm_eq_ofReal hα]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl e1)).trans_eq ?_
    ring
  obtain ⟨H, hH2, hHn⟩ := hH z l hl F w r hFm hw.isH10 fun φ hφ => by
    have e := hsol φ (∇ φ) hφ.isH10
    have i1 := integrable_mul hDm (hφ.memLp 2 _)
    have i2 := (integrable_mul hwm (hφ.memLp 2 _)).const_mul α
    have e2 : ∀ x, F x * φ x = σ⁻¹ * (D x * φ x - α * (w x * φ x)) := fun x => by
      simp only [hF, smul_eq_mul]; ring
    simp only [e2]
    rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, ← e, add_sub_cancel_right,
      inv_mul_cancel_left₀ hσ0.ne']
  have hHd : ∀ d, avgNorm 2 z l (H d) ≤ ENNReal.ofReal c * avgNorm 2 z l F := fun d => by
    refine avgNorm_le_of_sq hl (hH2.grad d).gradMemLp hFm hc0 ?_
    have e1 : ∫ x in openSquare z l, ‖H d x‖ ^ 2 ≤ ∑ i, ∫ x in openSquare z l, ‖H i x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ∫ x in openSquare z l, ‖H i x‖ ^ 2)
        (fun i _ => integral_nonneg fun x => by positivity) (Finset.mem_univ d)
    refine e1.trans (hHn.trans ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hc, Real.sq_sqrt (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun x => sq_nonneg _)
  have hrd : ∀ d, avgNorm 2 z l (fun x => r x d - cellMean z l j (fun y => r y d) x) ≤
      ENNReal.ofReal (C₁ * l * 3 ^ (-(j : ℝ)) * (c * 4)) * avgNorm 2 z l D := fun d => by
    refine ((hP z l hl _ _).1 (hH2.grad d) j).trans ?_
    refine (mul_le_mul' le_rfl ((hHd d).trans (mul_le_mul' le_rfl hFn))).trans_eq ?_
    rw [ENNReal.ofReal_mul (p := C₁ * l * 3 ^ (-(j : ℝ))) (by positivity),
      ENNReal.ofReal_mul hc0, ENNReal.ofReal_ofNat]
    ring
  refine (avgNorm_sub_cellMean_le_components hl j hrm).trans
    ((add_le_add (hrd 0) (hrd 1)).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (avgNorm_div_le h0 h1)
  have : 0 ≤ C₁ * l * 3 ^ (-(j : ℝ)) := by positivity
  nlinarith

/-- The factor of Schur's test. -/
@[expose] noncomputable def fac (j n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 ((3 : ℝ) ^ (-((j : ℝ) + (0 : ℕ) - n) / 2)))

/-- The solution with a field which is constant on the cells of generation `n`. -/
lemma step_decay (hM : Bg.MultiscalePoincare.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l σ α : ℝ), 0 < l → 1 / 2 ≤ σ → 0 ≤ α → ∀ (n : ℕ) (D : Plane → Plane),
      IsStep z l n D → ∀ w r, IsSol z l σ α D 0 w r → ∀ j : ℕ,
      avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
        ENNReal.ofReal C * (fac j n * avgNorm 2 z l D) := by
  obtain ⟨C₁, hC₁, hS⟩ := smooth_decay hM
  obtain ⟨C₂, hC₂, hK⟩ := exists_cutoff
  refine ⟨2 + 2 * C₂ + C₁ * C₂, by positivity, fun z l σ α hl hσ hα n D hD w r hw j => ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hDm := hD.memLp hl
  have hrm := hw.isH10.gradMemLp
  rcases le_or_gt j n with hjn | hjn
  · have h1 : fac j n = 1 := by
      rw [fac, min_eq_left, ENNReal.ofReal_one]
      refine Real.one_le_rpow (by norm_num) ?_
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      push_cast; linarith
    rw [h1, one_mul]
    refine ((avgNorm_sub_cellMean_le hl j hrm).trans (hw.energy hl hσ hα hDm)).trans ?_
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hC₁ hC₂])
  set t : ℝ := (3 : ℝ) ^ (-((j : ℝ) - n)) with ht
  have hjn' : (n : ℝ) < j := by exact_mod_cast hjn
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hst : √t = (3 : ℝ) ^ (-((j : ℝ) + (0 : ℕ) - n) / 2) := by
    rw [Real.sqrt_eq_rpow, ht, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hst0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hfac : fac j n = ENNReal.ofReal √t := by rw [fac, ← hst, min_eq_right hst1]
  obtain ⟨φ₀, φ₁, h0, h1, a, b⟩ := hK z l hl n t ht0 ht1 D hD
  have hΦ := memLp_field h0 h1
  obtain ⟨w₁, r₁, h₁⟩ := exists_sol (α := α) (q := 0) hσ0 hα hΦ MemLp.zero
  have hr₁ := h₁.isH10.gradMemLp
  have h₂ := hw.sub hDm hΦ MemLp.zero MemLp.zero h₁
  simp only [Pi.zero_apply, sub_zero] at h₂
  have hr₂ := h₂.isH10.gradMemLp
  have e1 : avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
      avgNorm 2 z l (fun x => r x - r₁ x) +
        avgNorm 2 z l (fun x => r₁ x - cellMean z l j r₁ x) := by
    refine le_trans (le_of_eq ?_) ((avgNorm_add_le _ _).trans
      (add_le_add (avgNorm_sub_cellMean_le hl j hr₂) le_rfl))
    refine congrArg _ (funext fun x => ?_)
    rw [cellMean_sub hl j hrm hr₁]
    abel
  have e2 : avgNorm 2 z l (fun x => r x - r₁ x) ≤
      ENNReal.ofReal (2 * C₂ * √t) * avgNorm 2 z l D := by
    refine (h₂.energy hl hσ hα (hDm.sub hΦ)).trans ((mul_le_mul' le_rfl a).trans_eq ?_)
    rw [mul_assoc 2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      mul_assoc]
  have e3 : avgNorm 2 z l (fun x => r₁ x - cellMean z l j r₁ x) ≤
      ENNReal.ofReal (C₁ * C₂ * √t) * avgNorm 2 z l D := by
    refine (hS z l σ α hl hσ hα φ₀ φ₁ h0 h1 w₁ r₁ h₁ j).trans
      ((mul_le_mul' le_rfl b).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e4 : (3 : ℝ) ^ (-(j : ℝ)) * 3 ^ n = √t * √t := by
      rw [Real.mul_self_sqrt ht0.le, ht, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc C₁ * l * 3 ^ (-(j : ℝ)) * (C₂ / (√t * l) * 3 ^ n)
        = C₁ * C₂ * (3 ^ (-(j : ℝ)) * 3 ^ n) / √t := by field_simp
      _ = _ := by rw [e4]; field_simp
  refine e1.trans ((add_le_add e2 e3).trans ?_)
  rw [hfac, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  nlinarith

/-- The map `Ψ ↦ ∇w` is bounded for `P_s`, uniformly in `α ≥ 0`. -/
lemma posNorm_sol_le (hM : Bg.MultiscalePoincare.Stmt) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ α : ℝ), 0 < l → 1 / 2 ≤ σ → 0 ≤ α →
      ∀ Ψ : Plane → Plane, MemLp Ψ 2 (volume.restrict (openSquare z l)) → posNorm s z l Ψ ≤ 1 →
      ∀ w r, IsSol z l σ α Ψ 0 w r → posNorm s z l r ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hS⟩ := step_decay hM
  set A : ℝ≥0∞ := 2 ^ 2 + ENNReal.ofReal C₁ ^ 2 *
    (kernSum s ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ (2 * s))) with hA
  have hAtop : A ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (kernSum_ne_top hs hs')) ENNReal.ofReal_ne_top)⟩
  have hC1 : 1 ≤ A.toReal + 1 := le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨A.toReal + 1, by positivity, fun z l σ α hl hσ hα Ψ hΨ hΨ1 w r hw => ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hrm := hw.isH10.gradMemLp
  have hmean : ∀ N, MemLp (cellMean z l N Ψ) 2 (volume.restrict (openSquare z l)) := fun N =>
    memLp_cellMean _ _ _ _ _ _
  -- the sum of the pieces
  have hpart : ∀ (j N : ℕ) w r, IsSol z l σ α (cellMean z l N Ψ) 0 w r →
      avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤ ENNReal.ofReal C₁ *
        ∑ n ∈ Finset.range (N + 1), fac j n * avgNorm 2 z l (piece z l Ψ n) := by
    intro j N
    induction N with
    | zero =>
      intro w r h
      rw [Finset.sum_range_one]
      exact hS z l σ α hl hσ hα 0 _ (isStep_piece hl Ψ 0) w r h j
    | succ N ih =>
      intro w r h
      have hp : MemLp (piece z l Ψ (N + 1)) 2 (volume.restrict (openSquare z l)) :=
        (isStep_piece hl Ψ (N + 1)).memLp hl
      obtain ⟨w₁, r₁, h₁⟩ := exists_sol (α := α) (q := 0) hσ0 hα hp MemLp.zero
      have h₂ := h.sub (hmean _) hp MemLp.zero MemLp.zero h₁
      simp only [Pi.zero_apply, sub_zero, piece, sub_sub_cancel] at h₂
      have e1 : avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
          avgNorm 2 z l (fun x => (r x - r₁ x) - cellMean z l j (fun y => r y - r₁ y) x) +
            avgNorm 2 z l (fun x => r₁ x - cellMean z l j r₁ x) := by
        refine le_trans (le_of_eq ?_) (avgNorm_add_le _ _)
        refine congrArg _ (funext fun x => ?_)
        rw [cellMean_sub hl j h.isH10.gradMemLp h₁.isH10.gradMemLp]
        abel
      rw [Finset.sum_range_succ, mul_add]
      exact e1.trans (add_le_add (ih _ _ h₂)
        (hS z l σ α hl hσ hα (N + 1) _ (isStep_piece hl Ψ (N + 1)) w₁ r₁ h₁ j))
  have hdec : ∀ j : ℕ, avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
      ENNReal.ofReal C₁ * ∑' n, fac j n * avgNorm 2 z l (piece z l Ψ n) := by
    intro j
    have h1 : ∀ N : ℕ, avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
        ENNReal.ofReal C₁ * (∑' n, fac j n * avgNorm 2 z l (piece z l Ψ n)) +
          2 * avgNorm 2 z l (fun x => Ψ x - cellMean z l N Ψ x) := by
      intro N
      obtain ⟨w₁, r₁, h₁⟩ := exists_sol (α := α) (q := 0) hσ0 hα (hmean N) MemLp.zero
      have h₂ := hw.sub hΨ (hmean N) MemLp.zero MemLp.zero h₁
      simp only [Pi.zero_apply, sub_zero] at h₂
      have e1 : avgNorm 2 z l (fun x => r x - cellMean z l j r x) ≤
          avgNorm 2 z l (fun x => r₁ x - cellMean z l j r₁ x) +
            avgNorm 2 z l (fun x => r x - r₁ x) := by
        refine le_trans (le_of_eq ?_) ((avgNorm_add_le _ _).trans
          (add_le_add le_rfl (avgNorm_sub_cellMean_le hl j h₂.isH10.gradMemLp)))
        refine congrArg _ (funext fun x => ?_)
        rw [cellMean_sub hl j hrm h₁.isH10.gradMemLp]
        abel
      exact e1.trans (add_le_add ((hpart j N w₁ r₁ h₁).trans
        (mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)))
          (h₂.energy hl hσ hα (hΨ.sub (hmean N))))
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (tendsto_avgNorm_sub_cellMean hl hΨ)
      (Or.inr (by norm_num))
    have h3 := h2.const_add
      (ENNReal.ofReal C₁ * ∑' n, fac j n * avgNorm 2 z l (piece z l Ψ n))
    rw [mul_zero, add_zero] at h3
    exact ge_of_tendsto' h3 h1
  have hP2 : avgNorm 2 z l Ψ ^ 2 + fracSq s z l Ψ ≤ 1 := by
    rw [← posNorm_sq]; exact pow_le_one' hΨ1 2
  have hfr : fracSq s z l r ≤ ENNReal.ofReal C₁ ^ 2 *
      (kernSum s ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ (2 * s))) := by
    have h9 : 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) :=
      ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by linarith))
    have e1 := tsum_weight_le s 0 fun n => avgNorm 2 z l (piece z l Ψ n)
    have h30 : (3 : ℝ) ^ (-(2 * s * (0 : ℕ))) = 1 := by simp
    rw [h30, ENNReal.ofReal_one, one_mul] at e1
    have e2 : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) *
        avgNorm 2 z l (piece z l Ψ n) ^ 2 ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) := by
      refine (tsum_piece_le hl hΨ s).trans ?_
      calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) * avgNorm 2 z l Ψ ^ 2 +
            ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) * fracSq s z l Ψ :=
            add_le_add ((pow_le_pow_left' (avgNorm_cellMean_le hl 0 hΨ) 2).trans
              (le_mul_of_one_le_left' h9)) le_rfl
        _ ≤ _ := by rw [← mul_add]; exact mul_le_of_le_one_right' hP2
    calc fracSq s z l r ≤ ∑' j : ℕ, ENNReal.ofReal C₁ ^ 2 *
          (ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) *
            (∑' n, fac j n * avgNorm 2 z l (piece z l Ψ n)) ^ 2) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          refine (mul_le_mul' le_rfl (pow_le_pow_left' (hdec j) 2)).trans_eq ?_
          ring
      _ = ENNReal.ofReal C₁ ^ 2 * _ := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul' le_rfl (e1.trans (mul_le_mul' le_rfl e2))
  refine le_of_sq_le ?_
  have hA2 : A ≤ ENNReal.ofReal (A.toReal + 1) ^ 2 := by
    refine le_trans ?_ (le_self_pow (ENNReal.one_le_ofReal.2 hC1) two_ne_zero)
    conv_lhs => rw [← ENNReal.ofReal_toReal hAtop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [posNorm_sq]
  refine (add_le_add (pow_le_pow_left' ((hw.energy hl hσ hα hΨ).trans
    (mul_le_of_le_one_right' ((Norms.avgNorm_le_posNorm s Ψ).trans hΨ1))) 2) hfr).trans hA2

end NormsPf

open NormsGrid NormsPf

theorem TK.NormsDual.proof_of (hM : Bg.MultiscalePoincare.Stmt) (hG : TK.NormsGradient.Stmt)
    (hF : TK.FunToPos.Stmt) : TK.NormsDual.Stmt := by
  intro s hs hs'
  obtain ⟨C₁, hC₁, hT⟩ := posNorm_sol_le hM hs hs'
  obtain ⟨C₂, hC₂, hP⟩ := poincare_cells hM
  obtain ⟨C₃, hC₃, hF⟩ := hF s s hs hs' hs (by linarith)
  obtain ⟨C₄, hC₄, hG⟩ := hG s hs hs'
  set K : ℝ := C₃ * ((C₂ + 1) * 2) with hK
  refine ⟨(C₄ + 1) * (C₁ + K), by positivity, ?_⟩
  intro z l σ α hl hσ hα G q y p hGm hq hy hsol
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hS := IsSol.of_weak hσ0 hGm hq hy hsol
  have hpm := hy.gradMemLp
  -- the bound of `∇y`
  have hN : negNorm s z l p ≤ ENNReal.ofReal C₁ * negNorm s z l G +
      ENNReal.ofReal (K * l) * negNorm s z l q := by
    refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun hΨ1 => ?_
    obtain ⟨w, r, h⟩ := exists_sol (α := α) (q := 0) hσ0 hα hΨ MemLp.zero
    have hr := hT z l σ α hl hσ.1 hα Ψ hΨ hΨ1 w r h
    have hrn : avgNorm 2 z l r ≤ 2 := (h.energy hl hσ.1 hα hΨ).trans
      (mul_le_of_le_one_right' ((Norms.avgNorm_le_posNorm s Ψ).trans hΨ1))
    have hw : posNorm s z l w ≤ ENNReal.ofReal (K * l) := by
      refine (hF z l hl w r h.isH10.toIsH1).2.2.trans ?_
      refine (mul_le_mul' le_rfl (add_le_add (((hP z l hl w r).2 h.isH10).trans
        (mul_le_mul' le_rfl hrn)) (mul_le_mul' le_rfl hrn))).trans_eq ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hl.le, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₃.le]
      congr 1
      rw [hK]; ring
    have e1 := hS.sol w r h.isH10
    have e2 := h.sol y p hy
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at e2
    have e3 : ∫ x in openSquare z l, ⟪p x, r x⟫ = ∫ x in openSquare z l, ⟪r x, p x⟫ := by
      simp only [real_inner_comm]
    have e4 : ∫ x in openSquare z l, y x * w x = ∫ x in openSquare z l, w x * y x := by
      simp only [mul_comm]
    have e5 : ∫ x in openSquare z l, ⟪p x, Ψ x⟫ =
        (∫ x in openSquare z l, ⟪G x, r x⟫) + ∫ x in openSquare z l, ⟪q x, -w x⟫ := by
      have e6 : ∫ x in openSquare z l, ⟪q x, -w x⟫ = -∫ x in openSquare z l, q x * w x := by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [mul_comm]
      have e7 : ∫ x in openSquare z l, ⟪p x, Ψ x⟫ = ∫ x in openSquare z l, ⟪Ψ x, p x⟫ := by
        simp only [real_inner_comm]
      rw [e6, e7]
      rw [e3, e4] at e1
      linarith
    have e8 : ⨍ x in openSquare z l, ⟪p x, Ψ x⟫ =
        (⨍ x in openSquare z l, ⟪G x, r x⟫) + ⨍ x in openSquare z l, ⟪q x, -w x⟫ := by
      rw [setAverage_eq, setAverage_eq, setAverage_eq, e5, smul_add]
    have hw' : posNorm s z l (fun x => -w x) ≤ ENNReal.ofReal (K * l) := by
      have := Norms.posNorm_const_smul (z := z) (l := l) s (-1) w
      simp only [neg_smul, one_smul, enorm_neg, enorm_one, one_mul] at this
      exact this.trans_le hw
    rw [e8]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · refine (Norms.pairing_le hl s (hr.trans_lt ENNReal.ofReal_lt_top).ne).trans ?_
      rw [mul_comm]
      exact mul_le_mul' hr le_rfl
    · refine (Norms.pairing_le hl s (hw'.trans_lt ENNReal.ofReal_lt_top).ne).trans ?_
      rw [mul_comm]
      exact mul_le_mul' hw' le_rfl
  have hy2 := (hG z l hl y p hy.toIsH1).2.2 hy
  calc funNorm s z l y p ≤ ENNReal.ofReal (C₄ * l) * negNorm s z l p +
        ENNReal.ofReal l * negNorm s z l p := add_le_add hy2 le_rfl
    _ = ENNReal.ofReal ((C₄ + 1) * l) * negNorm s z l p := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hl.le]
        congr 2; ring
    _ ≤ ENNReal.ofReal ((C₄ + 1) * l) * (ENNReal.ofReal (C₁ + K) * negNorm s z l G +
        ENNReal.ofReal ((C₁ + K) * l) * negNorm s z l q) := by
        have hK0 : 0 < K := by positivity
        refine mul_le_mul' le_rfl (hN.trans (add_le_add ?_ ?_)) <;>
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        · linarith
        · exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    _ = _ := by
        have hK0 : 0 < K := by positivity
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 3 <;> ring

theorem TK.NormsDual.proof : TK.NormsDual.Stmt :=
  TK.NormsDual.proof_of Bg.MultiscalePoincare.proof TK.NormsGradient.proof TK.FunToPos.proof

end PlanarDrift
