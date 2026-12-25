module

public import PlanarDrift.Proofs.Flow.Square.FrameSum
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Model1
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.Decay.Stmt` (Lemma 7.2, §7.1): the sum over the cells of the energy estimate, the
inequality `∫_{j□} w² ≤ q ∫_{(j+6)□} w²` with `q < 1`, its iteration, and the interior estimate in
`3□`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowComparison (isCoeff_one)

namespace PlanarDrift.FlowSquare

variable {δ σ c₁ : ℝ} {z : Plane} {ρ k w : Plane → ℝ} {e p : Plane → Plane}

/-- A coordinate of a point near the centre of the `κ`-th of `n` cells of side one. -/
private theorem cell_coord {u v n κ r : ℝ} (hn : n ≠ 0)
    (h : |u - (v - n / 2 + n / n * (κ + 1 / 2))| < r) :
    κ + 1 / 2 - r - n / 2 < u - v ∧ u - v < κ + 1 / 2 + r - n / 2 := by
  rw [div_self hn, one_mul, abs_lt] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The squares of side three around the cells of a square. -/
theorem triple_subset (z : Plane) {N : ℕ} (hN : 0 < N) (k : Fin 2 → Fin N) :
    openSquare (subCentre z N N k) 3 ⊆ openSquare z (N + 2) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  intro x hx i
  have h := hx i
  simp only [subCentre] at h
  obtain ⟨hl, hr⟩ := cell_coord hN' h
  have h1 : (k i : ℝ) + 1 ≤ N := by exact_mod_cast (k i).2
  have h2 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
  rw [abs_lt]
  exact ⟨by linarith only [hl, h2], by linarith only [hr, h1]⟩

/-- A cell of the square of side `m + 2` is in the square of side `m`, or the square of side three
around it does not meet the square of side `m - 2`. -/
theorem cell_or_frame (z : Plane) {m : ℕ} (k : Fin 2 → Fin (m + 2)) :
    openSquare (subCentre z (m + 2 : ℕ) (m + 2) k) 1 ⊆ openSquare z m ∨
      ∀ x ∈ openSquare (subCentre z (m + 2 : ℕ) (m + 2) k) 3, x ∉ openSquare z ((m : ℝ) - 2) := by
  have hN' : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  by_cases hk : ∀ i, 1 ≤ (k i : ℕ) ∧ (k i : ℕ) ≤ m
  · left
    intro x hx i
    have h := hx i
    simp only [subCentre] at h
    obtain ⟨hl, hr⟩ := cell_coord hN' h
    have h1 : (1 : ℝ) ≤ k i := by exact_mod_cast (hk i).1
    have h2 : (k i : ℝ) ≤ m := by exact_mod_cast (hk i).2
    push_cast at hl hr
    rw [abs_lt]
    exact ⟨by linarith only [hl, h1], by linarith only [hr, h2]⟩
  · right
    push Not at hk
    obtain ⟨i, hi⟩ := hk
    intro x hx hx'
    have h := hx i
    simp only [subCentre] at h
    obtain ⟨hl, hr⟩ := cell_coord hN' h
    have h' := abs_lt.1 (hx' i)
    push_cast at hl hr
    rcases Nat.eq_zero_or_pos (k i : ℕ) with h0 | h0
    · rw [h0, Nat.cast_zero] at hr
      linarith only [hr, h'.1]
    · have h2 : (k i : ℕ) = m + 1 := by have := hi h0; have := (k i).2; omega
      rw [h2] at hl
      push_cast at hl
      linarith only [hl, h'.2]

/-- §7.1: one step of the iteration. -/
theorem exists_step (hI : TK.Interior.Stmt) : ∃ δ₀ q : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 13 ∧ 0 < q ∧ q < 1 ∧
    ∀ (δ : ℝ) (ℓ : ℕ) (σ c₁ : ℝ) (z : Plane) (ρ k w : Plane → ℝ) (e p : Plane → Plane), 0 ≤ δ →
      δ ≤ δ₀ → IsFrameSol δ z ℓ ρ k e σ c₁ w p → ∀ j : ℕ, j + 6 ≤ ℓ →
      ∫ x in openSquare z j, w x ^ 2 ≤ q * ∫ x in openSquare z (j + 6 : ℕ), w x ^ 2 := by
  obtain ⟨B, hB, hcut⟩ := exists_cutoff
  obtain ⟨C, hC, hcell⟩ := exists_cell_bound hI hB
  refine ⟨min (1 / 13) (1 / (36 * C)), (9 * C + 1 / 2) / (9 * C + 1), by positivity,
    min_le_left _ _, by positivity, by rw [div_lt_one (by positivity)]; linarith only [], ?_⟩
  intro δ ℓ σ c₁ z ρ k w e p hδ hδ0 hF j hj
  have hδ1 : δ ≤ 1 / 13 := hδ0.trans (min_le_left _ _)
  have hδ2 : C * δ ≤ 1 / 36 := by
    have := mul_le_mul_of_nonneg_left (hδ0.trans (min_le_right _ _)) hC.le
    rwa [show C * (1 / (36 * C)) = 1 / 36 by field_simp] at this
  obtain ⟨θ, ht, h01, h1, hg0, hg, hl, hlg⟩ := hcut z ((j + 2 : ℕ) : ℝ) (by positivity)
  have hc2 : ContDiff ℝ 1 θ := ht.contDiff.of_le (by
    rw [show (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) from rfl]
    exact WithTop.coe_le_coe.2 le_top)
  have hθ : IsCutoff B θ := ⟨fun x => (h01 x).1, fun x => (h01 x).2,
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hc2.continuous_fderiv one_ne_zero),
    hc2.continuous, hg, hl, hlg⟩
  have hcast : ((j + 2 : ℕ) : ℝ) + 2 = ((j + 2 + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at ht
  have hjℓ : (j : ℝ) + 6 ≤ ℓ := by exact_mod_cast hj
  have hNℓ : ((j + 2 + 2 : ℕ) : ℝ) ≤ ℓ := by push_cast; linarith only [hjℓ]
  obtain ⟨i1, i2, i3, hE⟩ := energy_ineq hF hθ hNℓ ht
  set N := j + 2 + 2 with hN
  have hN0 : 0 < N := by omega
  have hw2 : IntegrableOn (fun x => w x ^ 2) (openSquare z ℓ) := hF.isH1.memLp.integrable_sq
  have hsm : ∀ s : ℝ, MeasurableSet (openSquare z s) := fun s =>
    (Norms.isOpen_openSquare z s).measurableSet
  -- the three squares
  let J : ℝ → ℝ := fun s => ∫ x in openSquare z s, w x ^ 2
  have hbig : openSquare z ((j : ℝ) + 6) ⊆ openSquare z ℓ := Hoelder.openSquare_mono z hjℓ
  have hw6 := hw2.mono_set hbig
  have h3sub : ∀ k : Fin 2 → Fin N, openSquare (subCentre z N N k) 3 ⊆ openSquare z ((j : ℝ) + 6) :=
    fun k => (triple_subset z hN0 k).trans
        (Hoelder.openSquare_mono z (le_of_eq (by rw [hN]; push_cast; ring)))
  -- the functions which are summed over the cells
  set G := (openSquare z ((j : ℝ) + 6)).indicator fun x => w x ^ 2 with hG
  set F := (openSquare z ((j : ℝ) + 6) \ openSquare z j).indicator fun x => w x ^ 2 with hFr
  have hGi : Integrable G := hw6.integrable_indicator (hsm _)
  have hFi : Integrable F :=
    (hw6.mono_set sdiff_subset).integrable_indicator ((hsm _).diff (hsm _))
  have hG0 : ∀ x, 0 ≤ G x := indicator_nonneg fun x _ => sq_nonneg _
  have hF0 : ∀ x, 0 ≤ F x := indicator_nonneg fun x _ => sq_nonneg _
  have hGe : ∫ x, G x = J (j + 6) := integral_indicator (hsm _)
  have hFe : ∫ x, F x = J (j + 6) - J j := by
    rw [hFr, integral_indicator ((hsm _).diff (hsm _)),
      setIntegral_sdiff (hsm _) hw6 (Hoelder.openSquare_mono z (by linarith only []))]
  have hG3 : ∀ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z N N k) 3, w x ^ 2 =
      ∫ x in openSquare (subCentre z N N k) 3, G x := fun k =>
    setIntegral_congr_fun (Norms.isOpen_openSquare _ _).measurableSet fun x hx =>
      (indicator_of_mem (h3sub k hx) (fun x => w x ^ 2)).symm
  have sG := sum_setIntegral_triple_le hN0 z hGi hG0
  have sF := sum_setIntegral_triple_le hN0 z hFi hF0
  rw [hGe] at sG
  rw [hFe] at sF
  have hb := fun i : Fin 2 → Fin N => hcell δ ℓ σ c₁ z ρ k w e p hδ hδ1 hF θ hθ
    (subCentre z N N i) ((h3sub i).trans hbig)
  -- the first term is zero outside the frame
  have hT1 : ∀ i : Fin 2 → Fin N,
      |∫ x in openSquare (subCentre z N N i) 1, w x * ⟪∇ θ x, flux ρ k p x⟫| ≤
        C * ∫ x in openSquare (subCentre z N N i) 3, F x := fun i => by
    rcases cell_or_frame z (m := j + 2) i with h | h
    · rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ))
        (Norms.isOpen_openSquare _ _).measurableSet fun x hx => by simp [hg0 x (h hx)]]
      simp only [integral_zero, abs_zero]
      exact mul_nonneg hC.le (integral_nonneg fun x => hF0 x)
    · refine (hb i).1.trans (le_of_eq ?_)
      congr 1
      refine setIntegral_congr_fun (Norms.isOpen_openSquare _ _).measurableSet fun x hx =>
        (indicator_of_mem (s := openSquare z ((j : ℝ) + 6) \ openSquare z j) ?_
          (fun x => w x ^ 2)).symm
      refine (mem_sdiff _).2 ⟨h3sub i hx, ?_⟩
      have := h x hx
      rwa [show ((j + 2 : ℕ) : ℝ) - 2 = j by push_cast; ring] at this
  have tot : ∀ (f g : Plane → ℝ) (K : ℝ), IntegrableOn f (openSquare z N) →
      (∀ i : Fin 2 → Fin N, |∫ x in openSquare (subCentre z N N i) 1, f x| ≤
        K * ∫ x in openSquare (subCentre z N N i) 3, g x) →
      |∫ x in openSquare z N, f x| ≤
        K * ∑ i : Fin 2 → Fin N, ∫ x in openSquare (subCentre z N N i) 3, g x := by
    intro f g K hf h
    rw [setIntegral_eq_sum_cells hN0 hf, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
  have t1 := tot _ F C i1 hT1
  have t2 := tot _ G (C * δ) i2 fun i => by rw [← hG3 i]; exact (hb i).2.1
  have t3 := tot _ G (C * δ) i3 fun i => by rw [← hG3 i]; exact (hb i).2.2
  have hjN : openSquare z (j : ℝ) ⊆ openSquare z N :=
    Hoelder.openSquare_mono z (by rw [hN]; push_cast; linarith only [])
  have hNi := hw2.mono_set (Hoelder.openSquare_mono z hNℓ)
  have hθi : IntegrableOn (fun x => θ x * w x ^ 2) (openSquare z N) :=
    Integrable.mono' hNi (hθ.cont'.aestronglyMeasurable.mul hNi.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hθ.nonneg x),
          abs_of_nonneg (sq_nonneg (w x))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hθ.le_one x))
  have hlow : J j ≤ ∫ x in openSquare z N, θ x * w x ^ 2 := by
    calc J j = ∫ x in openSquare z j, θ x * w x ^ 2 :=
          setIntegral_congr_fun (hsm _) fun x hx => by
            simp only [h1 x (Hoelder.openSquare_mono z (by push_cast; linarith only []) hx),
              one_mul]
      _ ≤ _ := setIntegral_mono_set hθi
          (.of_forall fun x => mul_nonneg (hθ.nonneg x) (sq_nonneg _)) hjN.eventuallyLE
  have hE' := hlow.trans hE
  have i1' : Integrable (fun x => -(w x * ⟪∇ θ x, flux ρ k p x⟫))
    (volume.restrict (openSquare z N)) := i1.neg
  have i12 : Integrable (fun x => -(w x * ⟪∇ θ x, flux ρ k p x⟫) - c₁ * (w x * ⟪θ x • e x, p x⟫))
    (volume.restrict (openSquare z N)) := i1'.sub (i2.const_mul c₁)
  rw [integral_sub i12 (i3.const_mul c₁), integral_sub i1' (i2.const_mul c₁), integral_neg,
    integral_const_mul, integral_const_mul] at hE'
  have hc : ∀ T : ℝ, -(c₁ * T) ≤ |T| := fun T => by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hF.coef
  have hJ6 : 0 ≤ J (j + 6) := setIntegral_nonneg (hsm _) fun x _ => sq_nonneg _
  have hCδ : 0 ≤ C * δ := mul_nonneg hC.le hδ
  have b1 := (neg_le_abs _).trans (t1.trans (mul_le_mul_of_nonneg_left sF hC.le))
  have b2 := (hc _).trans (t2.trans (mul_le_mul_of_nonneg_left sG hCδ))
  have b3 := (hc _).trans (t3.trans (mul_le_mul_of_nonneg_left sG hCδ))
  have b4 := mul_le_mul_of_nonneg_right hδ2 hJ6
  have hfin : (9 * C + 1) * J j ≤ (9 * C + 1 / 2) * J (j + 6) := by
    linarith only [hE', b1, b2, b3, b4]
  have hc6 : ((j + 6 : ℕ) : ℝ) = (j : ℝ) + 6 := by push_cast; ring
  rw [hc6, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hfin

/-- The iteration, §7.1: exponential decay of the integral over `3□`. -/
theorem exists_iterate (hI : TK.Interior.Stmt) : ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 13 ∧ 0 < C ∧
    0 < c ∧ ∀ (δ : ℝ) (ℓ : ℕ) (σ c₁ : ℝ) (z : Plane) (ρ k w : Plane → ℝ) (e p : Plane → Plane),
      0 ≤ δ → δ ≤ δ₀ → IsFrameSol δ z ℓ ρ k e σ c₁ w p → 3 ≤ ℓ →
      ∫ x in openSquare z 3, w x ^ 2 ≤
        C * Real.exp (-(c * ℓ)) * ∫ x in openSquare z ℓ, w x ^ 2 := by
  obtain ⟨δ₀, q, hδ₀, hδ₁, hq0, hq1, h⟩ := exists_step hI
  have hlog : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  refine ⟨δ₀, Real.exp (2 * -Real.log q), -Real.log q / 6, hδ₀, hδ₁, Real.exp_pos _,
    by positivity, ?_⟩
  intro δ ℓ σ c₁ z ρ k w e p hδ hδ0 hF hℓ
  have hit : ∀ n : ℕ, 3 + 6 * n ≤ ℓ → ∫ x in openSquare z 3, w x ^ 2 ≤
      q ^ n * ∫ x in openSquare z ((3 + 6 * n : ℕ) : ℝ), w x ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans ?_
      have := h δ ℓ σ c₁ z ρ k w e p hδ hδ0 hF (3 + 6 * n) (by omega)
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rwa [show 3 + 6 * (n + 1) = 3 + 6 * n + 6 by ring]
  set n := (ℓ - 3) / 6 with hn
  have hn1 : 3 + 6 * n ≤ ℓ := by omega
  have hn2 : ℓ ≤ 6 * n + 12 := by omega
  have hn2' : (ℓ : ℝ) ≤ 6 * n + 12 := by exact_mod_cast hn2
  refine (hit n hn1).trans (mul_le_mul ?_ ?_ (setIntegral_nonneg
    (Norms.isOpen_openSquare _ _).measurableSet fun x _ => sq_nonneg _) (by positivity))
  · rw [← Real.exp_add, ← Real.exp_log hq0, ← Real.exp_nat_mul, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hn2' hlog.le
    linarith only [this]
  · exact setIntegral_mono_set hF.isH1.memLp.integrable_sq (.of_forall fun x => sq_nonneg _)
      (Hoelder.openSquare_mono z (by exact_mod_cast hn1)).eventuallyLE

/-- The conclusion of the lemma for a solution in the form of `IsFrameSol`. -/
theorem exists_decay (hI : TK.Interior.Stmt) : ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧
    0 < c ∧ ∀ (δ : ℝ) (ℓ : ℕ) (σ c₁ : ℝ) (z : Plane) (ρ k w : Plane → ℝ) (e p : Plane → Plane),
      0 ≤ δ → δ ≤ δ₀ → IsFrameSol δ z ℓ ρ k e σ c₁ w p → 3 ≤ ℓ →
      avgNorm ∞ z 2 w + funNorm (1 / 10) z 2 w p ≤
        ENNReal.ofReal (C * Real.exp (-(c * ℓ))) *
          eLpNorm w 2 (volume.restrict (openSquare z ℓ)) := by
  obtain ⟨δ₀, C, c, hδ₀, hδ₁, hC, hc, h⟩ := exists_iterate hI
  obtain ⟨C', hC', h'⟩ := exists_interior_bound hI
  refine ⟨δ₀, C' * √C, c / 2, hδ₀, by positivity, by positivity,
    fun δ ℓ σ c₁ z ρ k w e p hδ hδ0 hF hℓ => ?_⟩
  have h1 := h δ ℓ σ c₁ z ρ k w e p hδ hδ0 hF hℓ
  have h2 := (h' δ ℓ σ c₁ z ρ k w e p hδ (hδ0.trans hδ₁) hF z 1 (by norm_num) le_rfl
    (Hoelder.openSquare_mono z (by rw [mul_one]; exact_mod_cast hℓ))).1
  rw [mul_one, mul_one] at h2
  have h3 : eLpNorm w 2 (volume.restrict (openSquare z ℓ)) =
      ENNReal.ofReal √(∫ x in openSquare z ℓ, w x ^ 2) := by
    rw [hF.isH1.memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp
  rw [h3, ← ENNReal.ofReal_mul (by positivity)]
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le, ← Real.exp_half] at h4
  calc _ ≤ C' * _ := mul_le_mul_of_nonneg_left h4 hC'.le
    _ = _ := by rw [show -(c * (ℓ : ℝ)) / 2 = -(c / 2 * ℓ) by ring]; ring

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- Lemma 7.2, §7.1. -/
theorem Flow.Decay.proof : Flow.Decay.Stmt := by
  have hP := TK.Primal.proof
  have hL := Excess.LocalGauge.proof
  have hD := Gauge.Density.proof
  have hR := Gauge.Residual.proof
  obtain ⟨δ₀, C, c, hδ₀, hC, hc, h⟩ := exists_decay TK.Interior.proof
  obtain ⟨Cs, hCs, hcell⟩ := Flow.CellSquare.proof
  refine ⟨δ₀ / (Cs + 1), C, c, by positivity, hc, ?_⟩
  intro a σ b z ℓ ha hb hb1 hσ _ hℓ w p hw hor
  have hℓ0 : (0 : ℝ) < ℓ := by positivity
  have hσ0 : 0 < σ := one_half_pos.trans_le hσ.1
  rcases hor with ⟨hg, hs⟩ | hs
  · obtain ⟨hex, _⟩ := hcell a σ _ b z ℓ ha hb hb1 hσ (by positivity) (by omega) hg
    obtain ⟨r1, r2⟩ := residual_bounds hR ha hb hb1 (by positivity) hg
    have hle : δ₀ / (Cs + 1) ≤ δ₀ := div_le_self hδ₀.le (by linarith)
    have hle' : Cs * (δ₀ / (Cs + 1)) ≤ δ₀ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith only [hδ₀]
    obtain ⟨_, hR'⟩ := hR a
    have hm := (hR' a 1 b ha one_pos (by simp) hb hb1).1.continuous.aestronglyMeasurable
      (μ := volume.restrict (openSquare z ℓ))
    refine h δ₀ ℓ σ (-1) z _ _ w _ p hδ₀.le le_rfl ⟨isCoeff_one hD hR ha hb hb1 _, hσ,
      fun y s hs hsub => (hex y s hs hsub).trans (ENNReal.ofReal_le_ofReal hle'), hm,
      fun x hx => (r1 x hx).trans hle,
      fun x hx y hy => (r2 x hx y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle zero_le_four) (Real.rpow_nonneg (norm_nonneg _) _)),
      by simp, hw, isPerturbedSol_of_resolvent hP hL ha hb hb1 hℓ0 hw hs⟩ hℓ
  · refine h 0 ℓ σ 0 z (fun _ => σ) (fun _ => 0) w (fun _ => 0) p le_rfl hδ₀.le
      ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 2, two_pos,
        .of_forall fun x => ⟨by rw [inv_eq_one_div]; exact hσ.1, hσ.2, by simp⟩⟩, hσ,
      fun y s hs _ => by rw [Coarse.excess_const (by linarith) hσ0]; simp,
      aestronglyMeasurable_const, by simp, by simp, by simp, hw,
      isPerturbedSol_of_laplace hσ0 hw hs⟩ hℓ

end PlanarDrift

end
