module

public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Proofs.Flow.MeanDot.Slope
public import PlanarDrift.Proofs.Flow.MeanDot.Sums
public import PlanarDrift.Proofs.Flow.Bonds.Osc

/-! The free bonds at two lengths `K ≤ K' ≤ 2K` (`Flow.FreeBond.Stmt`), with one constant and one
weight, and with the slope set to zero near the origin (§7.6). -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowMeanDot

open FlowBonds

/-- The bounds of `Flow.FreeBond.Stmt` at two lengths, with one constant `B`. -/
structure Free (B σ K K' : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) :
    Prop where
  B_ge : 1 ≤ B
  bond : IsBond B (1 / 4) (K + ℓ) R
  bond' : IsBond B (1 / 4) (K' + ℓ) R'
  exp : ∀ x u, 4 * (ℓ : ℝ) < ‖latticePoint x‖ →
    (R x u - ((1 - (K ^ 2)⁻¹) * u.integral) • ∑ j,
      freeSlope σ K j (latticePoint x) • LocalSpace.coord ℓ j).osc ≤
        B * Bg.weight 2 (1 / 4) (K + ℓ) x * ‖u‖
  exp' : ∀ x u, 4 * (ℓ : ℝ) < ‖latticePoint x‖ →
    (R' x u - ((1 - (K' ^ 2)⁻¹) * u.integral) • ∑ j,
      freeSlope σ K' j (latticePoint x) • LocalSpace.coord ℓ j).osc ≤
        B * Bg.weight 2 (1 / 4) (K' + ℓ) x * ‖u‖
  sub : ∀ x u, (R' x u - R x u).osc ≤
    B * (K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖
  sub_exp : ∀ x u, 4 * (ℓ : ℝ) < ‖latticePoint x‖ →
    (R' x u - R x u - u.integral • ∑ j, ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint x) -
      (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint x)) • LocalSpace.coord ℓ j).osc ≤
        B * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖

theorem exists_free (hF : Flow.FreeBond.Stmt) : ∃ C : ℕ, ∀ (B σ K K' : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K →
    K ≤ K' → K' ≤ 2 * K → 3 ≤ ℓ → IsFreeBond σ K ℓ R → IsFreeBond σ K' ℓ R' → 1 ≤ B →
    C * (ℓ : ℝ) ^ C * (1 + Real.log K') ≤ B → Free B σ K K' ℓ R R' := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun B σ K K' ℓ R R' hσ hK hKK hK2 hℓ hR hR' hB1 hB => ?_⟩
  obtain ⟨b, e, d⟩ := (hC σ K ℓ hσ hK hℓ).2 R hR
  obtain ⟨b', e', -⟩ := (hC σ K' ℓ hσ (hK.trans hKK) hℓ).2 R' hR'
  have hK0 : 0 < K := by linarith
  have hlog : Real.log K ≤ Real.log K' := Real.log_le_log hK0 hKK
  have hl0 : 0 ≤ Real.log K := Real.log_nonneg hK
  have hc : (0 : ℝ) ≤ C * (ℓ : ℝ) ^ C := by positivity
  have h1 : C * (ℓ : ℝ) ^ C * (1 + Real.log K) ≤ B := le_trans (by gcongr) hB
  have h2 : C * (ℓ : ℝ) ^ C ≤ B := by nlinarith
  have w := weight_nonneg
  have hs : ∀ x, 0 ≤ size x := fun x => (size_pos x).le
  refine ⟨hB1, ⟨fun x => (b.norm_le x).trans ?_, fun x u => (b.osc_le x u).trans ?_⟩,
    ⟨fun x => (b'.norm_le x).trans ?_, fun x u => (b'.osc_le x u).trans ?_⟩,
    fun x u hx => (e x u hx).trans ?_, fun x u hx => (e' x u hx).trans ?_,
    fun x u => ((d K' R' hKK hK2 hR' x u).1).trans ?_,
    fun x u hx => ((d K' R' hKK hK2 hR' x u).2 hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right h1 (w _ _ _ _)
  · have := w 1 (1 / 4) (K + ℓ) x; gcongr
  · exact mul_le_mul_of_nonneg_right hB (w _ _ _ _)
  · have := w 1 (1 / 4) (K' + ℓ) x; gcongr
  · have := w 2 (1 / 4) (K + ℓ) x; gcongr
  · have := w 2 (1 / 4) (K' + ℓ) x; gcongr
  · change _ ≤ B * (K ^ 2)⁻¹ * ((1 + ‖latticePoint x‖) * _) * _
    have := w 0 (1 / 4) (K' + ℓ) x; gcongr
  · have := w 0 (1 / 4) (K' + ℓ) x; gcongr

/-- The factor `γ = 1 - K⁻²`. -/
theorem gamma_mem {K : ℝ} (hK : 1 ≤ K) : 0 ≤ 1 - (K ^ 2)⁻¹ ∧ 1 - (K ^ 2)⁻¹ ≤ 1 := by
  have h1 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have h2 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  constructor <;> linarith

theorem gamma_sub {K K' : ℝ} (hK : 1 ≤ K) (h : K ≤ K') :
    |(1 - (K' ^ 2)⁻¹) - (1 - (K ^ 2)⁻¹)| ≤ (K ^ 2)⁻¹ := by
  have h1 : (K' ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ := by gcongr
  have h2 : 0 ≤ (K' ^ 2)⁻¹ := by positivity
  rw [abs_le]; constructor <;> linarith

theorem osc_smul_le_of {l c b : ℝ} {w : LocalSpace l} (hc : |c| ≤ 1) (hw : w.osc ≤ b) :
    (c • w).osc ≤ b :=
  (osc_smul_le c w).trans ((mul_le_of_le_one_left (osc_nonneg w) hc).trans hw)

/-- The slopes of `γR` and of `γ'R' - γR`, zero near the origin. -/
@[expose] noncomputable def slopeOne (σ K : ℝ) (ℓ : ℕ) (j : Fin 2) : (Fin 2 → ℤ) → ℝ :=
  far ℓ fun z => (1 - (K ^ 2)⁻¹) * ((1 - (K ^ 2)⁻¹) * freeSlope σ K j z)

@[expose] noncomputable def slopeTwo (σ K K' : ℝ) (ℓ : ℕ) (j : Fin 2) : (Fin 2 → ℤ) → ℝ :=
  far ℓ fun z => (1 - (K' ^ 2)⁻¹) *
    ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j z - (1 - (K ^ 2)⁻¹) * freeSlope σ K j z)

theorem slopes_odd (σ K K' : ℝ) (ℓ : ℕ) (j : Fin 2) (x : Fin 2 → ℤ) :
    slopeOne σ K ℓ j (-x) = -slopeOne σ K ℓ j x ∧
      slopeTwo σ K K' ℓ j (-x) = -slopeTwo σ K K' ℓ j x :=
  ⟨far_odd (fun z => by rw [slope_neg]; ring) x,
    far_odd (fun z => by rw [slope_neg, slope_neg]; ring) x⟩

theorem far_bdd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, 2 ≤ ‖z‖ → |f z| ≤ C) (x : Fin 2 → ℤ) : |far ℓ f x| ≤ C := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  by_cases hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · rw [far_pos hx]; exact h _ (by linarith)
  · rw [far_neg hx, abs_zero]; exact hC

theorem exists_slopes : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' : ℝ) (ℓ : ℕ) (j : Fin 2),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ →
    (∀ x, |slopeOne σ K ℓ j x| ≤ C ∧ |slopeTwo σ K K' ℓ j x| ≤ C) ∧
    ∀ x y, |slopeOne σ K ℓ j (x - y) - slopeOne σ K ℓ j (-y)| ≤
        C * ℓ * size x * ((size (x - y))⁻¹ * (size y)⁻¹) ∧
      |slopeTwo σ K K' ℓ j (x - y) - slopeTwo σ K K' ℓ j (-y)| ≤
        C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * size x := by
  obtain ⟨C, hC1, hC⟩ := exists_slope
  refine ⟨40 * C, by linarith, fun σ K K' ℓ j hσ hK hKK hℓ => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hK' := hK.trans hKK
  obtain ⟨g0, g1⟩ := gamma_mem hK
  obtain ⟨g0', g1'⟩ := gamma_mem hK'
  have gs := gamma_sub hK hKK
  set γ := 1 - (K ^ 2)⁻¹ with hγ
  set γ' := 1 - (K' ^ 2)⁻¹ with hγ'
  have hl : 0 ≤ Real.log K' := Real.log_nonneg hK'
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have ag : |γ| ≤ 1 := by rwa [abs_of_nonneg g0]
  have ag' : |γ'| ≤ 1 := by rwa [abs_of_nonneg g0']
  have one : ∀ (c : ℝ), |c| ≤ 1 → ∀ {t b : ℝ}, |t| ≤ b → |c * t| ≤ b := fun c hc t b ht => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg t) hc).trans ht
  have inv1 : ∀ z : Plane, 2 ≤ ‖z‖ → ‖z‖⁻¹ ≤ 1 := fun z hz =>
    inv_le_one_of_one_le₀ (by linarith)
  have inv2 : ∀ z : Plane, 2 ≤ ‖z‖ → (‖z‖ ^ 2)⁻¹ ≤ 1 := fun z hz =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  -- the pointwise bounds
  have p1 : ∀ z : Plane, 2 ≤ ‖z‖ → |γ * (γ * freeSlope σ K j z)| ≤ C * ‖z‖⁻¹ := fun z hz =>
    one γ ag (one γ ag (hC σ K K' j z 0 hσ hK hKK hz).1)
  have p2 : ∀ z k : Plane, 2 ≤ ‖z‖ → ‖k‖ ≤ ‖z‖ / 2 →
      |γ * (γ * freeSlope σ K j (z + k)) - γ * (γ * freeSlope σ K j z)| ≤
        C * ((‖z‖ ^ 2)⁻¹ * ‖k‖) := fun z k hz hk => by
    rw [← mul_sub, ← mul_sub]
    exact one γ ag (one γ ag ((hC σ K K' j z k hσ hK hKK hz).2.2 hk).1)
  set D := 2 * C * (1 + Real.log K') * (K ^ 2)⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  have hk' : (K ^ 2)⁻¹ * C ≤ C * (1 + Real.log K') * (K ^ 2)⁻¹ := by
    have : 0 ≤ C * (K ^ 2)⁻¹ := by positivity
    nlinarith
  have q1 : ∀ z : Plane, 2 ≤ ‖z‖ →
      |γ' * (γ' * freeSlope σ K' j z - γ * freeSlope σ K j z)| ≤ D * (1 + ‖z‖) := fun z hz => by
    refine one γ' ag' ?_
    have e : γ' * freeSlope σ K' j z - γ * freeSlope σ K j z =
        γ' * (freeSlope σ K' j z - freeSlope σ K j z) + (γ' - γ) * freeSlope σ K j z := by ring
    rw [e]
    have h1 := one γ' ag' (hC σ K K' j z 0 hσ hK hKK hz).2.1
    have h2 : |(γ' - γ) * freeSlope σ K j z| ≤ (K ^ 2)⁻¹ * C := by
      rw [abs_mul]
      exact mul_le_mul gs ((hC σ K K' j z 0 hσ hK hKK hz).1.trans
        (mul_le_of_le_one_right hC0 (inv1 z hz))) (abs_nonneg _) hk
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ C * (1 + Real.log K') * (K ^ 2)⁻¹ * ‖z‖ := by positivity
    rw [hD]; linarith
  have q2 : ∀ z k : Plane, 2 ≤ ‖z‖ → ‖k‖ ≤ ‖z‖ / 2 →
      |γ' * (γ' * freeSlope σ K' j (z + k) - γ * freeSlope σ K j (z + k)) -
        γ' * (γ' * freeSlope σ K' j z - γ * freeSlope σ K j z)| ≤ D * ‖k‖ := fun z k hz hz' => by
    rw [← mul_sub]
    refine one γ' ag' ?_
    have e : (γ' * freeSlope σ K' j (z + k) - γ * freeSlope σ K j (z + k)) -
        (γ' * freeSlope σ K' j z - γ * freeSlope σ K j z) =
        γ' * ((freeSlope σ K' j (z + k) - freeSlope σ K j (z + k)) -
          (freeSlope σ K' j z - freeSlope σ K j z)) +
          (γ' - γ) * (freeSlope σ K j (z + k) - freeSlope σ K j z) := by ring
    rw [e]
    obtain ⟨r1, r2⟩ := (hC σ K K' j z k hσ hK hKK hz).2.2 hz'
    have h1 := one γ' ag' r2
    have h2 : |(γ' - γ) * (freeSlope σ K j (z + k) - freeSlope σ K j z)| ≤
        (K ^ 2)⁻¹ * (C * ‖k‖) := by
      rw [abs_mul]
      refine mul_le_mul gs (r1.trans ?_) (abs_nonneg _) hk
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg k) (inv2 z hz)) hC0
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 := mul_le_mul_of_nonneg_right hk' (norm_nonneg k)
    rw [hD]; linarith
  refine ⟨fun x => ⟨far_bdd hℓ (by positivity) (fun z hz => ?_) x,
    far_bdd hℓ (by positivity) (fun z hz => ?_) x⟩, fun x y => ⟨?_, ?_⟩⟩
  · exact (p1 z hz).trans ((mul_le_of_le_one_right hC0 (inv1 z hz)).trans (by linarith))
  · refine one γ' ag' ?_
    have h1 := one γ' ag' ((hC σ K' K' j z 0 hσ hK' le_rfl hz).1.trans
      (mul_le_of_le_one_right hC0 (inv1 z hz)))
    have h2 := one γ ag ((hC σ K K' j z 0 hσ hK hKK hz).1.trans
      (mul_le_of_le_one_right hC0 (inv1 z hz)))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by linarith))
  · refine (far_sub_le hℓ hC0 p1 p2 x y).trans ?_
    have := inv_nonneg.2 (size_pos (x - y)).le
    have := inv_nonneg.2 (size_pos y).le
    have := (size_pos x).le
    change 20 * C * ℓ * size x * ((size (x - y))⁻¹ * (size y)⁻¹) ≤ _
    gcongr
    norm_num
  · refine (far_sub_le' hℓ hD0 q1 q2 x y).trans_eq ?_
    change 20 * D * ℓ * size x = _
    rw [hD]; ring

theorem side_pos {K K' : ℝ} (hK : 1 ≤ K) (hKK : K ≤ K') (ℓ : ℕ) : 0 < K' + ℓ := by
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  linarith

theorem weight_free_le {K K' : ℝ} (hK : 1 ≤ K) (hKK : K ≤ K') (ℓ : ℕ) (a : ℕ) (x : Fin 2 → ℤ) :
    Bg.weight a (1 / 4) (K + ℓ) x ≤ Bg.weight a (1 / 4) (K' + ℓ) x :=
  weight_mono le_rfl (by norm_num) le_rfl (by positivity) (by linarith) x

/-- Near the origin the factor `1 + |x|` is at most `5ℓ`. -/
theorem size_near {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {x : Fin 2 → ℤ} (hx : ¬4 * (ℓ : ℝ) < ‖latticePoint x‖) :
    size x ≤ 5 * ℓ := by
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  unfold size; linarith

theorem Free.B_le {B σ K K' : ℝ} {ℓ : ℕ}
    {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (h : Free B σ K K' ℓ R R')
    (hℓ : 3 ≤ ℓ) : B ≤ 10 * B * ℓ := by
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  nlinarith [h.B_ge]

theorem bond_sub_eq (K K' : ℝ) {ℓ : ℕ}
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (x : Fin 2 → ℤ) (u : SourceSpace) :
    ((1 - (K' ^ 2)⁻¹) • R' x - (1 - (K ^ 2)⁻¹) • R x) u = (1 - (K' ^ 2)⁻¹) • (R' x u - R x u) +
      ((1 - (K' ^ 2)⁻¹) - (1 - (K ^ 2)⁻¹)) • R x u := by
  simp only [sub_apply, smul_apply]
  module

namespace Free

variable {B σ K K' : ℝ} {ℓ : ℕ} {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  (h : Free B σ K K' ℓ R R') (hK : 1 ≤ K) (hKK : K ≤ K')
include h hK hKK

theorem R_osc (x : Fin 2 → ℤ) (u : SourceSpace) :
    (R x u).osc ≤ B * Bg.weight 1 (1 / 4) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  refine (h.bond.osc_le x u).trans ?_
  have := weight_free_le hK hKK ℓ 1 x
  gcongr

theorem G_osc (x : Fin 2 → ℤ) (u : SourceSpace) : (((1 - (K ^ 2)⁻¹) • R x) u).osc ≤
    B * Bg.weight 1 (1 / 4) (K' + ℓ) x * ‖u‖ := by
  obtain ⟨g0, g1⟩ := gamma_mem hK
  exact osc_smul_le_of (by rwa [abs_of_nonneg g0]) (h.R_osc hK hKK x u)

theorem rest_osc (x : Fin 2 → ℤ) (u : SourceSpace) :
    (((1 - (K' ^ 2)⁻¹) - (1 - (K ^ 2)⁻¹)) • R x u).osc ≤
      B * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  have hw : Bg.weight 1 (1 / 4) (K' + ℓ) x ≤ Bg.weight 0 (1 / 4) (K' + ℓ) x :=
    weight_mono zero_le_one (by norm_num) le_rfl (side_pos hK hKK ℓ) le_rfl x
  calc _ ≤ (K ^ 2)⁻¹ * (B * Bg.weight 1 (1 / 4) (K' + ℓ) x * ‖u‖) :=
        (osc_smul_le _ _).trans (mul_le_mul (gamma_sub hK hKK) (h.R_osc hK hKK x u)
          (osc_nonneg _) (by positivity))
    _ ≤ (K ^ 2)⁻¹ * (B * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖) := by gcongr
    _ = _ := by ring

theorem H_osc (x : Fin 2 → ℤ) (u : SourceSpace) :
    (((1 - (K' ^ 2)⁻¹) • R' x - (1 - (K ^ 2)⁻¹) • R x) u).osc ≤
      2 * B * (K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖ := by
  have hB := h.B_ge
  obtain ⟨g0, g1⟩ := gamma_mem (hK.trans hKK)
  have h0 := weight_nonneg 0 (1 / 4) (K' + ℓ) x
  rw [bond_sub_eq]
  refine (osc_add_le _ _).trans ((add_le_add (osc_smul_le_of (by rwa [abs_of_nonneg g0])
    (h.sub x u)) (h.rest_osc hK hKK x u)).trans ?_)
  have h1 := le_mul_of_one_le_left h0 (one_le_size x)
  have h2 : B * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖ ≤
      B * (K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖ := by gcongr
  linarith

theorem G_exp (hℓ : 3 ≤ ℓ) (x : Fin 2 → ℤ) (u : SourceSpace) :
    (((1 - (K ^ 2)⁻¹) • R x) u - u.integral • ∑ j, slopeOne σ K ℓ j x • LocalSpace.coord ℓ j).osc ≤
      10 * B * ℓ * Bg.weight 2 (1 / 4) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  obtain ⟨g0, g1⟩ := gamma_mem hK
  have h2 := weight_nonneg 2 (1 / 4) (K' + ℓ) x
  by_cases hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · have e : ((1 - (K ^ 2)⁻¹) • R x) u - u.integral • ∑ j, slopeOne σ K ℓ j x •
        LocalSpace.coord ℓ j = (1 - (K ^ 2)⁻¹) • (R x u - ((1 - (K ^ 2)⁻¹) * u.integral) • ∑ j,
          freeSlope σ K j (latticePoint x) • LocalSpace.coord ℓ j) := by
      simp only [slopeOne, far_pos hx, smul_apply, Fin.sum_univ_two]
      module
    rw [e]
    refine (osc_smul_le_of (by rwa [abs_of_nonneg g0]) (h.exp x u hx)).trans ?_
    have h4 := weight_free_le hK hKK ℓ 2 x
    have h3 := weight_nonneg 2 (1 / 4) (K + ℓ) x
    have := h.B_le hℓ
    gcongr
  · simp only [slopeOne, far_neg hx, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero]
    refine (h.G_osc hK hKK x u).trans ?_
    rw [← size_mul_weight 1]
    have := size_near hℓ hx
    calc _ ≤ B * (5 * ℓ * Bg.weight 2 (1 / 4) (K' + ℓ) x) * ‖u‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ B * ℓ * Bg.weight 2 (1 / 4) (K' + ℓ) x * ‖u‖ := by positivity
        linarith

theorem H_exp (hℓ : 3 ≤ ℓ) (x : Fin 2 → ℤ) (u : SourceSpace) :
    (((1 - (K' ^ 2)⁻¹) • R' x - (1 - (K ^ 2)⁻¹) • R x) u -
      u.integral • ∑ j, slopeTwo σ K K' ℓ j x • LocalSpace.coord ℓ j).osc ≤
        10 * B * ℓ * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  obtain ⟨g0, g1⟩ := gamma_mem (hK.trans hKK)
  have h2 := weight_nonneg 0 (1 / 4) (K' + ℓ) x
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : 0 ≤ B * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖ := by positivity
  by_cases hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · have e : ((1 - (K' ^ 2)⁻¹) • R' x - (1 - (K ^ 2)⁻¹) • R x) u -
        u.integral • ∑ j, slopeTwo σ K K' ℓ j x • LocalSpace.coord ℓ j =
        (1 - (K' ^ 2)⁻¹) • (R' x u - R x u - u.integral • ∑ j,
          ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint x) -
            (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint x)) • LocalSpace.coord ℓ j) +
        ((1 - (K' ^ 2)⁻¹) - (1 - (K ^ 2)⁻¹)) • R x u := by
      rw [bond_sub_eq]
      simp only [slopeTwo, far_pos hx, Fin.sum_univ_two]
      module
    rw [e]
    refine (osc_add_le _ _).trans ((add_le_add (osc_smul_le_of (by rwa [abs_of_nonneg g0])
      (h.sub_exp x u hx)) (h.rest_osc hK hKK x u)).trans ?_)
    nlinarith
  · simp only [slopeTwo, far_neg hx, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero]
    refine (h.H_osc hK hKK x u).trans ?_
    have := size_near hℓ hx
    calc _ ≤ 2 * B * (K ^ 2)⁻¹ * (5 * ℓ * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖ := by gcongr
      _ = _ := by ring

/-- A source with integral zero, for example an odd one. -/
theorem sub_zero_integral (hℓ : 3 ≤ ℓ) (x : Fin 2 → ℤ) {u : SourceSpace} (hu : u.integral = 0) :
    (R' x u - R x u).osc ≤ 10 * B * ℓ * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  have h2 := weight_nonneg 0 (1 / 4) (K' + ℓ) x
  have h3 := weight_nonneg 0 (1 / 10) (K' + ℓ) x
  have hw : Bg.weight 0 (1 / 4) (K' + ℓ) x ≤ Bg.weight 0 (1 / 10) (K' + ℓ) x :=
    weight_mono le_rfl (by norm_num) (by norm_num) (side_pos hK hKK ℓ) le_rfl x
  by_cases hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · have h1 := h.sub_exp x u hx
    rw [hu, zero_smul, sub_zero] at h1
    refine h1.trans ?_
    have := h.B_le hℓ
    gcongr
  · refine (h.sub x u).trans ?_
    have := size_near hℓ hx
    calc _ ≤ B * (K ^ 2)⁻¹ * (5 * ℓ * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ B * ℓ * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) x * ‖u‖ := by positivity
        linarith

theorem zero_integral (hℓ : 3 ≤ ℓ) (x : Fin 2 → ℤ) {u : SourceSpace} (hu : u.integral = 0) :
    (R' x u).osc ≤ 10 * B * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) x * ‖u‖ := by
  have hB := h.B_ge
  have h2 := weight_nonneg 2 (1 / 4) (K' + ℓ) x
  have h3 := weight_nonneg 2 (1 / 10) (K' + ℓ) x
  have hw : Bg.weight 2 (1 / 4) (K' + ℓ) x ≤ Bg.weight 2 (1 / 10) (K' + ℓ) x :=
    weight_mono le_rfl (by norm_num) (by norm_num) (side_pos hK hKK ℓ) le_rfl x
  by_cases hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · have h1 := h.exp' x u hx
    rw [hu, mul_zero, zero_smul, sub_zero] at h1
    refine h1.trans ?_
    have := h.B_le hℓ
    gcongr
  · refine (h.bond'.osc_le x u).trans ?_
    rw [← size_mul_weight 1]
    have := size_near hℓ hx
    calc _ ≤ B * (5 * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) x) * ‖u‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ B * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) x * ‖u‖ := by positivity
        linarith

end Free

end PlanarDrift.FlowMeanDot
