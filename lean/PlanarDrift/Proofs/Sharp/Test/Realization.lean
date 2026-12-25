module

public import PlanarDrift.Statements.Sharp.TestFlux
public import PlanarDrift.Statements.Sharp.TestLeading
public import PlanarDrift.Proofs.Sharp.Test.Numbers
import PlanarDrift.Proofs.Bg.Spaces.Local
import PlanarDrift.Proofs.Excess.FluxDefect.Form
import PlanarDrift.Proofs.Good.AssemblyBasic
import PlanarDrift.Proofs.Model.SetupSpace
import PlanarDrift.Proofs.Sharp.Basic

/-! Section 13, Lemma 13.1: the estimate for one length and one realization, §13.1, from the
deterministic statements and from the bounds which hold almost surely for large lengths. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.SharpTest

variable {S : Scales} {b : Drift} {φ : Plane → ℝ} {L₀ C₁ : ℝ}

lemma norm_matVec_unitX_le {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (h : ∀ i j, |A i j| ≤ c) :
    ‖matVec A unitX‖ ≤ 2 * c := by
  have e : matVec A unitX = EuclideanSpace.single 0 (A 0 0) + EuclideanSpace.single 1 (A 1 0) := by
    ext i
    fin_cases i <;> simp [FluxDefect.matVec_apply, unitX]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [h 0 0, h 1 0]

lemma norm_average_grad_le {G : ℝ} (hG : ∀ x, ‖∇ φ x‖ ≤ G) (z : Plane) (l : ℝ) :
    ‖⨍ x in openSquare z l, ∇ φ x‖ ≤ G := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := openSquare z l)
    (Spaces.isBounded_openSquare z l).measure_lt_top fun x _ => hG x
  rcases (measureReal_nonneg (μ := volume) (s := openSquare z l)).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hG0
  · rw [inv_mul_le_iff₀ h0, mul_comm]; exact h1

/-- The tile `h z` in units of `r` is the square `□_z`. -/
lemma corrected_tile (hU : Sharp.Test.FluxUnits.Stmt) (hr : 0 < S.r) (hh : 0 < S.h)
    (z : Fin 2 → ℤ) :
    correctedFluxDefect (openSquare (S.h • latticePoint z) S.h) (rescale 0 S.r (density S.η b S.r₀))
      (rescale 0 S.r (stream S.η b S.r₀)) S.σ = S.fluxCell z b := by
  have e : S.r * S.h = S.r₀ := mul_div_cancel₀ _ hr.ne'
  rw [hU _ _ _ _ _ _ _ hr hh, zero_add, smul_smul, e]
  rfl

/-- The sum of the corrected flux defects and that of the local ones. -/
lemma sum_flux_sub_le {c G : ℝ} (m : ℕ) (hG : ∀ x, ‖∇ φ x‖ ≤ G)
    (h : ∀ z ∈ tileBox m, ∀ i j, |S.fluxCell z b i j - S.localFlux z b i j| ≤ c) :
    |∑ z ∈ tileBox m, S.h ^ 2 * ⟪⨍ x in openSquare (S.h • latticePoint z) S.h, ∇ φ x,
        matVec (S.fluxCell z b) unitX⟫ -
      ∑ z ∈ tileBox m, S.h ^ 2 * ⟪⨍ x in openSquare (S.h • latticePoint z) S.h, ∇ φ x,
        matVec (S.localFlux z b) unitX⟫| ≤ ((2 * m + 1) * S.h) ^ 2 * (G * (2 * c)) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (S.h ^ 2 * (G * (2 * c))) fun z hz => ?_).trans_eq ?_)
  · rw [← mul_sub, ← inner_sub_right, ← FluxDefect.matVec_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (sq_nonneg _)
    exact mul_le_mul (norm_average_grad_le hG _ _)
      (norm_matVec_unitX_le fun i j => by simpa using h z hz i j) (norm_nonneg _) hG0
  · rw [nsmul_eq_mul, SharpBasic.card_tileBox]; push_cast; ring

/-- `|ẽ| ≤ δ` where it matters, from `IsTiledGauge.small`. -/
lemma norm_trueField_le {m : ℕ} {β : Plane → Plane} {ρ k : Plane → ℝ} (hr : 0 < S.r)
    (hh : 0 < S.h) (hL : L₀ ≤ (2 * m + 1) * S.h)
    (hT : IsTiledGauge C₁ S.δ S.σ S.h m β ρ k (rescale 0 S.r (S.r • residual S.η b S.r₀)))
    (y : Plane) (hy : ‖S.h • y‖ < L₀ / 2) : ‖S.trueField b y‖ ≤ S.δ := by
  have e : S.r * S.h = S.r₀ := mul_div_cancel₀ _ hr.ne'
  have h1 := hT.small (S.h • y) (subset_closure fun i => by
    have h2 := PiLp.norm_apply_le (S.h • y) i
    rw [Real.norm_eq_abs] at h2
    rw [PiLp.zero_apply, sub_zero]
    linarith)
  refine le_of_eq_of_le ?_ h1
  simp only [Scales.trueField, rescale, zero_add, Pi.smul_apply, norm_smul, smul_smul, e,
    Real.norm_of_nonneg hr.le]
  rw [← e, Real.norm_of_nonneg (by positivity)]
  ring

/-- §13.1 for one length and one realization. -/
theorem realization (hGG : ∀ (S : Scales) (m : ℕ) (b : Drift), 0 < S.η → 0 < S.r →
      0 < S.r₀ → S.h ≤ 1 → Odd S.N → 3 ≤ S.N → S.δ ∈ Ioc (0 : ℝ) 1 → S.σ ∈ Icc (1 / 2 : ℝ) 2 →
      (2 * m + 1) * S.h ∈ Icc L₀ (3 * L₀) → (∀ z ∈ tileBox m, b ∈ S.good z) →
      IsTiledGauge C₁ S.δ S.σ S.h m (fun x => (S.η * S.r) • b (S.r • x))
        (rescale 0 S.r (density S.η b S.r₀)) (rescale 0 S.r (stream S.η b S.r₀))
        (rescale 0 S.r (S.r • residual S.η b S.r₀)))
    (hGE : Sharp.Test.GaugedEquation.Stmt) (hU : Sharp.Test.FluxUnits.Stmt) {V : Set Plane}
    {Cd Co Cm Cl G M a t : ℝ} {ω : Plane → ℝ} (hV : IsOpen V) (hL₀ : 0 < L₀)
    (hVL : V ⊆ openSquare 0 L₀) (hC₁ : 1 ≤ C₁) (hCd : 0 < Cd) (hCo : 0 < Co) (hCm : 0 < Cm)
    (hCl : 1 ≤ Cl) (hG : ∀ x, ‖∇ φ x‖ ≤ G)
    (hdet : ∀ (δ σ h d : ℝ) (m : ℕ) (β e : Plane → Plane) (ρ k : Plane → ℝ),
      IsTiledGauge C₁ δ σ h m β ρ k e → (2 * m + 1) * h ∈ Icc L₀ (3 * L₀) →
      C₁ * δ / h ^ 2 ≤ d → d ≤ 1 → ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 V u p →
        IsWeakSol V ρ k 0 (fun x => -⟪e x, p x⟫) p →
        eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal d →
        |σ * (∫ x in V, (u x - x 0) * Δ φ x) - (∫ x, φ x * ⟪e x, unitX⟫) -
            ∑ z ∈ tileBox m, h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
              matVec (correctedFluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫| ≤
          Cd * (d ^ 2 + h * δ))
    (hop : ∀ (S : Scales) (b : Drift) (δ : ℝ), 0 ≤ δ → 0 < S.η → 0 < S.r → 0 < S.r₀ →
      S.σ ∈ Icc (1 / 2 : ℝ) 2 → (∀ y, ‖S.h • y‖ < L₀ / 2 → ‖S.trueField b y‖ ≤ δ) →
      |(∫ x, φ x * ⟪rescale 0 S.r (S.r • residual S.η b S.r₀) x, unitX⟫) -
          S.h * S.trueInt (fun y => φ (S.h • y) • unitX) b| ≤ Co * (S.h * δ))
    (hη : 0 < S.η) (hS : Sharp.IsLarge S (1 / 100)) (Z : Sizes S t) (ht1 : t ≤ 1)
    (htL : 3 * t ≤ L₀) (htd : 4 * (C₁ + |M|) * t ≤ 1)
    (hgood : ∀ z ∈ tileBox (S.halfTiles L₀), b ∈ S.good z)
    (hloc : ∀ z ∈ tileBox (S.halfTiles L₀), ∀ i j,
      |S.fluxCell z b i j - S.localFlux z b i j| ≤ Cl * S.δ ^ 2)
    (hflux : |∑ z ∈ tileBox (S.halfTiles L₀), S.h ^ 2 *
      ⟪⨍ x in openSquare (S.h • latticePoint z) S.h, ∇ φ x, matVec (S.localFlux z b) unitX⟫| ≤
        a * √S.g)
    (htrue : |S.h * S.trueInt (fun y => φ (S.h • y) • unitX) b -
      S.leading ω b (fun x => φ x • unitX)| ≤ a * √S.g)
    (hmean : |∫ d, S.leading ω d (fun x => φ x • unitX) ∂S.μ| ≤ Cm * (S.h * S.δ + S.g))
    (hfro : |S.leading ω b (fun x => φ x • unitX) -
      (∫ d, S.leading ω d (fun x => φ x • unitX) ∂S.μ) - S.testSum ω φ b| ≤ a * √S.g)
    (u : Plane → ℝ) (p : Plane → Plane)
    (hsol : IsHomogeneousSol V (fun x => (S.η * S.r) • b (S.r • x)) u p)
    (hu : eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal (M * S.D)) :
    |S.σ * (∫ x in V, (u x - x 0) * Δ φ x) - S.testSum ω φ b| ≤
      (Cd * (16 * (C₁ + |M|) ^ 2 + 1) + (3 * L₀) ^ 2 * (G * (2 * (Cl * 16))) + Co + 2 * Cm) *
        (t * √S.g) + 3 * a * √S.g := by
  have hr : 0 < S.r := one_pos.trans_le hS.one_le_r
  have hr0 : 0 < S.r₀ := one_pos.trans_le hS.one_le_r₀
  have hh := Z.h_pos
  have hh1 : S.h ≤ 1 := Z.h_le.trans ht1
  have hδ1 : S.δ ≤ 1 := Z.δ_le.trans ht1
  have hN : 3 ≤ S.N := le_trans (by norm_num) hS.le_N
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hside := side_mem hL₀ hh (by linarith only [Z.h_le, htL])
  set m := S.halfTiles L₀ with hm
  have hT := hGG S m b hη hr hr0 hh1 hS.odd_N hN ⟨Z.δ_pos, hδ1⟩ hS.σ_mem hside hgood
  have hVs : V ⊆ openSquare 0 ((2 * m + 1) * S.h) := fun x hx i =>
    (hVL hx i).trans_le (by linarith only [hside.1])
  have heq := hGE V (S.η * S.r) S.h (fun x => b (S.r • x)) _ _ _ hV hh
    ((Drift.measurable_coe b).comp (measurable_const_smul S.r)) (fun x => Drift.norm_value_le b _)
    (hT.gauge.mono hV hVs) u p hsol
  set w : ℝ := S.δ / S.h ^ 2 with hw
  have hw0 : 0 < w := div_pos Z.δ_pos (by positivity)
  have hδw : S.δ ≤ w := by
    rw [hw, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right Z.δ_pos.le (pow_le_one₀ hh.le hh1)
  have hM0 := abs_nonneg M
  have hD0 : 0 ≤ S.D := (Real.sqrt_nonneg _).trans hS.sqrt_le
  have d1 := hdet S.δ S.σ S.h ((C₁ + |M|) * w) m _ _ _ _ hT hside
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hM0]) hw0.le)
    (by
      calc _ ≤ (C₁ + |M|) * (4 * t) := by gcongr; exact Z.ratio
        _ = 4 * (C₁ + |M|) * t := by ring
        _ ≤ 1 := htd) u p hsol.isH1 heq
    (hu.trans (ENNReal.ofReal_le_ofReal (by
      calc M * S.D ≤ |M| * S.D := by gcongr; exact le_abs_self M
        _ ≤ |M| * w := by gcongr; exact hS.D_le.trans hδw
        _ ≤ _ := by gcongr; linarith only [hC₁])))
  simp only [corrected_tile hU hr hh] at d1
  have d2 := sum_flux_sub_le (S := S) (b := b) m hG hloc
  have d3 := hop S b S.δ Z.δ_pos.le hη hr hr0 hS.σ_mem
    fun y hy => norm_trueField_le hr hh hside.1 hT y hy
  -- the numbers
  have hs : 0 ≤ t * √S.g := mul_nonneg Z.t_pos.le (Real.sqrt_nonneg _)
  have n1 : Cd * (((C₁ + |M|) * w) ^ 2 + S.h * S.δ) ≤
      Cd * (16 * (C₁ + |M|) ^ 2 + 1) * (t * √S.g) := by
    calc _ = Cd * ((C₁ + |M|) ^ 2 * w ^ 2 + S.h * S.δ) := by ring
      _ ≤ Cd * ((C₁ + |M|) ^ 2 * (16 * (t * √S.g)) + t * √S.g) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left Z.ratio_sq
          (sq_nonneg _)) Z.hδ) hCd.le
      _ = _ := by ring
  have n2 : ((2 * m + 1) * S.h) ^ 2 * (G * (2 * (Cl * S.δ ^ 2))) ≤
      (3 * L₀) ^ 2 * (G * (2 * (Cl * 16))) * (t * √S.g) := by
    have h1 : S.δ ^ 2 ≤ 16 * (t * √S.g) :=
      (pow_le_pow_left₀ Z.δ_pos.le hδw 2).trans Z.ratio_sq
    calc _ ≤ (3 * L₀) ^ 2 * (G * (2 * (Cl * (16 * (t * √S.g))))) := by
          have h2 : ((2 * m + 1) * S.h) ^ 2 ≤ (3 * L₀) ^ 2 :=
            pow_le_pow_left₀ (hL₀.le.trans hside.1) hside.2 2
          have h3 : G * (2 * (Cl * S.δ ^ 2)) ≤ G * (2 * (Cl * (16 * (t * √S.g)))) := by gcongr
          exact mul_le_mul h2 h3 (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have n3 : Co * (S.h * S.δ) ≤ Co * (t * √S.g) :=
    mul_le_mul_of_nonneg_left Z.hδ hCo.le
  have n4 : Cm * (S.h * S.δ + S.g) ≤ 2 * Cm * (t * √S.g) := by
    calc _ ≤ Cm * (t * √S.g + t * √S.g) :=
          mul_le_mul_of_nonneg_left (add_le_add Z.hδ Z.g_le') hCm.le
      _ = _ := by ring
  rw [abs_le] at d1 d2 d3 hflux htrue hmean hfro ⊢
  constructor <;> linarith only [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, hflux.1, hflux.2, htrue.1,
    htrue.2, hmean.1, hmean.2, hfro.1, hfro.2, n1, n2, n3, n4]

end PlanarDrift.SharpTest
