module

public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Bg.FracNorms.Divergence
import PlanarDrift.Proofs.Bg.OddTiles.Main
import PlanarDrift.Proofs.Bg.Spaces.Local
import PlanarDrift.Proofs.Elliptic.Coarse.Pairs
import PlanarDrift.Proofs.Excess.FluxDefect.Basic
import PlanarDrift.Proofs.Sharp.Basic
import PlanarDrift.Proofs.Sharp.Test.AffineSolution
import PlanarDrift.Proofs.Sharp.Test.TileEnergy
import PlanarDrift.Proofs.Sharp.Test.TileOne

/-! Section 13, Lemma 13.1: the sum over the tiles (`Sharp.Test.TileFlux`), §13.1, from
(13.4) in `□` (`Sharp.Test.AffineSolution`), the estimate in one tile
(`Sharp.Test.TileOne`) and the energies of the tiles (`Sharp.Test.TileEnergy`). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace TileFlux

/-- The gradient of a test function is a `C¹` field, bounded with its derivative. -/
private lemma gradient_bounds {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ContDiff ℝ 1 (∇ φ) ∧ ∃ B : ℝ, 0 < B ∧ ∀ x, ‖∇ φ x‖ ≤ B ∧ ‖fderiv ℝ (∇ φ) x‖ ≤ B := by
  have hc : ContDiff ℝ 1 (∇ φ) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    simp only [Spaces.gradient_apply]
    exact (hφ.contDiff.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const
  obtain ⟨B₁, h1⟩ := hc.continuous.bounded_above_of_compact_support hφ.hasCompactSupport_gradient
  obtain ⟨B₂, h2⟩ := (hc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hφ.hasCompactSupport_gradient.fderiv ℝ)
  refine ⟨hc, max (max B₁ B₂) 1, by positivity, fun x => ⟨?_, ?_⟩⟩
  · exact (h1 x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h2 x).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The Cauchy–Schwarz inequality for sums over the tiles. -/
private lemma sum_tile_le {m : ℕ} {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (a : (Fin 2 → ℤ) → ℝ) (ha : ∑ z ∈ tileBox m, h ^ 2 * a z ^ 2 ≤ B ^ 2) :
    ∑ z ∈ tileBox m, h ^ 2 * a z ≤ (2 * m + 1) * h * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (tileBox m) (fun _ => h) (fun z => h * a z)
  have e1 : ∑ z ∈ tileBox m, h * (h * a z) = ∑ z ∈ tileBox m, h ^ 2 * a z :=
    Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ _z ∈ tileBox m, h ^ 2 = ((2 * m + 1) * h) ^ 2 := by
    rw [Finset.sum_const, SharpBasic.card_tileBox, nsmul_eq_mul]
    push_cast
    ring
  have e3 : ∑ z ∈ tileBox m, (h * a z) ^ 2 = ∑ z ∈ tileBox m, h ^ 2 * a z ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, e3] at hcs
  refine abs_le_of_sq_le_sq' (hcs.trans ?_) (by positivity) |>.2
  rw [mul_pow ((2 * (m : ℝ) + 1) * h) B]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

end TileFlux

open TileFlux in
theorem Sharp.Test.TileFlux.proof_of (hF : Excess.FluxDefectPair.Stmt) :
    Sharp.Test.TileFlux.Stmt := by
  intro φ L₀ C₁ hL₀ hC₁ hφ
  obtain ⟨CA, hCA, hA⟩ := Sharp.Test.AffineSolution.proof
  obtain ⟨C1, hC1, hO⟩ := Sharp.Test.TileOne.proof
  obtain ⟨CT, hCT, hE⟩ := Sharp.Test.TileEnergy.proof_of Bg.OddTiles.proof hF
  obtain ⟨hΦ, B, hB, hBb⟩ := gradient_bounds hφ
  refine ⟨C1 * B * (3 * L₀) ^ 2 * (CA + √CT), by positivity, ?_⟩
  intro δ σ h m β e ρ k hT hC₁δ hL w q hw hws hw0
  have hh := hT.h_mem.1
  have hδ := hT.δ_mem.1
  set L : ℝ := (2 * m + 1) * h with hLd
  have hL0 : 0 < L := by positivity
  have hc : IsCoeff (openSquare 0 L) ρ k := hT.gauge.isCoeff
  obtain ⟨hsub, -, -, hint⟩ := Bg.OddTiles.proof m h hh
  obtain ⟨hmean, henid, hZ, -, -, -⟩ := hA 0 L σ (C₁ * δ) ρ k hL0 hc hT.σ_mem
    ⟨by positivity, hC₁δ⟩ hT.excess_le w q hw hws hw0
  have hcI : ∀ z ∈ tileBox m, IsCoeff (openSquare (h • latticePoint z) h) ρ k := fun z hz =>
    FluxDefect.isCoeff_mono (hsub z hz).1 hc
  have hpair : ∀ z, ∃ (u v ψ : Plane → ℝ) (Du Dv Dψ : Plane → Plane), z ∈ tileBox m →
      IsPair (openSquare (h • latticePoint z) h) ρ k σ unitX u v ψ Du Dv Dψ := by
    intro z
    by_cases hz : z ∈ tileBox m
    · obtain ⟨u, v, ψ, Du, Dv, Dψ, hp⟩ := TK.PairExists.proof (h • latticePoint z) h σ ρ k hh
        (by linarith [hT.σ_mem.1]) (hcI z hz) unitX
      exact ⟨u, v, ψ, Du, Dv, Dψ, fun _ => hp⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hz⟩
  choose u v ψ Du Dv Dψ hp using hpair
  -- the energies
  have hZI : ∑ z ∈ tileBox m, h ^ 2 *
      avgEnergy (openSquare (h • latticePoint z) h) ρ q ^ 2 ≤ (L * CA) ^ 2 := by
    have hi := FluxDefect.integrable_rho_sq hc hw.gradMemLp
    have hsum := hint ℝ (fun x => ρ x * ‖q x‖ ^ 2) hi
    have hQ : ∫ x in openSquare 0 L, ρ x * ‖q x‖ ^ 2 =
        L ^ 2 * avgEnergy (openSquare 0 L) ρ q ^ 2 := by
      rw [Contraction.avgEnergy_sq hc, setAverage_eq, FracNorms.volume_real_square hL0,
        smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
    have : ∑ z ∈ tileBox m, h ^ 2 * avgEnergy (openSquare (h • latticePoint z) h) ρ q ^ 2 =
        L ^ 2 * avgEnergy (openSquare 0 L) ρ q ^ 2 := by
      rw [← hQ, hsum]
      exact Finset.sum_congr rfl fun z hz => by
        rw [Contraction.avgEnergy_sq (hcI z hz), smul_eq_mul]
    rw [this, mul_pow L CA]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Contraction.avgEnergy_nonneg _ _ _) hZ 2) (sq_nonneg _)
  have hZ' := hE h δ σ m ρ k hh ⟨hδ.le, hT.δ_mem.2⟩ hT.σ_mem hc hT.tile w q hw hws hmean henid
    u v ψ Du Dv Dψ fun z hz => hp z hz
  have S1 := sum_tile_le hh.le (by positivity : 0 ≤ L * CA) _ hZI
  have S2 := sum_tile_le (m := m) hh.le (by positivity : 0 ≤ √CT * δ * L)
    (fun z => avgEnergy (openSquare (h • latticePoint z) h) ρ (fun x => q x - Du z x))
    (hZ'.trans_eq (by rw [mul_pow _ L, mul_pow (√CT), Real.sq_sqrt hCT.le]))
  -- the integral is the sum over the tiles
  have hf : IntegrableOn (fun x => ⟪∇ φ x, flux ρ k q x - σ • q x⟫) (openSquare 0 L) :=
    DirichletAux.integrable_inner (hφ.memLp_gradient 2 _)
      ((FluxDefect.memLp_flux hc hw.gradMemLp).sub (hw.gradMemLp.const_smul σ))
  rw [hint ℝ _ hf, ← Finset.sum_sub_distrib]
  have htile : ∀ z ∈ tileBox m,
      |h ^ 2 • (⨍ x in openSquare (h • latticePoint z) h, ⟪∇ φ x, flux ρ k q x - σ • q x⟫) -
          h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
            matVec (fluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫| ≤
        C1 * B * δ * (h * (h ^ 2 * avgEnergy (openSquare (h • latticePoint z) h) ρ q) +
          h ^ 2 * avgEnergy (openSquare (h • latticePoint z) h) ρ (fun x => q x - Du z x)) := by
    intro z hz
    have hsubz := (hsub z hz).1
    have hwI : IsH1 (openSquare (h • latticePoint z) h) w q :=
      hw.mono (Spaces.isOpen_openSquare _ _) hsubz
    have key := hO (h • latticePoint z) h σ δ B ρ k (∇ φ) hh hT.σ_mem ⟨hδ.le, hT.δ_mem.2⟩
      (hcI z hz) (hT.tile z hz) hΦ hBb w q hwI (Contraction.weakSol_mono hws hsubz)
      (u z) (v z) (ψ z) (Du z) (Dv z) (Dψ z) (hp z hz)
    rw [smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg h)]
    refine (mul_le_mul_of_nonneg_left key (sq_nonneg h)).trans_eq ?_
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum htile).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL3 : L ≤ 3 * L₀ := hL.2
  calc _ ≤ C1 * B * δ * (h * (L * (L * CA)) + L * (√CT * δ * L)) := by
        gcongr
    _ = C1 * B * L ^ 2 * (CA * (h * δ) + √CT * δ ^ 2) := by ring
    _ ≤ C1 * B * (3 * L₀) ^ 2 * ((CA + √CT) * (h * δ + δ ^ 2)) := by
        have a : 0 ≤ CA * δ ^ 2 := by positivity
        have b : 0 ≤ √CT * (h * δ) := by positivity
        gcongr
        nlinarith only [a, b]
    _ = _ := by ring

end PlanarDrift
