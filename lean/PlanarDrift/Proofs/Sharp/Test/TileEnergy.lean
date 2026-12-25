module

public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Local
import PlanarDrift.Proofs.Elliptic.Dual.OneScale
import PlanarDrift.Proofs.Excess.Contraction.Tools
import PlanarDrift.Proofs.Excess.FluxDefect.Energy
import PlanarDrift.Proofs.Sharp.Basic

/-! Target `Sharp.Test.TileEnergy`, Lemma 13.1, Step 2, §13.1: (12.4) in each tile with
`v = w`, summed over the tiles. The terms with `w` cancel by the two hypotheses on `w`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace TileEnergy

variable {z : Plane} {l σ δ : ℝ} {ρ k : Plane → ℝ}

/-- One tile: (12.4) for an `𝐚`-harmonic function, with Lemma 12.1 (i). -/
lemma one_tile (hF : Excess.FluxDefectPair.Stmt) (hl : 0 < l) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hδ : 0 ≤ δ) (hc : IsCoeff (openSquare z l) ρ k)
    (he : excess z l ρ k σ ≤ ENNReal.ofReal δ) {w : Plane → ℝ} {q : Plane → Plane}
    (hw : IsH1 (openSquare z l) w q) (hs : IsWeakSol (openSquare z l) ρ k 0 0 q) {p : Plane}
    (hp : ‖p‖ = 1) {u v ψ : Plane → ℝ} {Du Dv Dψ : Plane → Plane}
    (hP : IsPair (openSquare z l) ρ k σ p u v ψ Du Dv Dψ) :
    avgEnergy (openSquare z l) ρ (fun x => q x - Du x) ^ 2 ≤
      (⨍ x in openSquare z l, ρ x * ‖q x‖ ^ 2) -
        ⟪p, ⨍ x in openSquare z l, (flux ρ k q x + σ • q x)⟫ + σ + δ ^ 2 := by
  have h1 := Excess.PairEnergy.proof z l hl ρ k σ hc p u v ψ Du Dv Dψ hP w q hw
  have h2 := ((hF z l hl ρ k σ δ hc hσ hδ ((DualAux.defect_le_excess z l ρ k σ).trans he)).2
    p u v ψ Du Dv Dψ hP).2.1
  rw [FluxDefect.avg_flux_H10 Bg.WeakSolH10.proof hc hw.gradMemLp hs hP.isH10, hp,
    ← Contraction.avgEnergy_sq hc, ← Contraction.avgEnergy_sq hc Dv] at h1
  have h3 := pow_le_pow_left₀ (Contraction.avgEnergy_nonneg _ _ _) h2 2
  have h4 : (√σ / 2 * δ * ‖p‖) ^ 2 = σ / 4 * δ ^ 2 := by
    rw [hp, mul_one, mul_pow, div_pow, Real.sq_sqrt (by linarith [hσ.1])]; ring
  have h5 : σ / 4 * δ ^ 2 ≤ δ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by linarith [hσ.2])
  rw [h4] at h3
  linarith

lemma sum_area (h : ℝ) (m : ℕ) : ∑ _z ∈ tileBox m, h ^ 2 = ((2 * m + 1) * h) ^ 2 := by
  rw [Finset.sum_const, SharpBasic.card_tileBox, nsmul_eq_mul]; push_cast; ring

end TileEnergy

open TileEnergy

/-- §13.1, from the partition into tiles and Lemma 12.1 (i). -/
theorem Sharp.Test.TileEnergy.proof_of (hT : Bg.OddTiles.Stmt) (hF : Excess.FluxDefectPair.Stmt) :
    Sharp.Test.TileEnergy.Stmt := by
  refine ⟨1, one_pos, ?_⟩
  intro h δ σ m ρ k hh hδ hσ hc he w q hw hs hmean hen u v ψ Du Dv Dψ hP
  obtain ⟨hsub, -, -, hint⟩ := hT m h hh
  have hL : 0 < (2 * (m : ℝ) + 1) * h := by positivity
  have hX : ‖unitX‖ = 1 := by simp [unitX]
  have hfl := Contraction.memLp_flux hc hw.gradMemLp
  have i1 : IntegrableOn (flux ρ k q) (openSquare 0 ((2 * m + 1) * h)) :=
    hfl.integrable one_le_two
  have i2 : IntegrableOn (fun x => σ • q x) (openSquare 0 ((2 * m + 1) * h)) :=
    (hw.gradMemLp.integrable one_le_two).smul σ
  have s1 := hint ℝ _ (FluxDefect.integrable_rho_sq hc hw.gradMemLp)
  have s2 := hint Plane (fun x => flux ρ k q x + σ • q x) (i1.add i2)
  rw [Hoelder.setIntegral_eq_sq_mul hL, ← Contraction.avgEnergy_sq hc, hen] at s1
  have hV : volume.real (openSquare 0 ((2 * (m : ℝ) + 1) * h)) = ((2 * m + 1) * h) ^ 2 :=
    Hoelder.volume_real_openSquare 0 hL.le
  have s3 : ∫ x in openSquare 0 ((2 * m + 1) * h), (flux ρ k q x + σ • q x) =
      ((2 * m + 1) * h) ^ 2 • ((⨍ x in openSquare 0 ((2 * m + 1) * h), flux ρ k q x) +
        σ • unitX) := by
    rw [← hmean, ← Contraction.average_smul, ← Contraction.average_add i1 i2, setAverage_eq, hV,
      smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have s4 := congrArg (fun y => ⟪unitX, y⟫) (s3.symm.trans s2)
  simp only [inner_sum, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hX]
    at s4
  simp only [smul_eq_mul] at s1
  have s5 := sum_area h m
  calc _ ≤ ∑ z ∈ tileBox m, h ^ 2 *
        ((⨍ x in openSquare (h • latticePoint z) h, ρ x * ‖q x‖ ^ 2) -
        ⟪unitX, ⨍ x in openSquare (h • latticePoint z) h, (flux ρ k q x + σ • q x)⟫ + σ +
          δ ^ 2) := by
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
        have hO := Spaces.isOpen_openSquare (h • latticePoint z) h
        exact one_tile hF hh hσ hδ.1 (FluxDefect.isCoeff_mono (hsub z hz).1 hc) (he z hz)
          (hw.mono hO (hsub z hz).1) (Contraction.weakSol_mono hs (hsub z hz).1) hX (hP z hz)
    _ = 1 * δ ^ 2 * ((2 * m + 1) * h) ^ 2 := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← s1, ← s4, ← Finset.sum_mul, ← Finset.sum_mul, s5]
        ring

end PlanarDrift
