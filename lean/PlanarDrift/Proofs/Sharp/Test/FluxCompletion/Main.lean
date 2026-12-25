module

public import PlanarDrift.Proofs.Sharp.Test.FluxCompletion.Halo
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Elliptic.Coarse.Cover
import PlanarDrift.Proofs.Excess.AssemblyFluxes
import PlanarDrift.Proofs.Excess.AssemblyTransfer

/-! `Sharp.Test.FluxCompletion`, §13.1: Lemma 12.3 with `r = s` for the gauges of a drift
`b` and of a completion `d` of `□`, at the same length, with `ε = A δ` and `K = ⌈5P⌉ + 1`. -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace FluxCompletion

/-- `N g^{-2P} ≤ ε^{-K}` for `K = ⌈5P⌉ + 1`, if `ε ≤ g^{2/5}` and `N ε ≤ 1`. -/
private lemma power_le {g P ε n : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (h0 : 0 ≤ n)
    (h : ε ≤ g ^ (2 / 5 : ℝ)) (hn : n * ε ≤ 1) :
    n * g ^ (-(2 * P)) ≤ (ε ^ (⌈5 * P⌉₊ + 1))⁻¹ := by
  have h1 : ε ^ ⌈5 * P⌉₊ ≤ g ^ (2 * P) := by
    calc _ ≤ (g ^ (2 / 5 : ℝ)) ^ ⌈5 * P⌉₊ := by gcongr
      _ = g ^ (2 / 5 * (⌈5 * P⌉₊ : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith [Nat.le_ceil (5 * P)])
  rw [Real.rpow_neg hg.le, pow_succ, mul_inv, mul_comm]
  have h2 : n ≤ ε⁻¹ := by rwa [← one_div, le_div_iff₀ hε]
  gcongr

end FluxCompletion

open FluxCompletion

/-- §13.1, from Lemma 12.3 and the local gauges of a drift. -/
theorem Sharp.Test.FluxCompletion.proof_of (hL : Excess.LocalGauge.Stmt)
    (hT : Excess.Transfer.Stmt) : Sharp.Test.FluxCompletion.Stmt := by
  obtain ⟨CT, hCT, hT⟩ := hT
  obtain ⟨Ch, hCh, hhalo⟩ := excess_triple TK.SquaresCover.proof
  set A : ℝ := Ch + 1 with hA
  have hA2 : 2 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine ⟨A + CT * (A + A ^ 2), by nlinarith [mul_pos hCT hA0, mul_pos hCT (pow_pos hA0 2)],
    fun P hP => ?_⟩
  obtain ⟨ε₀, hε₀, hT⟩ := hT (⌈5 * P⌉₊ + 1)
  refine ⟨min 1 ε₀ / A, by positivity, ?_⟩
  intro μ Q η δ s N x b d hη hs hodd hN hδ hNδ hσ hg hg1 hCg hG hd
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < A * δ := by positivity
  have hNε : N * (A * δ) ≤ min 1 ε₀ := by
    rw [le_div_iff₀ hA0] at hNδ
    linarith
  have hle : A * δ ≤ min 1 ε₀ := (le_mul_of_one_le_left hε.le hN1).trans hNε
  have hε1 : A * δ ≤ 1 := hle.trans (min_le_left _ _)
  have h2A : 2 * δ ≤ A * δ := by gcongr
  have hAg : A * δ ≤ coupling η Q s ^ (2 / 5 : ℝ) := by
    refine le_trans ?_ hCg
    gcongr
    have : 0 ≤ CT * (A + A ^ 2) := by positivity
    linarith
  have hs3 : 0 < 3 * s := by positivity
  have hNs : 0 < N * s := by positivity
  have hb1 := hL η s b hη hs x (3 * s) hs3
  have hd1 := hL η s d hη hs x (3 * s) hs3
  have hagree : ∀ᵐ z ∂volume.restrict (openSquare x (3 * s)), η • b z = η • d z :=
    (ae_restrict_of_ae_restrict_of_subset (triple_subset hs hN) hd.agree).mono fun z hz => by
      rw [hz]
  obtain ⟨rb, rb'⟩ := residual_triple hN hG hs hδ.le
  obtain ⟨-, rd'⟩ := residual_triple hN hd.good hs hδ.le
  have hx := rb x fun i => by simpa using hs
  have hpair : IsGaugePair (A * δ) (runningDiffusivity μ η s) s s x (fun z => η • b z)
      (density η b s) (stream η b s) (residual η b s) (density η d s) (stream η d s)
      (residual η d s) := by
    refine ⟨hb1, TilesA.localGauge_congr hd1 hagree, ?_, ?_, ?_, ?_⟩
    · refine (hhalo μ Q η P δ s N x d hodd hN hd.good hs hδ.le (by linarith [hσ.1])
        hd1.isCoeff).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      linarith
    · have h := rd' 0 (by rw [norm_zero, mul_zero]; positivity)
      simp only [sub_zero] at h
      exact h.trans (ENNReal.ofReal_le_ofReal h2A)
    · linarith
    · have e : s ^ 2 / s = s := by field_simp
      rw [e]
      exact (rb' _ hx).trans (ENNReal.ofReal_le_ofReal h2A)
  have hratio := (ratio_triple hN hG hd.good rfl hg hs (hL η s b hη hs x _ hNs).isCoeff
    (hL η s d hη hs x _ hNs).isCoeff).trans (ENNReal.ofReal_le_ofReal
      (power_le (P := P) hg hg1 hε hN0.le hAg (hNε.trans (min_le_left _ _))))
  obtain ⟨-, t2, t3⟩ := hT (A * δ) _ s s x _ _ _ _ _ _ _
    ⟨hε, hle.trans (min_le_right _ _)⟩ hσ hs le_rfl hpair hratio
  constructor
  · have h := t3.add t2
    rw [sub_add_cancel] at h
    refine h.mono ?_
    have h1 : A * δ * (A * δ) ≤ A * δ * A := by
      gcongr
      exact mul_le_of_le_one_right hA0.le (by nlinarith)
    have h2 : CT * (A * δ) ^ 2 ≤ CT * A ^ 2 * δ := by
      calc _ = CT * (A * δ * (A * δ)) := by ring
        _ ≤ CT * (A * δ * A) := by gcongr
        _ = _ := by ring
    have : 0 ≤ A * δ := hε.le
    linarith
  · refine t3.mono ?_
    have : 0 ≤ (A + CT * A) * δ ^ 2 := by positivity
    linarith

end PlanarDrift
