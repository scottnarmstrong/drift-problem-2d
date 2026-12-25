module

public import PlanarDrift.Proofs.Good.RatiosA.RingHarnack
public import PlanarDrift.Proofs.Good.RatiosA.Pairing
public import PlanarDrift.Proofs.Good.Squares.Density
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! For the target `Good.AveragesGauged`, §8.5: the estimates of Proposition 6.7 and Lemma 8.2
for a quotient `ζ` in the squares with centre `a + s c` and side `s/8`, `c` in the ring `ringU`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.RatiosA

open Norms

/-- The squares of side `s/5` with centres in the ring are contained in `{s/4 < |y-a| < 3s}`. -/
theorem square_subset_ring {c : Plane} (hc : c ∈ ringU) (a : Plane) {s : ℝ} (hs : 0 < s) :
    openSquare (a + s • c) (s / 5) ⊆ annulus a (s / 4) (3 * s) := by
  intro x hx
  rw [ringU, annulus, mem_ofPred_eq, dist_zero_right] at hc
  have h0 := abs_lt.1 (hx 0)
  have h1 := abs_lt.1 (hx 1)
  have h2 : ‖x - (a + s • c)‖ < 3 / 20 * s := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have q0 := sq_lt_sq' h0.1 h0.2
    have q1 := sq_lt_sq' h1.1 h1.2
    have q2 := pow_pos hs 2
    linarith only [q0, q1, q2]
  have h3 : ‖s • c‖ = s * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h4 : ‖x - a‖ ≤ ‖s • c‖ + ‖x - (a + s • c)‖ := by
    have : x - a = s • c + (x - (a + s • c)) := by abel
    rw [this]; exact norm_add_le (s • c) (x - (a + s • c))
  have h5 : ‖s • c‖ ≤ ‖x - a‖ + ‖x - (a + s • c)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le (x - a) (x - (a + s • c)))
    congr 1; abel
  rw [annulus, mem_ofPred_eq, dist_eq_norm]
  have h6 := mul_lt_mul_of_pos_left hc.1 hs
  have h7 := mul_lt_mul_of_pos_left hc.2 hs
  constructor <;> linarith only [h2, h3, h4, h5, h6, h7, hs]

/-- What the proof uses about a quotient in the small squares. -/
structure SquareBounds (ρ k : Plane → ℝ) (σ C δ s M : ℝ) (ζ : Plane → ℝ) (q : Plane → Plane)
    (z : Plane) : Prop where
  isH1 : IsH1 (openSquare z (s * (1 / 8))) ζ q
  isCoeff : IsCoeff (openSquare z (s * (1 / 8))) ρ k
  flux_le : ENNReal.ofReal s * negNorm (1 / 10) z (s * (1 / 8))
    (fun x => flux ρ (-k) q x - σ • q x) ≤ ENNReal.ofReal (C * δ * M)
  density_le : sourceNorm (1 / 10) z (s * (1 / 8))
    (source z (s * (1 / 8)) 0 fun x => (ρ x - 1) * ζ x) ≤ ENNReal.ofReal (C * δ * s ^ 2 * M)

theorem exists_squareBounds {N : ℝ} (hN : 8 ≤ N) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (l s : ℝ), IsGaugedSquare η b ρ k e σ r δ a l →
      δ ≤ δ₀ → 0 < s → l ∈ Icc (2 * N * s) (4 * N * s) → ∀ (ζ : Plane → ℝ) (q : Plane → Plane)
      (M : ℝ), 0 ≤ M → IsH1Loc (annulus a (s / 4) (3 * s)) ζ q →
      IsQuotientSol (annulus a (s / 4) (3 * s)) ρ k e 0 0 0 ζ q →
      (∀ x ∈ annulus a (s / 4) (3 * s), ‖ζ x‖ ≤ M) →
      ∀ c ∈ ringU, SquareBounds ρ k σ C δ s M ζ q (a + s • c) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := TK.Interior.proof 1
  obtain ⟨C₂, hC₂, h2⟩ := Good.DensityNorm.proof
  refine ⟨(22 * N)⁻¹, 16 * (C₁ * (22 * N)) + C₂ * (32 * N) * C₁, by positivity, by positivity,
    fun η b ρ k e σ r δ a l s hg hδ hs hl ζ q M hM hζ heq hζM c hc => ?_⟩
  have hl0 := hg.side_pos
  have hδ0 := hg.delta_pos
  have hδ1 : δ * (22 * N) ≤ 1 := by
    rwa [← le_div_iff₀ (by positivity), one_div]
  set z := a + s • c with hz
  set A := annulus a (s / 4) (3 * s) with hA
  have hAo : IsOpen A := isOpen_annulus _ _ _
  have hAl : A ⊆ openSquare a l :=
    annulus_subset_square a _ (by
      linarith only [hl.1, mul_le_mul_of_nonneg_right hN hs.le, hs])
  have h5 : openSquare z (s / 5) ⊆ A := square_subset_ring hc a hs
  have hQA : openSquare z (3 * (s / 16)) ⊆ A := (openSquare_mono z (by linarith)).trans h5
  have hQl := hQA.trans hAl
  have hQo := Spaces.isOpen_openSquare z (3 * (s / 16))
  have hsq : s * (1 / 8) = 2 * (s / 16) := by ring
  have hNs : 8 * s ≤ N * s := mul_le_mul_of_nonneg_right hN hs.le
  have hQ2 : openSquare z (s * (1 / 8)) ⊆ openSquare z (3 * (s / 16)) :=
    openSquare_mono z (by linarith)
  have hQo' := Spaces.isOpen_openSquare z (s * (1 / 8))
  have hcl : closure (openSquare z (3 * (s / 16))) ⊆ A :=
    (closure_openSquare_subset z (by linarith)).trans h5
  have hζ3 : IsH1 (openSquare z (3 * (s / 16))) ζ q := hζ z _ hcl
  have hg3 := (hg.gauge.mono hQo hQl).isCoeff
  -- the interior estimate
  have hex : excess z (3 * (s / 16)) ρ (-k) σ ≤ ENNReal.ofReal (δ * (22 * N)) := by
    rw [Coarse.excess_neg]
    refine (hg.excess z _ (by positivity) hQl).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 1 ≤ l / (3 * (s / 16)) := by
      rw [one_le_div (by positivity)]; linarith only [hl.1, hNs, hs]
    have h4 : l / (3 * (s / 16)) ≤ 22 * N := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hl.2, mul_pos hN0 hs]
    have h6 := (Real.rpow_le_rpow_of_exponent_le h3 (show (1 / 96 : ℝ) ≤ 1 by norm_num)).trans
      ((Real.rpow_one _).le.trans h4)
    gcongr
  have hres : ENNReal.ofReal (s / 16) * holderNorm (1 / 8) z (3 * (s / 16)) e ≤
      ENNReal.ofReal 1 := by
    have hsl : 3 * (s / 16) ≤ l := by linarith only [hl.1, hNs, hs]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (holderNorm_mono (by norm_num)
      (by positivity) hsl hQl e)).trans (hg.residual.trans (ENNReal.ofReal_le_ofReal
      ((le_mul_of_one_le_right hδ0.le (by linarith only [hN])).trans hδ1)))
    exact (show s / 16 ≤ l by linarith only [hsl, hs]).trans
      (le_mul_of_one_le_left hl0.le (le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨g1, g2⟩ := h1 z (s / 16) σ (δ * (22 * N)) ρ (-k) e (by positivity) hg3.neg hg.sigma_mem
    (by positivity) hδ1 hex hres 1 0 0 (by norm_num) (by norm_num) (by norm_num) 0 ζ q M hM
    (fun z' l' h => hζ z' l' (h.trans hQA))
    (by simpa [IsPerturbedSol, IsQuotientSol] using heq.mono hAo.measurableSet hQA)
    (by
      rw [posNorm_zero, mul_zero, add_zero]
      exact avgNorm_le_const (by positivity) hζ3.memLp.aestronglyMeasurable
        fun x hx => hζM x (hQA hx))
  rw [← hsq] at g1 g2
  have hf : funNorm (1 / 10) z (s * (1 / 8)) ζ q ≤ ENNReal.ofReal (C₁ * M) :=
    (le_add_self.trans le_self_add).trans g1
  have hδM : 0 ≤ δ * M := by positivity
  refine ⟨hζ3.mono hQo' hQ2, (hg.gauge.mono hQo' (hQ2.trans hQl)).isCoeff, ?_, ?_⟩
  · calc _ = ENNReal.ofReal 16 * (ENNReal.ofReal (s / 16) * negNorm (1 / 10) z (s * (1 / 8))
          (fun x => flux ρ (-k) q x - σ • q x)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
      _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (C₁ * (δ * (22 * N)) * M) := by gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C₂ * (32 * N) * C₁ * (δ * M) := by positivity
          linarith
  · have ht : s * (1 / 8) / l ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hl0).2 (by linarith only [hl.1, hNs, hs])⟩
    have htl : s * (1 / 8) / l * l = s * (1 / 8) := div_mul_cancel₀ _ hl0.ne'
    have hg' := Good.Smaller.proof η b ρ k e σ r δ a z l _ hg ht
      (by rw [htl]; exact hQ2.trans hQl)
    rw [htl] at hg'
    refine (h2 η b ρ k e σ r _ z _ hg' ζ q (hζ3.mono hQo' hQ2)).trans ?_
    refine (mul_le_mul_right hf _).trans ?_
    have hd : δ / (s * (1 / 8) / l) ≤ δ * (32 * N) := by
      rw [div_le_iff₀ ht.1, mul_assoc]
      refine le_mul_of_one_le_right hδ0.le ?_
      rw [mul_div_assoc', one_le_div hl0]
      linarith [hl.2]
    rw [← ENNReal.ofReal_mul (by have := hg'.delta_pos; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C₂ * (δ * (32 * N)) * (s * (1 / 8)) ^ 2 * (C₁ * M) := by gcongr
      _ = 1 / 64 * (C₂ * (32 * N) * C₁ * (δ * M * s ^ 2)) := by ring
      _ ≤ _ := by
          have h7 : 0 ≤ C₂ * (32 * N) * C₁ * (δ * M * s ^ 2) := by positivity
          have h8 : 0 ≤ 16 * (C₁ * (22 * N)) * (δ * M * s ^ 2) := by positivity
          linarith

end PlanarDrift.RatiosA
