module

public import PlanarDrift.Proofs.Good.Potentials.Source
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! Target `Good.DirichletSquare` (Lemma 8.5 for a square with zero boundary values,
§8.2, proof §8.2), and the bound of the solution which `Good.PotentialBound` uses. The
two terms with the residual are written as the divergence of a field of order `1/10` by
`TK.NormsSource`, so that both equations are treated together. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

/-- The solution in `H¹₀(□)` of `-∇·(𝐦∇u) = ∇·g + q - L`, where the functional `L` is at most `B δ`
times the norm of `u`: the bound of `u`, the field `g'` with `L = -∇·g'`, and the flux. -/
theorem exists_core (hD : TK.Dual.Stmt) (hD0 : TK.DualZero.Stmt) (hN : TK.NormsSource.Stmt)
    {B : ℝ} (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ δ A : ℝ) (ρ κ : Plane → ℝ)
      (g F p : Plane → Plane) (q h u : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ κ →
      σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ 1 → C * δ ≤ 1 → 0 ≤ A →
      excess z l ρ κ σ ≤ ENNReal.ofReal δ → MemLp g 2 (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare z l)) → MemLp F 2 (volume.restrict (openSquare z l)) →
      MemLp h 2 (volume.restrict (openSquare z l)) →
      sourceNorm (1 / 10) z l (source z l g q) ≤ ENNReal.ofReal A → IsH10 (openSquare z l) u p →
      (∀ φ r, IsH10 (openSquare z l) φ r → ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) ≤
        B * δ * (funNorm (1 / 10) z l u p).toReal * (funNorm (1 / 10) z l φ r).toReal) →
      (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪flux ρ κ p x, ∇ φ x⟫ =
        (∫ x in openSquare z l, (q x * φ x - ⟪g x, ∇ φ x⟫)) -
          ∫ x in openSquare z l, (⟪F x, ∇ φ x⟫ + h x * φ x)) →
      funNorm (1 / 10) z l u p ≤ ENNReal.ofReal (C * A) ∧
      ∃ g' : Plane → Plane, MemLp g' 2 (volume.restrict (openSquare z l)) ∧
        ENNReal.ofReal l * posNorm (1 / 10) z l g' ≤ ENNReal.ofReal (C * δ * A) ∧
        (∀ φ r, IsH10 (openSquare z l) φ r → ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) =
          ∫ x in openSquare z l, ⟪g' x, r x⟫) ∧
        ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ κ p x - σ • p x) ≤
          ENNReal.ofReal (C * δ * A) := by
  obtain ⟨C₀, hC₀, H0⟩ := hD0
  obtain ⟨C₁, hC₁, H1⟩ := hD
  obtain ⟨C₂, hC₂, H2⟩ := hN (1 / 10) (by norm_num) (by norm_num)
  refine ⟨8 * C₀ + 8 * C₀ * B + C₁ * (4 * C₀ + 4) + C₂ * (8 * C₀ * B), by positivity, ?_⟩
  intro z l σ δ A ρ κ g F p q h u hl hc hσ hδ hδ1 hCδ hA hex hg hq hF hh hsrc hu hL heq
  set N := (funNorm (1 / 10) z l u p).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNtop := funNorm_ne_top hl (1 / 10) hu.toIsH1
  have hNe : funNorm (1 / 10) z l u p = ENNReal.ofReal N := (ENNReal.ofReal_toReal hNtop).symm
  have hfl := hc.memLp_flux hu.gradMemLp
  set Y := A + B * δ * N with hY
  have hY0 : 0 ≤ Y := by positivity
  have hdiv : divNorm (1 / 10) z l (flux ρ κ p) ≤ ENNReal.ofReal Y := by
    refine sourceNorm_le hY0 fun φ r hφ => ?_
    -- the equation for the function `φ` in `H¹₀`
    have e1 := DirichletAux.eq_of_isTest (hfl.add hF) hg hh hq (fun ψ hψ => ?_) hφ
    · have i1 := integrable_inner hfl hφ.gradMemLp
      have i2 : Integrable (fun x => ⟪F x, r x⟫ + h x * φ x) (volume.restrict (openSquare z l)) :=
        (integrable_inner hF hφ.gradMemLp).add (hh.integrable_mul hφ.memLp)
      have e2 : ∫ x in openSquare z l, (⟪(flux ρ κ p + F) x, r x⟫ + h x * φ x) =
          (∫ x in openSquare z l, ⟪flux ρ κ p x, r x⟫) +
            ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) := by
        rw [← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply, inner_add_left]
        ring
      rw [e2] at e1
      have h1 := source_le hl hA hsrc hφ
      have h2 := hL _ _ (IsH10.neg hφ)
      have e3 : ∫ x in openSquare z l, (⟪F x, (-r) x⟫ + h x * (-φ) x) =
          -∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.neg_apply, inner_neg_right]
        ring
      have e4 : (funNorm (1 / 10) z l (-φ) (-r)).toReal ≤ (funNorm (1 / 10) z l φ r).toReal := by
        refine ENNReal.toReal_mono (funNorm_ne_top hl _ hφ.toIsH1) ?_
        simpa [Pi.neg_def] using funNorm_const_mul_le hl (1 / 10) (-1) φ r
      have h3 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ B * δ * N)
      rw [e3] at h2
      rw [hY, add_mul]
      linarith
    · have i1 := integrable_inner_test hfl hψ
      have i2 : Integrable (fun x => ⟪F x, ∇ ψ x⟫ + h x * ψ x)
          (volume.restrict (openSquare z l)) :=
        (integrable_inner_test hF hψ).add (integrable_mul_test hh hψ)
      have e2 : ∫ x in openSquare z l, (⟪(flux ρ κ p + F) x, ∇ ψ x⟫ + h x * ψ x) =
          (∫ x in openSquare z l, ⟪flux ρ κ p x, ∇ ψ x⟫) +
            ∫ x in openSquare z l, (⟪F x, ∇ ψ x⟫ + h x * ψ x) := by
        rw [← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply, inner_add_left]
        ring
      linarith [heq ψ hψ]
  obtain ⟨hE, hfun⟩ := H0 z l σ δ Y ρ κ hl hc hσ hδ.le hY0 hex u p hu hdiv
  have hsq : (1 + δ) ^ 2 ≤ 4 := by nlinarith
  have hN1 : N ≤ 4 * C₀ * Y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfun
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans ?_
    calc C₀ * (1 + δ) ^ 2 * Y ≤ C₀ * 4 * Y := by gcongr
      _ = _ := by ring
  have hs1 : 8 * C₀ * B * δ ≤ 1 := by
    refine le_trans ?_ hCδ
    gcongr
    have : 0 < 8 * C₀ + C₁ * (4 * C₀ + 4) + C₂ * (8 * C₀ * B) := by positivity
    linarith
  have hN2 : N ≤ 8 * C₀ * A := by
    have h1 : 4 * C₀ * Y = 4 * C₀ * A + 8 * C₀ * B * δ * N / 2 := by rw [hY]; ring
    have h2 : 8 * C₀ * B * δ * N ≤ 1 * N := mul_le_mul_of_nonneg_right hs1 hN0
    linarith
  have hBN : B * δ * N ≤ 8 * C₀ * B * δ * A := by
    calc B * δ * N ≤ B * δ * (8 * C₀ * A) := by gcongr
      _ = _ := by ring
  have hY2 : Y ≤ 2 * A := by
    have : 8 * C₀ * B * δ * A ≤ 1 * A := mul_le_mul_of_nonneg_right hs1 hA
    rw [hY]; linarith
  have p1 : 0 ≤ 8 * C₀ * B * A := by positivity
  have p2 : 0 ≤ C₁ * (4 * C₀ + 4) * A := by positivity
  have p3 : 0 ≤ C₂ * (8 * C₀ * B) * A := by positivity
  have p4 : 0 ≤ 8 * C₀ * A := by positivity
  refine ⟨?_, ?_⟩
  · rw [hNe]
    refine ENNReal.ofReal_le_ofReal (hN2.trans ?_)
    linarith
  · obtain ⟨g', hg', hgn, hge⟩ := H2 z l (B * δ * N) hl (by positivity) F h hF hh
      (sourceNorm_le (by positivity) hL)
    refine ⟨g', hg', hgn.trans (ENNReal.ofReal_le_ofReal ?_), hge, ?_⟩
    · calc C₂ * (B * δ * N) ≤ C₂ * (8 * C₀ * B * δ * A) := by gcongr
        _ = δ * (C₂ * (8 * C₀ * B) * A) := by ring
        _ ≤ δ * (8 * C₀ * A + 8 * C₀ * B * A + C₁ * (4 * C₀ + 4) * A +
            C₂ * (8 * C₀ * B) * A) := by gcongr; linarith
        _ = _ := by ring
    · refine ((H1 z l σ δ Y ρ κ hl hc hσ hδ.le hY0 hex u p hu.toIsH1 hdiv).1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 : energyNorm (openSquare z l) ρ p ≤ 4 * C₀ * A := by
        refine hE.trans ?_
        calc C₀ * (1 + δ) * Y ≤ C₀ * 2 * (2 * A) := by gcongr; linarith
          _ = _ := by ring
      have h2 : (1 + δ) * Y ≤ 4 * A := by
        calc (1 + δ) * Y ≤ 2 * (2 * A) := by gcongr; linarith
          _ = _ := by ring
      calc C₁ * δ * (energyNorm (openSquare z l) ρ p + (1 + δ) * Y)
          ≤ C₁ * δ * (4 * C₀ * A + 4 * A) := by gcongr
        _ = δ * (C₁ * (4 * C₀ + 4) * A) := by ring
        _ ≤ δ * (8 * C₀ * A + 8 * C₀ * B * A + C₁ * (4 * C₀ + 4) * A +
            C₂ * (8 * C₀ * B) * A) := by gcongr; linarith
        _ = _ := by ring

/-- The two equations of Lemma 8.5 in a gauged square with a small `δ`, in the common form of
`exists_core`: `𝐦` is `𝐚` or `𝐚ᵗ`, and the term with the residual is `∇·g'`. -/
theorem exists_square_bounds (hD : TK.Dual.Stmt) (hD0 : TK.DualZero.Stmt)
    (hN : TK.NormsSource.Stmt) (hR : Good.ResidualNorms.Stmt) (hP : TK.FunToPos.Stmt) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l →
      δ ≤ δ₀ → ∀ (g : Plane → Plane) (q : Plane → ℝ) (A : ℝ),
      MemLp g 2 (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare z l)) → 0 ≤ A →
      sourceNorm (1 / 10) z l (source z l g q) ≤ ENNReal.ofReal A →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH10 (openSquare z l) u p →
      (IsGaugedSol (openSquare z l) ρ k e g q p ∨ IsQuotientSol (openSquare z l) ρ k e 0 g q u p) →
      funNorm (1 / 10) z l u p ≤ ENNReal.ofReal (C * A) ∧
      ∃ (κ : Plane → ℝ) (g' : Plane → Plane), IsCoeff (openSquare z l) ρ κ ∧
        MemLp g' 2 (volume.restrict (openSquare z l)) ∧
        ENNReal.ofReal l * posNorm (1 / 10) z l g' ≤ ENNReal.ofReal (C * δ * A) ∧
        ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ κ p x - σ • p x) ≤
          ENNReal.ofReal (C * δ * A) ∧
        ∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪flux ρ κ p x, ∇ φ x⟫ =
          (∫ x in openSquare z l, (q x * φ x - ⟪g x, ∇ φ x⟫)) -
            ∫ x in openSquare z l, ⟪g' x, ∇ φ x⟫ := by
  obtain ⟨C₁, hC₁, hR⟩ := hR
  obtain ⟨C₂, hC₂, hP⟩ := hP (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C, hC, H⟩ := exists_core hD hD0 hN (B := C₁ + C₁ * C₂) (by positivity)
  refine ⟨min 1 C⁻¹, C, by positivity, min_le_left _ _, hC, ?_⟩
  intro η b ρ k e σ r δ z l h hδ g q A hg hq hA hsrc u p hu hsol
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hCδ : C * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have he := h.memLp_residual
  have hc := h.gauge.isCoeff
  have hex := excess_square h
  have hNtop := funNorm_ne_top hl (1 / 10) hu.toIsH1
  set N := (funNorm (1 / 10) z l u p).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNe : funNorm (1 / 10) z l u p = ENNReal.ofReal N := (ENNReal.ofReal_toReal hNtop).symm
  obtain ⟨r1, r2⟩ := hR e z l (δ / l) hl (by positivity) (holderNorm_residual h)
  have hlδ : l * (δ / l) = δ := by field_simp
  rw [hlδ] at r1 r2
  -- both equations have the form of `exists_core`
  obtain ⟨κ, F, w, hκ, hκe, hF, hw, hL, heq⟩ : ∃ (κ : Plane → ℝ) (F : Plane → Plane)
      (w : Plane → ℝ), IsCoeff (openSquare z l) ρ κ ∧ excess z l ρ κ σ ≤ ENNReal.ofReal δ ∧
      MemLp F 2 (volume.restrict (openSquare z l)) ∧
      MemLp w 2 (volume.restrict (openSquare z l)) ∧
      (∀ φ r, IsH10 (openSquare z l) φ r → ∫ x in openSquare z l, (⟪F x, r x⟫ + w x * φ x) ≤
        (C₁ + C₁ * C₂) * δ * N * (funNorm (1 / 10) z l φ r).toReal) ∧
      (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪flux ρ κ p x, ∇ φ x⟫ =
        (∫ x in openSquare z l, (q x * φ x - ⟪g x, ∇ φ x⟫)) -
          ∫ x in openSquare z l, (⟪F x, ∇ φ x⟫ + w x * φ x)) := by
    have hqg : ∀ φ, IsTest (openSquare z l) φ → Integrable (fun x => q x * φ x - ⟪g x, ∇ φ x⟫)
        (volume.restrict (openSquare z l)) := fun φ hφ =>
      (integrable_mul_test hq hφ).sub (integrable_inner_test hg hφ)
    have b1 : 0 ≤ C₁ * δ * N := by positivity
    have b2 : 0 ≤ C₁ * C₂ * δ * N := by positivity
    rcases hsol with hsol | hsol
    · have hw : MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) := by
        refine (hu.gradMemLp.norm.smul (r := 2) he.norm).mono
          (he.aestronglyMeasurable.inner hu.gradMemLp.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        simpa [norm_smul, mul_comm] using norm_inner_le_norm (𝕜 := ℝ) (e x) (p x)
      refine ⟨k, 0, _, hc, hex, MemLp.zero, hw, fun φ r hφ => ?_, fun φ hφ => ?_⟩
      · have h1 : sourceNorm (1 / 10) z l (source z l 0 fun x => ⟪e x, p x⟫) ≤
            ENNReal.ofReal (C₁ * δ * N) := by
          refine (r2 p hu.gradMemLp).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc,
            ENNReal.ofReal_mul (p := C₁ * δ) (by positivity), ← hNe]
          gcongr
          exact le_add_self
        have h2 := source_le hl b1 h1 hφ
        have h3 : (0 : ℝ) ≤ (funNorm (1 / 10) z l φ r).toReal := ENNReal.toReal_nonneg
        have h4 := mul_nonneg b2 h3
        simp only [Pi.zero_apply, inner_zero_left, sub_zero, zero_add] at h2 ⊢
        linarith
      · rw [hsol φ hφ, ← integral_sub (hqg φ hφ) (by simpa using integrable_mul_test hw hφ)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.zero_apply, inner_zero_left]
        ring
    · have hF := memLp_smul_residual he hu.memLp
      refine ⟨-k, _, 0, hc.neg, by rwa [Coarse.excess_neg], hF, MemLp.zero, fun φ r hφ => ?_,
        fun φ hφ => ?_⟩
      · have h1 : divNorm (1 / 10) z l (fun x => u x • e x) ≤
            ENNReal.ofReal (C₁ * C₂ * δ * N) := by
          refine (r1 u hu.memLp).trans ?_
          calc _ ≤ ENNReal.ofReal (C₁ * δ) * (ENNReal.ofReal C₂ * funNorm (1 / 10) z l u p) := by
                gcongr
                exact (hP z l hl u p hu.toIsH1).1
            _ = _ := by
                rw [hNe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have h2 := le_of_divNorm_le hl b2 h1 hφ
        have h3 : (0 : ℝ) ≤ (funNorm (1 / 10) z l φ r).toReal := ENNReal.toReal_nonneg
        have h4 := mul_nonneg b1 h3
        simp only [Pi.zero_apply, zero_mul, add_zero]
        linarith
      · rw [hsol φ hφ, ← integral_sub (hqg φ hφ) (by simpa using integrable_inner_test hF hφ)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.zero_apply, inner_add_left]
        ring
  obtain ⟨h1, g', hg', hgn, hge, hfl⟩ := H z l σ δ A ρ κ g F p q w u hl hκ h.sigma_mem hδ0 hδ1 hCδ
    hA hκe hg hq hF hw hsrc hu hL heq
  refine ⟨h1, κ, g', hκ, hg', hgn, hfl, fun φ hφ => ?_⟩
  rw [heq φ hφ, hge φ _ hφ.isH10]

end GoodPot

open GoodPot Norms

/-- Lemma 8.5 for `U = □` with zero boundary values, §8.2. -/
theorem Good.DirichletSquare.proof_of (hR : Good.ResidualNorms.Stmt) :
    Good.DirichletSquare.Stmt := by
  obtain ⟨δ₀, C, hδ₀, -, hC, H⟩ := exists_square_bounds TK.Dual.proof TK.DualZero.proof
    TK.NormsSource.proof hR TK.FunToPos.proof
  obtain ⟨C', hC', H'⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨δ₀, 2 * C' * C, hδ₀, by positivity, ?_⟩
  intro η b ρ k e σ r δ z l h hδ g q A hg hq hA hsrc u v p p' hu hsol hv hvs
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  obtain ⟨-, κ, g', hκ, hg', hgn, hfl, heq⟩ :=
    H η b ρ k e σ r δ z l h hδ g q A hg hq hA hsrc u p hu hsol
  have hG1 : MemLp (fun x => flux ρ κ p x - σ • p x) 2 (volume.restrict (openSquare z l)) :=
    (hκ.memLp_flux hu.gradMemLp).sub (hu.gradMemLp.const_smul σ)
  have hw : IsH10 (openSquare z l) (fun x => u x - v x) (fun x => p x - p' x) :=
    IsH10.sub hu hv
  have key := H' z l σ 0 hl h.sigma_mem le_rfl (fun x => (flux ρ κ p x - σ • p x) + g' x)
    (fun _ => 0) _ _ (hG1.add hg') MemLp.zero hw (fun φ hφ => ?_)
  · refine key.trans ?_
    rw [negNorm_zero, mul_zero, add_zero]
    calc _ ≤ ENNReal.ofReal (C' * l) * (negNorm (1 / 10) z l (fun x => flux ρ κ p x - σ • p x) +
          posNorm (1 / 10) z l g') := by
          gcongr
          exact (negNorm_add_le _ hG1 hg').trans (by gcongr; exact negNorm_le_posNorm hl _ _ hg')
      _ = ENNReal.ofReal C' * (ENNReal.ofReal l * negNorm (1 / 10) z l
            (fun x => flux ρ κ p x - σ • p x) + ENNReal.ofReal l * posNorm (1 / 10) z l g') := by
          rw [ENNReal.ofReal_mul hC'.le, mul_assoc, mul_add]
      _ ≤ ENNReal.ofReal C' * (ENNReal.ofReal (C * δ * A) + ENNReal.ofReal (C * δ * A)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hC'.le]
          congr 1; ring
  · have i1 := integrable_inner_test (hκ.memLp_flux hu.gradMemLp) hφ
    have i2 := integrable_inner_test hu.gradMemLp hφ
    have i3 := integrable_inner_test hv.gradMemLp hφ
    have i4 := integrable_inner_test hg' hφ
    have h1 := heq φ hφ
    have h2 := hvs φ hφ
    have e1 : ∀ s : Plane → Plane, ∀ x, flux (fun _ => σ) 0 s x = σ • s x := fun s x => by
      simp [flux]
    simp only [e1, real_inner_smul_left, inner_sub_left, inner_add_left, zero_mul, sub_zero,
      zero_sub] at h2 ⊢
    rw [integral_const_mul] at h2
    have i5 : Integrable (fun x => ⟪flux ρ κ p x, ∇ φ x⟫ - σ * ⟪p x, ∇ φ x⟫)
        (volume.restrict (openSquare z l)) := i1.sub (i2.const_mul σ)
    rw [integral_const_mul, integral_sub i2 i3, integral_neg, integral_add i5 i4,
      integral_sub i1 (i2.const_mul σ), integral_const_mul, h1, ← h2]
    ring

end PlanarDrift
