module

public import PlanarDrift.Proofs.Elliptic.Harmonic.Tools
public import PlanarDrift.Proofs.Elliptic.Norms.Source

/-! Step 1 of Proposition 6.9, §6.5, in one square `W`: the solution `f̄` with
the boundary values of `f`, and the bounds from those of `f`, of `(𝐚-σ)∇f` and of `g`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.HarmonicSq

open Norms

variable {z : Plane} {l σ c₁ c₂ c₃ : ℝ} {ρ k f h : Plane → ℝ} {e g p : Plane → Plane}

/-- A bounded functional on `H¹₀`, with absolute values. -/
lemma abs_le_of_sourceNorm (hl : 0 < l) {s Y : ℝ} (hY : 0 ≤ Y)
    {L : (Plane → ℝ) → (Plane → Plane) → ℝ}
    (hL : ∀ (c : ℝ) φ r, L (c • φ) (c • r) = c * L φ r)
    (h : sourceNorm s z l L ≤ ENNReal.ofReal Y) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) (h1 : funNorm s z l φ r ≤ 1) : |L φ r| ≤ Y := by
  have key : ∀ c : ℝ, |c| = 1 → c * L φ r ≤ Y := fun c hc => by
    rw [← hL]
    refine (le_of_sourceNorm_le hl hY hL h (hφ.const_smul c)).trans ?_
    have h2 : funNorm s z l (c • φ) (c • r) ≤ 1 := by
      refine (funNorm_const_mul_le hl s c φ r).trans ?_
      rw [Real.enorm_eq_ofReal_abs, hc, ENNReal.ofReal_one, one_mul]
      exact h1
    exact mul_le_of_le_one_right hY (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2))
  refine abs_le.2 ⟨?_, ?_⟩
  · have := key (-1) (by simp)
    linarith
  · simpa using key 1 (by simp)

lemma memLp_smulField {K : ℝ} (he : AEStronglyMeasurable e (volume.restrict (openSquare z l)))
    (hK : ∀ᵐ x ∂volume.restrict (openSquare z l), ‖e x‖ ≤ K)
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => f x • e x) 2 (volume.restrict (openSquare z l)) :=
  hf.of_le_mul (c := K) (hf.aestronglyMeasurable.smul he) (hK.mono fun x hx => by
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma memLp_innerField {K : ℝ} (he : AEStronglyMeasurable e (volume.restrict (openSquare z l)))
    (hK : ∀ᵐ x ∂volume.restrict (openSquare z l), ‖e x‖ ≤ K)
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) :=
  hp.of_le_mul (c := K) (he.inner hp.aestronglyMeasurable) (hK.mono fun _ hx =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

lemma flux_const (σ : ℝ) (p : Plane → Plane) (x : Plane) :
    flux (fun _ => σ) 0 p x = σ • p x := by simp [flux]

/-- The solution `f̄` of §6.5 with the boundary values of `f`. -/
theorem exists_boundary (hσ : 0 < σ) (h3 : c₃ ≤ 0) (hf : IsH1 (openSquare z l) f p) :
    ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z l) ∧
      (∀ x ∈ openSquare z l, -(σ * Δ h x) = c₃ * h x) ∧ IsH1 (openSquare z l) h (∇ h) ∧
      IsH10 (openSquare z l) (fun x => f x - h x) (fun x => p x - ∇ h x) := by
  have hU := isOpen_openSquare z l
  obtain ⟨u, q, hu, hu0, hs, -⟩ := Bg.Dirichlet.proof (openSquare z l) (fun _ => σ) 0 (-c₃) hU
    (Spaces.isBounded_openSquare z l) (NormsPf.isCoeff_const hσ _) (by linarith) f p hf 0 0
    MemLp.zero MemLp.zero
  obtain ⟨h, h1, h2, h4, h5, h6⟩ := exists_classical hU hσ hu fun φ hφ => by
    have := hs φ hφ
    simp only [flux_const, real_inner_smul_left, integral_const_mul, Pi.zero_apply, inner_zero_left,
      zero_sub, sub_zero, neg_mul, neg_neg, mul_assoc] at this
    exact this
  refine ⟨h, h1, h2, h6, (hu0.neg).congr_ae ?_ ?_⟩
  · filter_upwards [h4] with x hx
    simp [hx]
  · filter_upwards [h5] with x hx
    simp [hx]

/-- The equation of `f - f̄`, §6.5. -/
theorem weakSol_difference (hc : IsCoeff (openSquare z l) ρ k)
    (hE : MemLp (fun x => (c₁ * f x) • e x + g x) 2 (volume.restrict (openSquare z l)))
    (hq : MemLp (fun x => c₂ * ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)))
    (hf : IsH1 (openSquare z l) f p) (hh : IsH1 (openSquare z l) h (∇ h))
    (hs : ∀ φ, IsTest (openSquare z l) φ → σ * ∫ x in openSquare z l, ⟪∇ h x, ∇ φ x⟫ =
      c₃ * ∫ x in openSquare z l, h x * φ x)
    (hsol : IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p) :
    IsWeakSol (openSquare z l) (fun _ => σ) 0
      (fun x => ((c₁ * f x) • e x + g x) + (flux ρ k p x - σ • p x))
      (fun x => c₂ * ⟪e x, p x⟫ - -c₃ * (f x - h x)) (fun x => p x - ∇ h x) := by
  intro φ hφ
  have m1 := hφ.memLp_gradient 2 (volume.restrict (openSquare z l))
  have m2 := hφ.memLp 2 (volume.restrict (openSquare z l))
  have hF := hc.memLp_flux hf.gradMemLp
  have i1 := integrable_inner hF m1
  have i2 := integrable_inner hf.gradMemLp m1
  have i3 := integrable_inner hh.gradMemLp m1
  have i4 : Integrable (fun x => (c₂ * ⟪e x, p x⟫) * φ x) (volume.restrict (openSquare z l)) :=
    hq.integrable_mul m2
  have i5 : Integrable (fun x => f x * φ x) (volume.restrict (openSquare z l)) :=
    hf.memLp.integrable_mul m2
  have i6 : Integrable (fun x => h x * φ x) (volume.restrict (openSquare z l)) :=
    hh.memLp.integrable_mul m2
  have i7 := integrable_inner hE m1
  have e1 : ∫ x in openSquare z l, ⟪flux ρ k p x, ∇ φ x⟫ =
      (∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) +
        c₃ * (∫ x in openSquare z l, f x * φ x) -
        ∫ x in openSquare z l, ⟪(c₁ * f x) • e x + g x, ∇ φ x⟫ := by
    rw [hsol φ hφ, ← integral_const_mul, ← integral_add i4 (i5.const_mul c₃)]
    rw [← integral_sub (by exact i4.add (i5.const_mul c₃)) i7]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; ring
  have e2 : ∫ x in openSquare z l, ⟪flux (fun _ => σ) 0 (fun x => p x - ∇ h x) x, ∇ φ x⟫ =
      σ * (∫ x in openSquare z l, ⟪p x, ∇ φ x⟫) -
        σ * ∫ x in openSquare z l, ⟪∇ h x, ∇ φ x⟫ := by
    simp only [flux_const, real_inner_smul_left, inner_sub_left, integral_const_mul]
    rw [integral_sub i2 i3, mul_sub]
  have e3 : ∫ x in openSquare z l, ((c₂ * ⟪e x, p x⟫ - -c₃ * (f x - h x)) * φ x -
      ⟪((c₁ * f x) • e x + g x) + (flux ρ k p x - σ • p x), ∇ φ x⟫) =
      ((∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) +
        c₃ * ((∫ x in openSquare z l, f x * φ x) - ∫ x in openSquare z l, h x * φ x)) -
      ((∫ x in openSquare z l, ⟪(c₁ * f x) • e x + g x, ∇ φ x⟫) +
        ((∫ x in openSquare z l, ⟪flux ρ k p x, ∇ φ x⟫) -
          σ * ∫ x in openSquare z l, ⟪p x, ∇ φ x⟫)) := by
    rw [← integral_sub i5 i6, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i4 (by exact (i5.sub i6).const_mul c₃), ← integral_sub i1 (i2.const_mul σ),
      ← integral_add i7 (by exact i1.sub (i2.const_mul σ)),
      ← integral_sub (by exact i4.add ((i5.sub i6).const_mul c₃))
        (by exact i7.add (i1.sub (i2.const_mul σ)))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  rw [e2, e3, e1, hs φ hφ]
  ring

/-- The functional `-∇·(𝐚∇f) - c₃ f̄` of §6.5, by its parts. -/
theorem functional_eq (hc : IsCoeff (openSquare z l) ρ k)
    (hE : MemLp (fun x => (c₁ * f x) • e x) 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l)))
    (hq : MemLp (fun x => c₂ * ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)))
    (hf : IsH1 (openSquare z l) f p) (hh : MemLp h 2 (volume.restrict (openSquare z l)))
    (hsol : IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p) {φ : Plane → ℝ}
    {r : Plane → Plane} (hφ : IsH10 (openSquare z l) φ r) :
    ∫ x in openSquare z l, (⟪flux ρ k p x, r x⟫ - c₃ * h x * φ x) =
      (∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫ + c₃ * (f x - h x)) * φ x) -
      (∫ x in openSquare z l, ⟪(c₁ * f x) • e x, r x⟫) - ∫ x in openSquare z l, ⟪g x, r x⟫ := by
  have hw := Bg.WeakSolH10.proof _ ρ k _ p _ (isOpen_openSquare z l) hc (hE.add hg)
    (hq.add (hf.memLp.const_mul c₃)) hf.gradMemLp hsol φ r hφ
  have i1 := integrable_inner (hc.memLp_flux hf.gradMemLp) hφ.gradMemLp
  have i2 := integrable_inner hE hφ.gradMemLp
  have i3 := integrable_inner hg hφ.gradMemLp
  have i4 : Integrable (fun x => (c₂ * ⟪e x, p x⟫ + c₃ * (f x - h x)) * φ x)
      (volume.restrict (openSquare z l)) :=
    (hq.add ((hf.memLp.sub hh).const_mul c₃)).integrable_mul hφ.memLp
  have i5 : Integrable (fun x => c₃ * h x * φ x) (volume.restrict (openSquare z l)) :=
    (hh.const_mul c₃).integrable_mul hφ.memLp
  rw [integral_sub i1 i5, hw, ← integral_sub i4 i2, ← integral_sub (by exact i4.sub i2) i3,
    sub_eq_iff_eq_add, ← integral_add (by exact (i4.sub i2).sub i3) i5]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, inner_add_left]
  ring

/-- Step 1 in one square: all numbers are in units of the side. -/
theorem exists_weak_core : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ δ M ν : ℝ) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (c₁ c₂ c₃ : ℝ) (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane),
    0 < l → IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ δ → 0 ≤ M → 0 ≤ ν →
    δ * M ≤ ν → ENNReal.ofReal l * holderNorm (1 / 8) z l e ≤ ENNReal.ofReal δ →
    |c₁| ≤ 10 → |c₂| ≤ 10 → c₃ ≤ 0 → |c₃| * l ^ 2 ≤ 90 → IsH1 (openSquare z l) f p →
    IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p →
    funNorm (1 / 10) z l f p ≤ ENNReal.ofReal M →
    ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x) ≤
      ENNReal.ofReal ν →
    ENNReal.ofReal l * posNorm (1 / 10) z l g ≤ ENNReal.ofReal ν →
    ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z l) ∧
      (∀ x ∈ openSquare z l, -(σ * Δ h x) = c₃ * h x) ∧ IsH1 (openSquare z l) h (∇ h) ∧
      IsH10 (openSquare z l) (fun x => f x - h x) (fun x => p x - ∇ h x) ∧
      funNorm (1 / 10) z l (fun x => f x - h x) (fun x => p x - ∇ h x) +
        ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • ∇ h x) ≤
          ENNReal.ofReal (C * ν) ∧
      sourceNorm (1 / 10) z l (fun φ r => ∫ x in openSquare z l,
        (⟪flux ρ k p x, r x⟫ - c₃ * h x * φ x)) ≤ ENNReal.ofReal (C * ν) := by
  obtain ⟨Cp, hCp, hP⟩ := exists_products
  obtain ⟨Cf, hCf, hF⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨Cd, hCd, hD⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨Cs, hCs, hS⟩ := TK.SourceBounds.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set a₁ := 10 * (Cp * Cf) with ha₁
  set a₂ := 10 * Cp with ha₂
  set a₃ := Cd * (a₁ + 2 + a₂) with ha₃
  have h1 : 0 < a₁ := by positivity
  have h2 : 0 < a₂ := by positivity
  have h3 : 0 < a₃ := by positivity
  refine ⟨(1 + 3 * a₃) + (Cs * (a₂ + 90 * a₃) + a₁ + 1), by positivity, ?_⟩
  intro z l σ δ M ν ρ k e c₁ c₂ c₃ g f p hl hc hσ hδ hM hν hδM he hc1 hc2 hc3 hc3' hf hsol hfM
    hFν hgν
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK : 0 ≤ δ / l := by positivity
  have he' : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal (δ / l) := by
    rw [ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (by simp [hl]) (by simp), mul_comm]
    exact he
  obtain ⟨hem, heb⟩ := holder_regular hl hK he'
  obtain ⟨hP1, hP2⟩ := hP z l (δ / l) e hl he'
  have hg : MemLp g 2 (volume.restrict (openSquare z l)) :=
    NormsGrid.memLp_of_posNorm_ne_top hl (ne_top_of_mul_le hl hgν)
  have hE : MemLp (fun x => (c₁ * f x) • e x) 2 (volume.restrict (openSquare z l)) :=
    memLp_smulField hem heb (hf.memLp.const_mul c₁)
  have hq : MemLp (fun x => c₂ * ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) :=
    (memLp_innerField hem heb hf.gradMemLp).const_mul c₂
  obtain ⟨h, hh, heq, hH, h0⟩ := exists_boundary hσ0 hc3 hf
  have hweak := weakSol_difference (σ := σ) hc (hE.add hg) hq hf hH
    (fun φ hφ => weak_of_classical (isOpen_openSquare z l) hh heq hH.gradMemLp hφ) hsol
  have hR : MemLp (fun x => flux ρ k p x - σ • p x) 2 (volume.restrict (openSquare z l)) :=
    (hc.memLp_flux hf.gradMemLp).sub (hf.gradMemLp.const_smul σ)
  -- the products with `𝐞`
  have b1 : ENNReal.ofReal l * posNorm (1 / 10) z l (fun x => (c₁ * f x) • e x) ≤
      ENNReal.ofReal (a₁ * ν) := by
    have e0 : (fun x => (c₁ * f x) • e x) = fun x => c₁ • (f x • e x) := by
      funext x; rw [mul_smul]
    rw [e0, posNorm_const_smul, Real.enorm_eq_ofReal_abs]
    calc _ ≤ ENNReal.ofReal l * (ENNReal.ofReal 10 * (ENNReal.ofReal (Cp * (δ / l)) *
          (ENNReal.ofReal Cf * ENNReal.ofReal M))) := by
          gcongr
          exact (hP1 f).trans (mul_le_mul_right (((hF z l hl f p hf).1).trans
            (mul_le_mul_right hfM _)) _)
      _ = ENNReal.ofReal (a₁ * (δ * M)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hl.le]
          congr 1; rw [ha₁]; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  have b2 : ENNReal.ofReal (l ^ 2) * negNorm (1 / 10) z l (fun x => c₂ * ⟪e x, p x⟫) ≤
      ENNReal.ofReal (a₂ * ν) := by
    calc _ ≤ ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal 10 * (ENNReal.ofReal (Cp * (δ / l)) *
          negNorm (1 / 10) z l p)) := by
          gcongr
          refine (negNorm_const_smul_le hl _ c₂ fun x => ⟪e x, p x⟫).trans ?_
          rw [Real.enorm_eq_ofReal_abs]
          gcongr
          exact hP2 p
      _ = ENNReal.ofReal (a₂ * δ) * (ENNReal.ofReal l * negNorm (1 / 10) z l p) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [ha₂]; field_simp
      _ ≤ ENNReal.ofReal (a₂ * δ) * ENNReal.ofReal M := by
          gcongr; exact le_add_self.trans hfM
      _ = ENNReal.ofReal (a₂ * (δ * M)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  -- the difference
  have b3 : funNorm (1 / 10) z l (fun x => f x - h x) (fun x => p x - ∇ h x) ≤
      ENNReal.ofReal (a₃ * ν) := by
    refine (hD z l σ (-c₃) hl hσ (by linarith) _ _ _ _ ((hE.add hg).add hR) hq h0 hweak).trans ?_
    have n1 := negNorm_add_le (z := z) (l := l) (1 / 10) (hE.add hg) hR
    have n2 := negNorm_add_le (z := z) (l := l) (1 / 10) hE hg
    have n3 := negNorm_le_posNorm hl (1 / 10) (1 / 10) hE
    have n4 := negNorm_le_posNorm hl (1 / 10) (1 / 10) hg
    simp only [Pi.add_apply] at n1 ⊢
    rw [ENNReal.ofReal_mul hCd.le, ENNReal.ofReal_mul hCd.le, mul_assoc, mul_assoc, ← mul_add,
      ha₃, mul_assoc Cd, ENNReal.ofReal_mul hCd.le]
    refine mul_le_mul_right ?_ _
    calc _ ≤ ENNReal.ofReal l * ((posNorm (1 / 10) z l (fun x => (c₁ * f x) • e x) +
          posNorm (1 / 10) z l g) + negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x)) +
          ENNReal.ofReal (a₂ * ν) := by
          refine add_le_add (mul_le_mul_right (n1.trans (add_le_add (n2.trans
            (add_le_add n3 n4)) le_rfl)) _) b2
      _ ≤ ((ENNReal.ofReal (a₁ * ν) + ENNReal.ofReal ν) + ENNReal.ofReal ν) +
          ENNReal.ofReal (a₂ * ν) := by
          rw [mul_add, mul_add]
          exact add_le_add (add_le_add (add_le_add b1 hgν) hFν) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) hν, ← ENNReal.ofReal_add (by positivity) hν,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have h2a : 0 ≤ Cs * (a₂ + 90 * a₃) := by positivity
  refine ⟨h, hh, heq, hH, h0, ?_, ?_⟩
  · have e0 : (fun x => flux ρ k p x - σ • ∇ h x) =
        fun x => (flux ρ k p x - σ • p x) + σ • (p x - ∇ h x) := by
      funext x; rw [smul_sub]; abel
    have n1 := negNorm_add_le (z := z) (l := l) (1 / 10) hR (h0.gradMemLp.const_smul σ)
    have n2 := negNorm_const_smul_le (z := z) hl (1 / 10) σ (fun x => p x - ∇ h x)
    have hσe : ‖σ‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [Real.enorm_eq_ofReal hσ0.le]; exact ENNReal.ofReal_le_ofReal hσ.2
    rw [e0]
    calc _ ≤ ENNReal.ofReal (a₃ * ν) + (ENNReal.ofReal ν +
          ENNReal.ofReal 2 * ENNReal.ofReal (a₃ * ν)) := by
          refine add_le_add b3 ((mul_le_mul_right n1 _).trans ?_)
          rw [mul_add]
          refine add_le_add hFν ((mul_le_mul_right n2 _).trans ?_)
          rw [mul_left_comm]
          exact mul_le_mul' hσe (le_add_self.trans b3)
      _ = ENNReal.ofReal ((1 + 3 * a₃) * ν) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hν (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hν)
          linarith
  · -- the functional
    have hQ : MemLp (fun x => c₂ * ⟪e x, p x⟫ + c₃ * (f x - h x)) 2
        (volume.restrict (openSquare z l)) := hq.add (h0.memLp.const_mul c₃)
    have s1 : sourceNorm (1 / 10) z l (fun φ _ => ∫ x in openSquare z l,
        (c₂ * ⟪e x, p x⟫ + c₃ * (f x - h x)) * φ x) ≤
        ENNReal.ofReal (Cs * (a₂ + 90 * a₃) * ν) := by
      refine ((hS z l hl).2 _ hQ).trans ?_
      have n1 := negNorm_add_le (z := z) (l := l) (1 / 10) hq (h0.memLp.const_mul c₃)
      have n2 := negNorm_const_smul_le (z := z) hl (1 / 10) c₃ (fun x => f x - h x)
      have n3 := (negNorm_le_avgNorm hl (1 / 10) h0.memLp).trans (le_self_add.trans b3)
      rw [ENNReal.ofReal_mul hCs.le, mul_assoc, mul_assoc Cs, ENNReal.ofReal_mul hCs.le]
      refine mul_le_mul_right ((mul_le_mul_right n1 _).trans ?_) _
      rw [mul_add, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add b2 ((mul_le_mul_right n2 _).trans ?_)
      rw [Real.enorm_eq_ofReal_abs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (?_ : _ ≤ (90 : ℝ))) n3).trans (le_of_eq ?_)
      · linarith
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    have s2 := ((hS z l hl).1 _ hE).trans b1
    have s3 := ((hS z l hl).1 _ hg).trans hgν
    refine iSup₂_le fun φ r => iSup₂_le fun hφ hn => ENNReal.ofReal_le_ofReal ?_
    have t1 := abs_le_of_sourceNorm hl (by positivity) (L := fun φ _ => ∫ x in openSquare z l,
      (c₂ * ⟪e x, p x⟫ + c₃ * (f x - h x)) * φ x) (fun c φ r => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]) s1 hφ hn
    have t2 := abs_le_of_sourceNorm hl (by positivity)
      (L := fun _ r => ∫ x in openSquare z l, ⟪(c₁ * f x) • e x, r x⟫) (fun c φ r => by
        simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]) s2 hφ hn
    have t3 := abs_le_of_sourceNorm hl hν
      (L := fun _ r => ∫ x in openSquare z l, ⟪g x, r x⟫) (fun c φ r => by
        simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]) s3 hφ hn
    refine (functional_eq hc hE hg hq hf hH.memLp hsol hφ).trans_le ?_
    have t1' := (abs_le.1 t1).2
    have t2' := (abs_le.1 t2).1
    have t3' := (abs_le.1 t3).1
    have : 0 ≤ (1 + 3 * a₃) * ν := by positivity
    nlinarith

end PlanarDrift.HarmonicSq
