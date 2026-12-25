module

public import PlanarDrift.Proofs.Good.Squares.Density
public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Proofs.Closing.Elliptic1
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Good.WhitneyLocal` (`u.s8.whitney.local`, §8.2): the bounds (8.4) in one
square, from Proposition 6.4, (8.3) and l.EX.good. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace WDir

variable {y : Plane} {l : ℝ}

/-- A square in the unit square has a side at most one. -/
lemma side_le_one (hl : 0 < l) (h : openSquare y l ⊆ openSquare 0 1) : l ≤ 1 := by
  have h1 := measureReal_mono (μ := volume) h (Spaces.volume_openSquare_ne_top _ _)
  rw [Hoelder.volume_real_openSquare _ hl.le, Hoelder.volume_real_openSquare _ zero_le_one] at h1
  exact (pow_le_pow_iff_left₀ hl.le zero_le_one two_ne_zero).1 h1

/-- The residual in a gauged square of side one. -/
lemma holderNorm_le {η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ} {e : Plane → Plane} {σ r δ : ℝ}
    (h : IsGaugedSquare η b ρ k e σ r δ 0 1) :
    holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal δ := by
  refine le_trans ?_ h.residual
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  linarith only [sq_nonneg (r / 1)]

lemma sourceNorm_add_le {s : ℝ} {L L₁ L₂ : (Plane → ℝ) → (Plane → Plane) → ℝ}
    (h : ∀ φ r, IsH10 (openSquare y l) φ r → L φ r = L₁ φ r + L₂ φ r) :
    sourceNorm s y l L ≤ sourceNorm s y l L₁ + sourceNorm s y l L₂ := by
  refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun hn => ?_
  rw [h φ r hφ]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup_of_le φ (le_iSup_of_le r (le_iSup_of_le hφ (le_iSup_of_le hn le_rfl))))
    (le_iSup_of_le φ (le_iSup_of_le r (le_iSup_of_le hφ (le_iSup_of_le hn le_rfl)))))

/-- The absorption, as an inequality for real numbers; `a` is `ℓ^{-1/96}`. -/
lemma absorb {C C₁ C₂ C₃ δ l a M X Z Y : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ2 : 4 * C * C₃ * δ ≤ 1) (hl : 0 < l)
    (ha : 1 ≤ a) (hla : l * a ^ 2 ≤ 1) (hM : 0 ≤ M) (hX : 0 ≤ X) (hZM : Z ≤ M)
    (hY : Y = (C₁ + C₂) * M + C₃ * δ * l * X)
    (h : X ≤ C * ((1 + δ * a) * (Z + δ * a * Y))) :
    Y ≤ (C₁ + C₂ + C₃ * (4 * C * (1 + C₁ + C₂))) * M := by
  have ha0 : 0 < a := by linarith only [ha]
  have hδa : 0 < δ * a := mul_pos hδ ha0
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have h1 : 1 + δ * a ≤ 2 * a := by linarith only [ha, mul_le_of_le_one_left ha0.le hδ1]
  have h2 : (1 + δ * a) * (δ * a) ≤ 2 * δ * a ^ 2 := by
    calc _ ≤ 2 * a * (δ * a) := mul_le_mul_of_nonneg_right h1 hδa.le
      _ = _ := by ring
  have haa : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
  have h3 : X ≤ 2 * C * a ^ 2 * M + 2 * C * δ * a ^ 2 * Y := by
    calc X ≤ C * ((1 + δ * a) * (Z + δ * a * Y)) := h
      _ ≤ C * ((1 + δ * a) * (M + δ * a * Y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hZM le_rfl)
            (by linarith only [hδa])) hC.le
      _ = C * ((1 + δ * a) * M + (1 + δ * a) * (δ * a) * Y) := by ring
      _ ≤ C * (2 * a ^ 2 * M + 2 * δ * a ^ 2 * Y) := by
          have : (1 + δ * a) ≤ 2 * a ^ 2 := by linarith only [h1, haa]
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right this hM)
            (mul_le_mul_of_nonneg_right h2 hY0)) hC.le
      _ = _ := by ring
  have h4 : 2 * C * δ * a ^ 2 * Y ≤ 2 * C * a ^ 2 * (C₁ + C₂) * M + X / 2 := by
    have e : 2 * C * δ * a ^ 2 * Y = δ * (2 * C * a ^ 2 * (C₁ + C₂) * M) +
        (2 * C * C₃ * δ) * δ * (l * a ^ 2) * X := by rw [hY]; ring
    rw [e]
    refine add_le_add (mul_le_of_le_one_left (by positivity) hδ1) ?_
    have h : 2 * C * C₃ * δ ≤ 1 / 2 := by linarith only [hδ2]
    calc (2 * C * C₃ * δ) * δ * (l * a ^ 2) * X ≤ (1 / 2) * 1 * 1 * X :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h hδ1 hδ.le (by norm_num)) hla
            (mul_nonneg hl.le (sq_nonneg a)) (by norm_num)) hX
      _ = _ := by ring
  have h5 : l * X ≤ 4 * C * (1 + C₁ + C₂) * M := by
    have : X ≤ (4 * C * (1 + C₁ + C₂) * M) * a ^ 2 := by linarith only [h3, h4]
    calc l * X ≤ l * ((4 * C * (1 + C₁ + C₂) * M) * a ^ 2) := mul_le_mul_of_nonneg_left this hl.le
      _ = (4 * C * (1 + C₁ + C₂) * M) * (l * a ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hla
  calc Y = (C₁ + C₂) * M + C₃ * (δ * (l * X)) := by rw [hY]; ring
    _ ≤ (C₁ + C₂) * M + C₃ * (1 * (4 * C * (1 + C₁ + C₂) * M)) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul hδ1 h5 (mul_nonneg hl.le hX) zero_le_one) hC₃.le)
    _ = _ := by ring

/-- The bound `Y` of the right side `ρf - 𝐞·∇u` in the square, before the absorption. -/
lemma exists_source (hR : Good.ResidualNorms.Stmt) (hN : Good.DensityNorm.Stmt) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ 1 →
      ∀ (y : Plane) (l : ℝ), 0 < l → openSquare y l ⊆ openSquare 0 1 →
      ∀ (u f : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare y l) u p →
      IsH1 (openSquare y l) f q → IsGaugedSol (openSquare y l) ρ k e 0 (fun x => ρ x * f x) p →
      divNorm (1 / 10) y l (flux ρ k p) ≤
        ENNReal.ofReal ((C₁ + C₂) * (√(∫ x in openSquare y l, f x ^ 2) +
          l * √(∫ x in openSquare y l, ‖q x‖ ^ 2)) +
          C₃ * δ * l * (ENNReal.ofReal l * negNorm (1 / 10) y l p).toReal) := by
  obtain ⟨C₁, hC₁, hN⟩ := hN
  obtain ⟨C₃, hC₃, hR⟩ := hR
  obtain ⟨C₂, hC₂, hS⟩ := TK.SourceBounds.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃,
    fun η b ρ k e σ r δ hg hδ1 y l hl hsub u f p q hu hf hsol => ?_⟩
  have hδ := hg.delta_pos
  have hl1 := side_le_one hl hsub
  have hc := hg.gauge.isCoeff.mono hsub
  have hhol : holderNorm (1 / 8) y l e ≤ ENNReal.ofReal δ :=
    (holderNorm_mono (by norm_num) hl.le hl1 hsub e).trans (holderNorm_le hg)
  have hb := (Norms.holderNorm_bounds hl hδ.le hhol).1
  have hem : AEStronglyMeasurable e (volume.restrict (openSquare y l)) :=
    (hg.gauge.contDiffOn.continuousOn.mono hsub).aestronglyMeasurable
      (Norms.isOpen_openSquare _ _).measurableSet
  have hp := hu.gradMemLp
  have hρf : MemLp (fun x => ρ x * f x) 2 (volume.restrict (openSquare y l)) := by
    obtain ⟨m, hm, hbd⟩ := hc.bounds
    exact Norms.memLp_mul_of_bound (M := m) hc.aestronglyMeasurable_rho
      (hbd.mono fun x hx => abs_le.2 ⟨by linarith [inv_pos.2 hm], hx.2.1⟩) hf.memLp
  have hep : MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare y l)) :=
    hp.of_le_mul (c := δ) (hem.inner hp.aestronglyMeasurable)
      ((ae_restrict_iff' (Norms.isOpen_openSquare _ _).measurableSet).2 (.of_forall fun x hx =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))))
  have hρf1 : MemLp (fun x => (ρ x - 1) * f x) 2 (volume.restrict (openSquare y l)) :=
    (hρf.sub hf.memLp).ae_eq (.of_forall fun x => by simp [sub_mul])
  have heq : ∀ φ r, IsH10 (openSquare y l) φ r →
      ∫ x in openSquare y l, ⟪flux ρ k p x, r x⟫ =
        source y l 0 (fun x => (ρ x - 1) * f x) φ r +
          ((∫ x in openSquare y l, f x * φ x) +
            source y l 0 (fun x => ⟪e x, (fun x => -p x) x⟫) φ r) := by
    intro φ r hφ
    have h := Bg.WeakSolH10.proof _ ρ k 0 p _ (Norms.isOpen_openSquare _ _) hc MemLp.zero
      (hρf.sub hep) hp hsol φ r hφ
    rw [h]
    simp only [source, Pi.zero_apply, inner_zero_left, sub_zero, inner_neg_right, Pi.sub_apply]
    have i1 := hρf1.integrable_mul hφ.memLp
    have i2 := hf.memLp.integrable_mul hφ.memLp
    have i3 := hep.neg.integrable_mul hφ.memLp
    simp only [Pi.mul_def, Pi.neg_apply] at i1 i2 i3
    have i4 := integral_add i1 (i2.add i3)
    simp only [Pi.add_apply] at i4
    rw [← integral_add i2 i3, ← i4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only []
    ring
  set F := √(∫ x in openSquare y l, f x ^ 2)
  set Q := √(∫ x in openSquare y l, ‖q x‖ ^ 2)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hfa : avgNorm 2 y l f = ENNReal.ofReal (F / l) := by
    simpa only [Real.norm_eq_abs, sq_abs] using Triadic.avgNorm_two_eq y hl hf.memLp
  have hqa : avgNorm 2 y l q = ENNReal.ofReal (Q / l) := Triadic.avgNorm_two_eq y hl hf.gradMemLp
  have s1 : sourceNorm (1 / 10) y l (source y l 0 fun x => (ρ x - 1) * f x) ≤
      ENNReal.ofReal (C₁ * (F + l * Q)) := by
    have hsm := Good.Smaller.proof η b ρ k e σ r δ 0 y 1 l hg ⟨hl, hl1⟩ (by rwa [mul_one])
    rw [mul_one] at hsm
    refine (hN η b ρ k e σ r (δ / l) y l hsm f q hf).trans ?_
    have hfn : funNorm (1 / 10) y l f q ≤ ENNReal.ofReal (F / l + l * (Q / l)) := by
      rw [funNorm, ENNReal.ofReal_add (by positivity) (by positivity), hfa,
        ENNReal.ofReal_mul hl.le, ← hqa]
      gcongr
      exact Norms.negNorm_le_avgNorm hl _ hf.gradMemLp
    refine (mul_le_mul' le_rfl hfn).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : C₁ * (δ / l) * l ^ 2 * (F / l + l * (Q / l)) = δ * (C₁ * (F + l * Q)) := by
      field_simp
    rw [e1]
    exact mul_le_of_le_one_left (by positivity) hδ1
  have s2 : sourceNorm (1 / 10) y l (fun φ _ => ∫ x in openSquare y l, f x * φ x) ≤
      ENNReal.ofReal (C₂ * (F + l * Q)) := by
    refine ((hS y l hl).2 f hf.memLp).trans ?_
    refine (mul_le_mul' le_rfl (Norms.negNorm_le_avgNorm hl _ hf.memLp)).trans ?_
    rw [hfa, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : C₂ * l ^ 2 * (F / l) = l * (C₂ * F) := by field_simp
    rw [e1]
    refine (mul_le_of_le_one_left (by positivity) hl1).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hX : ENNReal.ofReal l * negNorm (1 / 10) y l p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Norms.negNorm_ne_top hl _ hp)
  have s3 : sourceNorm (1 / 10) y l (source y l 0 fun x => ⟪e x, (fun x => -p x) x⟫) ≤
      ENNReal.ofReal (C₃ * δ * l * (ENNReal.ofReal l * negNorm (1 / 10) y l p).toReal) := by
    refine ((hR e y l δ hl hδ.le hhol).2 (fun x => -p x) hp.neg).trans (le_of_eq ?_)
    rw [Norms.negNorm_neg, ENNReal.ofReal_mul (p := C₃ * δ * l) (by positivity),
      ENNReal.ofReal_toReal hX, ← mul_assoc (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  refine (sourceNorm_add_le heq).trans ((add_le_add s1 ((sourceNorm_add_le fun _ _ _ => rfl).trans
    (add_le_add s2 s3))).trans (le_of_eq ?_))
  have h0 : 0 ≤ F + l * Q := add_nonneg hF (mul_nonneg hl.le hQ)
  have h3 : 0 ≤ C₃ * δ * l * (ENNReal.ofReal l * negNorm (1 / 10) y l p).toReal :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₃.le hδ.le) hl.le) ENNReal.toReal_nonneg
  have h2 := mul_nonneg hC₂.le h0
  rw [← ENNReal.ofReal_add h2 h3,
    ← ENNReal.ofReal_add (mul_nonneg hC₁.le h0) (add_nonneg h2 h3)]
  congr 1
  ring

end WDir

open WDir

/-- The bounds (8.4) in one square. -/
theorem Good.WhitneyLocal.proof_of (hR : Good.ResidualNorms.Stmt) (hN : Good.DensityNorm.Stmt) :
    Good.WhitneyLocal.Stmt := by
  obtain ⟨C, hC, hD⟩ := TK.Dual.proof
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hS⟩ := exists_source hR hN
  set K := C₁ + C₂ + C₃ * (4 * C * (1 + C₁ + C₂))
  have hK : 0 < K := by positivity
  refine ⟨min 1 (4 * C * C₃)⁻¹, 2 * C * (1 + 2 * K), lt_min one_pos (by positivity), by positivity,
    fun η b ρ k e σ r δ hg hδ0 y l hl hsub u f p q M hu hf hsol hM => ?_⟩
  have hδ := hg.delta_pos
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have hδ2 : 4 * C * C₃ * δ ≤ 1 := by
    have := hδ0.trans (min_le_right _ _)
    rwa [← one_div, le_div_iff₀ (by positivity), mul_comm] at this
  have hl1 := side_le_one hl hsub
  have hc := hg.gauge.isCoeff.mono hsub
  set a := l ^ (-(1 / 96) : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have ha0 : 0 < a := by linarith
  have haa : l ^ (-(1 / 48) : ℝ) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
  have hla : l * a ^ 2 ≤ 1 := by
    rw [← haa]
    nth_rewrite 1 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]
    exact Real.rpow_le_one hl.le hl1 (by norm_num)
  have hex : excess y l ρ k σ ≤ ENNReal.ofReal (δ * a) := by
    refine (hg.excess y l hl hsub).trans (le_of_eq ?_)
    rw [ha, one_div, Real.inv_rpow hl.le, Real.rpow_neg hl.le]
  have hZ := Norms.energyNorm_nonneg (openSquare y l) ρ p
  have hdiv := hS η b ρ k e σ r δ hg hδ1 y l hl hsub u f p q hu hf hsol
  set X := (ENNReal.ofReal l * negNorm (1 / 10) y l p).toReal with hXdef
  have hXt : ENNReal.ofReal l * negNorm (1 / 10) y l p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Norms.negNorm_ne_top hl _ hu.gradMemLp)
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hZM : energyNorm (openSquare y l) ρ p ≤ M := by
    rw [hM, add_assoc]
    exact le_add_of_nonneg_right
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hl.le (Real.sqrt_nonneg _)))
  have hM0 : 0 ≤ M := hZ.trans hZM
  set Y := (C₁ + C₂) * M + C₃ * δ * l * X with hY
  have hY0 : 0 ≤ Y := by positivity
  have hdiv' : divNorm (1 / 10) y l (flux ρ k p) ≤ ENNReal.ofReal Y := by
    refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hY]
    gcongr
    rw [hM, add_assoc]
    exact le_add_of_nonneg_left hZ
  obtain ⟨d1, d2⟩ := hD y l σ (δ * a) Y ρ k hl hc hg.sigma_mem (by positivity) hY0 hex u p hu hdiv'
  -- from here on only the value of the energy norm is used
  generalize energyNorm (openSquare y l) ρ p = Z at hZ hZM d1 d2
  have hXle : X ≤ C * ((1 + δ * a) * (Z + δ * a * Y)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← mul_assoc]
    refine le_trans ?_ d2
    rw [funNorm]
    exact le_add_self.trans le_self_add
  have hYK : Y ≤ K * M := absorb hC hC₁ hC₂ hC₃ hδ hδ1 hδ2 hl ha1 hla hM0 hX0 hZM hY hXle
  clear_value a K X Y
  have h1a : 1 + δ * a ≤ 2 * a := by linarith only [ha1, mul_le_of_le_one_left ha0.le hδ1]
  have haa' : a ≤ a ^ 2 := le_self_pow₀ ha1 two_ne_zero
  have hKM : 0 ≤ K * M := by positivity
  rw [haa]
  constructor
  · refine d1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (δ * a) * (Z + (1 + δ * a) * Y)
        ≤ C * (δ * a) * (M + 2 * a * (K * M)) :=
          mul_le_mul_of_nonneg_left (add_le_add hZM (mul_le_mul h1a hYK hY0
            (mul_nonneg zero_le_two ha0.le))) (mul_nonneg hC.le (mul_nonneg hδ.le ha0.le))
      _ = C * δ * (a * M + 2 * a ^ 2 * (K * M)) := by ring
      _ ≤ C * δ * (a ^ 2 * M + 2 * a ^ 2 * (K * M)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right haa' hM0) le_rfl)
            (mul_nonneg hC.le hδ.le)
      _ = 1 * (C * (1 + 2 * K) * δ * a ^ 2 * M) := by ring
      _ ≤ 2 * (C * (1 + 2 * K) * δ * a ^ 2 * M) :=
          mul_le_mul_of_nonneg_right one_le_two (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg hC.le (by linarith only [hK])) hδ.le) (sq_nonneg a)) hM0)
      _ = _ := by ring
  · rw [mul_add]
    refine (add_le_add_left (le_add_self (b := avgNorm 2 y l
      (fun x => u x - ⨍ w in openSquare y l, u w))) _).trans
        (d2.trans (ENNReal.ofReal_le_ofReal ?_))
    calc C * (1 + δ * a) * (Z + δ * a * Y)
        ≤ C * (2 * a) * (M + 1 * a * (K * M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1a hC.le)
            (add_le_add hZM (mul_le_mul (mul_le_mul_of_nonneg_right hδ1 ha0.le) hYK hY0
              (mul_nonneg zero_le_one ha0.le)))
            (add_nonneg hZ (mul_nonneg (mul_nonneg hδ.le ha0.le) hY0))
            (mul_nonneg hC.le (mul_nonneg zero_le_two ha0.le))
      _ = 2 * C * (a * M + a ^ 2 * (K * M)) := by ring
      _ ≤ 2 * C * (a ^ 2 * M + a ^ 2 * (K * M)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right haa' hM0) le_rfl)
            (mul_nonneg zero_le_two hC.le)
      _ = 2 * C * a ^ 2 * M * (1 + K) := by ring
      _ ≤ 2 * C * a ^ 2 * M * (1 + 2 * K) :=
          mul_le_mul_of_nonneg_left (by linarith only [hK])
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC.le) (sq_nonneg a)) hM0)
      _ = _ := by ring

/-- `u.s8.whitney.local`, the bounds (8.4) in one square. -/
theorem Good.WhitneyLocal.proof : Good.WhitneyLocal.Stmt :=
  Good.WhitneyLocal.proof_of Good.ResidualNorms.proof Good.DensityNorm.proof

end PlanarDrift
