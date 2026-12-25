module

public import PlanarDrift.Proofs.Elliptic.Interior.Tools
public import PlanarDrift.Proofs.Elliptic.Norms.Interpolation
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.Norms.Source
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Statements.Elliptic.Interior

/-! `TK.Absorbed` (`u.TK.absorbed`), Step 1 of Proposition 6.7, (6.23) and (6.24),
§6.4. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace InteriorAux

open Norms

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ}

/-- The parts of the right side of (6.5) are square integrable. -/
lemma memLp_smulField {e : Plane → Plane} (hl : 0 < l) (he : holderNorm (1 / 8) z l e ≠ ∞)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => f x • e x) 2 (volume.restrict (openSquare z l)) := by
  obtain ⟨hc, M, hM⟩ := holderNorm_regular hl (by norm_num) he
  have hm := (isOpen_openSquare z l).measurableSet
  refine hf.of_le_mul (c := M) (hf.aestronglyMeasurable.smul (hc.aestronglyMeasurable hm)) ?_
  refine ae_restrict_of_forall_mem hm fun x hx => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

lemma memLp_innerField {e : Plane → Plane} (hl : 0 < l) (he : holderNorm (1 / 8) z l e ≠ ∞)
    {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) := by
  obtain ⟨hc, M, hM⟩ := holderNorm_regular hl (by norm_num) he
  have hm := (isOpen_openSquare z l).measurableSet
  refine hp.of_le_mul (c := M) ((hc.aestronglyMeasurable hm).inner hp.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem hm fun x hx => ?_
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

/-- The right side of (6.5) in the dual norm, by its four parts, §6.4. -/
theorem divNorm_flux_le (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {e g p : Plane → Plane}
    {f : Plane → ℝ} {c₁ c₂ c₃ : ℝ} (he : holderNorm (1 / 8) z l e ≠ ∞)
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) (hf : IsH1 (openSquare z l) f p)
    (hsol : IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p) (s : ℝ) :
    divNorm s z l (flux ρ k p) ≤ (divNorm s z l (fun x => (c₁ * f x) • e x) + divNorm s z l g) +
      (sourceNorm s z l (fun φ _ => ∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) +
        sourceNorm s z l (fun φ _ => ∫ x in openSquare z l, (c₃ * f x) * φ x)) := by
  refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun h1 => ?_
  have hp := hf.gradMemLp
  have m1 : MemLp (fun x => (c₁ * f x) • e x) 2 (volume.restrict (openSquare z l)) :=
    memLp_smulField hl he (hf.memLp.const_mul c₁)
  have m2 : MemLp (fun x => c₂ * ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) :=
    (memLp_innerField hl he hp).const_mul c₂
  have m3 : MemLp (fun x => c₃ * f x) 2 (volume.restrict (openSquare z l)) :=
    hf.memLp.const_mul c₃
  have h := Bg.WeakSolH10.proof _ ρ k _ p _ (isOpen_openSquare z l) hc (m1.add hg) (m2.add m3) hp
    hsol φ r hφ
  have i1 := integrable_inner m1 hφ.gradMemLp
  have i2 := integrable_inner hg hφ.gradMemLp
  have i3 : Integrable (fun x => (c₂ * ⟪e x, p x⟫) * φ x) (volume.restrict (openSquare z l)) :=
    m2.integrable_mul hφ.memLp
  have i4 : Integrable (fun x => (c₃ * f x) * φ x) (volume.restrict (openSquare z l)) :=
    m3.integrable_mul hφ.memLp
  have i5 : Integrable (fun x => (c₂ * ⟪e x, p x⟫) * φ x + (c₃ * f x) * φ x)
    (volume.restrict (openSquare z l)) := i3.add i4
  have i6 : Integrable (fun x => ⟪(c₁ * f x) • e x, r x⟫ + ⟪g x, r x⟫)
    (volume.restrict (openSquare z l)) := i1.add i2
  have e1 : ∫ x in openSquare z l, ⟪flux ρ k p x, r x⟫ =
      ((∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) +
        ∫ x in openSquare z l, (c₃ * f x) * φ x) -
      ((∫ x in openSquare z l, ⟪(c₁ * f x) • e x, r x⟫) + ∫ x in openSquare z l, ⟪g x, r x⟫) := by
    rw [h, ← integral_add i3 i4, ← integral_add i1 i2, ← integral_sub i5 i6]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.add_apply, inner_add_left, add_mul]
  have b1 := abs_le_divNorm (F := fun x => (c₁ * f x) • e x) hl hφ h1
  have b2 := abs_le_divNorm (F := g) hl hφ h1
  have b3 := abs_le_sourceNorm (L := fun φ _ => ∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x)
    hl (fun φ r => by simp [integral_neg]) hφ h1
  have b4 := abs_le_sourceNorm (L := fun φ _ => ∫ x in openSquare z l, (c₃ * f x) * φ x)
    hl (fun φ r => by simp [integral_neg]) hφ h1
  simp only at e1 b1 b2 b3 b4 ⊢
  rw [e1]
  generalize (∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) = a3 at *
  generalize (∫ x in openSquare z l, (c₃ * f x) * φ x) = a4 at *
  generalize (∫ x in openSquare z l, ⟪(c₁ * f x) • e x, r x⟫) = a1 at *
  generalize (∫ x in openSquare z l, ⟪g x, r x⟫) = a2 at *
  have hle : a3 + a4 - (a1 + a2) ≤ (|a1| + |a2|) + (|a3| + |a4|) := by
    linarith [neg_abs_le a1, neg_abs_le a2, le_abs_self a3, le_abs_self a4]
  refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans ?_)
  exact add_le_add (ENNReal.ofReal_add_le.trans (add_le_add b1 b2))
    (ENNReal.ofReal_add_le.trans (add_le_add b3 b4))

/-- (6.24) with the norm of `f` in `H^{9/10}` in place of the energy, §6.4. -/
theorem exists_lower (hP : TK.Product.Stmt) (hI : TK.Interpolation.Stmt) (hF : TK.FunToPos.Stmt)
    (hS : TK.SourceBounds.Stmt) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A B b : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < b ∧ ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ)
      (e : Plane → Plane), 0 < l → IsCoeff (openSquare z l) ρ k →
      ENNReal.ofReal l * holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
      ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → |c₃| * l ^ 2 ≤ 90 →
      ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (M : ℝ), 0 ≤ M →
        IsH1 (openSquare z l) f p → IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p →
        avgNorm 2 z l f + ENNReal.ofReal l * posNorm (1 / 10) z l g ≤ ENNReal.ofReal M →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          divNorm (1 / 10) z l (flux ρ k p) + posNorm (1 / 10) z l f ≤ ENNReal.ofReal
            (A * (ε * (funNorm (1 / 10) z l f p).toReal + B * ε ^ (-b) * M)) := by
  obtain ⟨C₁, hC₁, hP1⟩ := exists_products hP (s := 1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hP2⟩ := exists_products hP (s := 1 / 9) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hI⟩ := hI (1 / 10) (1 / 9) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, hF⟩ := hF (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₅, hC₅, hS⟩ := hS (1 / 10) (1 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨10 * (C₁ * K) + 10 * (C₅ * (C₂ * K)) + 90 * C₅ + 2, C₃ + C₄ + 1, C₃ + C₄,
    by nlinarith [mul_nonneg hC₁.le hK, mul_nonneg hC₅.le (mul_nonneg hC₂.le hK)],
    by linarith, by positivity, ?_⟩
  intro z l ρ k e hl hc he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg ε hε hε1
  have hKl : 0 ≤ K / l := by positivity
  have he' : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal (K / l) := by
    rw [ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (by simp [hl]) (by simp), mul_comm]
    exact he
  have hetop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he'
  have hMf : avgNorm 2 z l f ≤ ENNReal.ofReal M := le_self_add.trans hfg
  have hMg : ENNReal.ofReal l * posNorm (1 / 10) z l g ≤ ENNReal.ofReal M := le_add_self.trans hfg
  have hgtop : posNorm (1 / 10) z l g ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top (by simpa using hl)] at hMg
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hMg)
  have hg := NormsGrid.memLp_of_posNorm_ne_top hl hgtop
  set X := (funNorm (1 / 10) z l f p).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hXe : funNorm (1 / 10) z l f p = ENNReal.ofReal X :=
    (ENNReal.ofReal_toReal (funNorm_ne_top hl _ hf)).symm
  set T := ε * X + (C₃ + C₄ + 1) * ε ^ (-(C₃ + C₄)) * M
  have hp0 : 1 ≤ ε ^ (-(C₃ + C₄)) := one_le_rpow_neg hε hε1 (by positivity)
  have hT : 0 ≤ T := by positivity
  have hMT : M ≤ T := by
    have : 1 * 1 * M ≤ (C₃ + C₄ + 1) * ε ^ (-(C₃ + C₄)) * M := by gcongr; linarith
    have h0 : 0 ≤ ε * X := by positivity
    simp only [T]; linarith
  have hpow : ∀ C, 0 < C → C ≤ C₃ + C₄ → ε * X + C * ε ^ (-C) * M ≤ T := fun C h0 h => by
    have h4 := rpow_neg_mono hε hε1 h
    have : C * ε ^ (-C) * M ≤ (C₃ + C₄ + 1) * ε ^ (-(C₃ + C₄)) * M := by gcongr; linarith
    simp only [T]; linarith
  -- the two norms of lower order
  have a1 : ENNReal.ofReal l * negNorm (1 / 9) z l p ≤ ENNReal.ofReal T := by
    refine (hI z l hl f p hf ε hε hε1).trans ?_
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hpow C₃ hC₃ (by linarith)))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_mul (by positivity) (q := M), ← hXe]
    exact add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul_right hMf _)
  have a2 : posNorm (1 / 10) z l f ≤ ENNReal.ofReal T := by
    refine ((hF z l hl f p hf).2.1 ε hε hε1).trans ?_
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hpow C₄ hC₄ (by linarith)))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_mul (by positivity) (q := M), ← hXe]
    exact add_le_add le_rfl (mul_le_mul_right hMf _)
  have hc1 : ‖c₁‖ₑ ≤ ENNReal.ofReal 10 := by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal h1
  have hc2 : ‖c₂‖ₑ ≤ ENNReal.ofReal 10 := by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal h2
  -- the four parts
  have t1 : divNorm (1 / 10) z l (fun x => (c₁ * f x) • e x) ≤
      ENNReal.ofReal (10 * (C₁ * K) * T) := by
    refine ((hS z l hl).1 _ (memLp_smulField hl hetop (hf.memLp.const_mul c₁))).trans ?_
    have e0 : (fun x => (c₁ * f x) • e x) = fun x => c₁ • (f x • e x) := by
      funext x; rw [mul_smul]
    rw [e0, posNorm_const_smul]
    calc _ ≤ ENNReal.ofReal l * (ENNReal.ofReal 10 *
          (ENNReal.ofReal (C₁ * (K / l)) * ENNReal.ofReal T)) := by
          gcongr
          exact ((hP1 z l (K / l) hl).1 e f he').trans (mul_le_mul_right a2 _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul hl.le]
          congr 1; field_simp
  have t2 : divNorm (1 / 10) z l g ≤ ENNReal.ofReal T :=
    (((hS z l hl).1 g hg).trans hMg).trans (ENNReal.ofReal_le_ofReal hMT)
  have t3 : sourceNorm (1 / 10) z l (fun φ _ => ∫ x in openSquare z l, (c₂ * ⟪e x, p x⟫) * φ x) ≤
      ENNReal.ofReal (10 * (C₅ * (C₂ * K)) * T) := by
    refine ((hS z l hl).2 (fun x => c₂ * ⟪e x, p x⟫)
      ((memLp_innerField hl hetop hf.gradMemLp).const_mul c₂)).trans ?_
    calc _ ≤ ENNReal.ofReal (C₅ * l ^ 2) * (ENNReal.ofReal 10 *
          (ENNReal.ofReal (C₂ * (K / l)) * negNorm (1 / 9) z l p)) := by
          gcongr
          refine (negNorm_const_smul_le hl _ c₂ fun x => ⟪e x, p x⟫).trans ?_
          gcongr
          exact (hP2 z l (K / l) hl).2.1 e p he'
      _ = ENNReal.ofReal (10 * (C₅ * (C₂ * K))) *
          (ENNReal.ofReal l * negNorm (1 / 9) z l p) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity) (q := T)]
          exact mul_le_mul_right a1 _
  have t4 : sourceNorm (1 / 10) z l (fun φ _ => ∫ x in openSquare z l, (c₃ * f x) * φ x) ≤
      ENNReal.ofReal (90 * C₅ * T) := by
    refine ((hS z l hl).2 (fun x => c₃ * f x) (hf.memLp.const_mul c₃)).trans ?_
    calc _ ≤ ENNReal.ofReal (C₅ * l ^ 2) * (ENNReal.ofReal |c₃| * ENNReal.ofReal T) := by
          gcongr
          refine (negNorm_const_smul_le hl _ c₃ f).trans ?_
          rw [Real.enorm_eq_ofReal_abs]
          gcongr
          exact (negNorm_le_avgNorm hl _ hf.memLp).trans
            (hMf.trans (ENNReal.ofReal_le_ofReal hMT))
      _ = ENNReal.ofReal (C₅ * (|c₃| * l ^ 2) * T) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hT)
          nlinarith
  have hCK1 : 0 ≤ C₁ * K := by positivity
  have hCK2 : 0 ≤ C₅ * (C₂ * K) := by positivity
  refine (add_le_add ((divNorm_flux_le hl hc hetop hg hf hsol _).trans
    (add_le_add (add_le_add t1 t2) (add_le_add t3 t4))) a2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) hT, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hT]
  congr 1; ring

/-- The choice of `ε / D` in place of `ε`, §6.4. -/
lemma lower_numeric {A B b C D R X Z M ε : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hD1 : 1 ≤ D) (hD : A * R ≤ D) (hX : X ≤ R * (Z + M)) (hbC : b ≤ C)
    (hAC : 1 + A * B * D ^ b ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    A * (ε / D * X + B * (ε / D) ^ (-b) * M) ≤ ε * Z + C * ε ^ (-C) * M := by
  have hD0 : 0 < D := by linarith
  have hC : 0 ≤ C := hb.trans hbC
  have hpow : (ε / D) ^ (-b) = D ^ b * ε ^ (-b) := by
    rw [Real.div_rpow hε.le hD0.le, Real.rpow_neg hD0.le, div_inv_eq_mul, mul_comm]
  have e1 : A * (ε / D * X) ≤ ε * (Z + M) := by
    have e2 : A * R / D ≤ 1 := (div_le_one hD0).2 hD
    calc A * (ε / D * X) ≤ A * (ε / D * (R * (Z + M))) := by gcongr
      _ = A * R / D * (ε * (Z + M)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) e2
  have hq1 : 1 ≤ ε ^ (-b) := one_le_rpow_neg hε hε1 hb
  have hq2 : ε ^ (-b) ≤ ε ^ (-C) := rpow_neg_mono hε hε1 hbC
  have hεM : ε * M ≤ ε ^ (-b) * M := mul_le_mul_of_nonneg_right (hε1.trans hq1) hM
  calc A * (ε / D * X + B * (ε / D) ^ (-b) * M)
      = A * (ε / D * X) + A * B * D ^ b * (ε ^ (-b) * M) := by rw [hpow]; ring
    _ ≤ ε * (Z + M) + A * B * D ^ b * (ε ^ (-b) * M) := by gcongr
    _ ≤ ε * Z + (1 + A * B * D ^ b) * (ε ^ (-b) * M) := by linarith
    _ ≤ ε * Z + C * (ε ^ (-C) * M) := by gcongr
    _ = _ := by ring

end InteriorAux

open Norms InteriorAux

/-- `u.TK.absorbed`, Step 1 of Proposition 6.7, §6.4. -/
theorem TK.Absorbed.proof_of (hD : TK.Dual.Stmt) : TK.Absorbed.Stmt := by
  intro K₀
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKK : ENNReal.ofReal K₀ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨A, B, b, hA, hB, hb, hL⟩ := exists_lower TK.Product.proof
    TK.Interpolation.proof TK.FunToPos.proof TK.SourceBounds.proof K hK
  obtain ⟨C, hC, hD⟩ := hD
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  -- the first estimate has the constant `R`
  set Q := C * (1 + K) * (K * A) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set ε₀ := 1 / (2 * Q + 1) with hε₀
  have hε0 : 0 < ε₀ := by positivity
  have hε1 : ε₀ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hQε : Q * ε₀ ≤ 1 / 2 := by
    rw [hε₀, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  set S := Q * (B * ε₀ ^ (-b)) with hS'
  have hS0 : 0 ≤ S := by positivity
  set R := 2 * (C * (1 + K) + 1 + S) with hR
  have hR0 : 0 < R := by positivity
  -- the second one
  set D := A * R + 1 with hDdef
  have hD1 : 1 ≤ D := by simp only [D]; nlinarith [mul_nonneg hA0.le hR0.le]
  have hD0 : 0 < D := by linarith
  set C' := R + b + (1 + A * B * D ^ b)
  refine ⟨C', by positivity, ?_⟩
  intro z l σ ρ k e hl hc hσ hex he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg
  have hL := hL z l ρ k e hl hc (he.trans hKK) c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg
  set Z := energyNorm (openSquare z l) ρ p
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  set X := (funNorm (1 / 10) z l f p).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hXe : funNorm (1 / 10) z l f p = ENNReal.ofReal X :=
    (ENNReal.ofReal_toReal (funNorm_ne_top hl _ hf)).symm
  have hNtop : ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (negNorm_ne_top hl _ (hc.memLp_flux hf.gradMemLp))
  set N := (ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p)).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNe : ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p) = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal hNtop).symm
  set Y := A * (ε₀ * X + B * ε₀ ^ (-b) * M) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hdual := (hD z l σ K Y ρ k hl hc hσ hK hY0 (hex.trans hKK) f p hf
    (le_self_add.trans (hL ε₀ hε0 hε1))).2
  -- the sum of the two norms, with the norm of `f` absorbed
  have hXN : X + N ≤ R * (Z + M) := by
    have e1 : ENNReal.ofReal (X + N) ≤
        ENNReal.ofReal (M + C * (1 + K) * (Z + K * Y)) := by
      rw [ENNReal.ofReal_add hX0 hN0, ENNReal.ofReal_add hM (by positivity), ← hXe, ← hNe]
      calc _ = avgNorm 2 z l f + (ENNReal.ofReal l * negNorm (1 / 10) z l p +
            ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p)) := by rw [funNorm, add_assoc]
        _ ≤ _ := add_le_add (le_self_add.trans hfg)
          ((add_le_add le_add_self le_rfl).trans hdual)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at e1
    have e2 : M + C * (1 + K) * (Z + K * Y) =
        M + C * (1 + K) * Z + Q * ε₀ * X + S * M := by
      simp only [hY, hQ, hS']; ring
    have e3 : Q * ε₀ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hQε hX0
    have e4 : R * (Z + M) = 2 * (C * (1 + K) * Z + M + S * M) +
        2 * ((1 + S) * Z + C * (1 + K) * M) := by simp only [hR]; ring
    have e5 : 0 ≤ (1 + S) * Z + C * (1 + K) * M := by positivity
    rw [e4]
    linarith
  have hRC : R ≤ C' := by
    have : 0 ≤ b + (1 + A * B * D ^ b) := by positivity
    simp only [C']; linarith
  constructor
  · rw [hXe, hNe, ← ENNReal.ofReal_add hX0 hN0]
    exact ENNReal.ofReal_le_ofReal (hXN.trans (mul_le_mul_of_nonneg_right hRC (by positivity)))
  · intro ε hε hε'
    have hεD : 0 < ε / D := by positivity
    have hεD1 : ε / D ≤ 1 := (div_le_one hD0).2 (hε'.trans hD1)
    refine (hL (ε / D) hεD hεD1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine lower_numeric (R := R) hA0.le hb.le hZ hM hD1 (by simp only [hDdef]; linarith)
      (by linarith) ?_ ?_ hε hε'
    · have : 0 ≤ R + (1 + A * B * D ^ b) := by positivity
      simp only [C']; linarith
    · simp only [C']; linarith

end PlanarDrift
