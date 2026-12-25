module

public import PlanarDrift.Proofs.Excess.Contraction.Cutoff
public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Elliptic.Dual

/-! `Excess.HarmonicReplacement`: Step 1 of the proof of Lemma 12.2, with (12.7),
§12.2.

The difference of the localized energies is computed without an integration by parts of `v²`: with
`y = v - H`, `r = ∇y` and `g = (𝐚-σ)∇v` the two tested equations give
`⨍ϑρ|∇v|² - σ⨍ϑ|∇H|² = -⨍g·v∇ϑ - σ⨍r·v∇ϑ - σ⨍∇v·y∇ϑ + σ⨍r·y∇ϑ`, and each term is a pairing of
the orders `-1/10` and `9/10`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.DirichletAux (integrable_inner)

namespace PlanarDrift.Contraction

variable {z : Plane} {l t A σ : ℝ} {θ ρ k v H : Plane → ℝ} {Dv DH : Plane → Plane}

/-- `v - H` solves `-σΔ(v-H) = ∇·((𝐚-σ)∇v)`. -/
lemma weakSol_replacement (hc : IsCoeff (openSquare z l) ρ k) (hv : IsH1 (openSquare z l) v Dv)
    (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) (hH : IsH1 (openSquare z l) H DH)
    (hsH : IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH) :
    IsWeakSol (openSquare z l) (fun _ => σ) 0 (fun x => flux ρ k Dv x - σ • Dv x)
      (fun x => (0 : Plane → ℝ) x - 0 * (v x - H x)) (fun x => Dv x - DH x) := by
  intro φ hφ
  have e1 := weakSol_iff.1 hs φ hφ
  have e2 := weakSol_iff.1 hsH φ hφ
  have hφ2 := hφ.memLp_gradient 2 (volume.restrict (openSquare z l))
  have i1 := integrable_inner hv.gradMemLp hφ2
  have i2 := integrable_inner hH.gradMemLp hφ2
  have i3 := integrable_inner (memLp_flux hc hv.gradMemLp) hφ2
  have hf1 : ∀ p : Plane → Plane, ∀ x, flux (fun _ => 1) 0 p x = p x := fun p x => by
    simp [flux]
  have hf2 : ∀ p : Plane → Plane, ∀ x, flux (fun _ => σ) 0 p x = σ • p x := fun p x => by
    simp [flux]
  simp only [hf1] at e2
  simp only [hf2, inner_sub_left, real_inner_smul_left, Pi.zero_apply, zero_mul, sub_zero,
    zero_sub, integral_neg, integral_const_mul]
  rw [integral_sub i1 i2, integral_sub i3 (i1.const_mul σ), integral_const_mul, e1, e2]
  ring

lemma negNorm_zero (hl : 0 < l) (s : ℝ) : negNorm s z l (0 : Plane → ℝ) = 0 := by
  have h0 : MemLp (0 : Plane → ℝ) 2 (volume.restrict (openSquare z l)) := MemLp.zero
  have h1 : avgNorm 2 z l (0 : Plane → ℝ) = 0 := eLpNorm_zero
  exact le_antisymm ((Norms.negNorm_le_avgNorm hl s h0).trans h1.le) zero_le

lemma avgNorm_le_add (z : Plane) (l : ℝ) (v H : Plane → ℝ) :
    avgNorm 2 z l H ≤ avgNorm 2 z l v + avgNorm 2 z l fun x => v x - H x := by
  have h := eLpNorm_sub_le (μ := squareMeasure z l) (f := v) (g := v - H) one_le_two
  rwa [sub_sub_cancel] at h

/-- `(𝐚-σ)∇v` is at most `C E`, from (3.12). -/
lemma negNorm_flux_le {C₁ E : ℝ} (h₁ : 0 < C₁) (hl : 0 < l) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hE : 0 ≤ E) (hex : excess z l ρ k σ ≤ ENNReal.ofReal E)
    (hen : energyNorm (openSquare z l) ρ Dv ≤ l)
    (h : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k Dv x - σ • Dv x) ≤
      ENNReal.ofReal (C₁ * √σ) * excess z l ρ k σ *
        ENNReal.ofReal (energyNorm (openSquare z l) ρ Dv)) :
    negNorm (1 / 10) z l (fun x => flux ρ k Dv x - σ • Dv x) ≤ ENNReal.ofReal (2 * C₁ * E) := by
  have hsq : √σ ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hσ.2])
  refine cancel_side hl (h.trans ?_)
  calc ENNReal.ofReal (C₁ * √σ) * excess z l ρ k σ *
        ENNReal.ofReal (energyNorm (openSquare z l) ρ Dv)
      ≤ ENNReal.ofReal (C₁ * 2) * ENNReal.ofReal E * ENNReal.ofReal l := by gcongr
    _ = ENNReal.ofReal (2 * C₁ * E * l) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- The bounds of §12.2: `v` is of order `9/10`, and `(𝐚-σ)∇v` and `v - H` are of size `E`. -/
theorem exists_replacement_bounds (hD : TK.Dual.Stmt) (hN : TK.WeakNorm.Stmt)
    (hL : TK.NormsDual.Stmt) (hW : Bg.WeakSolH10.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ E : ℝ),
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 →
      excess z l ρ k σ ≤ ENNReal.ofReal E →
      ∀ (v H : Plane → ℝ) (Dv DH : Plane → Plane), IsH1 (openSquare z l) v Dv →
        IsWeakSol (openSquare z l) ρ k 0 0 Dv → ⨍ x in openSquare z l, v x = 0 →
        avgEnergy (openSquare z l) ρ Dv ≤ 1 → IsH1 (openSquare z l) H DH →
        IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH →
        IsH10 (openSquare z l) (fun x => v x - H x) (fun x => Dv x - DH x) →
        funNorm (1 / 10) z l v Dv ≤ ENNReal.ofReal (C * l) ∧
        negNorm (1 / 10) z l Dv ≤ ENNReal.ofReal C ∧
        negNorm (1 / 10) z l (fun x => flux ρ k Dv x - σ • Dv x) ≤ ENNReal.ofReal (C * E) ∧
        funNorm (1 / 10) z l (fun x => v x - H x) (fun x => Dv x - DH x) ≤
          ENNReal.ofReal (C * E * l) ∧
        negNorm (1 / 10) z l (fun x => Dv x - DH x) ≤ ENNReal.ofReal (C * E) ∧
        avgNorm 2 z l H ≤ ENNReal.ofReal (C * l) := by
  obtain ⟨C₁, h₁, H₁⟩ := hN
  obtain ⟨C₂, h₂, H₂⟩ := hL (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₃, h₃, H₃⟩ := hD
  refine ⟨2 * C₁ + 2 * C₁ * C₂ + 2 * C₃, by positivity, ?_⟩
  intro z l hl ρ k σ E hc hσ hE hex v H Dv DH hv hs hmean hZ hH hsH h0
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hE0 := hE.1
  have hen : energyNorm (openSquare z l) ρ Dv ≤ l := by
    rw [energyNorm_eq hl]; exact mul_le_of_le_one_right hl.le hZ
  have hen0 : 0 ≤ energyNorm (openSquare z l) ρ Dv := Real.sqrt_nonneg _
  set g : Plane → Plane := fun x => flux ρ k Dv x - σ • Dv x with hg
  have hgL : MemLp g 2 (volume.restrict (openSquare z l)) :=
    (memLp_flux hc hv.gradMemLp).sub (hv.gradMemLp.const_smul σ)
  have b1 : negNorm (1 / 10) z l g ≤ ENNReal.ofReal (2 * C₁ * E) :=
    negNorm_flux_le h₁ hl hσ hE0 hex hen (H₁ z l σ ρ k hl hσ0 hc v Dv hv hs)
  have b2 : funNorm (1 / 10) z l (fun x => v x - H x) (fun x => Dv x - DH x) ≤
      ENNReal.ofReal (2 * C₁ * C₂ * E * l) := by
    refine (H₂ z l σ 0 hl hσ le_rfl g 0 _ _ hgL MemLp.zero h0
      (weakSol_replacement hc hv hs hH hsH)).trans ?_
    rw [negNorm_zero hl, mul_zero, add_zero]
    calc ENNReal.ofReal (C₂ * l) * negNorm (1 / 10) z l g
        ≤ ENNReal.ofReal (C₂ * l) * ENNReal.ofReal (2 * C₁ * E) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have b3 : negNorm (1 / 10) z l (fun x => Dv x - DH x) ≤ ENNReal.ofReal (2 * C₁ * C₂ * E) :=
    cancel_side hl (le_add_self.trans b2)
  have hdiv : divNorm (1 / 10) z l (flux ρ k Dv) ≤ ENNReal.ofReal 0 := by
    refine iSup₂_le fun φ r => iSup₂_le fun hφ _ => ?_
    exact (congrArg ENNReal.ofReal
      (integral_test hW (Norms.isOpen_openSquare z l) hc hv.gradMemLp hs hφ)).le
  have b4 : funNorm (1 / 10) z l v Dv ≤ ENNReal.ofReal (2 * C₃ * l) := by
    have h := (H₃ z l σ E 0 ρ k hl hc hσ hE0 le_rfl hex v Dv hv hdiv).2
    simp only [hmean, sub_zero, mul_zero, add_zero] at h
    refine le_self_add.trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have : C₃ * (1 + E) ≤ 2 * C₃ := by nlinarith [hE.2]
    exact mul_le_mul this hen hen0 (by positivity)
  have b5 : negNorm (1 / 10) z l Dv ≤ ENNReal.ofReal (2 * C₃) :=
    cancel_side hl (le_add_self.trans b4)
  have b6 : avgNorm 2 z l H ≤ ENNReal.ofReal (2 * C₃ * l + 2 * C₁ * C₂ * l) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (avgNorm_le_add z l v H).trans
      (add_le_add (le_self_add.trans b4) ((le_self_add.trans b2).trans ?_))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hl.le)
    exact mul_le_of_le_one_right (by positivity) hE.2
  have p1 : 0 ≤ C₁ * E := by positivity
  have p2 : 0 ≤ C₁ * C₂ * E := by positivity
  have p3 : 0 ≤ C₃ * E := by positivity
  have p4 : 0 < C₁ * C₂ := by positivity
  refine ⟨b4.trans ?_, b5.trans ?_, b1.trans ?_, b2.trans ?_, b3.trans ?_, b6.trans ?_⟩ <;>
    refine ENNReal.ofReal_le_ofReal ?_
  · exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  · linarith
  · nlinarith
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hl.le
  · nlinarith
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hl.le

/-- The equation tested with `ϑ v`. -/
lemma average_test_cutoff (hW : Bg.WeakSolH10.Stmt) (hc : IsCoeff (openSquare z l) ρ k)
    (hv : IsH1 (openSquare z l) v Dv) (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv)
    (hθ : IsTest (openSquare z l) θ) :
    ⨍ x in openSquare z l, ⟪flux ρ k Dv x, θ x • Dv x + v x • ∇ θ x⟫ = 0 := by
  rw [setAverage_eq, integral_test hW (Norms.isOpen_openSquare z l) hc hv.gradMemLp hs
    (Bg.H1Cutoff.proof _ (Norms.isOpen_openSquare z l) v Dv θ hv hθ), smul_zero]

/-- A linear combination of averages, for the identity below. -/
private lemma average_comb {U : Set Plane} {f₁ f₂ f₃ f₄ f₅ f₆ g₁ g₂ : Plane → ℝ}
    (i₁ : IntegrableOn f₁ U) (i₂ : IntegrableOn f₂ U) (i₃ : IntegrableOn f₃ U)
    (i₄ : IntegrableOn f₄ U) (i₅ : IntegrableOn f₅ U) (i₆ : IntegrableOn f₆ U)
    (j₁ : IntegrableOn g₁ U) (j₂ : IntegrableOn g₂ U) (h₁ : ⨍ x in U, f₁ x = 0)
    (h₂ : ⨍ x in U, f₂ x = 0) (h : ∀ x, g₁ x - σ * g₂ x =
      f₁ x - σ * f₂ x - f₃ x - σ * f₄ x - σ * f₅ x + σ * f₆ x) :
    (⨍ x in U, g₁ x) - σ * ⨍ x in U, g₂ x =
      -(⨍ x in U, f₃ x) - σ * (⨍ x in U, f₄ x) - σ * (⨍ x in U, f₅ x) + σ * ⨍ x in U, f₆ x := by
  have k₂ : IntegrableOn (fun x => σ * f₂ x) U := i₂.const_mul σ
  have k₄ : IntegrableOn (fun x => σ * f₄ x) U := i₄.const_mul σ
  have k₅ : IntegrableOn (fun x => σ * f₅ x) U := i₅.const_mul σ
  have k₆ : IntegrableOn (fun x => σ * f₆ x) U := i₆.const_mul σ
  have m₁ : IntegrableOn (fun x => f₁ x - σ * f₂ x) U := i₁.sub k₂
  have m₂ : IntegrableOn (fun x => f₁ x - σ * f₂ x - f₃ x) U := m₁.sub i₃
  have m₃ : IntegrableOn (fun x => f₁ x - σ * f₂ x - f₃ x - σ * f₄ x) U := m₂.sub k₄
  have m₄ : IntegrableOn (fun x => f₁ x - σ * f₂ x - f₃ x - σ * f₄ x - σ * f₅ x) U := m₃.sub k₅
  rw [← average_mul, ← average_sub j₁ (j₂.const_mul σ)]
  simp only [h]
  rw [average_add m₄ k₆, average_sub m₃ k₅, average_sub m₂ k₄, average_sub m₁ i₃,
    average_sub i₁ k₂]
  simp only [average_mul, h₁, h₂]
  ring

/-- The identity for the difference of the localized energies. -/
theorem localized_energy (hW : Bg.WeakSolH10.Stmt)
    (hc : IsCoeff (openSquare z l) ρ k) (hv : IsH1 (openSquare z l) v Dv)
    (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) (hH : IsH1 (openSquare z l) H DH)
    (hsH : IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH) (h : IsCellCutoff z l t A θ) :
    (⨍ x in openSquare z l, θ x * (ρ x * ‖Dv x‖ ^ 2)) -
        σ * ⨍ x in openSquare z l, θ x * ‖DH x‖ ^ 2 =
      -(⨍ x in openSquare z l, ⟪flux ρ k Dv x - σ • Dv x, v x • ∇ θ x⟫) -
        σ * (⨍ x in openSquare z l, ⟪Dv x - DH x, v x • ∇ θ x⟫) -
        σ * (⨍ x in openSquare z l, ⟪Dv x, (v x - H x) • ∇ θ x⟫) +
        σ * ⨍ x in openSquare z l, ⟪Dv x - DH x, (v x - H x) • ∇ θ x⟫ := by
  have t1 := average_test_cutoff hW hc hv hs h.isTest
  have t2 := average_test_cutoff hW (coeff_const _ one_pos) hH hsH h.isTest
  have hf1 : ∀ x, flux (fun _ => 1) 0 DH x = DH x := fun x => by simp [flux]
  simp only [hf1] at t2
  have mv := Cutoff.memLp_smul h hv.memLp
  have mH := Cutoff.memLp_smul h hH.memLp
  have my := Cutoff.memLp_smul h (hv.memLp.sub hH.memLp)
  have hb : ∀ᵐ x ∂volume.restrict (openSquare z l), |θ x| ≤ 1 := .of_forall fun x =>
    abs_le.2 ⟨by linarith [(h.mem_Icc x).1], (h.mem_Icc x).2⟩
  have hm := h.isTest.continuous.aestronglyMeasurable (μ := volume.restrict (openSquare z l))
  have mθv := memLp_bdd_smul hm hb hv.gradMemLp
  have mθH := memLp_bdd_smul hm hb hH.gradMemLp
  have mf := memLp_flux hc hv.gradMemLp
  have mg := mf.sub (hv.gradMemLp.const_smul σ)
  have mr := hv.gradMemLp.sub hH.gradMemLp
  have i1 : IntegrableOn (fun x => ⟪flux ρ k Dv x, θ x • Dv x + v x • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner mf (mθv.add mv)
  have i2 : IntegrableOn (fun x => ⟪DH x, θ x • DH x + H x • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner hH.gradMemLp (mθH.add mH)
  have i3 : IntegrableOn (fun x => ⟪flux ρ k Dv x - σ • Dv x, v x • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner mg mv
  have i4 : IntegrableOn (fun x => ⟪Dv x - DH x, v x • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner mr mv
  have i5 : IntegrableOn (fun x => ⟪Dv x, (v x - H x) • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner hv.gradMemLp my
  have i6 : IntegrableOn (fun x => ⟪Dv x - DH x, (v x - H x) • ∇ θ x⟫) (openSquare z l) :=
    integrable_inner mr my
  have j1 : IntegrableOn (fun x => θ x * (ρ x * ‖Dv x‖ ^ 2)) (openSquare z l) := by
    refine (integrable_inner mf mθv).congr (.of_forall fun x => ?_)
    simp only [real_inner_smul_right, DirichletAux.inner_flux_self]
  have j2 : IntegrableOn (fun x => θ x * ‖DH x‖ ^ 2) (openSquare z l) := by
    refine (integrable_inner hH.gradMemLp mθH).congr (.of_forall fun x => ?_)
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine average_comb i1 i2 i3 i4 i5 i6 j1 j2 t1 t2 fun x => ?_
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
    DirichletAux.inner_flux_self, real_inner_self_eq_norm_sq]
  ring

end PlanarDrift.Contraction

namespace PlanarDrift

open Contraction

/-- Step 1 of the proof of Lemma 12.2, with (12.7). -/
theorem Excess.HarmonicReplacement.proof_of (hD : TK.Dual.Stmt) (hN : TK.WeakNorm.Stmt)
    (hL : TK.NormsDual.Stmt) (hF : TK.FunToPos.Stmt) (hPr : TK.Product.Stmt) :
    Excess.HarmonicReplacement.Stmt := by
  have hW := Bg.WeakSolH10.proof
  obtain ⟨C, hC, HB⟩ := exists_replacement_bounds hD hN hL hW
  obtain ⟨C', hC', HP⟩ := Cutoff.exists_pairing hF hPr
  intro A
  refine ⟨C + 7 * C' * |A| * C * C, by positivity, ?_⟩
  intro z l hl ρ k σ E hc hσ hE hex v H Dv DH hv hs hmean hZ hH hsH h0
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ :=
    HB z l hl ρ k σ E hc hσ hE hex v H Dv DH hv hs hmean hZ hH hsH h0
  have hE0 := hE.1
  have hle : C ≤ C + 7 * C' * |A| * C * C := le_add_of_nonneg_right (by positivity)
  refine ⟨b4.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    b6.trans (ENNReal.ofReal_le_ofReal (by gcongr)), fun t θ ht h => ?_⟩
  have hA := Cutoff.const_nonneg hl ht.1 h
  have ht0 := ht.1
  have p1 := HP z l t A θ hl ht h v Dv _ C (C * E) hv hC.le (by positivity) b1 b3
  have p2 := HP z l t A θ hl ht h v Dv _ C (C * E) hv hC.le (by positivity) b1 b5
  have p3 := HP z l t A θ hl ht h _ _ _ (C * E) C h0.toIsH1 (by positivity) hC.le b4 b2
  have p4 := HP z l t A θ hl ht h _ _ _ (C * E) (C * E) h0.toIsH1 (by positivity) (by positivity)
    b4 b5
  rw [localized_energy hW hc hv hs hH hsH h]
  set X := C' * A * C * C * E / t ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : C' * A * C * (C * E) / t ^ 2 = X := by rw [hX]; ring
  have e2 : C' * A * (C * E) * C / t ^ 2 = X := by rw [hX]; ring
  have e3 : C' * A * (C * E) * (C * E) / t ^ 2 ≤ X := by
    rw [show C' * A * (C * E) * (C * E) / t ^ 2 = X * E by rw [hX]; ring]
    exact mul_le_of_le_one_right hX0 hE.2
  rw [e1] at p1 p2
  rw [e2] at p3
  have q : ∀ a : ℝ, |a| ≤ X → |σ * a| ≤ 2 * X := fun a ha => by
    rw [abs_mul, abs_of_nonneg (by linarith [hσ.1])]
    exact mul_le_mul hσ.2 ha (abs_nonneg _) (by norm_num)
  have q2 := abs_le.1 (q _ p2)
  have q3 := abs_le.1 (q _ p3)
  have q4 := abs_le.1 (q _ (p4.trans e3))
  have q1 := abs_le.1 p1
  have fin : 7 * X ≤ (C + 7 * C' * |A| * C * C) * E / t ^ 2 := by
    rw [hX, abs_of_nonneg hA, add_mul, add_div]
    have : 0 ≤ C * E / t ^ 2 := by positivity
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left this)
    ring
  refine le_trans ?_ fin
  exact abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2],
    by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]⟩

end PlanarDrift
