module

public import PlanarDrift.Proofs.Good.Squares.Residual
public import PlanarDrift.Proofs.Elliptic.Lines.Density

/-! Target `Good.DensityNorm`, Lemma 8.2, §8.1: `(ρ-1)f = r²(∇·(f𝐞) - 𝐞·∇f)`, tested in
`H¹₀` of the square, and the bounds of `Good.ResidualNorms`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodSquares

variable {z : Plane} {l : ℝ}

/-- `(ρ-1)f = r²(∇·(f𝐞) - 𝐞·∇f)`, tested with functions in `H¹₀`. -/
lemma density_identity {r M : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ} (hl : 0 < l)
    (hM : 0 ≤ M) (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal M)
    (hg : IsLocalGauge (openSquare z l) r β ρ k e) {f : Plane → ℝ} {p : Plane → Plane}
    (hf : IsH1 (openSquare z l) f p) {φ : Plane → ℝ} {q : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ q) :
    ∫ x in openSquare z l, (ρ x - 1) * f x * φ x =
      -(r ^ 2 * ((∫ x in openSquare z l, ⟪e x, p x⟫ * φ x) +
        ∫ x in openSquare z l, ⟪f x • e x, q x⟫)) := by
  have hO := Norms.isOpen_openSquare z l
  obtain ⟨B, hB, hb⟩ := hg.isCoeff.bounds
  have m1 : MemLp (fun x => ρ x * f x) 2 (volume.restrict (openSquare z l)) :=
    Norms.memLp_mul_of_bound hg.isCoeff.aestronglyMeasurable_rho (M := B) (hb.mono fun x hx =>
      abs_le.2 ⟨by linarith [inv_pos.2 hB, hx.1], hx.2.1⟩) hf.memLp
  have m2 : MemLp (fun x => (ρ x - 1) * f x) 2 (volume.restrict (openSquare z l)) :=
    (m1.sub hf.memLp).ae_eq (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have m3 := memLp_inner_field hl hM he hf.gradMemLp
  have m4 := memLp_smul_field hl hM he hf.memLp
  have m5 : MemLp (fun x => (ρ x - 1) * f x + r ^ 2 * ⟪e x, p x⟫) 2
      (volume.restrict (openSquare z l)) := m2.add (m3.const_mul (r ^ 2))
  have m6 : MemLp (fun x => (-r ^ 2) • f x • e x) 2 (volume.restrict (openSquare z l)) :=
    m4.const_smul (-r ^ 2)
  have i : ∀ {a b : Plane → ℝ}, MemLp a 2 (volume.restrict (openSquare z l)) →
      MemLp b 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => a x * b x) (volume.restrict (openSquare z l)) := Lines.isH10_integrable
  have hsol : IsWeakSol (openSquare z l) ρ k (fun x => (-r ^ 2) • f x • e x)
      (fun x => (ρ x - 1) * f x + r ^ 2 * ⟪e x, p x⟫) 0 := by
    intro ψ hψ
    have hψ' := IsTest.isH10 hψ
    have h := TK.Density.proof _ r β e ρ k hO hg f p
      (fun z' l' h => hf.mono (Norms.isOpen_openSquare z' l') (subset_closure.trans h)) ψ hψ
    have j1 := i m1 hψ'.memLp
    have j2 := i hf.memLp hψ'.memLp
    have j3 := Norms.integrable_inner m4 hψ'.gradMemLp
    have j4 := i m3 hψ'.memLp
    have j5 := (j3.add j4).const_mul (r ^ 2)
    have e0 : ∀ x, ⟪flux ρ k 0 x, ∇ ψ x⟫ = 0 := fun x => by
      have : rot (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [rot]
      simp [flux, this]
    simp only [e0, integral_zero]
    rw [← sub_eq_zero, ← integral_sub j1 ((j2.sub j5).congr (.of_forall fun x => ?_))] at h
    · rw [← h]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [inner_smul_left, conj_trivial]
      ring
    · simp only [Pi.sub_apply, Pi.add_apply, inner_smul_left, conj_trivial]
  have h := Bg.WeakSolH10.proof _ ρ k _ 0 _ hO hg.isCoeff m6 m5 MemLp.zero hsol φ q hφ
  have e0 : ∀ x, ⟪flux ρ k 0 x, q x⟫ = 0 := fun x => by
    have : rot (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [rot]
    simp [flux, this]
  have j1 := i m2 hφ.memLp
  have j2 := (i m3 hφ.memLp).const_mul (r ^ 2)
  have j3 := (Norms.integrable_inner m4 hφ.gradMemLp).const_mul (r ^ 2)
  have e1 : ∀ x, ((ρ x - 1) * f x + r ^ 2 * ⟪e x, p x⟫) * φ x - ⟪(-r ^ 2) • f x • e x, q x⟫ =
      (ρ x - 1) * f x * φ x + r ^ 2 * (⟪e x, p x⟫ * φ x) + r ^ 2 * ⟪f x • e x, q x⟫ := fun x => by
    rw [inner_smul_left (f x • e x), conj_trivial]
    ring
  simp only [e0, integral_zero, e1] at h
  have j12 : Integrable (fun x => (ρ x - 1) * f x * φ x + r ^ 2 * (⟪e x, p x⟫ * φ x))
      (volume.restrict (openSquare z l)) := j1.add j2
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul,
    integral_const_mul] at h
  linarith

lemma funNorm_neg (s : ℝ) (φ : Plane → ℝ) (q : Plane → Plane) :
    funNorm s z l (-φ) (-q) = funNorm s z l φ q := by
  unfold funNorm avgNorm
  rw [eLpNorm_neg]
  congr 2
  exact Norms.negNorm_neg s q

/-- The gauge is bounded in `C^{1/8}` by `δ (1+ω)⁻¹`, in units of the side. -/
lemma residual_le {η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ} {e : Plane → Plane} {σ r δ : ℝ}
    (h : IsGaugedSquare η b ρ k e σ r δ z l) :
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal (δ / ((1 + (r / l) ^ 2) * l)) := by
  have hl := h.side_pos
  have hw : 0 < (1 + (r / l) ^ 2) * l := by positivity
  rw [ENNReal.ofReal_div_of_pos hw, ENNReal.le_div_iff_mul_le (.inl (by simpa using hw))
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h.residual

end GoodSquares

open GoodSquares

/-- Lemma 8.2, §8.1. -/
theorem Good.DensityNorm.proof : Good.DensityNorm.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := Good.ResidualNorms.proof
  obtain ⟨C₂, hC₂, h2⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C₁ * (C₂ + 1), by positivity, fun η b ρ k e σ r δ z l h f p hf => ?_⟩
  have hl := h.side_pos
  have hδ := h.delta_pos
  have he := residual_le h
  set M := δ / ((1 + (r / l) ^ 2) * l) with hMdef
  have hM : 0 ≤ M := by positivity
  obtain ⟨h3, h4⟩ := h1 e z l M hl hM he
  have h3 := h3 f hf.memLp
  have h4 := h4 p hf.gradMemLp
  rw [source_zero] at h4 ⊢
  have h5 := (h2 z l hl f p hf).1
  set A : ℝ≥0∞ := sourceNorm (1 / 10) z l fun φ _ => ∫ x in openSquare z l, ⟪e x, p x⟫ * φ x
  set D : ℝ≥0∞ := divNorm (1 / 10) z l fun x => f x • e x with hD
  have key : A + D ≤ ENNReal.ofReal (C₁ * (C₂ + 1) * (l * M)) * funNorm (1 / 10) z l f p := by
    have h6 : ENNReal.ofReal l * negNorm (1 / 10) z l p ≤ funNorm (1 / 10) z l f p := le_add_self
    calc A + D ≤ ENNReal.ofReal (C₁ * (l * M)) * funNorm (1 / 10) z l f p +
          ENNReal.ofReal (C₁ * (l * M)) * (ENNReal.ofReal C₂ * funNorm (1 / 10) z l f p) := by
          refine add_le_add (h4.trans ?_) (h3.trans (mul_le_mul' le_rfl h5))
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          exact mul_le_mul' le_rfl h6
      _ = _ := by
          have : ENNReal.ofReal (C₁ * (C₂ + 1) * (l * M)) =
              ENNReal.ofReal (C₁ * (l * M)) +
                ENNReal.ofReal (C₁ * (l * M)) * ENNReal.ofReal C₂ := by
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
          rw [this]
          ring
  have hrM : r ^ 2 * (C₁ * (C₂ + 1) * (l * M)) ≤ C₁ * (C₂ + 1) * δ * l ^ 2 := by
    have : r ^ 2 * (l * M) ≤ δ * l ^ 2 := by
      have e1 : r ^ 2 * (l * M) = δ * l ^ 2 * (r ^ 2 / (l ^ 2 + r ^ 2)) := by
        rw [hMdef]
        have := h.length_pos
        field_simp
      rw [e1]
      refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
      nlinarith [sq_nonneg l]
    calc _ = C₁ * (C₂ + 1) * (r ^ 2 * (l * M)) := by ring
      _ ≤ C₁ * (C₂ + 1) * (δ * l ^ 2) := by gcongr
      _ = _ := by ring
  refine iSup_le fun φ => iSup_le fun q => iSup_le fun hφ => iSup_le fun hq => ?_
  have hφ' := hφ.neg
  have hq' : funNorm (1 / 10) z l (-φ) (-q) ≤ 1 := by rwa [funNorm_neg]
  have a1 : ENNReal.ofReal (∫ x in openSquare z l, ⟪e x, p x⟫ * (-φ) x) ≤ A :=
    le_iSup_of_le (-φ) (le_iSup_of_le (-q) (le_iSup_of_le hφ' (le_iSup_of_le hq' le_rfl)))
  have a2 : ENNReal.ofReal (∫ x in openSquare z l, ⟪f x • e x, (-q) x⟫) ≤ D :=
    le_iSup_of_le (-φ) (le_iSup_of_le (-q) (le_iSup_of_le hφ' (le_iSup_of_le hq' le_rfl)))
  have id := density_identity hl hM he h.gauge hf hφ
  calc ENNReal.ofReal (∫ x in openSquare z l, (ρ x - 1) * f x * φ x)
      = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal
          ((∫ x in openSquare z l, ⟪e x, p x⟫ * (-φ) x) +
            ∫ x in openSquare z l, ⟪f x • e x, (-q) x⟫) := by
        rw [id, ← ENNReal.ofReal_mul (sq_nonneg r)]
        simp only [Pi.neg_apply, inner_neg_right, mul_neg, integral_neg]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (r ^ 2) * (A + D) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add a1 a2))
    _ ≤ _ := by
        refine (mul_le_mul' le_rfl key).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r)]
        gcongr

end PlanarDrift
