module

public import PlanarDrift.Proofs.Flow.Square.Exit
public import PlanarDrift.Proofs.Flow.Square.PatchCore

/-! `Flow.Patch.Stmt` (Lemma 7.1, §7.1): the killed resolvents solve the two equations of
`PatchCore.lean`, and the constants are powers of the side. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowComparison (isCoeff_one isLocalGauge_one)

namespace PlanarDrift.FlowSquare

variable {a σ : ℝ} {b : Plane → Plane} {z : Plane} {l : ℝ} {f : Plane → ℝ} {pf : Plane → Plane}

/-- `𝖯^U f` solves the equation with the field `𝐚` of the gauge at the length one. -/
theorem killedMean_gauged (hK : Killed.Solves.Stmt) (hP : TK.Primal.Stmt)
    (hL : Excess.LocalGauge.Stmt) (ha : 0 ≤ a) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hl : 0 < l) (hf : IsH1 (openSquare z l) f pf) :
    ∃ p, IsH10 (openSquare z l) (killedMean (openSquare z l) a b 1 f) p ∧
      IsWeakSol (openSquare z l) (density a b 1) (stream a b 1)
        (fun x => (f x - killedMean (openSquare z l) a b 1 f x) • residual a b 1 x)
        (fun x => (f x - killedMean (openSquare z l) a b 1 f x) - ⟪residual a b 1 x, pf x⟫) p := by
  have ho := Norms.isOpen_openSquare z l
  obtain ⟨_, _, _, p, hp, hs, _⟩ := hK (openSquare z l) a 1 b ho (.inl one_pos) hb hb1 f hf.memLp
  have hu : killedMean (openSquare z l) a b 1 f = killedSol (openSquare z l) a b 1 f := by
    ext x; rw [KilledB.killedMean_eq]; simp
  rw [hu]
  refine ⟨p, hp, ?_⟩
  have h := hP (openSquare z l) a 1 1 b _ _ _ ho one_pos hb hb1 (isLocalGauge_one hL ha hb hb1 z hl)
    _ f p pf (isH1Loc_of_isH1 hp.toIsH1) (isH1Loc_of_isH1 hf) hs
  convert h using 2 with x x
  · rw [← add_smul]; congr 1; ring
  · ring

/-- `𝖧^U f` solves the equation with the matrix `σ I`. -/
theorem killedMean_laplace (hK : Killed.Solves.Stmt) (hσ : 0 < σ) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hf : IsH1 (openSquare z l) f pf) :
    ∃ q, IsH10 (openSquare z l) (killedMean (openSquare z l) 0 b (√σ) f) q ∧
      IsWeakSol (openSquare z l) (fun _ => σ) 0 0
        (fun x => f x - killedMean (openSquare z l) 0 b (√σ) f x) q := by
  have ho := Norms.isOpen_openSquare z l
  obtain ⟨_, _, _, p, hp, hs, _⟩ := hK (openSquare z l) 0 σ⁻¹ b ho (.inl (by positivity)) hb hb1 f
    hf.memLp
  have hu : killedMean (openSquare z l) 0 b (√σ) f =
      σ⁻¹ • killedSol (openSquare z l) 0 b σ⁻¹ f := by
    ext x; rw [KilledB.killedMean_eq, Real.sq_sqrt hσ.le]; rfl
  rw [hu]
  refine ⟨_, hp.const_smul σ⁻¹, fun φ hφ => ?_⟩
  have m1 := hφ.memLp 2 (volume.restrict (openSquare z l))
  have i1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict (openSquare z l)) :=
    Norms.integrable_inner hp.gradMemLp (hφ.memLp_gradient 2 _)
  have i2 : Integrable (fun x => killedSol (openSquare z l) 0 b σ⁻¹ f x * φ x)
    (volume.restrict (openSquare z l)) := hp.memLp.integrable_mul m1
  have i3 : Integrable (fun x => f x * φ x) (volume.restrict (openSquare z l)) :=
    hf.memLp.integrable_mul m1
  have h := hs φ hφ
  generalize killedSol (openSquare z l) 0 b σ⁻¹ f = u at *
  have e1 : ∀ x, ⟪p x, ∇ φ x⟫ + (0 * ⟪b x, p x⟫ + σ⁻¹ * u x) * φ x =
      ⟪p x, ∇ φ x⟫ + σ⁻¹ * (u x * φ x) := fun x => by ring
  simp only [e1] at h
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at h
  have e2 : ∀ x, ⟪flux (fun _ => σ) 0 (σ⁻¹ • p) x, ∇ φ x⟫ = ⟪p x, ∇ φ x⟫ := fun x => by
    simp [flux, smul_smul, hσ.ne']
  have e3 : ∀ x, (f x - (σ⁻¹ • u) x) * φ x - ⟪(0 : Plane → Plane) x, ∇ φ x⟫ =
      f x * φ x - σ⁻¹ * (u x * φ x) := fun x => by simp; ring
  simp only [e2, e3]
  rw [integral_sub i3 (i2.const_mul _), integral_const_mul]
  linarith

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- Lemma 7.1, §7.1. -/
theorem Flow.Patch.proof_of (hK : Killed.Solves.Stmt) : Flow.Patch.Stmt := by
  have hP := TK.Primal.proof
  have hL := Excess.LocalGauge.proof
  have hD := Gauge.Density.proof
  have hR := Gauge.Residual.proof
  obtain ⟨Q, hQ, hdiff⟩ := exists_difference
  obtain ⟨Cs, hCs, hcell⟩ := Flow.CellSquare.proof
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * Q * Cs + Cs) (by norm_num : (1 : ℝ) < 3)
  refine ⟨m + 4, ?_⟩
  intro a σ δ b z ℓ ha hb hb1 hσ hδ _ hℓ hsmall hg f pf hf
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hQ0 : 0 < Q := by linarith
  -- a constant is a power of the side
  have hB : (2 * Q * Cs + Cs) * (ℓ ^ 4 * δ) ≤ (ℓ : ℝ) ^ (m + 4) * δ := by
    rw [pow_add, mul_assoc ((ℓ : ℝ) ^ m)]
    gcongr
    exact hm.le.trans (by gcongr)
  have h24 : (ℓ : ℝ) ^ 2 * δ ≤ ℓ ^ 4 * δ := by
    gcongr; norm_num
  have h04 : δ ≤ ℓ ^ 4 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hℓ1)
  have h4 : 0 ≤ (ℓ : ℝ) ^ 4 * δ := by positivity
  have hQC : 0 ≤ Q * Cs * (ℓ ^ 4 * δ) := by positivity
  have hC4 : Cs * δ ≤ Cs * (ℓ ^ 4 * δ) := by gcongr
  have hC4' : 0 ≤ Cs * (ℓ ^ 4 * δ) := by positivity
  obtain ⟨hex, hho⟩ := hcell a σ δ b z ℓ ha hb hb1 hσ hδ (by omega) hg
  obtain ⟨p, hp, hsp⟩ := killedMean_gauged hK hP hL ha hb hb1 hℓ0 hf
  obtain ⟨q, hq, hsq⟩ := killedMean_laplace hK (by linarith [hσ.1] : 0 < σ) hb hb1 hf
  refine ⟨fun x => p x - q x, hp.sub hq, ?_⟩
  refine (hdiff z ℓ σ (Cs * δ) (Cs * ℓ * δ) _ _ _ _ _ f p q pf hℓ1 (isCoeff_one hD hR ha hb hb1 _)
    hσ (by positivity) ?_ (by positivity) ?_ (hex z ℓ hℓ1 le_rfl) hho hp hq hf hsp hsq).trans ?_
  · linarith
  · calc _ = Q * Cs * (ℓ ^ 4 * δ) := by ring
      _ ≤ 1 := by linarith
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc _ = 2 * Q * Cs * (ℓ ^ 2 * δ) := by ring
      _ ≤ 2 * Q * Cs * (ℓ ^ 4 * δ) := by gcongr
      _ ≤ _ := by linarith

end PlanarDrift

end
