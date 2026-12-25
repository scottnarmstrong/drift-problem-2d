module

public import PlanarDrift.Proofs.Elliptic.Harmonic.WeakCore
public import PlanarDrift.Statements.Elliptic.Dual
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Step 2 of Proposition 6.9 in one small square `V`, §6.5: the bound (6.27) of `v_V - f̄`,
and the bound of the energy of `v_V`, by the numbers `E` (excess), `Y` (right side and `∇f̄`) and
`b` (the field `𝐆_ℓ`), all in units of the side of `V`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.HarmonicSq

open Norms

/-- The algebra of §6.5. -/
lemma small_numeric {C D E Y Z N F b w : ℝ} (hC : 0 < C) (hD : 0 < D) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hEw : 1 + E ≤ w) (hb : b ≤ Y)
    (hF : F ≤ C * (1 + E) * (Z + E * Y)) (hN : N ≤ D * (C * E * (Z + (1 + E) * Y) + b))
    (hZ2 : Z ^ 2 ≤ Y * F + Y * N) :
    N ≤ D * (C * (C + D * (C + 1) + 2) * (E * w * Y) + b) := by
  have hw : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  set a := w * Y with ha
  have ha0 : 0 ≤ a := by positivity
  have hYa : Y ≤ a := by rw [ha]; nlinarith
  have e1 : F ≤ C * (w * (Z + a)) := by
    have : (1 + E) * (Z + E * Y) ≤ w * (Z + a) := by
      refine mul_le_mul hEw ?_ (by positivity) hw0.le
      rw [ha]; gcongr; linarith
    calc F ≤ C * ((1 + E) * (Z + E * Y)) := by rw [← mul_assoc]; exact hF
      _ ≤ _ := by gcongr
  have e2 : E * (Z + (1 + E) * Y) ≤ E * (Z + a) := by rw [ha]; gcongr
  have e3 : N ≤ D * (C + 1) * (w * (Z + a)) := by
    have h1 : E * (Z + a) ≤ w * (Z + a) := by gcongr; linarith
    have h2 : b ≤ w * (Z + a) := by nlinarith
    calc N ≤ D * (C * (E * (Z + (1 + E) * Y)) + b) := by rw [← mul_assoc C]; exact hN
      _ ≤ D * (C * (w * (Z + a)) + w * (Z + a)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (e2.trans h1) hC.le) h2) hD.le
      _ = _ := by ring
  set S := C + D * (C + 1) with hS
  have hS0 : 0 < S := by positivity
  have e4 : Z ^ 2 ≤ S * a * (Z + a) := by
    calc Z ^ 2 ≤ Y * (C * (w * (Z + a))) + Y * (D * (C + 1) * (w * (Z + a))) :=
          hZ2.trans (add_le_add (by gcongr) (by gcongr))
      _ = _ := by rw [hS, ha]; ring
  have e5 : Z ≤ (S + 1) * a := by
    by_contra hcon
    have h1 := not_le.1 hcon
    have h2 : 0 < Z := lt_of_le_of_lt (by positivity) h1
    have h3 : (S + 1) * a * Z < Z * Z := mul_lt_mul_of_pos_right h1 h2
    have h4 : a * ((S + 1) * a) ≤ a * Z := mul_le_mul_of_nonneg_left h1.le ha0
    nlinarith
  calc N ≤ D * (C * (E * (Z + (1 + E) * Y)) + b) := by rw [← mul_assoc C]; exact hN
    _ ≤ D * (C * (E * ((S + 1) * a + a)) + b) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (e2.trans (by gcongr)) hC.le) le_rfl) hD.le
    _ = _ := by rw [ha]; ring

/-- (6.27) and the bound of the energy, §6.5. -/
theorem exists_small_core (hDu : TK.Dual.Stmt) : ∃ D : ℝ, 0 < D ∧
    ∀ (x : Plane) (l σ c₃ E Y b w : ℝ) (ρ k h v : Plane → ℝ) (q G : Plane → Plane), 0 < l →
    IsCoeff (openSquare x l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → 0 ≤ Y → 0 ≤ b → b ≤ Y →
    1 + E ≤ w → excess x l ρ k σ ≤ ENNReal.ofReal E →
    IsH1 (openSquare x l) h (∇ h) →
    (∀ φ, IsTest (openSquare x l) φ → σ * ∫ y in openSquare x l, ⟪∇ h y, ∇ φ y⟫ =
      c₃ * ∫ y in openSquare x l, h y * φ y) →
    IsH1 (openSquare x l) v q →
    IsH10 (openSquare x l) (fun y => v y - h y) (fun y => q y - ∇ h y) →
    MemLp G 2 (volume.restrict (openSquare x l)) →
    IsWeakSol (openSquare x l) ρ k (fun y => (-1 : ℝ) • G y) (fun y => c₃ * h y) q →
    ENNReal.ofReal l * posNorm (1 / 10) x l G ≤ ENNReal.ofReal b →
    ENNReal.ofReal l * posNorm (1 / 10) x l (∇ h) ≤ ENNReal.ofReal Y →
    divNorm (1 / 10) x l (flux ρ k q) ≤ ENNReal.ofReal Y →
    funNorm (1 / 10) x l (fun y => v y - h y) (fun y => q y - ∇ h y) ≤
      ENNReal.ofReal (D * (E * w * Y + b)) := by
  obtain ⟨C, hC, hDu⟩ := hDu
  obtain ⟨D, hD, hN⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨D * (C * (C + D * (C + 1) + 2) + 1), by positivity, ?_⟩
  intro x l σ c₃ E Y b w ρ k h v q G hl hc hσ hE hY hb hbY hEw hex hh hs hv h0 hG hsol hGb hhY hdiv
  obtain ⟨d1, d2⟩ := hDu x l σ E Y ρ k hl hc hσ hE hY hex v q hv hdiv
  have hF := hc.memLp_flux hv.gradMemLp
  have hR : MemLp (fun y => flux ρ k q y - σ • q y) 2 (volume.restrict (openSquare x l)) :=
    hF.sub (hv.gradMemLp.const_smul σ)
  set Z := energyNorm (openSquare x l) ρ q with hZdef
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  -- the equation of `v - h`
  have hweak : IsWeakSol (openSquare x l) (fun _ => σ) 0
      (fun y => (flux ρ k q y - σ • q y) - G y)
      (fun y => (0 : Plane → ℝ) y - 0 * (v y - h y)) (fun y => q y - ∇ h y) := by
    intro φ hφ
    have m1 := hφ.memLp_gradient 2 (volume.restrict (openSquare x l))
    have m2 := hφ.memLp 2 (volume.restrict (openSquare x l))
    have i1 := integrable_inner hF m1
    have i2 := integrable_inner hv.gradMemLp m1
    have i3 := integrable_inner hh.gradMemLp m1
    have i4 := integrable_inner hG m1
    have i5 : Integrable (fun y => h y * φ y) (volume.restrict (openSquare x l)) :=
      hh.memLp.integrable_mul m2
    have e1 : ∫ y in openSquare x l, ⟪flux ρ k q y, ∇ φ y⟫ =
        c₃ * (∫ y in openSquare x l, h y * φ y) + ∫ y in openSquare x l, ⟪G y, ∇ φ y⟫ := by
      rw [hsol φ hφ, ← integral_const_mul, ← integral_add (i5.const_mul c₃) i4]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [real_inner_smul_left]; ring
    have e2 : ∫ y in openSquare x l, ⟪flux (fun _ => σ) 0 (fun y => q y - ∇ h y) y, ∇ φ y⟫ =
        σ * (∫ y in openSquare x l, ⟪q y, ∇ φ y⟫) -
          σ * ∫ y in openSquare x l, ⟪∇ h y, ∇ φ y⟫ := by
      simp only [flux_const, real_inner_smul_left, inner_sub_left, integral_const_mul]
      rw [integral_sub i2 i3, mul_sub]
    have e3 : ∫ y in openSquare x l, (((0 : Plane → ℝ) y - 0 * (v y - h y)) * φ y -
        ⟪(flux ρ k q y - σ • q y) - G y, ∇ φ y⟫) =
        (∫ y in openSquare x l, ⟪G y, ∇ φ y⟫) - ((∫ y in openSquare x l, ⟪flux ρ k q y, ∇ φ y⟫) -
          σ * ∫ y in openSquare x l, ⟪q y, ∇ φ y⟫) := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul σ),
        ← integral_sub i4 (by exact i1.sub (i2.const_mul σ))]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [inner_sub_left, real_inner_smul_left, Pi.zero_apply]
      ring
    rw [e2, e3, e1, hs φ hφ]
    ring
  -- the numbers
  have hNt := funNorm_ne_top hl (1 / 10) h0.toIsH1
  set N := (funNorm (1 / 10) x l (fun y => v y - h y) (fun y => q y - ∇ h y)).toReal with hNdef
  have hNe := (ENNReal.ofReal_toReal hNt).symm
  have hFt : ENNReal.ofReal l * negNorm (1 / 10) x l (flux ρ k q) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (negNorm_ne_top hl _ hF)
  set F := (ENNReal.ofReal l * negNorm (1 / 10) x l (flux ρ k q)).toReal with hFdef
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hFe := (ENNReal.ofReal_toReal hFt).symm
  have n1 : F ≤ C * (1 + E) * (Z + E * Y) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (le_add_self.trans d2)
  have n2 : N ≤ D * (C * E * (Z + (1 + E) * Y) + b) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (hN x l σ 0 hl hσ le_rfl _ 0 _ _ (hR.sub hG) MemLp.zero h0 hweak).trans ?_
    have z0 : negNorm (1 / 10) x l (0 : Plane → ℝ) = 0 := negNorm_zero (E := ℝ) _
    have t1 := negNorm_sub_le (z := x) (l := l) (1 / 10) hR hG
    have t2 := negNorm_le_posNorm hl (1 / 10) (1 / 10) hG
    rw [z0, mul_zero, add_zero, ENNReal.ofReal_mul hD.le, mul_assoc, ENNReal.ofReal_mul hD.le,
      ENNReal.ofReal_add (by positivity) hb]
    refine mul_le_mul_right ((mul_le_mul_right (t1.trans (add_le_add le_rfl t2)) _).trans ?_) _
    rw [mul_add]
    exact add_le_add d1 hGb
  have n3 : Z ^ 2 ≤ Y * F + Y * N := by
    have m1 := integrable_inner hF hh.gradMemLp
    have m2 := integrable_inner hF h0.gradMemLp
    have s1 : ∫ y in openSquare x l, ⟪flux ρ k q y, ∇ h y⟫ ≤ Y * F := by
      rw [Hoelder.setIntegral_eq_sq_mul hl, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hY, ← hFe, ENNReal.ofReal_pow hl.le]
      have hp : posNorm (1 / 10) x l (∇ h) ≠ ∞ := ne_top_of_mul_le hl hhY
      calc _ ≤ ENNReal.ofReal l ^ 2 * (negNorm (1 / 10) x l (flux ρ k q) *
            posNorm (1 / 10) x l (∇ h)) := mul_le_mul_right (pairing_le hl _ hp) _
        _ = (ENNReal.ofReal l * posNorm (1 / 10) x l (∇ h)) *
            (ENNReal.ofReal l * negNorm (1 / 10) x l (flux ρ k q)) := by ring
        _ ≤ _ := mul_le_mul_left hhY _
    have s2 := le_of_divNorm_le hl hY hdiv h0
    rw [hZdef, energyNorm_sq hc q]
    have e : ∫ y in openSquare x l, ⟪flux ρ k q y, q y⟫ =
        (∫ y in openSquare x l, ⟪flux ρ k q y, ∇ h y⟫) +
          ∫ y in openSquare x l, ⟪flux ρ k q y, q y - ∇ h y⟫ := by
      rw [← integral_add m1 m2]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [inner_sub_right]; ring
    rw [e]
    exact add_le_add s1 s2
  have hw : 0 ≤ w := by linarith
  rw [hNe]
  refine ENNReal.ofReal_le_ofReal
    ((small_numeric hC hD hE hY hZ hEw hbY n1 n2 n3).trans ?_)
  have p1 : 0 ≤ E * w * Y := by positivity
  have p2 : 0 ≤ C * (C + D * (C + 1) + 2) := by positivity
  rw [mul_assoc D]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  nlinarith [mul_nonneg p2 hb]

end PlanarDrift.HarmonicSq
