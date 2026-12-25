module

public import PlanarDrift.Proofs.Bg.Elementary.Iteration
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Proposition 6.7 from its inner statements: the energy estimate (6.25) from the
inequality of Step 2, §6.4, and the proposition from (6.25) and Step 3, §6.4. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open Norms

/-- (6.25) from `TK.CaccioppoliStep`, the iteration, `TK.Absorbed` and `TK.Dual`. -/
theorem TK.InteriorEnergy.proof_of (hG : TK.GridChange.Stmt) (hS : TK.SquaresCover.Stmt)
    (hA : TK.Absorbed.Stmt) (hI : TK.CaccioppoliStep.Stmt) (hD : TK.Dual.Stmt) :
    TK.InteriorEnergy.Stmt := by
  intro K
  rcases lt_or_ge K 0 with hK | hK
  · exact ⟨1, one_pos, fun z L σ E ρ k e _ _ _ h1 h2 => absurd (h1.trans h2) (not_le.2 hK)⟩
  obtain ⟨Cs, hCs, hS⟩ := restrict_excess hS
  obtain ⟨Cr, hCr, hR⟩ := restrict_norms hG (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    one_le_two
  obtain ⟨Ci, hCi, hI⟩ := hI K
  obtain ⟨Ct, hCt, hT⟩ := Bg.Iteration.proof (1 / 2) Ci (by norm_num) (by norm_num) hCi.le
  obtain ⟨Ca, hCa, hA⟩ := hA ((Cs + 7 / 3) * K)
  obtain ⟨Cd, hCd, hD⟩ := hD
  -- the bound of the energy is `Ce * M`
  set Ce := √(Ct * Ci * (1 / 3) ^ (-Ci)) with hCe
  have hCe0 : 0 ≤ Ce := Real.sqrt_nonneg _
  set a := 7 / 3 * Cr
  have ha : 0 < a := by positivity
  set y := Ce + Ca * a
  have hy : 0 < y := by positivity
  refine ⟨Ca * (Ce + a) + y + Ce + Cd * Cs * (Ce + (1 + Cs * K) * y), by positivity, ?_⟩
  intro z L σ E ρ k e hL hc hσ hE hEK hex he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg
  have hl : 0 < 7 / 3 * L := by positivity
  have h73 : 7 / 3 * L ≤ 3 * L := by linarith only [hL]
  have h32 : 3 * L ≤ 2 * (7 / 3 * L) := by linarith only [hL]
  have hsub : openSquare z (7 / 3 * L) ⊆ openSquare z (3 * L) := Hoelder.openSquare_mono z h73
  have hcW := hc.mono hsub
  have hfW : IsH1 (openSquare z (7 / 3 * L)) f p :=
    hf z _ (closure_square_subset z (by linarith only [hL]))
  set Z := energyNorm (openSquare z (7 / 3 * L)) ρ p with hZdef
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  -- Step 1: the energy
  have hZM : Z ≤ Ce * M := by
    have hH : ∀ t, t < 3 → IsH1 (openSquare z (t * L)) f p := fun t ht =>
      hf z _ (closure_square_subset z (mul_lt_mul_of_pos_right ht hL))
    have hbd : ∀ t ∈ Icc (7 / 3 : ℝ) (8 / 3), 0 ≤ energyNorm (openSquare z (t * L)) ρ p ^ 2 ∧
        energyNorm (openSquare z (t * L)) ρ p ^ 2 ≤
          energyNorm (openSquare z (8 / 3 * L)) ρ p ^ 2 := fun t ht => by
      refine ⟨sq_nonneg _, pow_le_pow_left₀ (energyNorm_nonneg _ _ _) ?_ 2⟩
      exact energyNorm_mono (hc.mono (Hoelder.openSquare_mono z
          (mul_le_mul_of_nonneg_right (by linarith only [ht.2]) hL.le)))
        (hH _ (by norm_num)).gradMemLp
        (Hoelder.openSquare_mono z (mul_le_mul_of_nonneg_right ht.2 hL.le))
    have := hT (7 / 3) (8 / 3) (Ci * M ^ 2) _ (fun t => energyNorm (openSquare z (t * L)) ρ p ^ 2)
      (by norm_num) (by positivity) hbd fun s t hs hst ht => by
        refine (hI z L σ ρ k e hL hc hσ (hex.trans (ENNReal.ofReal_le_ofReal hEK)) he c₁ c₂ c₃
          h1 h2 h3 g f p M hM hf hsol hfg s t
          (le_trans (by norm_num) hs) hst (ht.trans_lt (by norm_num))).trans
          (le_of_eq (by ring))
    refine (Real.le_sqrt_of_sq_le (y := Ct * Ci * (1 / 3) ^ (-Ci) * M ^ 2) ?_).trans (le_of_eq ?_)
    · refine this.trans (le_of_eq ?_)
      rw [show (8 / 3 - 7 / 3 : ℝ) = 1 / 3 by norm_num]
      ring
    · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]
  -- from here on only the sign of `Ce` is used
  clear_value Ce
  -- the hypotheses in the square `(7/3)□`
  have hexW : excess z (7 / 3 * L) ρ k σ ≤ ENNReal.ofReal (Cs * E) :=
    hS z z (3 * L) (7 / 3 * L) σ E ρ k hl h32 (by linarith only [hσ.1]) hE hsub (by positivity)
      hc hex
  have hCsE : Cs * E ≤ Cs * K := mul_le_mul_of_nonneg_left hEK hCs.le
  have heW : ENNReal.ofReal (7 / 3 * L) * holderNorm (1 / 8) z (7 / 3 * L) e ≤
      ENNReal.ofReal ((Cs + 7 / 3) * K) := by
    have : ENNReal.ofReal (7 / 3 * L) * holderNorm (1 / 8) z (7 / 3 * L) e ≤
        ENNReal.ofReal (7 / 3 * K) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine mul_le_mul_right (le_trans (mul_le_mul_right ?_ _) he) _
      exact holderNorm_restrict (by norm_num) hl.le h73 hsub e
    exact this.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [hCs]) hK))
  have hMW : avgNorm 2 z (7 / 3 * L) f + ENNReal.ofReal (7 / 3 * L) *
      posNorm (1 / 10) z (7 / 3 * L) g ≤ ENNReal.ofReal (a * M) := by
    have e1 : avgNorm 2 z (7 / 3 * L) f ≤ ENNReal.ofReal a * avgNorm 2 z (3 * L) f := by
      refine (avgNorm_restrict (by positivity) hl hsub f).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal ?_) _)
      rw [mul_div_mul_right _ _ hL.ne']
      simp only [a]; linarith only [hCr]
    have e2 : ENNReal.ofReal (7 / 3 * L) * posNorm (1 / 10) z (7 / 3 * L) g ≤
        ENNReal.ofReal a * (ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g) := by
      refine (mul_le_mul_right (hR Plane z z (3 * L) (7 / 3 * L) hl h73 h32
        hsub g).1 _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul ha.le]
      congr 2
      simp only [a]; ring
    refine (add_le_add e1 e2).trans ?_
    rw [← mul_add, ENNReal.ofReal_mul ha.le]
    exact mul_le_mul_right hfg _
  have hsolW : IsPerturbedSol (openSquare z (7 / 3 * L)) ρ k e c₁ c₂ c₃ g f p :=
    weakSol_restrict h73 hsol
  have h3W : |c₃| * (7 / 3 * L) ^ 2 ≤ 90 := by
    linarith only [h3, mul_nonneg (abs_nonneg c₃) (sq_nonneg L)]
  obtain ⟨b1, b2⟩ := hA z (7 / 3 * L) σ ρ k e hl hcW hσ
    (hexW.trans (ENNReal.ofReal_le_ofReal (by linarith only [hCsE, hK]))) heW c₁ c₂ c₃ h1 h2 h3W
    g f p (a * M) (by positivity) hfW hsolW hMW
  have b3 : divNorm (1 / 10) z (7 / 3 * L) (flux ρ k p) ≤ ENNReal.ofReal (y * M) := by
    refine ((le_add_right le_rfl).trans (b2 1 one_pos le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Real.one_rpow, y]; linarith only [hZM]
  have b4 : funNorm (1 / 10) z (7 / 3 * L) f p ≤ ENNReal.ofReal (Ca * (Ce + a) * M) := by
    refine ((le_add_right le_rfl).trans b1).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hZM hCa.le
    linarith only [this]
  constructor
  · refine (add_le_add (add_le_add b4 b3) (ENNReal.ofReal_le_ofReal hZM)).trans ?_
    have x1 : 0 ≤ Ca * (Ce + a) * M := mul_nonneg (mul_nonneg hCa.le (add_nonneg hCe0 ha.le)) hM
    have x2 : 0 ≤ y * M := mul_nonneg hy.le hM
    rw [← ENNReal.ofReal_add x1 x2,
      ← ENNReal.ofReal_add (add_nonneg x1 x2) (mul_nonneg hCe0 hM)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM
  · have := (hD z (7 / 3 * L) σ (Cs * E) (y * M) ρ k hl hcW hσ (by positivity) (by positivity) hexW
      f p hfW b3).1
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hL])) _).trans
      (this.trans (ENNReal.ofReal_le_ofReal ?_))
    calc Cd * (Cs * E) * (Z + (1 + Cs * E) * (y * M))
        ≤ Cd * (Cs * E) * (Ce * M + (1 + Cs * K) * (y * M)) :=
          mul_le_mul_of_nonneg_left (add_le_add hZM (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl hCsE) (mul_nonneg hy.le hM)))
            (mul_nonneg hCd.le (mul_nonneg hCs.le hE))
      _ = Cd * Cs * (Ce + (1 + Cs * K) * y) * (E * M) := by ring
      _ ≤ (Ca * (Ce + a) + y + Ce + Cd * Cs * (Ce + (1 + Cs * K) * y)) * (E * M) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = _ := by ring

/-- Proposition 6.7 from (6.25), `TK.SupBound` and `TK.ContinuousVersion`. -/
theorem TK.Interior.proof_of (hG : TK.GridChange.Stmt) (hS : TK.SquaresCover.Stmt)
    (hE : TK.InteriorEnergy.Stmt) (hB : TK.SupBound.Stmt) (hV : TK.ContinuousVersion.Stmt) :
    TK.Interior.Stmt := by
  intro K
  rcases lt_or_ge K 0 with hK | hK
  · exact ⟨1, one_pos, fun z L σ E ρ k e _ _ _ h1 h2 => absurd (h1.trans h2) (not_le.2 hK)⟩
  obtain ⟨Cs, hCs, hS⟩ := restrict_excess hS
  obtain ⟨Cr, hCr, hR⟩ := restrict_norms hG (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    one_le_two
  obtain ⟨Cf, hCf, hF⟩ := restrict_funNorm hG (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    one_le_two
  obtain ⟨C₁, hC₁, hE⟩ := hE K
  obtain ⟨C₂, hC₂, hB⟩ := hB (Cs * K) (1 / 14) (by norm_num)
  refine ⟨(C₂ + Cf + 1 + Cr) * C₁, by positivity, ?_⟩
  intro z L σ E ρ k e hL hc hσ hE0 hEK hex he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg
  have hl : 0 < 7 / 3 * L := by positivity
  have h73 : 7 / 3 * L ≤ 3 * L := by linarith only [hL]
  have h32 : 3 * L ≤ 2 * (7 / 3 * L) := by linarith only [hL]
  have h76 : 2 * L ≤ 7 / 3 * L := by linarith only [hL]
  have h67 : 7 / 3 * L ≤ 2 * (2 * L) := by linarith only [hL]
  have hsub : openSquare z (7 / 3 * L) ⊆ openSquare z (3 * L) := Hoelder.openSquare_mono z h73
  have hsub2 : openSquare z (2 * L) ⊆ openSquare z (7 / 3 * L) := Hoelder.openSquare_mono z h76
  have hcW := hc.mono hsub
  have hfW : IsH1 (openSquare z (7 / 3 * L)) f p :=
    hf z _ (closure_square_subset z (by linarith only [hL]))
  obtain ⟨b1, b2⟩ := hE z L σ E ρ k e hL hc hσ hE0 hEK hex he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf
    hsol hfg
  have hexW : excess z (7 / 3 * L) ρ k σ ≤ ENNReal.ofReal (Cs * K) :=
    (hS z z (3 * L) (7 / 3 * L) σ E ρ k hl h32 (by linarith only [hσ.1]) hE0 hsub
      (by positivity) hc hex).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hgtop : posNorm (1 / 10) z (3 * L) g ≠ ∞ :=
    ne_top_of_mul_le hL ((le_add_left le_rfl).trans hfg)
  obtain ⟨f', hf'c, hf'⟩ := hV z (3 * L) ρ k e c₁ c₂ c₃ g f p (by positivity) hc
    (ne_top_of_mul_le hL he) hgtop hf hsol
  have hf'W : f' =ᵐ[volume.restrict (openSquare z (7 / 3 * L))] f :=
    ae_restrict_of_ae_restrict_of_subset hsub hf'
  have b3 : funNorm (1 / 10) z (7 / 3 * L) f p ≤ ENNReal.ofReal (C₁ * M) :=
    (le_add_right (le_add_right le_rfl)).trans b1
  have hsup : ∀ x ∈ openSquare z (2 * L), ‖f' x‖ ≤ C₂ * (C₁ * M) := fun x hx =>
    hB z (7 / 3 * L) σ (C₁ * M) ρ k hl hcW hσ hexW (by positivity) f' p
      (hfW.congr_ae hf'W.symm EventuallyEq.rfl) (hf'c.mono hsub)
      ((funNorm_congr _ hf'W EventuallyEq.rfl).trans_le b3)
      ((le_add_right (le_add_left le_rfl)).trans b1) x
      (square_subset_of_mem hx (by linarith only [hL]))
  have c1 : avgNorm ∞ z (2 * L) f ≤ ENNReal.ofReal (C₂ * (C₁ * M)) := by
    rw [avgNorm_congr (ae_restrict_of_ae_restrict_of_subset hsub2 hf'W.symm)]
    exact avgNorm_top_le ((hf'c.mono (hsub2.trans hsub)).aestronglyMeasurable
      (isOpen_openSquare _ _).measurableSet) hsup
  have c2 : funNorm (1 / 10) z (2 * L) f p ≤ ENNReal.ofReal (Cf * (C₁ * M)) := by
    refine (hF z z (7 / 3 * L) (2 * L) (by positivity) h76 h67 hsub2 f
      p).trans ?_
    rw [ENNReal.ofReal_mul (by linarith only [hCf])]
    exact mul_le_mul_right b3 _
  have c3 : ENNReal.ofReal (energyNorm (openSquare z (2 * L)) ρ p) ≤ ENNReal.ofReal (C₁ * M) :=
    (ENNReal.ofReal_le_ofReal (energyNorm_mono hcW hfW.gradMemLp hsub2)).trans
      ((le_add_left le_rfl).trans b1)
  have hCr0 : 0 ≤ Cr := by linarith only [hCr]
  have hCf0 : 0 ≤ Cf := by linarith only [hCf]
  constructor
  · refine (add_le_add (add_le_add c1 c2) c3).trans ?_
    have x3 : 0 ≤ C₁ * M := mul_nonneg hC₁.le hM
    have x1 : 0 ≤ C₂ * (C₁ * M) := mul_nonneg hC₂.le x3
    have x2 : 0 ≤ Cf * (C₁ * M) := mul_nonneg hCf0 x3
    rw [← ENNReal.ofReal_add x1 x2, ← ENNReal.ofReal_add (add_nonneg x1 x2) x3]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ Cr * (C₁ * M) := by positivity
    linarith only [this]
  · refine (mul_le_mul_right (hR Plane z z (7 / 3 * L) (2 * L) (by positivity) h76
      h67 hsub2 _).2 _).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_right b2 _).trans ?_
    rw [← ENNReal.ofReal_mul hCr0]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (C₂ + Cf + 1) * (C₁ * E * M) := by positivity
    linarith only [this]

end PlanarDrift
