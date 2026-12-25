module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Flow.Series.SeriesMean

/-! Assembly of `Flow.MeanProduct.Stmt`, Step 2 of Proposition 7.14 (§7.10): the form `𝖡` of the
mean
bond is that of the free bond up to two forms with the difference of the two bonds, which has the
additional factor `εK`. -/

public section

open Set

namespace PlanarDrift.FlowVariance

open FlowSeries

/-- The class `Λ` for a product of four factors. -/
private theorem four_le {g x y z w : ℝ} {a b c d : ℕ} (hg : g ∈ Ioo (0 : ℝ) 1) (hx : x ≤ logs a g)
    (hy0 : 0 ≤ y) (hy : y ≤ logs b g) (hz0 : 0 ≤ z) (hz : z ≤ logs c g) (hw0 : 0 ≤ w)
    (hw : w ≤ logs d g) : x * (y * z) * w ≤ logs ((a * (b * c + b + c) + a + (b * c + b + c)) * d +
      (a * (b * c + b + c) + a + (b * c + b + c)) + d) g :=
  mul_le_logs hg (mul_le_logs hg hx (mul_nonneg hy0 hz0) (mul_le_logs hg hy hz0 hz)) hw0 hw

/-- The decomposition of the form, if all series converge. -/
private theorem bondProduct_split {ℓ : ℕ} {Rm R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hC : Flow.CellProduct.Stmt) (hℓ : 1 ≤ ℓ) (x : Fin 2 → ℤ) (u u' : SourceSpace)
    (h1 : Summable fun y => cellProduct ((fun x => Rm x - R x) y u) (Rm (y - x) u'))
    (h2 : Summable fun y => cellProduct (R y u) ((fun x => Rm x - R x) (y - x) u'))
    (h3 : Summable fun y => cellProduct (R y u) (R (y - x) u')) :
    bondProduct Rm Rm x u u' = bondProduct (fun x => Rm x - R x) Rm x u u' +
      bondProduct R (fun x => Rm x - R x) x u u' + bondProduct R R x u u' := by
  obtain ⟨F, hF, -⟩ := hC ℓ hℓ
  unfold bondProduct
  rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
  refine tsum_congr fun y => ?_
  simp only [← hF, _root_.sub_apply, map_sub]
  abel

end PlanarDrift.FlowVariance

namespace PlanarDrift

open FlowSeries FlowVariance in
/-- Step 2 of Proposition 7.14 for the mean bond. -/
theorem Flow.MeanProduct.proof_of (H0 : Flow.CellProduct.Stmt) (H1 : Flow.BondProduct.Stmt)
    (H2 : Flow.FreeProduct.Stmt) (H3 : Flow.FreeBond.Stmt) (H4 : Flow.MeanBond.Stmt) :
    Flow.MeanProduct.Stmt := by
  intro L
  obtain ⟨C₀, H1⟩ := H1
  obtain ⟨CF, H2⟩ := H2
  obtain ⟨N, H3⟩ := exists_free H3 L
  obtain ⟨C₁, g₀, hg₀, H4⟩ := H4 L
  obtain ⟨NF, hNF⟩ := exists_free_const L CF
  obtain ⟨c₁, hc₁⟩ := exists_pow_le_logs L C₀
  obtain ⟨c₂, hc₂⟩ := exists_pow_le_logs (1 + L) 2
  set p := C₀ * c₁ + C₀ + c₁
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ g ∈ Ioo (0 : ℝ) 1, ∀ x y : ℝ, x ≤ logs p g → 0 ≤ y → y ≤ logs c₂ g →
      x * (logs C₁ g * logs C₁ g) * y ≤ logs a g :=
    ⟨_, fun g hg x y hx hy0 hy => four_le hg hx (logs_nn hg _) le_rfl (logs_nn hg _) le_rfl hy0 hy⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ g ∈ Ioo (0 : ℝ) 1, ∀ x y : ℝ, x ≤ logs p g → 0 ≤ y → y ≤ logs c₂ g →
      x * (logs N g * logs C₁ g) * y ≤ logs b g :=
    ⟨_, fun g hg x y hx hy0 hy => four_le hg hx (logs_nn hg _) le_rfl (logs_nn hg _) le_rfl hy0 hy⟩
  refine ⟨a + b + NF, g₀, hg₀, fun g σ K A ℓ R T hg hr hR hT x => ?_⟩
  have hg' := hr.g_mem
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith only [hK]
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hM := one_le_length hr
  have hM0 : 0 < K + ℓ := by linarith only [hM]
  obtain ⟨-, -, -, -, bm, bd⟩ := H4 g σ K A ℓ R T hg hr hR hT
  have bf := isBond_mono (H3 g σ K A ℓ R hr hR) le_rfl (logs_nn hg' N)
    (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4) hM0
  set Rm := meanBond (1 - (K ^ 2)⁻¹) R T
  set e := g ^ (49 / 100 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg hg'.1.le _
  have l1 := logs_nn hg' C₁
  have l2 := logs_nn hg' N
  have la := logs_nn hg' a
  have lb := logs_nn hg' b
  have lF := logs_nn hg' NF
  have lab := logs_add_le hg' a b
  have labF := logs_add_le hg' (a + b) NF
  -- the constant of the form
  have hx : C₀ * (ℓ : ℝ) ^ C₀ ≤ logs p g := mul_le_logs hg' (natCast_le_logs hg' C₀) (by positivity)
    ((pow_le_pow_left₀ (by positivity) hr.side_le C₀).trans (hc₁ g hg'))
  have lM := logs_nn hg' (1 + L)
  have hM2 : (K + ℓ) ^ 2 ≤ logs (1 + L) g ^ 2 * K ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hM0.le (length_add_le hr) 2
  have hA := ha g hg' _ _ hx (pow_nonneg lM 2) (hc₂ g hg')
  have hB := hb g hg' _ _ hx (pow_nonneg lM 2) (hc₂ g hg')
  obtain ⟨-, F, hF, hF'⟩ := H1 ℓ (K + ℓ) _ _ Rm Rm hℓ hM bm bm x
  obtain ⟨s1, F1, hF1, hF1'⟩ := H1 ℓ (K + ℓ) _ _ (fun x => Rm x - R x) Rm hℓ hM bd bm x
  obtain ⟨s2, F2, hF2, hF2'⟩ := H1 ℓ (K + ℓ) _ _ R (fun x => Rm x - R x) hℓ hM bf bd x
  obtain ⟨s3, -⟩ := H1 ℓ (K + ℓ) _ _ R R hℓ hM bf bf x
  refine ⟨⟨F, hF, hF'.trans ?_⟩, fun u u' hxu => ?_⟩
  · calc C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * logs C₁ g * (K + ℓ) ^ 2)
        ≤ C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * logs C₁ g * (logs (1 + L) g ^ 2 * K ^ 2)) := by gcongr
      _ = C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * logs C₁ g) * logs (1 + L) g ^ 2 * K ^ 2 := by ring
      _ ≤ logs (a + b + NF) g * K ^ 2 := by gcongr; linarith only [hA, lb, lF, lab, labF]
  have n1 : ‖F1‖ ≤ logs a g * (e * K ^ 3) := by
    refine hF1'.trans ?_
    calc C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * (e * K) * logs C₁ g * (K + ℓ) ^ 2)
        ≤ C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * (e * K) * logs C₁ g *
          (logs (1 + L) g ^ 2 * K ^ 2)) := by gcongr
      _ = C₀ * (ℓ : ℝ) ^ C₀ * (logs C₁ g * logs C₁ g) * logs (1 + L) g ^ 2 * (e * K ^ 3) := by ring
      _ ≤ _ := by gcongr
  have n2 : ‖F2‖ ≤ logs b g * (e * K ^ 3) := by
    refine hF2'.trans ?_
    calc C₀ * (ℓ : ℝ) ^ C₀ * (logs N g * (logs C₁ g * (e * K)) * (K + ℓ) ^ 2)
        ≤ C₀ * (ℓ : ℝ) ^ C₀ * (logs N g * (logs C₁ g * (e * K)) *
          (logs (1 + L) g ^ 2 * K ^ 2)) := by gcongr
      _ = C₀ * (ℓ : ℝ) ^ C₀ * (logs N g * logs C₁ g) * logs (1 + L) g ^ 2 * (e * K ^ 3) := by ring
      _ ≤ _ := by gcongr
  have q1 := (F1.le_opNorm₂ u u').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right n1 (norm_nonneg u)) (norm_nonneg u'))
  have q2 := (F2.le_opNorm₂ u u').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right n2 (norm_nonneg u)) (norm_nonneg u'))
  have q3 := (H2 σ K ℓ R hr.sigma_mem hK hr.three_le hR x u u' hxu).trans
    (mul_le_mul_of_nonneg_right (hNF g σ K A ℓ hr) (by positivity))
  rw [hF1, Real.norm_eq_abs] at q1
  rw [hF2, Real.norm_eq_abs] at q2
  rw [bondProduct_split H0 hℓ x u u' (s1 u u') (s2 u u') (s3 u u')]
  have r0 : 0 ≤ e * K ^ 3 := by positivity
  have r : (logs a g + logs b g) * (e * K ^ 3) + logs NF g ≤
      logs (a + b + NF) g * (e * K ^ 3 + 1) := by
    have t1 := mul_le_mul_of_nonneg_right (lab.trans ((le_add_of_nonneg_right lF).trans labF)) r0
    have t2 : logs NF g ≤ logs (a + b + NF) g := by linarith only [la, lb, lab, labF]
    linarith only [t1, t2]
  have r' := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ ‖u‖ * ‖u'‖)
  refine le_trans ?_ r'
  rw [abs_le] at q1 q2 q3 ⊢
  constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]

end PlanarDrift
