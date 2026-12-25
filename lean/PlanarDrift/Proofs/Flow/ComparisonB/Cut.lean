module

public import PlanarDrift.Proofs.Flow.ComparisonB.Tools
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Closing.Flow2
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Close.Stmt`, §7.7: the product of a datum with a cut-off function, and the norm
of the data of `φ (𝖯_θ N - N - c)`, by `Flow.Regular.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSpace (eq_of_fn fn_sub)

namespace PlanarDrift.FlowClose

private theorem holderNorm_smul_id_le {χ : Plane → ℝ} {B l : ℝ} (hl : 0 < l) (hB0 : 0 ≤ B)
    (hχ : ContDiff ℝ 1 χ) (hB : ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) :
    holderNorm 1 0 l (fun x => χ x • ContinuousLinearMap.id ℝ Plane) ≤
      ENNReal.ofReal ((1 + l) * B) := by
  have h1 (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Plane‖ ≤ |c| := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 (x y : Plane) : |χ x - χ y| ≤ B * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hB x).2) (mem_univ y) (mem_univ x)
  rw [show (1 + l) * B = B + l * B by ring, ENNReal.ofReal_add hB0 (by positivity),
    ENNReal.ofReal_mul hl.le, holderNorm, Real.rpow_one]
  refine add_le_add (iSup₂_le fun x _ => ?_) (mul_le_mul_right (iSup₂_le fun x _ =>
    iSup₂_le fun y _ => ?_) _)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (hB x).1)
  · rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    have e : χ x • ContinuousLinearMap.id ℝ Plane - χ y • ContinuousLinearMap.id ℝ Plane =
        (χ x - χ y) • ContinuousLinearMap.id ℝ Plane := (sub_smul _ _ _).symm
    rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (h2 x y))

theorem gradient_mul {χ f : Plane → ℝ} (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f) (x : Plane) :
    ∇ (fun x => χ x * f x) x = χ x • ∇ f x + f x • ∇ χ x := by
  have h1 := (hχ.differentiable (by simp) x).hasFDerivAt
  have h2 := (hf.differentiable (by simp) x).hasFDerivAt
  have h3 : fderiv ℝ (fun x => χ x * f x) x = χ x • fderiv ℝ f x + f x • fderiv ℝ χ x :=
    (h1.mul h2).fderiv
  rw [gradient, h3, map_add, map_smul, map_smul]
  rfl

/-- The product with a function of class `C¹` in the norm of the data. -/
theorem exists_cut_norm : ∃ C : ℝ, 0 < C ∧ ∀ (l B : ℝ) (χ f : Plane → ℝ), 1 ≤ l →
    ∀ (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f), (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) →
    ‖LocalSpace.ofContDiff l (fun x => χ x * f x) (hχ.mul hf)‖ ≤
      C * l * B * ‖LocalSpace.ofContDiff l f hf‖ := by
  obtain ⟨C₀, hC₀, hP⟩ := TK.Product.proof (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl
  refine ⟨2 + 2 * C₀, by positivity, fun l B χ f hl hχ hf hB => ?_⟩
  have hl0 : 0 < l := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hm := LocalSpace.isH1_of_contDiff (hχ.mul hf) 0 l
  have h := LocalSpace.isH1_of_contDiff hf 0 l
  have hg : Continuous (∇ χ) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hχ.continuous_fderiv (by simp))
  set F := funNorm (1 / 10) 0 l f (∇ f) with hF
  have hFt : F ≠ ∞ := Norms.funNorm_ne_top hl0 _ h
  have m1 : MemLp (fun x => χ x • ∇ f x) 2 (volume.restrict (openSquare 0 l)) := by
    refine h.gradMemLp.of_le_mul (c := B) (hχ.continuous.aestronglyMeasurable.smul
      h.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have m2 : MemLp (fun x => f x • ∇ χ x) 2 (volume.restrict (openSquare 0 l)) := by
    refine h.memLp.of_le_mul (c := B) (h.memLp.aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have hae {E : Type} [NormedAddCommGroup E] {g : Plane → E}
      (hg : MemLp g 2 (volume.restrict (openSquare 0 l))) :
      AEStronglyMeasurable g (squareMeasure 0 l) :=
    ((Norms.memLp_squareMeasure_iff hl0).2 hg).aestronglyMeasurable
  have a1 : avgNorm 2 0 l (fun x => χ x * f x) ≤ ENNReal.ofReal B * avgNorm 2 0 l f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae hm.memLp) (.of_forall fun x => ?_) 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have a2 : avgNorm 2 0 l (fun x => f x • ∇ χ x) ≤ ENNReal.ofReal B * avgNorm 2 0 l f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae m2) (.of_forall fun x => ?_) 2
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have a3 := (hP Plane Plane 0 l ((1 + l) * B) hl0 _ (holderNorm_smul_id_le hl0 hB0 hχ hB) (∇ f)).2
  simp only [smul_apply, ContinuousLinearMap.id_apply] at a3
  have a4 : negNorm (1 / 10) 0 l (∇ fun x => χ x * f x) ≤
      ENNReal.ofReal (C₀ * ((1 + l) * B)) * negNorm (1 / 10) 0 l (∇ f) +
        ENNReal.ofReal B * avgNorm 2 0 l f := by
    rw [funext (gradient_mul hχ hf)]
    exact (Norms.negNorm_add_le _ m1 m2).trans (add_le_add a3
      ((Norms.negNorm_le_avgNorm hl0 _ m2).trans a2))
  have f1 : avgNorm 2 0 l f ≤ F := le_self_add
  have f2 : ENNReal.ofReal l * negNorm (1 / 10) 0 l (∇ f) ≤ F := le_add_self
  have key : funNorm (1 / 10) 0 l (fun x => χ x * f x) (∇ fun x => χ x * f x) ≤
      ENNReal.ofReal ((2 + 2 * C₀) * l * B) * F := by
    rw [funNorm]
    calc _ ≤ ENNReal.ofReal B * F + (ENNReal.ofReal (C₀ * ((1 + l) * B)) * F +
          ENNReal.ofReal (l * B) * F) := by
          refine add_le_add (a1.trans (by gcongr)) ((mul_le_mul_right a4 _).trans ?_)
          rw [mul_add]
          refine add_le_add ?_ ?_
          · rw [mul_left_comm]; gcongr
          · rw [← mul_assoc, ← ENNReal.ofReal_mul hl0.le]; gcongr
      _ = ENNReal.ofReal (B + (C₀ * ((1 + l) * B) + l * B)) * F := by
          rw [ENNReal.ofReal_add hB0 (by positivity), ENNReal.ofReal_add (by positivity)
            (by positivity)]
          ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have k1 : B ≤ l * B := le_mul_of_one_le_left hB0 hl
          have k2 : C₀ * B ≤ C₀ * (l * B) := mul_le_mul_of_nonneg_left k1 hC₀.le
          nlinarith
  rw [LocalSpace.ofContDiff, LocalSpace.norm_ofH1, LocalSpace.ofContDiff, LocalSpace.norm_ofH1]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFt) key).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The function `ofContDiff` of a difference with a constant. -/
theorem fn_ofContDiff {l : ℝ} (hl : 0 < l) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    (LocalSpace.ofContDiff l f hf).fn =ᵐ[volume.restrict (openSquare 0 l)] f :=
  FlowSpace.fn_ofH1 hl _

theorem eLpNorm_le_of_sup {l Q : ℝ} (hl : 0 < l) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare 0 l)))
    (h : ∀ x ∈ openSquare 0 l, |f x| ≤ Q) :
    eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal (l * Q) := by
  rw [eLpNorm_eq_avgNorm hl, ENNReal.ofReal_mul hl.le]
  gcongr
  exact FlowComparison.avgNorm_le_of_forall hl hf h 2

/-- The norm of the datum of `χ (𝖯_θ N - N - c)`, if the cells are good and the functions are at
most `Q`. -/
theorem exists_datum_bound : ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ ∀ (a σ K Q B c : ℝ) (b : Plane → Plane)
    (ℓ : ℕ), 0 ≤ a → Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → Odd ℓ → 3 ≤ ℓ →
    1 ≤ K → IsGoodCells a b σ δ 0 (ℓ + 2) → ∀ χ N u : Plane → ℝ, ContDiff ℝ 1 χ →
    ContDiff ℝ 1 N → ContDiff ℝ 1 u →
    IsWeakDriftSol univ a b (K ^ 2)⁻¹ (fun x => (K ^ 2)⁻¹ * N x) u (∇ u) →
    (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) →
    (∀ x ∈ openSquare 0 (ℓ + 2), |N x| + ‖fderiv ℝ N x‖ ≤ Q) →
    (∀ x ∈ openSquare 0 (ℓ + 2), |u x - N x - c| ≤ Q) → |c| ≤ Q →
    ∀ h : ContDiff ℝ 1 fun x => χ x * (u x - N x - c),
    ‖LocalSpace.ofContDiff ℓ (fun x => χ x * (u x - N x - c)) h‖ ≤ n * (ℓ : ℝ) ^ n * B * Q := by
  obtain ⟨δ, C, hδ, hR⟩ := Flow.Regular.proof
  obtain ⟨C₁, hC₁, hcut⟩ := exists_cut_norm
  obtain ⟨n, hn⟩ := exists_nat_ge (C₁ * (10 * C + 4))
  refine ⟨δ, max n (C + 2), hδ, fun a σ K Q B c b ℓ ha hb hb1 hσ hodd hℓ hK hg χ N u hχ hN hu hsol
    hB hNQ hv hc h => ?_⟩
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hQ : 0 ≤ Q := (abs_nonneg _).trans hc
  have hsub : openSquare (0 : Plane) ℓ ⊆ openSquare 0 (ℓ + 2) := fun x hx i =>
    (hx i).trans (by linarith)
  have hK2 : (K ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hK)⟩
  have hub : ∀ x ∈ openSquare 0 (ℓ + 2 : ℝ), |u x| ≤ 3 * Q := fun x hx => by
    have h1 := hNQ x hx
    have h2 := hv x hx
    have h3 := norm_nonneg (fderiv ℝ N x)
    have h4 : u x = (u x - N x - c) + N x + c := by ring
    rw [h4]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have r1 := hR a σ (K ^ 2)⁻¹ Q b 0 ℓ ha hb hb1 hσ hK2 hodd hℓ hg N u (∇ u) hN hNQ
    (LocalSpace.isH1_of_contDiff hu 0 _) (KilledB.weakSol_mono (subset_univ _) hsol)
  have r2 := eLpNorm_le_of_sup (by linarith : (0 : ℝ) < ℓ + 2)
    hu.continuous.aestronglyMeasurable hub
  have r3 : ‖LocalSpace.ofContDiff ℓ u hu‖ ≤ C * (ℓ : ℝ) ^ C * (10 * ℓ * Q) := by
    rw [LocalSpace.ofContDiff, LocalSpace.norm_ofH1]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (r1.trans ?_)
    rw [ENNReal.ofReal_mul (p := C * (ℓ : ℝ) ^ C) (by positivity)]
    gcongr
    refine (add_le_add r2 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hQ]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hNc : ContDiff ℝ 1 fun x => N x + c := hN.add contDiff_const
  have r4 : ‖LocalSpace.ofContDiff ℓ (fun x => N x + c) hNc‖ ≤ 4 * ℓ * Q := by
    refine (FlowSeries.norm_ofContDiff_le hℓ0 hNc (a := 2 * Q) (c := Q) (by positivity) hQ
      (fun x hx => ?_) fun x hx => ?_).trans (by nlinarith)
    · have h1 := hNQ x (hsub hx)
      have h3 := norm_nonneg (fderiv ℝ N x)
      refine (abs_add_le _ _).trans ?_
      linarith
    · have h1 := hNQ x (hsub hx)
      rw [Basic.norm_gradient_eq, fderiv_add_const]
      linarith [abs_nonneg (N x)]
  have hvc : ContDiff ℝ 1 fun x => u x - N x - c := (hu.sub hN).sub contDiff_const
  have r5 : LocalSpace.ofContDiff ℓ (fun x => u x - N x - c) hvc =
      LocalSpace.ofContDiff ℓ u hu - LocalSpace.ofContDiff ℓ (fun x => N x + c) hNc := by
    refine eq_of_fn hℓ0 ?_
    filter_upwards [fn_ofContDiff hℓ0 hvc, fn_ofContDiff hℓ0 hu, fn_ofContDiff hℓ0 hNc,
      ae_restrict_of_ae (fn_sub hℓ0 (LocalSpace.ofContDiff ℓ u hu)
        (LocalSpace.ofContDiff ℓ (fun x => N x + c) hNc))] with x h1 h2 h3 h4
    rw [h1, h4, h2, h3]; ring
  have r6 := hcut ℓ B χ _ hℓ1 hχ hvc hB
  rw [r5] at r6
  refine r6.trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add r3 r4))
    (by positivity)).trans ?_)
  have hp : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (C + 1) := le_self_pow₀ hℓ1 (by omega)
  calc C₁ * ℓ * B * (C * (ℓ : ℝ) ^ C * (10 * ℓ * Q) + 4 * ℓ * Q)
      = C₁ * ℓ * B * Q * (10 * C * (ℓ : ℝ) ^ (C + 1) + 4 * ℓ) := by ring
    _ ≤ C₁ * ℓ * B * Q * (10 * C * (ℓ : ℝ) ^ (C + 1) + 4 * (ℓ : ℝ) ^ (C + 1)) := by gcongr
    _ = C₁ * (10 * C + 4) * (ℓ : ℝ) ^ (C + 2) * B * Q := by ring
    _ ≤ _ := by
        gcongr
        · exact hn.trans (by exact_mod_cast le_max_left _ _)
        · exact le_max_right _ _

end PlanarDrift.FlowClose
