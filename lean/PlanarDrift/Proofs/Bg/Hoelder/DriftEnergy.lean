module

public import PlanarDrift.Defs.Coarse
import PlanarDrift.Proofs.Bg.Hoelder.Caccioppoli
import PlanarDrift.Proofs.Bg.Hoelder.Cut
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! The equation `-∇·(∇u + u b₁) + b₂·∇u = f` as an equation `-∇·∇u = ∇·g + q`, and Caccioppoli's
inequality for it. Tools for `Bg.DriftHolder` (§6.4, §9.2, §9.3). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Hoelder

/-- A function which is integrable in small squares and vanishes outside a compact set is
integrable. -/
theorem integrableOn_of_local {U K : Set Plane} (hK : IsCompact K) (hKU : K ⊆ U)
    {h : Plane → ℝ} (h0 : ∀ x ∉ K, h x = 0)
    (hloc : ∀ y ∈ U, ∃ V ∈ 𝓝 y, IntegrableOn h V) : IntegrableOn h U := by
  have h1 : LocallyIntegrableOn h K := fun y hy => by
    obtain ⟨V, hV, hi⟩ := hloc y (hKU hy)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hi⟩
  have h2 := h1.integrableOn_isCompact hK
  have h3 : Integrable h := (integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra h'
    exact hx (h0 x h')).1 h2
  exact h3.integrableOn

/-- The coefficient field `I`. -/
theorem isCoeff_one (U : Set Plane) : IsCoeff U (fun _ => 1) (fun _ => 0) where
  aestronglyMeasurable_rho := aestronglyMeasurable_const
  aestronglyMeasurable_k := aestronglyMeasurable_const
  bounds := ⟨1, one_pos, ae_of_all _ fun x => by simp⟩

theorem flux_one (p : Plane → Plane) : flux (fun _ => 1) (fun _ => 0) p = p := by
  ext x : 1; simp [flux]

variable {U : Set Plane} {b₁ b₂ p : Plane → Plane} {u f : Plane → ℝ} {B : ℝ}

theorem memLp_drift_mul {V : Set Plane} {q : ℝ≥0∞}
    (hb : AEStronglyMeasurable b₁ (volume.restrict V))
    (hB : ∀ᵐ x ∂volume.restrict V, ‖b₁ x‖ ≤ B) (hu : MemLp u q (volume.restrict V)) :
    MemLp (fun x => u x • b₁ x) q (volume.restrict V) := by
  refine hu.of_le_mul (c := B) (hu.aestronglyMeasurable.smul hb) ?_
  filter_upwards [hB] with x hx
  rw [norm_smul, mul_comm]
  gcongr

theorem memLp_drift_inner {V : Set Plane} (hb : AEStronglyMeasurable b₂ (volume.restrict V))
    (hB : ∀ᵐ x ∂volume.restrict V, ‖b₂ x‖ ≤ B) (hp : MemLp p 2 (volume.restrict V)) :
    MemLp (fun x => ⟪b₂ x, p x⟫) 2 (volume.restrict V) := by
  refine hp.of_le_mul (c := B) (hb.inner hp.aestronglyMeasurable) ?_
  filter_upwards [hB] with x hx
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr

/-- The equation in the form of `IsWeakSol`. -/
theorem isWeakSol_of_drift (hb₁ : AEStronglyMeasurable b₁ (volume.restrict U))
    (hb₂ : AEStronglyMeasurable b₂ (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B)
    (hloc : ∀ y ∈ U, ∃ l, 0 < l ∧ openSquare y l ⊆ U ∧ IsH1 (openSquare y l) u p ∧
      MemLp f 2 (volume.restrict (openSquare y l)))
    (h : ∀ φ, IsTest U φ →
      ∫ x in U, (⟪p x + u x • b₁ x, ∇ φ x⟫ + ⟪b₂ x, p x⟫ * φ x) = ∫ x in U, f x * φ x) :
    IsWeakSol U (fun _ => 1) (fun _ => 0) (fun x => u x • b₁ x) (fun x => f x - ⟪b₂ x, p x⟫) p := by
  intro φ hφ
  rw [flux_one]
  have all {h : Plane → ℝ} (h0 : ∀ x ∉ tsupport φ, h x = 0)
      (hi : ∀ y l, openSquare y l ⊆ U → IsH1 (openSquare y l) u p →
        MemLp f 2 (volume.restrict (openSquare y l)) → IntegrableOn h (openSquare y l)) :
      IntegrableOn h U :=
    integrableOn_of_local hφ.compact hφ.support h0 fun y hy => by
      obtain ⟨l, hl, h1, h2, h3⟩ := hloc y hy
      exact ⟨_, (Spaces.isOpen_openSquare y l).mem_nhds (self_mem_openSquare y hl), hi y l h1 h2 h3⟩
  have z0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have z1 : ∀ x ∉ tsupport φ, ∇ φ x = 0 := fun x hx => by
    have : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [gradient, this]
  have i1 : IntegrableOn (fun x => ⟪p x, ∇ φ x⟫) U :=
    all (fun x hx => by rw [z1 x hx, inner_zero_right]) fun y l _ hu _ =>
      DirichletAux.integrable_inner hu.gradMemLp (hφ.memLp_gradient 2 _)
  have i2 : IntegrableOn (fun x => ⟪u x • b₁ x, ∇ φ x⟫) U :=
    all (fun x hx => by rw [z1 x hx, inner_zero_right]) fun y l hs hu _ =>
      DirichletAux.integrable_inner (memLp_drift_mul (hb₁.mono_set hs)
        ((ae_restrict_of_ae_restrict_of_subset hs hB).mono fun x hx => hx.1) hu.memLp)
        (hφ.memLp_gradient 2 _)
  have i3 : IntegrableOn (fun x => ⟪b₂ x, p x⟫ * φ x) U :=
    all (fun x hx => by rw [z0 x hx, mul_zero]) fun y l hs hu _ =>
      (memLp_drift_inner (hb₂.mono_set hs)
        ((ae_restrict_of_ae_restrict_of_subset hs hB).mono fun x hx => hx.2)
        hu.gradMemLp).integrable_mul (hφ.memLp 2 _)
  have i4 : IntegrableOn (fun x => f x * φ x) U :=
    all (fun x hx => by rw [z0 x hx, mul_zero]) fun y l _ _ hf =>
      hf.integrable_mul (hφ.memLp 2 _)
  have e := h φ hφ
  have e1 : ∫ x in U, (⟪p x + u x • b₁ x, ∇ φ x⟫ + ⟪b₂ x, p x⟫ * φ x) =
      (∫ x in U, ⟪p x, ∇ φ x⟫) + (∫ x in U, ⟪u x • b₁ x, ∇ φ x⟫) + ∫ x in U, ⟪b₂ x, p x⟫ * φ x := by
    have i12 : IntegrableOn (fun x => ⟪p x, ∇ φ x⟫ + ⟪u x • b₁ x, ∇ φ x⟫) U := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    simp only [inner_add_left]
  have e2 : ∫ x in U, ((f x - ⟪b₂ x, p x⟫) * φ x - ⟪u x • b₁ x, ∇ φ x⟫) =
      (∫ x in U, f x * φ x) - (∫ x in U, ⟪b₂ x, p x⟫ * φ x) - ∫ x in U, ⟪u x • b₁ x, ∇ φ x⟫ := by
    have i43 : IntegrableOn (fun x => f x * φ x - ⟪b₂ x, p x⟫ * φ x) U := i4.sub i3
    rw [← integral_sub i4 i3, ← integral_sub i43 i2]
    simp only [sub_mul]
  rw [e2]
  linarith

/-- Caccioppoli's inequality for the equation with a drift. -/
theorem exists_drift_caccioppoli (A : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (z : Plane) (l : ℝ) (b₁ b₂ p : Plane → Plane) (u f : Plane → ℝ) (B : ℝ), 0 < l → 0 ≤ B →
      B * l ≤ A → AEStronglyMeasurable b₁ (volume.restrict (openSquare z l)) →
      AEStronglyMeasurable b₂ (volume.restrict (openSquare z l)) →
      (∀ᵐ x ∂volume.restrict (openSquare z l), ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B) →
      IsH1 (openSquare z l) u p → MemLp f 2 (volume.restrict (openSquare z l)) →
      IsWeakSol (openSquare z l) (fun _ => 1) (fun _ => 0) (fun x => u x • b₁ x)
        (fun x => f x - ⟪b₂ x, p x⟫) p →
      ∫ x in openSquare z (3 / 4 * l), ‖p x‖ ^ 2 ≤
        K * (l⁻¹ ^ 2 * (∫ x in openSquare z l, u x ^ 2) +
          l ^ 2 * ∫ x in openSquare z l, f x ^ 2) := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff
  refine ⟨2 * (34 * (4 * M) ^ 2 + 6 * A ^ 2 + 1), by positivity, ?_⟩
  intro z l b₁ b₂ p u f B hl hB0 hBA hb₁ hb₂ hB hu hf h
  obtain ⟨ζ, z1, z2, z3, -, z5⟩ := hcut z (3 / 4 * l) l (by positivity) (by linarith)
  set V := openSquare z l with hVdef
  have hV : IsOpen V := Spaces.isOpen_openSquare _ _
  have : IsFiniteMeasure (volume.restrict V) := Spaces.isFiniteMeasure_openSquare _ _
  have mg := memLp_drift_mul hb₁ (hB.mono fun x hx => hx.1) hu.memLp
  have mb := memLp_drift_inner hb₂ (hB.mono fun x hx => hx.2) hu.gradMemLp
  have mq : MemLp (fun x => f x - ⟪b₂ x, p x⟫) 2 (volume.restrict V) := hf.sub mb
  have h1 := caccioppoli one_pos le_rfl hV (isCoeff_one V) (ae_of_all _ fun x => by simp) hu mg mq h
    z1 z2 0
  have mX := memLp_cut_smul hu z1 z2
  have iX : Integrable (fun x => ζ x ^ 2 * ‖p x‖ ^ 2) (volume.restrict V) := by
    refine mX.norm.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have iu : Integrable (fun x => u x ^ 2) (volume.restrict V) := hu.memLp.integrable_sq
  have i_f : Integrable (fun x => f x ^ 2) (volume.restrict V) := hf.integrable_sq
  have hw := isH10_test hV hu z1 0
  simp only [sub_zero, inv_one, one_pow, mul_one] at h1 hw
  set X := ∫ x in V, ζ x ^ 2 * ‖p x‖ ^ 2 with hX
  set S := ∫ x in V, u x ^ 2 with hS
  set F := ∫ x in V, f x ^ 2 with hF
  have hBl : B ≤ A * l⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hl]; exact hBA
  have hB2 : B ^ 2 ≤ A ^ 2 * l⁻¹ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hB0 hBl 2
  have a1 : ∫ x in V, u x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ (4 * M) ^ 2 * l⁻¹ ^ 2 * S := by
    rw [hS, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (iu.const_mul _)
      (ae_of_all _ fun x => ?_)
    have : ‖∇ ζ x‖ ≤ 4 * M * l⁻¹ := (z5 x).trans (le_of_eq (by field_simp; ring))
    simp only
    calc _ ≤ u x ^ 2 * (4 * M * l⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  have a2 : ∫ x in V, ‖u x • b₁ x‖ ^ 2 ≤ B ^ 2 * S := by
    rw [hS, ← integral_const_mul]
    refine integral_mono_ae mg.norm.integrable_sq (iu.const_mul _) ?_
    filter_upwards [hB] with x hx
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    gcongr
    exact hx.1
  have a3 : 2 * ∫ x in V, (f x - ⟪b₂ x, p x⟫) * (ζ x ^ 2 * u x) ≤
      l ^ 2 * F + (l⁻¹ ^ 2 + 2 * B ^ 2) * S + 1 / 2 * X := by
    have i1 : Integrable (fun x => l ^ 2 * f x ^ 2 + (l⁻¹ ^ 2 + 2 * B ^ 2) * u x ^ 2)
        (volume.restrict V) := (i_f.const_mul _).add (iu.const_mul _)
    rw [hF, hS, hX, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (i_f.const_mul _) (iu.const_mul _),
      ← integral_add i1 (iX.const_mul _)]
    refine integral_mono_ae ((mq.integrable_mul hw.memLp).const_mul _)
      (i1.add (iX.const_mul _)) ?_
    filter_upwards [hB] with x hx
    obtain ⟨c0, c1⟩ := z2 x
    have d1 : 2 * (f x * (ζ x ^ 2 * u x)) ≤ l ^ 2 * f x ^ 2 + l⁻¹ ^ 2 * u x ^ 2 := by
      have e1 : 2 * (f x * (ζ x ^ 2 * u x)) ≤ l ^ 2 * f x ^ 2 + l⁻¹ ^ 2 * (ζ x ^ 2 * u x) ^ 2 := by
        have := sq_nonneg (l * f x - l⁻¹ * (ζ x ^ 2 * u x))
        have e : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
        have : (l * f x - l⁻¹ * (ζ x ^ 2 * u x)) ^ 2 = l ^ 2 * f x ^ 2 +
          l⁻¹ ^ 2 * (ζ x ^ 2 * u x) ^ 2 - 2 * (l * l⁻¹) * (f x * (ζ x ^ 2 * u x)) := by ring
        rw [e] at this
        linarith
      have e2 : (ζ x ^ 2 * u x) ^ 2 ≤ u x ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (by positivity) (pow_le_one₀ c0 c1))
      have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ l⁻¹ ^ 2)
      linarith
    have d2 : -(2 * (⟪b₂ x, p x⟫ * (ζ x ^ 2 * u x))) ≤
        2 * B ^ 2 * u x ^ 2 + 1 / 2 * (ζ x ^ 2 * ‖p x‖ ^ 2) := by
      have e1 : |⟪b₂ x, p x⟫| ≤ B * ‖p x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
      have e2 : -(⟪b₂ x, p x⟫ * (ζ x ^ 2 * u x)) ≤ (ζ x * ‖p x‖) * (B * |u x|) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ζ x)), sq]
        calc _ ≤ B * ‖p x‖ * (ζ x * 1 * |u x|) := by gcongr
          _ = _ := by ring
      have e3 := sq_nonneg (ζ x * ‖p x‖ - 2 * (B * |u x|))
      have e4 : |u x| ^ 2 = u x ^ 2 := sq_abs _
      rw [← e4]
      linarith
    linarith
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  have hF0 : 0 ≤ F := integral_nonneg fun x => by positivity
  have h2 : ∫ x in openSquare z (3 / 4 * l), ‖p x‖ ^ 2 ≤ X := by
    have hQm : MeasurableSet (openSquare z (3 / 4 * l)) :=
      (Spaces.isOpen_openSquare _ _).measurableSet
    have e : ∫ x in openSquare z (3 / 4 * l), ‖p x‖ ^ 2 =
        ∫ x in openSquare z (3 / 4 * l), ζ x ^ 2 * ‖p x‖ ^ 2 := by
      refine setIntegral_congr_fun hQm fun x hx => ?_
      simp only [z3 x fun i => (hx i).le, one_pow, one_mul]
    rw [e]
    exact setIntegral_mono_set iX (ae_of_all _ fun x => by positivity)
      (openSquare_mono z (by linarith)).eventuallyLE
  have h3 := mul_le_mul_of_nonneg_right hB2 hS0
  have h4 : 0 ≤ (34 * (4 * M) ^ 2 + 6 * A ^ 2) * (l ^ 2 * F) := by positivity
  linarith

end PlanarDrift.Hoelder
