module

public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.FracNorms.Divergence
import PlanarDrift.Proofs.Bg.OddTiles.Main
import PlanarDrift.Proofs.Bg.Spaces.Skew
import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Excess.FluxDefect.Form
import PlanarDrift.Proofs.Residual.Basic
import PlanarDrift.Proofs.Sharp.Basic

/-! Section 13, Lemma 13.1: the flux defects may be replaced by the corrected ones
(`Sharp.Test.CorrectedSum`), §13.1. Not the summation by parts of the paper: in each tile the
divergence theorem is applied to `(ψ - ⨍ψ) F`, where `F` is the residual or its rotation, and the
field `ψ F` vanishes on the boundary of `□`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace CorrectedSum

open Comparison Spaces

private lemma integrableOn_square {z : Plane} {l : ℝ} {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f (openSquare z l) :=
  (hf.continuousOn.integrableOn_compact (isBounded_openSquare z l).isCompact_closure).mono_set
    subset_closure

/-- The divergence of `(ψ - c) F`. -/
private lemma divergence_sub_smul {F : Plane → Plane} {ψ : Plane → ℝ} (hF : ContDiff ℝ 1 F)
    (hψ : ContDiff ℝ 1 ψ) (c : ℝ) (x : Plane) :
    divergence (fun y => (ψ y - c) • F y) x =
      divergence (fun y => ψ y • F y) x - c * divergence F x := by
  have hFd := (hF.differentiable one_ne_zero) x
  have hψd := (hψ.differentiable one_ne_zero) x
  have e : (fun y => (ψ y - c) • F y) = (fun y => ψ y • F y) - c • F := by
    funext y
    simp [sub_smul]
  have h : HasFDerivAt (fun y => (ψ y - c) • F y)
      (fderiv ℝ (fun y => ψ y • F y) x - c • fderiv ℝ F x) x := by
    rw [e]
    exact (hψd.smul hFd).hasFDerivAt.sub (hFd.hasFDerivAt.const_smul c)
  simp only [divergence, h.fderiv, sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma norm_sub_le_two_mul {z x y : Plane} {h : ℝ} (hh : 0 ≤ h)
    (hx : ∀ i, |x i - z i| ≤ h / 2) (hy : ∀ i, |y i - z i| ≤ h / 2) : ‖x - y‖ ≤ 2 * h := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
  have key : ∀ i, ‖(x - y) i‖ ^ 2 ≤ h ^ 2 := fun i => by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_sub_le (x i) (z i) (y i)
    rw [abs_sub_comm (z i)] at this
    linarith [hx i, hy i]
  nlinarith [key 0, key 1, sq_nonneg h]

/-- The estimate for one of `ρ - 1` and `k`, which are `h²` times the divergence of a field of
size `δ/h` in `□`. -/
private lemma abs_sum_le {m : ℕ} {h δ M : ℝ} (hh : 0 < h)
    (hM : 0 ≤ M) {F : Plane → Plane} {ψ g : Plane → ℝ} (hF : ContDiff ℝ 1 F)
    (hψ : ContDiff ℝ 1 ψ) (hψM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M)
    (hψQ : tsupport ψ ⊆ openSquare 0 ((2 * m + 1) * h))
    (hFb : ∀ y ∈ closure (openSquare 0 ((2 * m + 1) * h)), ‖F y‖ ≤ δ / h)
    (hg : ∀ x ∈ openSquare 0 ((2 * m + 1) * h), h ^ 2 * divergence F x = g x) :
    |∑ z ∈ tileBox m, h ^ 2 * ((⨍ x in openSquare (h • latticePoint z) h, g x) *
        ⨍ x in openSquare (h • latticePoint z) h, ψ x)| ≤
      8 * M * ((2 * m + 1) * h) ^ 2 * (h * δ) := by
  set L : ℝ := (2 * m + 1) * h with hLd
  have hL0 : 0 < L := by positivity
  obtain ⟨hsub, -, -, hint⟩ := Bg.OddTiles.proof m h hh
  set I : (Fin 2 → ℤ) → Set Plane := fun z => openSquare (h • latticePoint z) h with hId
  set c : (Fin 2 → ℤ) → ℝ := fun z => ⨍ x in I z, ψ x with hcd
  have hG : ContDiff ℝ 1 fun y => ψ y • F y := hψ.smul hF
  have hGc : ∀ d : ℝ, ContDiff ℝ 1 fun y => (ψ y - d) • F y := fun d =>
    (hψ.sub contDiff_const).smul hF
  -- the field `ψ F` has mean-free divergence in `□`
  have hzero : ∫ x in openSquare 0 L, divergence (fun y => ψ y • F y) x = 0 := by
    have hb : ∀ x ∈ frontier (openSquare 0 L), ‖ψ x • F x - 0‖ ≤ 0 := fun x hx => by
      rw [(isOpen_openSquare _ _).frontier_eq] at hx
      have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx.2 (hψQ hx')
      simp [this]
    have := (Bg.DivergenceMean.proof _ 0 0 L 0 hG hL0 hb).1
    rw [mul_zero, zero_div, abs_nonpos_iff, setAverage_eq, smul_eq_zero] at this
    rcases this with h0 | h0
    · rw [FracNorms.volume_real_square hL0] at h0
      exact absurd (inv_eq_zero.1 h0) (by positivity)
    · exact h0
  have hsum0 : ∑ z ∈ tileBox m, h ^ 2 * ⨍ x in I z, divergence (fun y => ψ y • F y) x = 0 := by
    have := hint ℝ _ (integrableOn_square (continuous_divergence hG))
    rw [hzero] at this
    exact this.symm
  -- one tile
  have hterm : ∀ z ∈ tileBox m, h ^ 2 * ((⨍ x in I z, g x) * c z) =
      h ^ 2 * (h ^ 2 * ⨍ x in I z, divergence (fun y => ψ y • F y) x) -
        h ^ 4 * ⨍ x in I z, divergence (fun y => (ψ y - c z) • F y) x := by
    intro z hz
    have hgI : ⨍ x in I z, g x = h ^ 2 * ⨍ x in I z, divergence F x := by
      have e : ∫ x in I z, g x = h ^ 2 * ∫ x in I z, divergence F x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (isOpen_openSquare _ _).measurableSet fun x hx =>
          (hg x ((hsub z hz).1 hx)).symm
      rw [setAverage_eq, setAverage_eq, e, smul_eq_mul, smul_eq_mul]
      ring
    have hd : ⨍ x in I z, divergence (fun y => (ψ y - c z) • F y) x =
        (⨍ x in I z, divergence (fun y => ψ y • F y) x) - c z * ⨍ x in I z, divergence F x := by
      have i1 : IntegrableOn (divergence fun y => ψ y • F y) (I z) :=
        integrableOn_square (continuous_divergence hG)
      have i2 : IntegrableOn (divergence F) (I z) := integrableOn_square (continuous_divergence hF)
      have e : ∫ x in I z, divergence (fun y => (ψ y - c z) • F y) x =
          (∫ x in I z, divergence (fun y => ψ y • F y) x) -
            c z * ∫ x in I z, divergence F x := by
        simp only [divergence_sub_smul hF hψ]
        rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
      simp only [setAverage_eq, e, smul_eq_mul]
      ring
    rw [hgI, hd]
    ring
  have hbound : ∀ z ∈ tileBox m,
      |⨍ x in I z, divergence (fun y => (ψ y - c z) • F y) x| ≤ 4 * (2 * M * h * (δ / h)) / h := by
    intro z hz
    have hcl : closure (I z) ⊆ closure (openSquare 0 L) := closure_mono (hsub z hz).1
    have hvol : volume.real (I z) = h ^ 2 := (hsub z hz).2
    have hb : ∀ x ∈ frontier (I z), ‖(ψ x - c z) • F x - 0‖ ≤ 2 * M * h * (δ / h) := by
      intro x hx
      have hxc := frontier_subset_closure hx
      have hdiff : ‖c z - ψ x‖ ≤ 2 * M * h := by
        have i1 : IntegrableOn ψ (I z) := integrableOn_square hψ.continuous
        have htop : volume (I z) < ⊤ := (volume_openSquare_ne_top _ _).lt_top
        have i2 : IntegrableOn (fun _ => ψ x) (I z) := integrableOn_const htop.ne
        have e : c z - ψ x = (h ^ 2)⁻¹ * ∫ y in I z, (ψ y - ψ x) := by
          rw [integral_sub i1 i2, setIntegral_const, hvol, hcd]
          simp only [setAverage_eq, hvol, smul_eq_mul]
          field_simp
        have hb' : ∀ y ∈ I z, ‖ψ y - ψ x‖ ≤ 2 * M * h := fun y hy => by
          have h1 : ‖ψ y - ψ x‖ ≤ M * ‖y - x‖ :=
            convex_univ.norm_image_sub_le_of_norm_fderiv_le
              (fun w _ => (hψ.differentiable one_ne_zero) w) (fun w _ => hψM w) (mem_univ x)
              (mem_univ y)
          refine h1.trans ?_
          have h2 := norm_sub_le_two_mul (z := h • latticePoint z) hh.le
            (fun i => (hy i).le) fun i => Basic.abs_le_of_mem_closure hxc i
          calc M * ‖y - x‖ ≤ M * (2 * h) := mul_le_mul_of_nonneg_left h2 hM
            _ = 2 * M * h := by ring
        have h1 := norm_setIntegral_le_of_norm_le_const htop hb'
        rw [hvol] at h1
        rw [e, norm_mul, norm_inv, Real.norm_of_nonneg (sq_nonneg h), inv_mul_le_iff₀
          (by positivity), mul_comm (h ^ 2)]
        exact h1
      rw [sub_zero, norm_smul, ← norm_neg (ψ x - c z), neg_sub]
      exact mul_le_mul hdiff (hFb x (hcl hxc)) (norm_nonneg _) (by positivity)
    exact (Bg.DivergenceMean.proof _ _ 0 h _ (hGc _) hh hb).1
  have e : ∑ z ∈ tileBox m, h ^ 2 * ((⨍ x in I z, g x) * c z) =
      -∑ z ∈ tileBox m, h ^ 4 * ⨍ x in I z, divergence (fun y => (ψ y - c z) • F y) x := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, mul_zero,
      zero_sub]
  change |∑ z ∈ tileBox m, h ^ 2 * ((⨍ x in I z, g x) * c z)| ≤ _
  rw [e, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => h ^ 4 * (4 * (2 * M * h * (δ / h)) / h)) fun z hz => ?_).trans_eq ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)
  · rw [Finset.sum_const, SharpBasic.card_tileBox, nsmul_eq_mul, hLd]
    push_cast
    field_simp
    ring

/-- A uniform bound for the derivative of a test function. -/
private lemma exists_fderiv_bound {U : Set Plane} {ψ : Plane → ℝ} (hψ : IsTest U ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hψ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ.compact.fderiv ℝ)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private lemma average_gradient_apply {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (V : Set Plane) (i : Fin 2) :
    (⨍ x in V, ∇ φ x) i = ⨍ x in V, fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have hi : Integrable (∇ φ) (volume.restrict V) :=
    (hφ.continuous_gradient.integrable_of_hasCompactSupport
      hφ.hasCompactSupport_gradient).restrict
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
  simp only [PiLp.proj_apply] at h
  simp only [setAverage_eq, PiLp.smul_apply, smul_eq_mul, ← h, gradient_apply]

/-- The rotated residual, whose divergence is `curl e`. -/
private noncomputable def turn (e : Plane → Plane) (x : Plane) : Plane :=
  WithLp.toLp 2 ![e x 1, -(e x 0)]

private lemma contDiff_turn {e : Plane → Plane} (he : ContDiff ℝ 1 e) : ContDiff ℝ 1 (turn e) := by
  have a := (contDiff_piLp 2).1 he
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact a 1
  · exact (a 0).neg

private lemma divergence_turn {e : Plane → Plane} (he : ContDiff ℝ 1 e) (x : Plane) :
    divergence (turn e) x = curl e x := by
  have key : ∀ (G : Plane → Plane), Differentiable ℝ G → ∀ (i : Fin 2) (v : Plane),
      fderiv ℝ G x v i = fderiv ℝ (fun y => G y i) x v := by
    intro G hG i v
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hG x).hasFDerivAt
    have h' : HasFDerivAt (fun y => G y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G x)) x := h
    rw [h'.fderiv]
    rfl
  have he' := he.differentiable one_ne_zero
  have ht := (contDiff_turn he).differentiable one_ne_zero
  have e0 : (fun y => turn e y 0) = fun y => e y 1 := rfl
  have e1 : (fun y => turn e y 1) = -fun y => e y 0 := rfl
  rw [divergence, curl, key _ ht 0, key _ ht 1, key _ he' 1, key _ he' 0, e0, e1, fderiv_neg]
  simp [sub_eq_add_neg]

private lemma norm_turn (e : Plane → Plane) (x : Plane) : ‖turn e x‖ = ‖e x‖ := by
  simp [turn, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

end CorrectedSum

open CorrectedSum in
theorem Sharp.Test.CorrectedSum.proof : Sharp.Test.CorrectedSum.Stmt := by
  intro φ L₀ C₁ hL₀ _ hφ
  have hψ := fun i : Fin 2 => hφ.fderiv_apply (EuclideanSpace.single i 1)
  obtain ⟨M0, hM0, b0⟩ := exists_fderiv_bound (hψ 0)
  obtain ⟨M1, hM1, b1⟩ := exists_fderiv_bound (hψ 1)
  refine ⟨24 * (M0 + M1) * (3 * L₀) ^ 2 + 1, by positivity, ?_⟩
  intro δ σ h m β e ρ k hT hL
  have hh := hT.h_mem.1
  have hδ := hT.δ_mem.1
  set L : ℝ := (2 * m + 1) * h with hLd
  have hL0 : 0 < L := by positivity
  have hQ : openSquare 0 L₀ ⊆ openSquare 0 L := fun x hx i => (hx i).trans_le (by
    linarith [hL.1])
  have hsmall : ∀ y ∈ closure (openSquare 0 L), ‖e y‖ ≤ δ / h := fun y hy => by
    rw [le_div_iff₀ hh, mul_comm]
    exact hT.small y hy
  set ψ : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ φ x (EuclideanSpace.single i 1) with hψd
  have hsup : ∀ i, tsupport (ψ i) ⊆ openSquare 0 L := fun i => (hψ i).support.trans hQ
  have hsm : ∀ i, ContDiff ℝ 1 (ψ i) := fun i =>
    (hψ i).contDiff.of_le (by exact_mod_cast le_top)
  set a : (Fin 2 → ℤ) → ℝ := fun z =>
    ⨍ x in openSquare (h • latticePoint z) h, (ρ x - 1) with had
  set bb : (Fin 2 → ℤ) → ℝ := fun z => ⨍ x in openSquare (h • latticePoint z) h, k x with hbd
  set c : Fin 2 → (Fin 2 → ℤ) → ℝ := fun i z =>
    ⨍ x in openSquare (h • latticePoint z) h, ψ i x with hcd
  have A := abs_sum_le (m := m) hh (add_nonneg hM0 hM1) (F := e) (ψ := ψ 0)
    (g := fun x => ρ x - 1) hT.contDiff (hsm 0)
    (fun x => (b0 x).trans (le_add_of_nonneg_right hM1)) (hsup 0) hsmall
    (fun x hx => hT.gauge.divergence_eq x hx)
  have B := abs_sum_le (m := m) hh (add_nonneg hM0 hM1) (F := turn e) (ψ := ψ 1)
    (g := k) (contDiff_turn hT.contDiff) (hsm 1)
    (fun x => (b1 x).trans (le_add_of_nonneg_left hM0)) (hsup 1)
    (fun y hy => (norm_turn e y).trans_le (hsmall y hy))
    (fun x hx => by rw [divergence_turn hT.contDiff]; exact hT.gauge.curl_eq x hx)
  have hterm : ∀ z ∈ tileBox m, h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
        matVec (correctedFluxDefect (openSquare (h • latticePoint z) h) ρ k σ -
          fluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫ =
      -σ * (h ^ 2 * (a z * c 0 z)) + h ^ 2 * (bb z * c 1 z) := by
    intro z _
    have hm : correctedFluxDefect (openSquare (h • latticePoint z) h) ρ k σ -
        fluxDefect (openSquare (h • latticePoint z) h) ρ k σ =
          (-(σ * a z)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + bb z • rotMatrix := by
      rw [correctedFluxDefect, had, hbd, neg_smul]
      abel
    have hr : rot unitX = EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [rot, unitX]
    rw [hm, FluxDefect.matVec_add, FluxDefect.matVec_smul, FluxDefect.matVec_smul,
      FluxDefect.matVec_one, FluxDefect.matVec_rotMatrix, hr, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp only [average_gradient_apply hφ, conj_trivial, hcd, hψd]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hσ := hT.σ_mem
  have hL3 : L ≤ 3 * L₀ := hL.2
  have hσabs : |-σ| ≤ 2 := by
    rw [abs_neg, abs_of_nonneg (by linarith [hσ.1])]
    exact hσ.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hA' := mul_le_mul hσabs A (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  refine (add_le_add hA' B).trans ?_
  calc 2 * (8 * (M0 + M1) * L ^ 2 * (h * δ)) + 8 * (M0 + M1) * L ^ 2 * (h * δ)
      = 24 * (M0 + M1) * L ^ 2 * (h * δ) := by ring
    _ ≤ (24 * (M0 + M1) * (3 * L₀) ^ 2 + 1) * (h * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : L ^ 2 ≤ (3 * L₀) ^ 2 := pow_le_pow_left₀ hL0.le hL3 2
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 24 * (M0 + M1))
        linarith

end PlanarDrift
