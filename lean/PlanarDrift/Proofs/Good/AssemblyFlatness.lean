module

public import PlanarDrift.Proofs.Bg.Harmonic.Interior
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Excess.Contraction.Interior
public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Statements.Elliptic.Harmonic
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Section 8, assembly of Proposition 8.11, §8.4: Harnack's inequality, the harmonic
approximation in `¼□`, and the interior estimate in `3λ□`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

open Norms (posNorm_zero)

/-- A bound at every point bounds the normalized norm. -/
theorem avgNorm_two_le_of_forall {z : Plane} {l M : ℝ} (hl : 0 < l) {f : Plane → ℝ}
    (hf : ContinuousOn f (openSquare z l)) (h : ∀ x ∈ openSquare z l, |f x| ≤ M) :
    avgNorm 2 z l f ≤ ENNReal.ofReal M := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hm : AEStronglyMeasurable f (squareMeasure z l) :=
    (hf.aestronglyMeasurable (Spaces.isOpen_openSquare z l).measurableSet).smul_measure _
  refine (eLpNorm_le_of_ae_bound (C := M) hm (Norms.ae_squareMeasure
    (ae_restrict_of_forall_mem (Spaces.isOpen_openSquare z l).measurableSet h))).trans ?_
  simp

/-- A function which is harmonic in the classical sense is a weak solution in a smaller set. -/
theorem weakSol_of_laplacian_eq_zero {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVU : closure V ⊆ U) {h : Plane → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) (h0 : ∀ x ∈ U, Δ h x = 0) :
    IsH1 V h (∇ h) ∧ IsWeakSol V (fun _ => 1) 0 0 0 (∇ h) := by
  have hK : IsCompact (closure V) := hVb.isCompact_closure
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by simpa using hVb.measure_lt_top⟩
  have bdd : ∀ {E : Type} [NormedAddCommGroup E] (F : Plane → E), ContinuousOn F U →
      MemLp F 2 (volume.restrict V) := by
    intro E _ F hF
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono hVU)
    have hFV : ContinuousOn F V := hF.mono (subset_closure.trans hVU)
    exact MemLp.of_bound (hFV.aestronglyMeasurable hV.measurableSet) M
      (ae_restrict_of_forall_mem hV.measurableSet fun x hx => hM x (subset_closure hx))
  have h1 : ∀ g : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U → IsH1 V g (∇ g) := by
    intro g hg
    refine Bg.H1OfContDiff.proof V hV g ((hg.mono (subset_closure.trans hVU)).of_le (by norm_cast))
      (bdd _ hg.continuousOn) (bdd _ ?_)
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU (by norm_cast))
  refine ⟨h1 h hh, Contraction.weakSol_iff.2 fun φ hφ => ?_⟩
  set g : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ h x (EuclideanSpace.single i 1) with hg
  have hgC : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (g i) U := fun i =>
    (hh.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const
  have hgH := fun i => h1 (g i) (hgC i)
  have hf : ∀ x, flux (fun _ => 1) 0 (∇ h) x = ∇ h x := fun x => by simp [flux]
  have hi : ∀ i : Fin 2, Integrable (fun x => g i x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict V) := fun i =>
    (hgH i).memLp.integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have hj : ∀ i : Fin 2, Integrable (fun x => ∇ (g i) x i * φ x) (volume.restrict V) := fun i =>
    (Spaces.memLp_apply (hgH i).gradMemLp i).integrable_mul (hφ.memLp 2 _)
  have e1 : ∀ x, ⟪flux (fun _ => 1) 0 (∇ h) x, ∇ φ x⟫ =
      g 0 x * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        g 1 x * fderiv ℝ φ x (EuclideanSpace.single 1 1) := fun x => by
    simp only [hf, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Spaces.gradient_apply, hg]
    ring
  simp only [e1]
  rw [integral_add (hi 0) (hi 1), (hgH 0).weakGrad φ hφ 0, (hgH 1).weakGrad φ hφ 1, ← neg_add,
    ← integral_add (hj 0) (hj 1), neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hxU := hVU (subset_closure hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
    ((hh.fderiv_of_isOpen hU (m := 1) (by norm_cast)).contDiffAt (hU.mem_nhds hxU)).differentiableAt
      one_ne_zero
  have e2 : ∀ i, ∇ (g i) x i = fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := fun i => by
    rw [Spaces.gradient_apply, hg]
    simp only
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have e3 := h0 x hxU
  rw [Basic.laplacian_eq_sum, Fin.sum_univ_two] at e3
  rw [e2, e2, ← add_mul, e3, zero_mul]

/-- `a / b ≤ m` gives `(a/b)^{1/96} ≤ m`, for `1 ≤ a/b`. -/
theorem rpow_div_le {a b m : ℝ} (h1 : 1 ≤ a / b) (hm : a / b ≤ m) : (a / b) ^ (1 / 96 : ℝ) ≤ m :=
  ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 96 : ℝ) ≤ 1)).trans
    (Real.rpow_one _).le).trans hm

/-- A multiple of a solution of the homogeneous equation of the quotients. -/
theorem IsQuotientSol.const_smul {U : Set Plane} {ρ k ζ : Plane → ℝ} {e p : Plane → Plane}
    (h : IsQuotientSol U ρ k e 0 0 0 ζ p) (c : ℝ) :
    IsQuotientSol U ρ k e 0 0 0 (fun x => c * ζ x) (c • p) := by
  intro φ hφ
  have h1 := h φ hφ
  simp only [Pi.zero_apply, add_zero, zero_mul, sub_zero, zero_sub] at h1 ⊢
  have e1 : ∀ x, ⟪flux ρ (-k) (c • p) x, ∇ φ x⟫ = c * ⟪flux ρ (-k) p x, ∇ φ x⟫ := fun x => by
    have : flux ρ (-k) (c • p) x = c • flux ρ (-k) p x := by
      simp only [flux, Pi.smul_apply, Spaces.rot_smul, smul_sub, smul_comm c]
    rw [this, real_inner_smul_left]
  have e2 : ∀ x, -⟪(c * ζ x) • e x, ∇ φ x⟫ = c * -⟪ζ x • e x, ∇ φ x⟫ := fun x => by
    rw [mul_smul, real_inner_smul_left]
    ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, h1]

/-- Harmonic approximation, §8.4: a quotient with `ζ(x) = 1` and `0 ≤ ζ ≤ M` in `¼□` is within
`C(λ+δ)` of one in the square of side `4λS`. -/
theorem flatness_sup (hA : TK.Harmonic.Stmt) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η σ r δ lam : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ) (x : Plane)
      (S : ℝ), IsGaugedSquare η b ρ k e σ r δ x S → 4 * δ ≤ 1 → lam ∈ Ioc (0 : ℝ) (1 / 64) →
      ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH1Loc (openSquare x S) ζ p →
        ContinuousOn ζ (openSquare x S) → IsQuotientSol (openSquare x S) ρ k e 0 0 0 ζ p →
        (∀ y ∈ openSquare x (1 / 4 * S), |ζ y| ≤ M) → ζ x = 1 →
        ∀ y ∈ openSquare x (4 * lam * S), |ζ y - 1| ≤ C * (lam + δ) := by
  obtain ⟨CA, hCA, hA⟩ := hA
  obtain ⟨B, hB, hB'⟩ := Contraction.exists_interior_gradient Bg.InteriorDerivatives.proof
    (c := M * (1 + CA)) (by positivity)
  refine ⟨8 * CA * M + 112 * B, by positivity, ?_⟩
  intro η σ r δ lam b e ρ k x S hg hδ hlam ζ p hζ hζc hs hζM hζ1 y hy
  have hS := hg.side_pos
  have hδ0 := hg.delta_pos
  obtain ⟨hlam0, hlam1⟩ := hlam
  set L := S / 12 with hL
  have hL0 : 0 < L := by positivity
  have hS12 : S = 12 * L := by rw [hL]; ring
  have hUo := Spaces.isOpen_openSquare x S
  have h3 : openSquare x (3 * L) ⊆ openSquare x S := openSquare_mono x (by linarith)
  have hq : openSquare x (3 * L) = openSquare x (1 / 4 * S) := by rw [hS12]; ring_nf
  have hc := (hg.gauge.mono (Spaces.isOpen_openSquare x (3 * L)) h3).isCoeff
  have hex : excess x (3 * L) ρ (-k) σ ≤ ENNReal.ofReal (4 * δ) := by
    rw [Coarse.excess_neg]
    refine (hg.excess x (3 * L) (by positivity) h3).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm 4 δ]
    have h1 : S / (3 * L) = 4 := by rw [hS12]; field_simp; norm_num
    gcongr
    exact rpow_div_le (by rw [h1]; norm_num) h1.le
  have he : ENNReal.ofReal L * holderNorm (1 / 8) x (3 * L) e ≤ ENNReal.ofReal (4 * δ) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (holderNorm_mono (by norm_num)
      (by positivity) (by linarith) h3 e)).trans (hg.residual.trans (ENNReal.ofReal_le_ofReal
      (by linarith)))
    nlinarith [sq_nonneg (r / S)]
  obtain ⟨h, hhC, hheq, -, hhA⟩ := hA x L σ (4 * δ) ρ (-k) e hL0 (by positivity) hδ hc.neg
    hg.sigma_mem hex he 1 0 0 (by norm_num) (by norm_num) le_rfl (by simp) 0 ζ p M 0 hM le_rfl
    (fun z l hz => hζ z l (hz.trans h3))
    (by simpa [IsPerturbedSol, IsQuotientSol] using hs.mono hUo.measurableSet h3)
    (avgNorm_two_le_of_forall (by positivity) (hζc.mono h3) fun z hz => hζM z (hq ▸ hz))
    (by rw [posNorm_zero]; simp)
  have h2 : openSquare x (2 * L) ⊆ openSquare x (3 * L) := openSquare_mono x (by linarith)
  have hd : ∀ z ∈ openSquare x (2 * L), |ζ z - h z| ≤ CA * (4 * δ * M) := by
    refine Norms.abs_le_of_avgNorm_top (by positivity) (by positivity)
      ((hζc.mono (h2.trans h3)).sub hhC.continuousOn) ?_
    have h4 := (le_self_add.trans le_self_add).trans hhA
    rwa [add_zero] at h4
  have hσ : σ ≠ 0 := by linarith [hg.sigma_mem.1]
  have hΔ : ∀ z ∈ openSquare x (2 * L), Δ h z = 0 := fun z hz => by
    have h4 := hheq z hz
    rw [zero_mul, neg_eq_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left hσ
  -- the gradient of `h`
  set L₁ := 7 / 4 * L with hL₁
  have hL₁0 : 0 < L₁ := by positivity
  have hcl : closure (openSquare x L₁) ⊆ openSquare x (2 * L) :=
    closure_openSquare_subset x (by linarith)
  have h1L := subset_closure.trans hcl
  obtain ⟨hh1, hhw⟩ := weakSol_of_laplacian_eq_zero (Spaces.isOpen_openSquare x _)
    (Spaces.isOpen_openSquare x L₁) (Spaces.isBounded_openSquare x L₁) hcl hhC hΔ
  have hhM : ∀ z ∈ openSquare x L₁, |h z| ≤ M * (1 + CA) := fun z hz => by
    have h4 := hd z (h1L hz)
    have h5 := hζM z (hq ▸ h2 (h1L hz))
    have h6 : CA * (4 * δ * M) ≤ CA * M := by
      have : 4 * δ * M ≤ 1 * M := by gcongr
      nlinarith
    have h7 := abs_sub_abs_le_abs_sub (h z) (ζ z)
    rw [abs_sub_comm] at h7
    linarith
  obtain ⟨g, hg1, hg2, -⟩ := hB' x L₁ (1 / 2) (fun z => L₁ * h z) (fun z => L₁ • ∇ h z) hL₁0
    ⟨by norm_num, by norm_num⟩ (hh1.const_smul L₁) (Contraction.weakSol_iff.2 fun φ hφ => by
      have h4 := Contraction.weakSol_iff.1 hhw φ hφ
      have h5 : ∀ z, ⟪flux (fun _ => 1) 0 (fun z => L₁ • ∇ h z) z, ∇ φ z⟫ =
          L₁ * ⟪flux (fun _ => 1) 0 (∇ h) z, ∇ φ z⟫ := fun z => by
        simp [flux]
      simp only [h5]
      rw [integral_const_mul, h4, mul_zero])
    (avgNorm_two_le_of_forall hL₁0 ((hhC.continuousOn.mono h1L).const_smul L₁) fun z hz => by
      rw [abs_mul, abs_of_pos hL₁0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hhM z hz) hL₁0.le)
  set W := openSquare x ((1 - 1 / 2) * L₁) with hW
  have hWo : IsOpen W := Spaces.isOpen_openSquare x _
  have hWL : W ⊆ openSquare x (2 * L) := openSquare_mono x (by linarith)
  have hgr : ∀ z ∈ W, ‖fderiv ℝ h z‖ ≤ 4 * B / L₁ := by
    have hcont : ContinuousOn (fun z => 4 * B / L₁ - ‖fderiv ℝ h z‖) W :=
      continuousOn_const.sub ((hhC.continuousOn_fderiv_of_isOpen (Spaces.isOpen_openSquare x _)
        (by norm_cast)).mono hWL).norm
    refine fun z hz => sub_nonneg.1 (nonneg_of_ae_nonneg hWo hcont ?_ z hz)
    filter_upwards [hg1, ae_restrict_mem hWo.measurableSet] with z hz hzW
    have h4 := hg2 z hzW
    rw [hz, norm_smul, Real.norm_of_nonneg hL₁0.le, Basic.norm_gradient_eq_iteratedFDeriv,
      norm_iteratedFDeriv_one] at h4
    rw [sub_nonneg, le_div_iff₀ hL₁0, mul_comm]
    refine h4.trans (le_of_eq ?_)
    ring
  have hxW : x ∈ W := fun i => by simp; positivity
  have hyW : y ∈ W := openSquare_mono x (by rw [hS12]; nlinarith) hy
  have hosc : |h y - h x| ≤ 112 * B * lam := by
    have h4 := (Basic.convex_openSquare x
      ((1 - 1 / 2) * L₁)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := h) (fun z hz => ((hhC.contDiffAt ((Spaces.isOpen_openSquare x _).mem_nhds
        (hWL hz))).differentiableAt (by simp))) hgr hxW hyW
    have h5 : ‖y - x‖ ≤ 4 * lam * S := by
      refine (norm_le_abs_add _).trans ?_
      have h6 := hy 0
      have h7 := hy 1
      simp only [PiLp.sub_apply]
      linarith
    rw [Real.norm_eq_abs] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_)
    rw [hS12, hL₁, show 4 * B / (7 / 4 * L) * (4 * lam * (12 * L)) = 768 / 7 * (B * lam) by
      field_simp; ring]
    have : 0 ≤ B * lam := by positivity
    linarith
  have h4 := hd y (hWL hyW)
  have h5 := hd x (hWL hxW)
  rw [hζ1] at h5
  calc |ζ y - 1| = |(ζ y - h y) + (h y - h x) - (1 - h x)| := by ring_nf
    _ ≤ |ζ y - h y| + |h y - h x| + |1 - h x| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ CA * (4 * δ * M) + 112 * B * lam + CA * (4 * δ * M) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ 8 * CA * M * lam := by positivity
        have : 0 ≤ 112 * B * δ := by positivity
        nlinarith

/-- The norm of order `1/10` of a field from its Hölder norm. -/
theorem posNorm_le_of_holderNorm (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Plane → Plane) (K : ℝ) (y : Plane) (ℓ : ℝ), 0 < ℓ → 0 < K →
      holderNorm (1 / 8) y ℓ g ≤ ENNReal.ofReal K →
      posNorm (1 / 10) y ℓ g ≤ ENNReal.ofReal (C * K) := by
  obtain ⟨C, hC, hT⟩ := posNorm_smul_residual_le hT hF
  refine ⟨C, hC, fun g K y ℓ hℓ hK hg => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (openSquare y ℓ)) :=
    ⟨by simpa using (Spaces.isBounded_openSquare y ℓ).measure_lt_top⟩
  have h1 := hT g K y ℓ (fun _ => 1) 0 hℓ hK hg (IsH1.const 1)
  simp only [one_smul, Pi.zero_apply, enorm_zero, enorm_one, one_pow, setLIntegral_const,
    one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero,
    Norms.volume_openSquare y hℓ.le] at h1
  rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, add_zero, ENNReal.ofReal_pow hℓ.le,
    rpow_half_sq, mul_comm (ENNReal.ofReal (C * K))] at h1
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hℓ) ENNReal.ofReal_ne_top).1 h1

/-- The interior estimate, §8.4: `|ζ - 1| ≤ N` in a gauged square of side `4l` with the
constant `δ` bounds `∇ζ` and the flux in the square of side `l`. -/
theorem flatness_grad (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt)
    (hGr : TK.GridChange.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η σ r δ : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ) (x : Plane)
      (l : ℝ), IsGaugedSquare η b ρ k e σ r δ x (4 * l) → 4 * δ ≤ 1 → 0 < l →
      ∀ (ζ : Plane → ℝ) (p : Plane → Plane) (N : ℝ), 0 ≤ N → IsH1Loc (openSquare x (4 * l)) ζ p →
        ContinuousOn ζ (openSquare x (4 * l)) →
        IsQuotientSol (openSquare x (4 * l)) ρ k e 0 0 0 ζ p →
        (∀ y ∈ openSquare x (4 * l), |ζ y - 1| ≤ N) →
        ENNReal.ofReal l * negNorm (1 / 10) x l p ≤ ENNReal.ofReal (C * (N + δ)) ∧
        ENNReal.ofReal l * negNorm (1 / 10) x l (fun y => flux ρ (-k) p y - σ • p y) ≤
          ENNReal.ofReal (C * δ * (N + δ)) := by
  obtain ⟨CT, hCT, hT⟩ := posNorm_le_of_holderNorm hT hF
  obtain ⟨CI, hCI, hI⟩ := hI 1
  obtain ⟨CR, hCR, hR⟩ := Norms.restrict_norms hGr (s := 1 / 10) (m := 2) (by norm_num)
    (by norm_num) one_le_two
  have hCR0 : 0 < CR := by linarith
  refine ⟨CR * CI * 4 * (1 + CT), by positivity, ?_⟩
  intro η σ r δ b e ρ k x l hg hδ hl ζ p N hN hζ hζc hs hζN
  have hδ0 := hg.delta_pos
  have hUo := Spaces.isOpen_openSquare x (4 * l)
  have h3 : openSquare x (3 * l) ⊆ openSquare x (4 * l) := openSquare_mono x (by linarith)
  have h3o := Spaces.isOpen_openSquare x (3 * l)
  have hc := (hg.gauge.mono h3o h3).isCoeff
  have hex : excess x (3 * l) ρ (-k) σ ≤ ENNReal.ofReal (4 * δ) := by
    rw [Coarse.excess_neg]
    refine (hg.excess x (3 * l) (by positivity) h3).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 * l / (3 * l) = 4 / 3 := mul_div_mul_right _ _ hl.ne'
    rw [mul_comm 4 δ]
    gcongr
    exact rpow_div_le (by rw [h1]; norm_num) (by rw [h1]; norm_num)
  have he4 : ENNReal.ofReal (4 * l) * holderNorm (1 / 8) x (4 * l) e ≤ ENNReal.ofReal δ := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans hg.residual
    nlinarith [sq_nonneg (r / (4 * l))]
  have hmono := holderNorm_mono (α := 1 / 8) (by norm_num) (by positivity) (by linarith) h3 e
  have he : ENNReal.ofReal l * holderNorm (1 / 8) x (3 * l) e ≤ ENNReal.ofReal 1 := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hmono).trans (he4.trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
  have he3 : holderNorm (1 / 8) x (3 * l) e ≤ ENNReal.ofReal (δ / (4 * l)) := by
    refine hmono.trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (by simpa using hl)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact he4
  have hpos : ENNReal.ofReal l * posNorm (1 / 10) x (3 * l) e ≤ ENNReal.ofReal (CT * δ) := by
    refine (mul_le_mul_right (hT e (δ / (4 * l)) x (3 * l) (by positivity) (by positivity) he3)
      _).trans ?_
    rw [← ENNReal.ofReal_mul hl.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show l * (CT * (δ / (4 * l))) = 1 / 4 * (CT * δ) by field_simp]
    have : 0 ≤ CT * δ := by positivity
    linarith
  obtain ⟨r1, r2⟩ := hI x l σ (4 * δ) ρ (-k) e hl hc.neg hg.sigma_mem (by positivity) hδ hex he
    1 0 0 (by norm_num) (by norm_num) (by simp) e (fun y => ζ y - 1) p (N + CT * δ) (by positivity)
    (fun z t hz => by
      have hf' : IsFiniteMeasure (volume.restrict (openSquare z t)) :=
        ⟨by simpa using (Spaces.isBounded_openSquare z t).measure_lt_top⟩
      have h1 := (hζ z t (hz.trans h3)).sub (IsH1.const 1)
      rwa [sub_zero] at h1)
    (by
      intro φ hφ
      have h1 := hs.mono hUo.measurableSet h3 φ hφ
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero, zero_sub, one_mul]
      rw [sub_smul, one_smul, sub_add_cancel])
    (by
      rw [ENNReal.ofReal_add hN (by positivity)]
      exact add_le_add (avgNorm_two_le_of_forall (by positivity)
        ((hζc.mono h3).sub continuousOn_const) fun y hy => hζN y (h3 hy)) hpos)
  have hsub : openSquare x l ⊆ openSquare x (2 * l) := openSquare_mono x (by linarith)
  have hNδ : N + CT * δ ≤ (1 + CT) * (N + δ) := by nlinarith
  constructor
  · have h1 := (hR Plane x x (2 * l) l hl (by linarith) le_rfl hsub p).2
    have h2 : ENNReal.ofReal (2 * l) * negNorm (1 / 10) x (2 * l) p ≤
        ENNReal.ofReal (CI * (N + CT * δ)) :=
      le_add_self.trans ((le_add_self.trans le_self_add).trans r1)
    calc ENNReal.ofReal l * negNorm (1 / 10) x l p
        ≤ ENNReal.ofReal (2 * l) * (ENNReal.ofReal CR * negNorm (1 / 10) x (2 * l) p) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) h1
      _ = ENNReal.ofReal CR * (ENNReal.ofReal (2 * l) * negNorm (1 / 10) x (2 * l) p) := by ring
      _ ≤ ENNReal.ofReal CR * ENNReal.ofReal (CI * (N + CT * δ)) := by gcongr
      _ = ENNReal.ofReal (CR * CI * (N + CT * δ)) := by
          rw [← ENNReal.ofReal_mul hCR0.le, mul_assoc]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc CR * CI * (N + CT * δ) ≤ CR * CI * ((1 + CT) * (N + δ)) := by gcongr
            _ ≤ 4 * (CR * CI * ((1 + CT) * (N + δ))) := by
                have : 0 ≤ CR * CI * ((1 + CT) * (N + δ)) := by positivity
                linarith
            _ = _ := by ring
  · have h1 := (hR Plane x x (2 * l) l hl (by linarith) le_rfl hsub
      (fun y => flux ρ (-k) p y - σ • p y)).2
    calc _ ≤ ENNReal.ofReal l * (ENNReal.ofReal CR *
          negNorm (1 / 10) x (2 * l) (fun y => flux ρ (-k) p y - σ • p y)) := by gcongr
      _ = ENNReal.ofReal CR * (ENNReal.ofReal l *
          negNorm (1 / 10) x (2 * l) (fun y => flux ρ (-k) p y - σ • p y)) := by ring
      _ ≤ ENNReal.ofReal CR * ENNReal.ofReal (CI * (4 * δ) * (N + CT * δ)) := by gcongr
      _ = ENNReal.ofReal (CR * CI * 4 * δ * (N + CT * δ)) := by
          rw [← ENNReal.ofReal_mul hCR0.le]
          ring_nf
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc CR * CI * 4 * δ * (N + CT * δ) ≤ CR * CI * 4 * δ * ((1 + CT) * (N + δ)) := by gcongr
            _ = _ := by ring

/-- Proposition 8.11, §8.4. -/
theorem Good.Flatness.proof_of (hG : Good.OfGood.Stmt) (hH : Good.HarnackGauged.Stmt)
    (hP : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt) (hHa : TK.Harmonic.Stmt)
    (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt)
    (hGr : TK.GridChange.Stmt) : Good.Flatness.Stmt := by
  obtain ⟨CG, hCG, hG⟩ := hG
  have hK : closure (openSquare 0 (1 / 4)) ⊆ openSquare 0 1 :=
    closure_openSquare_subset 0 (by norm_num)
  obtain ⟨δH, CH, hδH, hCH, hH⟩ := hH (openSquare 0 1) (closure (openSquare 0 (1 / 4)))
    (Spaces.isOpen_openSquare 0 1) (Basic.convex_openSquare 0 1).isPreconnected subset_rfl
    (Spaces.isBounded_openSquare 0 (1 / 4)).isCompact_closure hK
  obtain ⟨C₁, hC₁, h1⟩ := flatness_sup hHa hCH.le
  obtain ⟨C₂, hC₂, h2⟩ := flatness_grad hI hT hF hGr
  have hCG0 : 0 < CG := by linarith
  refine ⟨min (δH / CG) (1 / (4 * CG)), C₁ * CG + C₂ * CG * CG * (C₁ + 1), by positivity,
    by positivity, ?_⟩
  intro η σ r δ δ' lam b x S hlam hg hg' hδ hδ' w hw
  have hgS := hG η σ r δ b x S hg
  have hgS' := hG η σ r δ' b x (4 * lam * S) hg'
  set ρ := density η b r with hρ
  set k := stream η b r with hk
  set e := residual η b r with he
  have hS := hgS.side_pos
  have hUo := Spaces.isOpen_openSquare x S
  have hδ0 := hg.delta_mem.1
  have hδ0' := hg'.delta_mem.1
  have hlam0 := hlam.1
  have small : ∀ d : ℝ, d ≤ min (δH / CG) (1 / (4 * CG)) → CG * d ≤ δH ∧ 4 * (CG * d) ≤ 1 := by
    intro d hd
    have h3 := (le_div_iff₀ hCG0).1 (hd.trans (min_le_left _ _))
    have h4 := (le_div_iff₀ (by positivity : 0 < 4 * CG)).1 (hd.trans (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  have hρ0 : ∀ y ∈ openSquare x S, 0 < ρ y := fun y hy => hgS.gauge.pos hUo hy
  have hxS : ∀ t : ℝ, 0 < t → x ∈ openSquare x t := fun t ht i => by simpa using ht
  obtain ⟨q, hq, hqs⟩ := posSols.exists_quotient hP hA hUo hgS.measurable hgS.norm_le
    hgS.length_pos hρ0 hgS.gauge hw
  set c := w x / ρ x with hc
  have hc0 : 0 < c := div_pos (hw.2 x (hxS S hS)) (hρ0 x (hxS S hS))
  have hfun : (fun y => w y / (c * ρ y)) = fun y => c⁻¹ * (w y / ρ y) := by
    funext y
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  have hζ : IsH1Loc (openSquare x S) (fun y => w y / (c * ρ y)) (c⁻¹ • q) := fun z l hz => by
    rw [hfun]
    exact (hq z l hz).const_smul c⁻¹
  have hζs : IsQuotientSol (openSquare x S) ρ k e 0 0 0 (fun y => w y / (c * ρ y)) (c⁻¹ • q) := by
    rw [hfun]
    exact hqs.const_smul c⁻¹
  have hζc : ContinuousOn (fun y => w y / (c * ρ y)) (openSquare x S) :=
    hw.1.choose_spec.continuousOn.div (continuousOn_const.mul (hgS.gauge.continuousOn hUo))
      fun y hy => (mul_pos hc0 (hρ0 y hy)).ne'
  -- Harnack's inequality
  have hD : (fun y => x + S • y) '' openSquare 0 1 = openSquare x S := by
    rw [image_openSquare_unit x hS, mul_one]
  have hharn : ∀ y ∈ openSquare x (1 / 4 * S), |w y / (c * ρ y)| ≤ CH := by
    intro y hy
    have hy' : y ∈ (fun y => x + S • y) '' openSquare 0 (1 / 4) := by
      rwa [image_openSquare_unit x hS, mul_comm]
    obtain ⟨u, hu, rfl⟩ := hy'
    have h3 := hH η b ρ k e σ r (CG * δ) x S hgS (small δ hδ).1 w (by rwa [hD]) u
      (subset_closure hu) 0 (subset_closure fun i => by simp)
    simp only [smul_zero, add_zero] at h3
    have hyS := openSquare_mono x (by linarith : 1 / 4 * S ≤ S) hy
    simp only at hyS
    rw [abs_of_pos (div_pos (hw.2 _ hyS) (mul_pos hc0 (hρ0 _ hyS))), div_mul_eq_div_div_swap,
      div_le_iff₀ hc0]
    exact h3
  have hsup := h1 η σ r (CG * δ) lam b e ρ k x S hgS (small δ hδ).2 hlam _ _ hζ hζc hζs hharn
    (by rw [hc]; field_simp [(hw.2 x (hxS S hS)).ne', (hρ0 x (hxS S hS)).ne'])
  -- the interior estimate
  have h4S : openSquare x (4 * lam * S) ⊆ openSquare x S :=
    openSquare_mono x (by nlinarith [hlam.2])
  have e4 : 4 * lam * S = 4 * (lam * S) := by ring
  rw [e4] at hgS' h4S hsup
  obtain ⟨g1, g2⟩ := h2 η σ r (CG * δ') b e ρ k x (lam * S) hgS' (small δ' hδ').2 (by positivity)
    _ _ (C₁ * (lam + CG * δ)) (by positivity) (fun z l hz => hζ z l (hz.trans h4S))
    (hζc.mono h4S) (hζs.mono hUo.measurableSet h4S) hsup
  have b1 : lam + CG * δ ≤ CG * (lam + δ + δ') := by
    have : 0 ≤ CG * δ' := by positivity
    nlinarith
  have b2 : C₁ * (lam + CG * δ) + CG * δ' ≤ CG * (C₁ + 1) * (lam + δ + δ') := by
    have h5 : CG * δ' ≤ CG * (lam + δ + δ') := by gcongr; linarith
    calc _ ≤ C₁ * (CG * (lam + δ + δ')) + CG * (lam + δ + δ') := by gcongr
      _ = _ := by ring
  have hs0 : 0 ≤ lam + δ + δ' := by positivity
  refine ⟨c, c⁻¹ • q, hc0, hζ, hζs, fun y hy => ?_, g1.trans (ENNReal.ofReal_le_ofReal ?_),
    g2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine (hsup y (openSquare_mono x (by nlinarith) hy)).trans ?_
    calc _ ≤ C₁ * (CG * (lam + δ + δ')) := by gcongr
      _ ≤ C₁ * (CG * (lam + δ + δ')) + C₂ * CG * CG * (C₁ + 1) * (lam + δ + δ') :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · calc _ ≤ C₂ * (CG * (C₁ + 1) * (lam + δ + δ')) := by gcongr
      _ ≤ CG * (C₂ * (CG * (C₁ + 1) * (lam + δ + δ'))) := le_mul_of_one_le_left (by positivity) hCG
      _ ≤ CG * (C₂ * (CG * (C₁ + 1) * (lam + δ + δ'))) + C₁ * CG * (lam + δ + δ') :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · calc _ ≤ C₂ * (CG * δ') * (CG * (C₁ + 1) * (lam + δ + δ')) := by gcongr
      _ ≤ C₂ * (CG * δ') * (CG * (C₁ + 1) * (lam + δ + δ')) + C₁ * CG * δ' * (lam + δ + δ') :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

end PlanarDrift
