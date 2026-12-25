module

public import PlanarDrift.Proofs.Flow.FreeSum.Moment
public import PlanarDrift.Proofs.Flow.Bonds.Norms

/-! The periodic function of `Flow.Torus.Stmt` as a datum in the square of side three, and its
gradient as the sum of the translates of the gradient of the convolution, for `Flow.FreeSum.Stmt`
(§7.3). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeSum

open BgMean FlowBonds Kernels

/-! ### Sums of translates in a square -/

theorem lintegral_square_ne_top {F : Plane → ℝ} (hF : Integrable F) (z : Plane) (l : ℝ) :
    ∑' k, ∫⁻ y in openSquare z l, ‖F (y + latticePoint k)‖ₑ ≠ ∞ := by
  have h1 : ∀ k : Fin 2 → ℤ, ∫⁻ y in openSquare z l, ‖F (y + latticePoint k)‖ₑ ≤
      ∑ n ∈ outerCells z l, ∫⁻ y in cellAt n, ‖F (y + latticePoint k)‖ₑ := fun k =>
    (lintegral_mono_set (openSquare_subset_biUnion_outerCells z l)).trans
      (lintegral_biUnion_finset (pairwise_disjoint_cellAt.set_pairwise _)
        (fun n _ => measurableSet_cellAt n) _).le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (ENNReal.sum_lt_top.2 fun n _ => ?_).ne
  rw [lintegral_cells (fun y => ‖F y‖ₑ)]
  exact hF.hasFiniteIntegral

theorem summable_square {F : Plane → ℝ} (hF : Integrable F) (z : Plane) (l : ℝ) :
    Summable fun k : Fin 2 → ℤ => ∫ y in openSquare z l, ‖F (y + latticePoint k)‖ := by
  refine (ENNReal.summable_toReal (lintegral_square_ne_top hF z l)).congr fun k => ?_
  exact (integral_norm_eq_lintegral_enorm
    (hF.comp_add_right (latticePoint k)).aestronglyMeasurable.restrict).symm

theorem aestronglyMeasurable_per {F : Plane → ℝ} (hF : Integrable F) :
    AEStronglyMeasurable (per F) volume := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin 2 → ℤ)))
    (f := fun s y => ∑ k ∈ s, F (y + latticePoint k)) (fun s => ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum s fun k _ =>
      (hF.comp_add_right (latticePoint k)).aestronglyMeasurable
  · filter_upwards [ae_summable hF] with y hy
    exact hy.hasSum

theorem integrableOn_per {F : Plane → ℝ} (hF : Integrable F) (z : Plane) (l : ℝ) :
    IntegrableOn (per F) (openSquare z l) := by
  refine ⟨(aestronglyMeasurable_per hF).restrict, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun y => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum fun k =>
    (hF.comp_add_right (latticePoint k)).aestronglyMeasurable.enorm.restrict]
  exact (lintegral_square_ne_top hF z l).lt_top

theorem hasSum_test {F ψ : Plane → ℝ} (hF : Integrable F) (hψ : Continuous ψ) {M : ℝ}
    (hM : ∀ x, ‖ψ x‖ ≤ M) (z : Plane) (l : ℝ) :
    HasSum (fun k => ∫ y in openSquare z l, F (y + latticePoint k) * ψ y)
      (∫ y in openSquare z l, per F y * ψ y) := by
  have hi : ∀ k : Fin 2 → ℤ, Integrable (fun y => F (y + latticePoint k))
      (volume.restrict (openSquare z l)) := fun k =>
    (hF.comp_add_right (latticePoint k)).integrableOn
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun (k : Fin 2 → ℤ) y => F (y + latticePoint k) * ψ y)
    (μ := volume.restrict (openSquare z l))
    (fun k => (hi k).mul_bdd (c := M) hψ.aestronglyMeasurable (.of_forall hM)) ?_
  · simpa only [per, tsum_mul_right] using h
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _) (fun k => ?_)
      ((summable_square hF z l).mul_left M)
    rw [← integral_const_mul]
    refine integral_mono ((hi k).mul_bdd (c := M) hψ.aestronglyMeasurable (.of_forall hM)).norm
      ((hi k).norm.const_mul M) fun y => ?_
    simp only
    rw [norm_mul, mul_comm]
    gcongr
    exact hM y

/-! ### The gradient -/

variable {θ : ℝ} {u : Plane → ℝ}

theorem weak_translate (hθ : 0 < θ) (hu : IsLocalFun u) {φ : Plane → ℝ}
    (hφ : IsTest (openSquare 0 3) φ) (i : Fin 2) (k : Fin 2 → ℤ) :
    ∫ y in openSquare 0 3, conv (yukawa θ) u (y + latticePoint k) *
        fderiv ℝ φ y (EuclideanSpace.single i 1) =
      -∫ y in openSquare 0 3, conv (dk θ i) u (y + latticePoint k) * φ y := by
  have h := (isH1_yconv hθ hu (latticePoint k) (l := 3) (by norm_num)).weakGrad φ hφ i
  refine h.trans (congrArg Neg.neg (integral_congr_ae (ae_restrict_of_ae ?_)))
  have hi := integrable_prod_kernel (integrable_gradient_yukawa hθ) hu.integrable (latticePoint k)
  filter_upwards [hi.prod_right_ae] with y hy
  have h1 : (yconvGrad θ u (latticePoint k) y) i =
      ∫ y', u y' * (∇ (yukawa θ) (y + latticePoint k - y')) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hy).symm
  simp only [h1, conv, dk]
  congr 2; ext y'; ring

/-- The weak gradient of the sum of the translates. -/
theorem gradient_eq (hθ : 0 < θ) (hu : IsLocalFun u) {p : Plane → Plane} {f : Plane → ℝ} {c : ℝ}
    (hf : ∀ x, f x = c * per (conv (yukawa θ) u) x) (h : IsH1 (openSquare 0 3) f p) (i : Fin 2) :
    ∀ᵐ x, x ∈ openSquare 0 3 → p x i = c * per (conv (dk θ i) u) x := by
  have hS := LocalSpace.isOpen_square 0 3
  have hfin := LocalSpace.isFiniteMeasure_restrict 0 3
  have iV := integrable_conv (integrable_yukawa hθ) hu.integrable
  have iD := integrable_conv (integrable_dk hθ i) hu.integrable
  have ip : IntegrableOn (fun x => p x i) (openSquare 0 3) :=
    (LocalSpace.memLp_coord h.gradMemLp i).integrable (by norm_num)
  have iP := (integrableOn_per iD 0 3).const_mul c
  have hl := (ip.sub iP).locallyIntegrableOn
  have key := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun φ h1 h2 h3 => ?_
  · filter_upwards [key] with x hx hxS
    exact sub_eq_zero.1 (hx hxS)
  have hφ : IsTest (openSquare 0 3) φ := ⟨h1, h2, h3⟩
  obtain ⟨M, hM⟩ := (LocalSpace.continuous_partial hφ i).bounded_above_of_compact_support
    (LocalSpace.hasCompactSupport_partial hφ i)
  obtain ⟨M', hM'⟩ := h1.continuous.bounded_above_of_compact_support h2
  have s1 := hasSum_test iV (LocalSpace.continuous_partial hφ i) hM 0 3
  have s2 := (hasSum_test iD h1.continuous hM' 0 3).neg
  have e := s1.unique (hasSum_congr' s2 fun k => weak_translate hθ hu hφ i k)
  have w := h.weakGrad φ hφ i
  simp only [hf, mul_assoc] at w
  rw [integral_const_mul, e] at w
  have e1 : ∫ x, φ x • ((fun x => p x i) - fun x => c * per (conv (dk θ i) u) x) x =
      ∫ x in openSquare 0 3, φ x • ((fun x => p x i) - fun x => c * per (conv (dk θ i) u) x) x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]).symm
  have j1 : Integrable (fun x => p x i * φ x) (volume.restrict (openSquare 0 3)) :=
    ip.mul_bdd (c := M') h1.continuous.aestronglyMeasurable (.of_forall hM')
  have j2 : Integrable (fun x => per (conv (dk θ i) u) x * φ x)
      (volume.restrict (openSquare 0 3)) :=
    (integrableOn_per iD 0 3).mul_bdd (c := M') h1.continuous.aestronglyMeasurable (.of_forall hM')
  rw [e1]
  calc _ = ∫ x in openSquare 0 3, (p x i * φ x - c * (per (conv (dk θ i) u) x * φ x)) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [Pi.sub_apply, smul_eq_mul]; ring
    _ = 0 := by
        rw [integral_sub j1 (j2.const_mul c), integral_const_mul]
        linarith

/-! ### The periodic function -/

/-- The kernel of `(θ-σΔ)⁻¹`, `θ = K⁻²`. -/
@[expose] noncomputable def gk (σ K : ℝ) (z : Plane) : ℝ := σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) z

/-- The periodic function of `Flow.Torus.Stmt`. -/
@[expose] noncomputable def pot (σ : ℝ) (u : Plane → ℝ) (K : ℝ) (x : Plane) : ℝ :=
  per (conv (gk σ K) u) x - K ^ 2 * ∫ y, u y

theorem pot_add (σ : ℝ) (u : Plane → ℝ) (K : ℝ) (y : Plane) (n : Fin 2 → ℤ) :
    pot σ u K (y + latticePoint n) = pot σ u K y := by rw [pot, pot, per_add]

/-- The norm in `L²` of the plane. -/
@[expose] noncomputable def nrm (u : Plane → ℝ) : ℝ := (eLpNorm u 2 volume).toReal

theorem nrm_nonneg (u : Plane → ℝ) : 0 ≤ nrm u := ENNReal.toReal_nonneg

theorem l2_add_le {f g : Plane → Plane} (hf : MemLp f 2 (volume.restrict (openSquare 0 3)))
    (hg : MemLp g 2 (volume.restrict (openSquare 0 3))) :
    l2 3 (fun x => f x + g x) ≤ l2 3 f + l2 3 g := by
  rw [l2, l2, l2, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

/-- The data `X`, `X'` of the periodic function for the lengths `K`, `K'`, with gradients. -/
structure IsPot (C σ K K' : ℝ) (u : Plane → ℝ) (X X' : LocalSpace 3) (p p' : Plane → Plane) :
    Prop where
  isH1 : IsH1 (openSquare 0 3) (pot σ u K) p
  isH1' : IsH1 (openSquare 0 3) (pot σ u K') p'
  fn : ∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = pot σ u K x
  fn' : ∀ᵐ x, x ∈ openSquare 0 3 → X'.fn x = pot σ u K' x
  norm_le : ‖X‖ ≤ C * nrm u
  norm_le' : ‖X'‖ ≤ C * nrm u
  norm_sub : ‖X' - X‖ ≤ C * (K ^ 2)⁻¹ * nrm u
  grad_le : l2 3 p ≤ C * nrm u
  grad_le' : l2 3 p' ≤ C * nrm u
  grad_sub : l2 3 (fun x => p' x - p x) ≤ C * (K ^ 2)⁻¹ * nrm u

theorem exists_isPot (hT : Flow.Torus.Stmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ K K' : ℝ) (u : Plane → ℝ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → IsLocalFun u →
      ∃ X X' p p', IsPot C σ K K' u X X' p p' := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨8 * |C|, by positivity, fun σ K K' u hσ hK h1 h2 hu => ?_⟩
  obtain ⟨-, p, p', H, H', b, b'⟩ := hC σ K K' u hσ hK h1 h2 hu.memLp hu.zero (pot σ u)
    fun k x => rfl
  have a0 := abs_nonneg C
  have n0 := nrm_nonneg u
  have hK2 : 0 < (K ^ 2)⁻¹ := by positivity
  have hK1 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have conv : ∀ {f : Plane → ℝ} {q : Plane → Plane} {D : ℝ}, 0 ≤ D →
      h1Norm (openSquare 0 3) f q ≤ ENNReal.ofReal D * eLpNorm u 2 volume →
      l2 3 f + 3 * l2 3 q ≤ 4 * (D * nrm u) ∧ l2 3 q ≤ D * nrm u := by
    intro f q D hD h
    have e : ENNReal.ofReal D * eLpNorm u 2 volume = ENNReal.ofReal (D * nrm u) := by
      rw [ENNReal.ofReal_mul hD, nrm, ENNReal.ofReal_toReal hu.memLp.eLpNorm_ne_top]
    rw [e, h1Norm] at h
    have q1 := l2_le (by positivity) (le_self_add.trans h)
    have q2 := l2_le (by positivity) (le_add_self.trans h)
    constructor <;> linarith
  have b1 := conv a0 (b.trans (by gcongr; exact le_abs_self C))
  have b2 := conv (D := |C| * (K ^ 2)⁻¹) (by positivity)
    (b'.trans (by gcongr; exact le_abs_self C))
  have H2 := LocalSpace.isH1_add H' (LocalSpace.isH1_smul (-1) H)
  have e1 : pot σ u K' + (-1 : ℝ) • pot σ u K = fun x => pot σ u K' x - pot σ u K x := by
    ext x; simp [sub_eq_add_neg]
  have e2 : p' + (-1 : ℝ) • p = fun x => p' x - p x := by
    ext1 x; simp [sub_eq_add_neg]
  have n1 := norm_ofH1_le (by norm_num) H
  have n2 := norm_ofH1_le (by norm_num) H2
  have e3 : LocalSpace.ofH1 H2 = LocalSpace.ofH1 H' - LocalSpace.ofH1 H := by
    rw [ofH1_add H' (LocalSpace.isH1_smul (-1) H), ofH1_smul (-1) H, neg_one_smul,
      sub_eq_add_neg]
  rw [e3, e1, e2] at n2
  have c1 : |C| * (K ^ 2)⁻¹ * nrm u ≤ |C| * nrm u := by
    have : |C| * (K ^ 2)⁻¹ ≤ |C| := mul_le_of_le_one_right a0 hK1
    gcongr
  have fnl : ∀ {f : Plane → ℝ} {q : Plane → Plane} (h : IsH1 (openSquare 0 3) f q),
      ∀ᵐ x, x ∈ openSquare 0 3 → (LocalSpace.ofH1 h).fn x = f x := fun h => by
    filter_upwards [fn_ofH1 h] with x hx hxS
    rw [hx, indicator_of_mem hxS]
  have m0 : 0 ≤ |C| * nrm u := by positivity
  have m1 : 0 ≤ |C| * (K ^ 2)⁻¹ * nrm u := by positivity
  refine ⟨LocalSpace.ofH1 H, LocalSpace.ofH1 H', p, p', H, H', fnl H, fnl H', ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · linarith [b1.1]
  · have := norm_add_le (LocalSpace.ofH1 H' - LocalSpace.ofH1 H) (LocalSpace.ofH1 H)
    rw [sub_add_cancel] at this
    linarith [b1.1, b2.1]
  · calc _ ≤ 4 * (|C| * (K ^ 2)⁻¹ * nrm u) := n2.trans b2.1
      _ ≤ _ := by linarith
  · linarith [b1.2]
  · have := l2_add_le (f := fun x => p' x - p x) (H'.gradMemLp.sub H.gradMemLp) H.gradMemLp
    simp only [sub_add_cancel] at this
    change l2 3 p' ≤ _ at this
    linarith [b1.2, b2.2]
  · calc _ ≤ |C| * (K ^ 2)⁻¹ * nrm u := b2.2
      _ ≤ _ := by linarith

end PlanarDrift.FreeSum
