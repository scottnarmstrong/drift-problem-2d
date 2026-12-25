module

public import PlanarDrift.Proofs.Residual.Comparison.Iterate
public import PlanarDrift.Proofs.Residual.Comparison.Products
public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The comparison of the two residuals, from Lemma 11.5 (iii) by a partition of unity, §11.3:
a test field in the square of side `4` is a sum of test fields in the squares `2V` with `3V` in the
square of side `8`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-! ### The partition -/

/-- The points of `ℤ²` which are used for the square of side `4`. -/
def cells : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-2) 2

lemma mem_cells {k : Fin 2 → ℤ} : k ∈ cells ↔ ∀ i, -2 ≤ k i ∧ k i ≤ 2 := by
  simp [cells, Fintype.mem_piFinset]

lemma cell_subset {k : Fin 2 → ℤ} (hk : k ∈ cells) :
    openSquare (latticePoint k) 3 ⊆ openSquare 0 8 := by
  intro x hx i
  have h1 := abs_lt.1 (hx i)
  obtain ⟨h2, h3⟩ := mem_cells.1 hk i
  have h2' : (-2 : ℝ) ≤ k i := by exact_mod_cast h2
  have h3' : (k i : ℝ) ≤ 2 := by exact_mod_cast h3
  simp only [latticePoint, PiLp.zero_apply, sub_zero] at h1 ⊢
  exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma sum_choose_le {j : ℕ} (hj : j ≤ 2) {a b : ℕ → ℝ} {K B : ℝ} (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i ≤ 2, a i ≤ K) (hb : ∀ i ≤ 2, b i ≤ B) :
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * b (j - i) ≤ 4 * K * B := by
  have h0 : 0 ≤ K * B := by positivity
  have h : ∀ i ≤ 2, ∀ k ≤ 2, a i * b k ≤ K * B := fun i hi k hk =>
    mul_le_mul (ha i hi) (hb k hk) (hb0 k) hK
  have h00 := h 0 (by norm_num) 0 (by norm_num)
  have h01 := h 0 (by norm_num) 1 (by norm_num)
  have h02 := h 0 (by norm_num) 2 (by norm_num)
  have h10 := h 1 (by norm_num) 0 (by norm_num)
  have h11 := h 1 (by norm_num) 1 (by norm_num)
  have h20 := h 2 (by norm_num) 0 (by norm_num)
  interval_cases j <;> norm_num [Finset.sum_range_succ] <;> linarith

/-- The product of a cutoff function and a test field. -/
lemma ckTest_mul {ω : Plane → ℝ} {φ : Plane → Plane} {K B : ℝ} {U V : Set Plane}
    (hω : ContDiff ℝ 2 ω) (hs : tsupport ω ⊆ V) (hK : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ω x‖ ≤ K)
    (h : IsCkTest 2 1 U B φ) : IsCkTest 2 1 V (4 * K * B) fun x => ω x • φ x := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  have hφ : ContDiff ℝ 2 φ := h.contDiff
  have hb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ B := fun i hi x => by
    have h1 := h.bound i hi x
    rwa [one_pow, one_mul] at h1
  have h1 : ContDiff ℝ 2 fun x => ω x • φ x := hω.smul hφ
  have h2 : HasCompactSupport fun x => ω x • φ x := h.compact.smul_left (f := ω)
  have h3 : tsupport (fun x => ω x • φ x) ⊆ V := (tsupport_smul_subset_left ω φ).trans hs
  have h4 : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (fun x => ω x • φ x) x‖ ≤ 4 * K * B := by
    intro j hj x
    exact (norm_iteratedFDeriv_smul_le hω hφ x (n := j) (by exact_mod_cast hj)).trans
      (sum_choose_le hj (a := fun i => ‖iteratedFDeriv ℝ i ω x‖)
        (b := fun i => ‖iteratedFDeriv ℝ i φ x‖) hK0 (ckTest_nonneg h) (fun _ => norm_nonneg _)
        (fun i hi => hK i hi x) fun i hi => hb i hi x)
  exact ⟨h1, h2, h3, fun j hj x => by rw [one_pow, one_mul]; exact h4 j hj x⟩

theorem exists_split : ∃ K : ℝ, 0 < K ∧ ∀ (φ : Plane → Plane) (B : ℝ),
    IsCkTest 2 1 (openSquare 0 4) B φ → ∃ ψ : (Fin 2 → ℤ) → Plane → Plane,
      (∀ k ∈ cells, IsCkTest 2 1 (openSquare (latticePoint k) 2) (K * B) (ψ k)) ∧
      φ = fun x => ∑ k ∈ cells, ψ k x := by
  obtain ⟨ω, hω, -, hsum, -⟩ := Bg.LatticePartition.proof
  have hω2 : ContDiff ℝ 2 ω :=
    hω.contDiff.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)
  have h1 : ∀ j : ℕ, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ j ω x‖ ≤ K := fun j =>
    (hω.contDiff.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hω.compact.iteratedFDeriv j)
  choose K hK using h1
  set L := |K 0| + |K 1| + |K 2| + 1 with hL
  have hL0 : 0 < L := by positivity
  have hKL : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ω x‖ ≤ L := fun j hj x => by
    refine (hK j x).trans ((le_abs_self _).trans ?_)
    have a0 := abs_nonneg (K 0)
    have a1 := abs_nonneg (K 1)
    have a2 := abs_nonneg (K 2)
    interval_cases j <;> linarith
  refine ⟨4 * L, by positivity, fun φ B h => ⟨fun k x => ω (x - latticePoint k) • φ x,
    fun k _ => ckTest_mul (hω2.comp (contDiff_id.sub contDiff_const)) ?_ (fun j hj x => ?_) h, ?_⟩⟩
  · have h2 : tsupport (fun x => ω (x - latticePoint k)) ⊆
        (fun x => x - latticePoint k) ⁻¹' tsupport ω :=
      closure_minimal (fun u hu => subset_tsupport ω hu)
        ((isClosed_tsupport ω).preimage (by fun_prop))
    intro x hx i
    have := hω.support (h2 hx) i
    simpa using this
  · have := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := ω) j (latticePoint k) x
    exact (congrArg norm this).trans_le (hKL j hj _)
  · funext x
    rw [← Finset.sum_smul]
    by_cases hx : φ x = 0
    · rw [hx, smul_zero]
    have hx4 := h.support (subset_tsupport φ hx)
    rw [← finsum_eq_sum_of_support_subset, hsum x, one_smul]
    intro k hk
    rw [Finset.mem_coe, mem_cells]
    intro i
    have h3 := abs_lt.1 (hω.support (subset_tsupport ω hk) i)
    have h4 := abs_lt.1 (hx4 i)
    simp only [latticePoint, PiLp.zero_apply, PiLp.sub_apply, sub_zero] at h3 h4
    have h5 : (-3 : ℝ) < k i := by linarith [h3.2, h4.1]
    have h6 : (k i : ℝ) < 3 := by linarith [h3.1, h4.2]
    have h5' : (-3 : ℤ) < k i := by exact_mod_cast h5
    have h6' : k i < (3 : ℤ) := by exact_mod_cast h6
    omega

/-! ### The right side of (11.2) is additive -/

lemma identityPair_sum {η : ℝ} {d : Plane → Plane} {ρ k χ : Plane → ℝ} {e p : Plane → Plane}
    (G : UnitGauge 1 η d ρ k e) (hχ : Continuous χ)
    (hp : ∀ (z : Plane) (l : ℝ), IsH1 (openSquare z l) χ p) (σ : ℝ) {ι : Type*} (s : Finset ι)
    {ψ : ι → Plane → Plane} (hψ : ∀ i ∈ s, ContDiff ℝ 1 (ψ i) ∧ HasCompactSupport (ψ i)) :
    identityPair ρ k e σ χ p (fun x => ∑ i ∈ s, ψ i x) =
      ∑ i ∈ s, identityPair ρ k e σ χ p (ψ i) := by
  simp only [identityPair]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have hd : fderiv ℝ (fun x => ∑ i ∈ s, ψ i x) x = ∑ i ∈ s, fderiv ℝ (ψ i) x :=
      fderiv_fun_sum fun i hi => (hψ i hi).1.differentiable one_ne_zero x
    have h1 : divergence (fun x => ∑ i ∈ s, ψ i x) x = ∑ i ∈ s, divergence (ψ i) x := by
      simp only [divergence, hd, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_add_distrib]
    have h2 : curl (fun x => ∑ i ∈ s, ψ i x) x = ∑ i ∈ s, curl (ψ i) x := by
      simp only [curl, hd, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_sub_distrib]
    simp only [h1, h2, inner_sum, Finset.mul_sum, Finset.sum_add_distrib]
  · intro i hi
    obtain ⟨h1, hc⟩ := hψ i hi
    obtain ⟨R, hR, hs⟩ := exists_square hc
    have hO := isOpen_openSquare 0 R
    have hb := isBounded_openSquare 0 R
    have off : ∀ x ∉ openSquare 0 R, x ∉ tsupport (ψ i) := fun x hx h => hx (hs h)
    have hp2 := (hp 0 R).gradMemLp
    have cw : Continuous fun x => χ x - 1 := hχ.sub continuous_const
    have ci : ∀ {f : Plane → ℝ}, Continuous f → Integrable f (volume.restrict (openSquare 0 R)) :=
      fun hf => memLp_one_iff_integrable.1 (memLp_of_continuous hO hb hf 1)
    refine (integrableOn_iff_integrable_of_support_subset (s := openSquare 0 R) fun x hx => ?_).1 ?_
    · by_contra h'
      refine hx ?_
      simp only
      rw [image_eq_zero_of_notMem_tsupport (off x h'), div_zero_off (off x h'),
        curl_zero_off (off x h')]
      simp
    · refine Integrable.add (Integrable.add (Integrable.add ?_ ?_) ?_) ?_
      · exact ci (cw.mul (G.contDiff.continuous.inner h1.continuous))
      · exact integrable_inner (((G.isCoeff _).neg.memLp_flux hp2).sub (hp2.const_smul σ))
          (memLp_of_continuous hO hb h1.continuous 2)
      · exact ci ((continuous_const.mul (cw.mul (G.cont_rho.sub continuous_const))).mul
          (continuous_divergence h1))
      · exact ci ((cw.mul G.cont_k).mul (continuous_curl h1))

/-! ### The comparison -/

/-- The difference of `𝐟_r` for `b` and `𝓑(s 𝐞_s)` for `d`, tested in the square of side `4`, from a
bound of `χ - 1` in the square of side `8`. -/
theorem exists_compare (H : Gauges) (hF : Residual.Flux.Stmt) (hI : Residual.Identity.Stmt)
    (hQ : Residual.QuotientField.Stmt) : ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 < C ∧
    ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane) (b d : Drift),
      QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ → 8 ≤ N → ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ openSquare 0 8, |densityQuotient η b d r s X u - 1| ≤ M) →
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ (φ : Plane → Plane) (B : ℝ),
        IsCkTest 2 1 (openSquare 0 4) B φ →
        |rhsPair η b r σ X s φ -
            ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
          C * (δ + |runningDiffusivity μ η s - σ|) * (M + (1 - (s / r) ^ 2) * δ) * B := by
  obtain ⟨δ₁, C, hδ₁, hC, h1⟩ := hQ
  obtain ⟨K, hK, h2⟩ := exists_split
  refine ⟨δ₁, 25 * C * K, hδ₁, by positivity,
    fun μ Q η P N δ s r X b d h hδ hN8 M hM hsup σ hσ φ B hφ => ?_⟩
  obtain ⟨hs, hr⟩ := setting_pos h
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast hφ.contDiff
  have cχ := (continuous_quotient H h).sub (continuous_const (y := (1 : ℝ)))
  have h8 : openSquare (0 : Plane) 8 ⊆ openSquare 0 N := Hoelder.openSquare_mono 0 hN8'
  obtain ⟨p, hp, hid⟩ := hI η r s s b d X h.eta_pos hr hs hs
  have hid := hid σ (halo N s X) φ (isOpen_openSquare _ _) h.completion.agree hφ2 hφ.compact
    fun y hy => (mem_halo hs y).2 (h8 (Hoelder.openSquare_mono 0 (by norm_num) (hφ.support hy)))
  have hp' : ∀ (z : Plane) (l : ℝ), IsH1 (openSquare z l) (densityQuotient η b d r s X) p :=
    fun z l => hp z l (subset_univ _)
  rw [(hF η s σ d X φ h.eta_pos hs hφ2 hφ.compact).1, hid]
  obtain ⟨ψ, hψ, e⟩ := h2 φ B hφ
  rw [e]
  have hsum := identityPair_sum (H.unit_self h.eta_pos hs d X) (continuous_quotient H h) hp' σ
    cells (ψ := ψ) fun k hk => ⟨(hψ k hk).contDiff.of_le (by norm_num), (hψ k hk).compact⟩
  refine (congrArg abs hsum).trans_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hcard : cells.card = 25 := by decide
  refine (Finset.sum_le_card_nsmul _ _
    (C * (δ + |runningDiffusivity μ η s - σ|) * (M + (1 - (s / r) ^ 2) * δ) * (K * B))
    fun k hk => ?_).trans (le_of_eq ?_)
  · have hk3 := cell_subset hk
    exact h1 μ Q η P N δ s r X b d h hδ (latticePoint k) p M (hk3.trans h8) (hp' _ _) hM
      (avgNorm_le_of_sup (by norm_num) cχ fun u hu => hsup u (hk3 hu)) σ hσ (ψ k) _ (hψ k hk)
  · rw [hcard, nsmul_eq_mul]
    push_cast
    ring

end PlanarDrift.Comparison
