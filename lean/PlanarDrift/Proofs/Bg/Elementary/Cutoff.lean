module

public import PlanarDrift.Statements.Bg.Elementary
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Proof of `Bg.Cutoff.Stmt` (node `b.cutoff`, §6.4 and §12.2 of the paper): a cutoff function
between two concentric squares, a product of smooth steps in the two coordinates. -/

public section

open Set Finset

namespace PlanarDrift

/-- Every derivative of the smooth step is bounded. -/
private theorem elementary_smoothTransition_bound (n : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, ‖iteratedDeriv n Real.smoothTransition t‖ ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun t => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have hc : Continuous (iteratedDeriv n Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := n)).continuous_iteratedDeriv n le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hzero : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → iteratedDeriv n Real.smoothTransition t = 0 := by
    intro t ht
    have hconst : ∀ (c : ℝ), iteratedDeriv n (fun _ : ℝ => c) t = 0 := by
      intro c
      rw [iteratedDeriv_const, ite_eq_right hn.ne']
    rcases not_and_or.1 ht with h | h
    · have he : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [(he.iteratedDeriv n).eq_of_nhds, hconst]
    · have he : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [(he.iteratedDeriv n).eq_of_nhds, hconst]
  refine ⟨max M 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [hzero t ht, norm_zero]
    exact le_max_right _ _

/-- Leibniz's rule for two factors with geometric bounds of their derivatives. -/
private theorem elementary_leibniz_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {M N : ℕ → ℝ} {r : ℝ} (hM : ∀ i x, ‖iteratedFDeriv ℝ i f x‖ ≤ M i * r ^ i)
    (hN : ∀ i x, ‖iteratedFDeriv ℝ i g x‖ ≤ N i * r ^ i) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * M i * N (n - i)) * r ^ n := by
  refine (norm_iteratedFDeriv_mul_le (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hf hg x
    (by exact_mod_cast le_top)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 := mul_le_mul (hM i x) (hN (n - i) x) (norm_nonneg _)
    ((norm_nonneg _).trans (hM i x))
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n.choose i) : (0 : ℝ) ≤ _)
  refine (le_of_eq (by ring)).trans (h2.trans_eq ?_)
  have hr : r ^ n = r ^ i * r ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
  rw [hr]
  ring

/-- The derivatives of a step `s ↦ S (c + a s)`. -/
private theorem elementary_affine_step {M : ℕ → ℝ}
    (hM : ∀ (n : ℕ) (t : ℝ), ‖iteratedDeriv n Real.smoothTransition t‖ ≤ M n) (c a : ℝ)
    (n : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s => Real.smoothTransition (c + a * s)) s‖ ≤ M n * |a| ^ n := by
  have hS : ContDiff ℝ n (fun u => Real.smoothTransition (c + u)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_mul hS a]
  simp only [iteratedDeriv_comp_const_add]
  rw [norm_mul, norm_pow, Real.norm_eq_abs a, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM n _) (pow_nonneg (abs_nonneg a) n)

theorem Bg.Cutoff.proof : Bg.Cutoff.Stmt := by
  choose M hM using elementary_smoothTransition_bound
  set K : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * M i * M (n - i) with hK
  set L : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * K i * K (n - i) with hL
  refine ⟨fun n => L n * 4 ^ n, fun z a b ha hab => ?_⟩
  set d := (b - a) / 4 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set c := a / 2 + d with hc
  set H : ℝ → ℝ := fun s => Real.smoothTransition (c / d + -d⁻¹ * s) *
    Real.smoothTransition (c / d + d⁻¹ * s) with hH
  have hHsm : ContDiff ℝ (⊤ : ℕ∞) H :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hHbd : ∀ (n : ℕ) (s : ℝ), ‖iteratedFDeriv ℝ n H s‖ ≤ K n * d⁻¹ ^ n := by
    intro n s
    have hdi : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.2 hd0)
    refine elementary_leibniz_bound (M := M) (N := M)
      (Real.smoothTransition.contDiff.comp (by fun_prop))
      (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun i x => ?_) (fun i x => ?_) n s
    · have := elementary_affine_step hM (c / d) (-d⁻¹) i x
      rwa [abs_neg, hdi] at this
    · have := elementary_affine_step hM (c / d) d⁻¹ i x
      rwa [hdi] at this
  have hH01 : ∀ s, 0 ≤ H s ∧ H s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)⟩
  have hplus : ∀ s, c / d + d⁻¹ * s = (c + s) / d := fun s => by
    rw [inv_mul_eq_div]
    exact (add_div _ _ _).symm
  have hminus : ∀ s, c / d + -d⁻¹ * s = (c - s) / d := fun s => by
    rw [neg_mul, inv_mul_eq_div, ← sub_eq_add_neg]
    exact (sub_div _ _ _).symm
  have hH1 : ∀ s, |s| ≤ a / 2 → H s = 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    have e1 : 1 ≤ (c - s) / d := by rw [le_div_iff₀ hd0]; linarith
    have e2 : 1 ≤ (c + s) / d := by rw [le_div_iff₀ hd0]; linarith
    simp only [hH, hminus, hplus, Real.smoothTransition.one_of_one_le e1,
      Real.smoothTransition.one_of_one_le e2, mul_one]
  have hH0 : ∀ s, H s ≠ 0 → |s| ≤ c := by
    intro s hs
    rw [abs_le]
    constructor
    · by_contra h
      have e : (c + s) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
      exact hs (by simp only [hH, hplus, Real.smoothTransition.zero_of_nonpos e, mul_zero])
    · by_contra h
      have e : (c - s) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
      exact hs (by simp only [hH, hminus, Real.smoothTransition.zero_of_nonpos e, zero_mul])
  set F : Fin 2 → Plane → ℝ := fun i x => H (x i - z i) with hF
  have hFsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i) := fun i =>
    hHsm.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)
  have hFbd : ∀ (i : Fin 2) (n : ℕ) (x : Plane),
      ‖iteratedFDeriv ℝ n (F i) x‖ ≤ K n * d⁻¹ ^ n := by
    intro i n x
    set G : ℝ → ℝ := fun s => H (s - z i) with hG
    have hGsm : ContDiff ℝ (⊤ : ℕ∞) G := hHsm.comp (contDiff_id.sub contDiff_const)
    have hFG : F i = G ∘ EuclideanSpace.proj (𝕜 := ℝ) i := rfl
    have hproj : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le y i
    rw [hFG, ContinuousLinearMap.iteratedFDeriv_comp_right _ hGsm x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hGbd : ∀ s, ‖iteratedFDeriv ℝ n G s‖ ≤ K n * d⁻¹ ^ n := by
      intro s
      rw [hG, iteratedFDeriv_comp_sub]
      exact hHbd n _
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hGbd _)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hproj
  set θ : Plane → ℝ := fun x => F 0 x * F 1 x with hθ
  have hsub : tsupport θ ⊆ {x : Plane | ∀ i, |x i - z i| ≤ c} := by
    refine closure_minimal (fun x hx i => ?_) ?_
    · have hx' : F 0 x ≠ 0 ∧ F 1 x ≠ 0 := mul_ne_zero_iff.1 hx
      refine hH0 _ ?_
      fin_cases i
      · exact hx'.1
      · exact hx'.2
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const
  have hcpt : HasCompactSupport θ := by
    refine HasCompactSupport.intro (isCompact_closedBall z (2 * c)) fun x hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have hi := hsub h
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq,
      Real.sqrt_le_left (by linarith), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hi 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hi 1) 2
    nlinarith only [h0, h1, hc0]
  refine ⟨θ, ⟨(hFsm 0).mul (hFsm 1), hcpt, fun x hx i => ?_⟩, fun x => ?_, fun x hx => ?_,
    fun n x => ?_⟩
  · refine lt_of_le_of_lt (hsub hx i) ?_
    rw [hc, hd]
    linarith
  · exact ⟨mul_nonneg (hH01 _).1 (hH01 _).1,
      (mul_le_mul (hH01 _).2 (hH01 _).2 (hH01 _).1 zero_le_one).trans_eq (mul_one 1)⟩
  · simp only [hθ, hF, hH1 _ (hx 0), hH1 _ (hx 1), mul_one]
  · refine (elementary_leibniz_bound (M := K) (N := K) (hFsm 0) (hFsm 1) (hFbd 0) (hFbd 1)
      n x).trans_eq ?_
    change L n * d⁻¹ ^ n = L n * 4 ^ n / (b - a) ^ n
    rw [hd, inv_div, div_pow, mul_div_assoc]

end PlanarDrift
