module

public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain

/-! Tools for the comparison principles of Section 8 (§8.3): an inequality which holds for
nonnegative test functions holds for the nonnegative functions in `H¹₀(U)`. A test function `φ` is
replaced by `G ∘ φ` with a smooth function `G ≥ 0`, `G(0) = 0`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

/-- The smooth step: zero for `t ≤ 0`, one for `t ≥ 1`, with a bounded derivative. -/
theorem exists_step : ∃ (S S' : ℝ → ℝ) (D : ℝ), 0 < D ∧ ContDiff ℝ (⊤ : ℕ∞) S ∧ Continuous S' ∧
    (∀ t, HasDerivAt S (S' t) t) ∧ (∀ t, 0 ≤ S t ∧ S t ≤ 1) ∧ (∀ t ≤ 0, S t = 0) ∧
    (∀ t, 1 ≤ t → S t = 1) ∧ (∀ t, 0 ≤ S' t ∧ S' t ≤ D) ∧ ∀ t, S' t ≠ 0 → 0 ≤ t ∧ t ≤ 1 := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hc.continuous_deriv (by simp)
  have h0 : ∀ t, deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    by_contra hn
    refine ht ?_
    rcases not_and_or.1 hn with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
  have hmono : Monotone Real.smoothTransition := Real.smoothTransition.monotone
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨Real.smoothTransition, deriv Real.smoothTransition, max D 1, by positivity, hc, hd,
    fun t => (hc.differentiable (by simp) t).hasDerivAt,
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩,
    fun t ht => Real.smoothTransition.zero_of_nonpos ht,
    fun t ht => Real.smoothTransition.one_of_one_le ht, fun t => ⟨hmono.deriv_nonneg, ?_⟩, h0⟩
  by_cases ht : deriv Real.smoothTransition t = 0
  · rw [ht]; positivity
  · exact ((le_abs_self _).trans (hD t (h0 t ht))).trans (le_max_left _ _)

variable {U : Set Plane}

/-- The composition of `v ∈ H¹₀(U)` with a smooth function `G ≥ 0`, `G(0) = 0`, with a bounded
derivative, is a limit in `H¹(U)` of nonnegative test functions. -/
theorem exists_nonneg_tests {v : Plane → ℝ} {r : Plane → Plane} (hv : IsH10 U v r) {G G' : ℝ → ℝ}
    {D : ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG' : Continuous G')
    (hd : ∀ t, HasDerivAt G (G' t) t ∧ |G' t| ≤ D) (h0 : G 0 = 0) (hpos : ∀ t, 0 ≤ G t) :
    IsH10 U (fun x => G (v x)) (fun x => G' (v x) • r x) ∧
    ∃ ψ : ℕ → Plane → ℝ, (∀ n, IsTest U (ψ n) ∧ ∀ x, 0 ≤ ψ n x) ∧
      Tendsto (fun n => eLpNorm (fun x => ψ n x - G (v x)) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => ∇ (ψ n) x - G' (v x) • r x) 2 (volume.restrict U))
        atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hv.approx
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h1).exists_seq_tendsto_ae
  have hvm := hv.memLp.aestronglyMeasurable
  have hm : ∀ n, AEStronglyMeasurable (φ (ns n)) (volume.restrict U) := fun n =>
    (hφ _).continuous.aestronglyMeasurable
  have hlip := abs_sub_le_of_hasDerivAt hd
  have hψ : ∀ n, IsTest U fun x => G (φ (ns n) x) := fun n =>
    ⟨hG.comp (hφ _).contDiff, (hφ _).compact.comp_left h0,
      (tsupport_comp_subset h0 _).trans (hφ _).support⟩
  have hgr : ∀ n x, ∇ (fun x => G (φ (ns n) x)) x = G' (φ (ns n) x) • ∇ (φ (ns n)) x := by
    intro n x
    have h : HasFDerivAt (fun x => G (φ (ns n) x)) (G' (φ (ns n) x) • fderiv ℝ (φ (ns n)) x) x :=
      (hd _).1.comp_hasFDerivAt x ((hφ _).differentiable x).hasFDerivAt
    ext i
    rw [gradient_apply, h.fderiv, PiLp.smul_apply, gradient_apply]
    rfl
  have hD : ∀ t, ‖G' t‖ ≤ D := fun t => (hd t).2
  have mG : MemLp (fun x => G (v x)) 2 (volume.restrict U) := by
    refine hv.memLp.of_le_mul (c := D) (hG.continuous.comp_aestronglyMeasurable hvm)
      (Eventually.of_forall fun x => ?_)
    simpa [h0] using hlip (v x) 0
  have mG' : MemLp (fun x => G' (v x) • r x) 2 (volume.restrict U) := by
    refine hv.gradMemLp.of_le_mul (c := D)
      ((hG'.comp_aestronglyMeasurable hvm).smul hv.gradMemLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
  have t1 : Tendsto (fun n => eLpNorm (fun x => G (φ (ns n) x) - G (v x)) 2 (volume.restrict U))
      atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le D
      (fun n => (hG.continuous.comp_aestronglyMeasurable (hm n)).sub mG.aestronglyMeasurable)
      (fun n x => hlip _ _) (h1.comp hns.tendsto_atTop)
  have t2 : Tendsto (fun n => eLpNorm (fun x => ∇ (fun x => G (φ (ns n) x)) x - G' (v x) • r x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => eLpNorm (fun x => G' (φ (ns n) x) • (∇ (φ (ns n)) x - r x)) 2
        (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_eLpNorm_of_norm_le D
        (fun n => (hG'.comp_aestronglyMeasurable (hm n)).smul
          ((hφ _).continuous_gradient.aestronglyMeasurable.sub hv.gradMemLp.aestronglyMeasurable))
        (fun n x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)) (h2.comp hns.tendsto_atTop)
    have a2 := tendsto_eLpNorm_comp_sub_smul hG' (fun t => (hd t).2) hvm hv.gradMemLp hm hae
    refine (tendsto_eLpNorm_add one_le_two a1 a2).congr fun n => ?_
    congr 1
    funext x
    rw [Pi.add_apply, hgr, smul_sub, sub_smul]
    abel
  exact ⟨IsH10.of_tendsto_test hψ mG mG' t1 t2, _, fun n => ⟨hψ n, fun x => hpos _⟩, t1, t2⟩

theorem integral_pair_split {μ : Measure Plane} {F s : Plane → Plane} {a T : Plane → ℝ}
    (hF : MemLp F 2 μ) (ha : MemLp a 2 μ) (hs : MemLp s 2 μ) (hT : MemLp T 2 μ) :
    ∫ x, (⟪F x, s x⟫ + a x * T x) ∂μ = (∫ x, ⟪F x, s x⟫ ∂μ) + ∫ x, T x * a x ∂μ := by
  have h : Integrable (fun x => a x * T x) μ := ha.integrable_mul hT
  rw [integral_add (integrable_inner hF hs) h]
  simp only [mul_comm (T _)]

theorem tendsto_integral_pair {μ : Measure Plane} {F s : Plane → Plane} {a T : Plane → ℝ}
    (hF : MemLp F 2 μ) (ha : MemLp a 2 μ) (hs : MemLp s 2 μ) (hT : MemLp T 2 μ)
    {sn : ℕ → Plane → Plane} {Tn : ℕ → Plane → ℝ} (hsn : ∀ n, MemLp (sn n) 2 μ)
    (hTn : ∀ n, MemLp (Tn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fun x => Tn n x - T x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => sn n x - s x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (⟪F x, sn n x⟫ + a x * Tn n x) ∂μ) atTop
      (𝓝 (∫ x, (⟪F x, s x⟫ + a x * T x) ∂μ)) := by
  rw [integral_pair_split hF ha hs hT]
  refine ((tendsto_integral_inner hsn hs hF h2).add
    (tendsto_integral_mul hTn hT ha h1)).congr fun n => ?_
  rw [integral_pair_split hF ha (hsn n) (hTn n)]

/-- An inequality for nonnegative test functions, tested with `G ∘ v`, `v ∈ H¹₀(U)`. -/
theorem weak_comp_nonneg {F : Plane → Plane} {a : Plane → ℝ} (hF : MemLp F 2 (volume.restrict U))
    (ha : MemLp a 2 (volume.restrict U))
    (H : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in U, (⟪F x, ∇ φ x⟫ + a x * φ x))
    {v : Plane → ℝ} {r : Plane → Plane} (hv : IsH10 U v r) {G G' : ℝ → ℝ}
    {D : ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG' : Continuous G')
    (hd : ∀ t, HasDerivAt G (G' t) t ∧ |G' t| ≤ D) (h0 : G 0 = 0) (hpos : ∀ t, 0 ≤ G t) :
    0 ≤ ∫ x in U, (⟪F x, G' (v x) • r x⟫ + a x * G (v x)) := by
  obtain ⟨hw, ψ, hψ, t1, t2⟩ := exists_nonneg_tests hv hG hG' hd h0 hpos
  exact ge_of_tendsto' (tendsto_integral_pair hF ha hw.gradMemLp hw.memLp
    (fun n => (hψ n).1.memLp_gradient 2 _) (fun n => (hψ n).1.memLp 2 _) t1 t2)
    fun n => H _ (hψ n).1 (hψ n).2

/-- An inequality for nonnegative test functions holds for the nonnegative functions in `H¹₀(U)`. -/
theorem weak_nonneg (hU : IsOpen U) {F : Plane → Plane} {a : Plane → ℝ}
    (hF : MemLp F 2 (volume.restrict U)) (ha : MemLp a 2 (volume.restrict U))
    (H : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in U, (⟪F x, ∇ φ x⟫ + a x * φ x))
    {T : Plane → ℝ} {s : Plane → Plane} (hT : IsH10 U T s)
    (h0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ T x) :
    0 ≤ ∫ x in U, (⟪F x, s x⟫ + a x * T x) := by
  obtain ⟨S, S', D, hD, hS, hS', hSd, hS01, hS0, hS1, hSD, hSs⟩ := exists_step
  -- `G_n(t) = t S(n t)`
  set G : ℕ → ℝ → ℝ := fun n t => t * S (n * t) with hGdef
  set G' : ℕ → ℝ → ℝ := fun n t => S (n * t) + (n * t) * S' (n * t) with hG'def
  have hd : ∀ n t, HasDerivAt (G n) (G' n t) t ∧ |G' n t| ≤ 1 + D := by
    intro n t
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) n t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have h2 := (hasDerivAt_id t).mul ((hSd (n * t)).comp t h1)
      refine h2.congr_deriv ?_
      simp only [id, hG'def, Function.comp_apply]
      ring
    · have h1 := hS01 (n * t)
      have h2 := hSD (n * t)
      have h3 : 0 ≤ (n * t) * S' (n * t) ∧ (n * t) * S' (n * t) ≤ D := by
        by_cases h : S' (n * t) = 0
        · rw [h, mul_zero]; exact ⟨le_rfl, hD.le⟩
        · have h4 := hSs _ h
          exact ⟨mul_nonneg h4.1 h2.1, (mul_le_mul h4.2 h2.2 h2.1 zero_le_one).trans
            (one_mul D).le⟩
      rw [hG'def, abs_of_nonneg (add_nonneg h1.1 h3.1)]
      exact add_le_add h1.2 h3.2
  have hG : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n) := fun n =>
    contDiff_id.mul (hS.comp (contDiff_const.mul contDiff_id))
  have hG'c : ∀ n, Continuous (G' n) := fun n => by fun_prop
  have hpos : ∀ n t, 0 ≤ G n t := fun n t => by
    rcases le_total t 0 with ht | ht
    · rw [hGdef]
      simp only
      rw [hS0 _ (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ht), mul_zero]
    · exact mul_nonneg ht (hS01 _).1
  have h00 : ∀ n, G n 0 = 0 := fun n => by simp [hGdef]
  have key : ∀ n, 0 ≤ ∫ x in U, (⟪F x, G' n (T x) • s x⟫ + a x * G n (T x)) := fun n =>
    weak_comp_nonneg hF ha H hT (hG n) (hG'c n) (hd n) (h00 n) (hpos n)
  have hev : ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, S (n * t) = 1 ∧ S' (n * t) = 0 := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 < n * t := by
      rw [div_lt_iff₀ ht] at hN
      exact hN.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) ht.le)
    refine ⟨hS1 _ h1.le, ?_⟩
    by_contra h
    exact absurd (hSs _ h).2 (not_le.2 h1)
  have hTm := hT.memLp.aestronglyMeasurable
  have m1 : ∀ n, MemLp (fun x => G n (T x)) 2 (volume.restrict U) := fun n =>
    (exists_nonneg_tests hT (hG n) (hG'c n) (hd n) (h00 n) (hpos n)).1.memLp
  have m2 : ∀ n, MemLp (fun x => G' n (T x) • s x) 2 (volume.restrict U) := fun n =>
    (exists_nonneg_tests hT (hG n) (hG'c n) (hd n) (h00 n) (hpos n)).1.gradMemLp
  refine ge_of_tendsto' (tendsto_integral_pair hF ha hT.gradMemLp hT.memLp m2 m1 ?_ ?_) key
  · refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun x => T x)
      (fun n => ((m1 n).sub hT.memLp).aestronglyMeasurable) hT.memLp (fun n x => ?_) ?_
    · rw [show G n (T x) - T x = T x * (S (n * T x) - 1) by simp only [hGdef]; ring, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hS01 (n * T x)).1, (hS01 (n * T x)).2]
    · filter_upwards [h0] with x hx
      rcases hx.eq_or_lt with h | h
      · simp [← h, h00]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev _ h] with n hn
        simp only [hGdef, hn.1]
        ring
  · have m3 : MemLp (fun x => (2 + D) • s x) 2 (volume.restrict U) :=
      hT.gradMemLp.const_smul (2 + D)
    refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun x => (2 + D) • s x)
      (fun n => ((m2 n).sub hT.gradMemLp).aestronglyMeasurable) m3
      (fun n x => ?_) ?_
    · rw [show G' n (T x) • s x - s x = (G' n (T x) - 1) • s x by rw [sub_smul, one_smul],
        norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := abs_le.1 (hd n (T x)).2
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 2 + D), abs_le]
      constructor <;> linarith
    · filter_upwards [h0, hT.toIsH1.grad_eq_zero_of_eq_zero hU] with x hx hs
      rcases hx.eq_or_lt with h | h
      · simp [hs h.symm]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev _ h] with n hn
        simp only [hG'def, hn.1, hn.2]
        simp

end GoodExit

end PlanarDrift
