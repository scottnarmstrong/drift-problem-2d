module

public import PlanarDrift.Proofs.Sharp.Test.Realization
public import PlanarDrift.Proofs.Sharp.Iterated.Frame

/-! **Assembly of Lemma 13.1** (`Sharp.Test`), §13.1, from the statements of
`Statements/Sharp/{Test,TestFlux,TestLeading}.lean`: the almost sure bounds are collected on one
event which does not depend on the solution, and `SharpTest.realization` is applied for each large
`n`. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

open SharpFrame SharpTest

lemma SharpTest.atAll_one_le {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} :
    AtAllLengths μ Q A fun S => 1 ≤ (S 1).P :=
  ⟨1, fun _ _ _ hP => ⟨1, one_pos, fun _ _ _ => hP⟩⟩

theorem Sharp.Test.proof_of (hNum : Sharp.Test.Numbers.Stmt) (hGG : Sharp.Test.GoodGauge.Stmt)
    (hGT : Sharp.Test.GoodTiles.Stmt) (hGE : Sharp.Test.GaugedEquation.Stmt)
    (hDet : Sharp.Test.Deterministic.Stmt) (hU : Sharp.Test.FluxUnits.Stmt)
    (hFL : Sharp.Test.FluxLocal.Stmt) (hFS : Sharp.Test.FluxSum.Stmt)
    (hOp : Sharp.Test.TestOperator.Stmt) (hTL : Sharp.Test.TrueLeading.Stmt)
    (hLM : Sharp.Test.LeadingMean.Stmt) (hFr : Sharp.Test.Frozen.Stmt) : Sharp.Test.Stmt := by
  intro ω hω μ hμ Q hQ
  obtain ⟨A₁, hGT⟩ := hGT μ Q hQ
  obtain ⟨A₂, hTL⟩ := hTL ω hω μ Q hQ
  obtain ⟨A₃, hLM⟩ := hLM ω hω μ Q hQ
  obtain ⟨Cl, hCl, hFL⟩ := hFL
  refine ⟨max 100 (max A₁ (max A₂ A₃)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hA0, hA1, hA2, hA3⟩ := hA
  refine atAll_mono (atAll_and atAll_one_le (atAll_and (hNum μ Q hQ A hA0) (atAll_and (hGT A hA1)
    (atAll_and (hFS μ Q hQ A hA0) (atAll_and (hTL A hA2) (atAll_and (hLM A hA3)
      (hFr ω hω μ Q hQ A hA0))))))) ?_
  rintro Cst P η - hη - ⟨hP, hNum, hGT, hFS, hTL, hLM, hFr⟩ V φ M hV hVb hφ
  dsimp only at hP hNum hGT hFS hTL hLM hFr ⊢
  obtain ⟨ε₀, hε₀, hFL⟩ := hFL P (zero_le_one.trans hP)
  -- the constants
  obtain ⟨K, hK, hVK⟩ := hVb.subset_ball_lt 0 (0 : Plane)
  set L₀ : ℝ := 2 * K with hLd
  have hL₀ : 0 < L₀ := by positivity
  have hbox : Metric.ball (0 : Plane) K ⊆ openSquare 0 L₀ := fun x hx i => by
    have h2 := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h2
    have h3 : ‖x‖ < K := by simpa using hx
    rw [PiLp.zero_apply, sub_zero]
    linarith
  have hVL := hVK.trans hbox
  have hφL : IsTest (openSquare 0 L₀) φ := ⟨hφ.contDiff, hφ.compact, hφ.support.trans hVL⟩
  have hφu : IsTest univ φ := ⟨hφ.contDiff, hφ.compact, subset_univ _⟩
  have hφK : IsTest (Metric.ball 0 (L₀ / 2)) φ := ⟨hφ.contDiff, hφ.compact,
    hφ.support.trans (hVK.trans_eq (by rw [hLd]; congr 1; ring))⟩
  obtain ⟨C₁, hC₁, hGG⟩ := hGG L₀ hL₀
  obtain ⟨Cd, hCd, hDet⟩ := hDet V φ L₀ C₁ hV hL₀ hVL (by linarith) hφ
  obtain ⟨Co, hCo, hOp⟩ := hOp φ (L₀ / 2) hφK
  obtain ⟨Cm, hCm, hLM⟩ := hLM φ hφu
  obtain ⟨G, hG⟩ : ∃ G, ∀ x, ‖∇ φ x‖ ≤ G := by
    obtain ⟨G, hG⟩ := (hφ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hφ.compact.fderiv (𝕜 := ℝ))
    exact ⟨G, fun x => by rw [gradient, LinearIsometryEquiv.norm_map]; exact hG x⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set T : ℝ := Cd * (16 * (C₁ + |M|) ^ 2 + 1) + (3 * L₀) ^ 2 * (G * (2 * (Cl * 16))) + Co +
    2 * Cm with hTd
  have hM0 := abs_nonneg M
  have hT0 : 0 < T := by positivity
  -- one null set
  have hFLa : ∀ᵐ b ∂μ, ∀ n : ℕ, _ := ae_all_iff.2 fun n : ℕ =>
    eventually_imp_distrib_left.2 fun hyp : ((⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).N *
        (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).δ ≤ ε₀ ∧
        1 ≤ (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ ∧
        Odd (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).N ∧
        3 ≤ (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).N ∧
        0 < (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).δ ∧
        (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).δ ≤ 1 ∧
        (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).σ ∈ Icc (1 / 2 : ℝ) 2 ∧
        0 < coupling η Q (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ ∧
        coupling η Q (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ < 1 ∧
        Cl * (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).δ ≤
          coupling η Q (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ ^ (2 / 5 : ℝ) ∧
        coupling η Q (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ ^ 2 ≤
          (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).δ) =>
      hFL ⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ rfl hQ hη hyp.2.1 hyp.2.2.1 hyp.2.2.2.1 hyp.2.2.2.2.1
        hyp.2.2.2.2.2.1 hyp.1 hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.1
        hyp.2.2.2.2.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.2.2
  filter_upwards [hGT L₀ hL₀, hFS φ L₀ hL₀ hφL, hTL φ hφu, hFr φ hφu, hFLa] with b b1 b2 b3 b4 b5
  intro ε hε
  -- the size of `t = g^{2/25}`
  obtain ⟨t₀, ht₀, c1, c2, c3, c4, c5, c6⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ 3 * t₀ ≤ L₀ ∧
      4 * (C₁ + |M|) * t₀ ≤ 1 ∧ T * t₀ ≤ ε / 2 ∧ t₀ ≤ ε₀ ∧ Cl * t₀ ≤ 1 := by
    have p1 : 0 < 4 * (C₁ + |M|) := by positivity
    have p2 : 0 < Cl := by linarith
    refine ⟨min (1 / 4) (min (L₀ / 3) (min (1 / (4 * (C₁ + |M|))) (min (ε / 2 / T)
      (min ε₀ (1 / Cl))))), by positivity, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀' (by norm_num)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀' p1]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← le_div_iff₀' hT0]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    · rw [← le_div_iff₀' p2]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
  filter_upwards [b1, b2 (ε / 6) (by positivity), b3 (ε / 6) (by positivity),
    b4 (ε / 6) (by positivity), hLM, hNum (1 / 100) (by norm_num),
    hNum (t₀ ^ (25 / 2 : ℝ)) (by positivity)] with n e1 e2 e3 e4 e5 hS hS' u p hsol hu
  set S : Scales := ⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ with hSd
  have Z := sizes hS
  have ht := t_le ht₀ hS'
  set t := S.g ^ (2 / 25 : ℝ) with htdef
  have hg := hS.g_pos
  have hg1 : S.g ≤ 1 := hS.g_le.trans (by norm_num)
  have hs : 0 < √S.g := Real.sqrt_pos.2 hg
  have hs1 : √S.g ≤ 1 := Real.sqrt_le_one.2 hg1
  have ht1 : t ≤ 1 / 4 := ht.trans c1
  have hc0 : 0 < coupling η Q S.r₀ := hg.trans_le hS.le_coupling
  have hc2 : coupling η Q S.r₀ ≤ 2 * (t * √S.g) := hS.coupling_le.trans (by linarith [Z.g_le'])
  have hc3 : coupling η Q S.r₀ ≤ √S.g := hc2.trans (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hs.le (by linarith only [ht1]))
  have hloc := b5 n ⟨Z.Nδ.trans (ht.trans c5), hS.one_le_r₀, hS.odd_N,
    le_trans (by norm_num) hS.le_N, Z.δ_pos, Z.δ_le.trans (by linarith), hS.σ_mem, hc0,
    hc2.trans_lt (by linarith only [mul_le_mul ht1 hs1 hs.le (by norm_num)]), by
      calc Cl * S.δ ≤ Cl * (t * S.g ^ (2 / 5 : ℝ)) := by gcongr; exact Z.δ_le'
        _ = Cl * t * S.g ^ (2 / 5 : ℝ) := by ring
        _ ≤ 1 * S.g ^ (2 / 5 : ℝ) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left ht (by linarith)).trans c6
        _ ≤ _ := by
          rw [one_mul]
          exact Real.rpow_le_rpow hg.le hS.le_coupling (by norm_num), by
      calc _ ≤ √S.g * 1 := by
            rw [sq]; exact mul_le_mul hc3 (hc3.trans hs1) hc0.le hs.le
        _ ≤ _ := by rw [mul_one]; exact hS.sqrt_le.trans hS.D_le⟩
  have hR := realization hGG hGE hU hV hL₀ hVL hC₁ hCd hCo hCm hCl hG hDet hOp hη hS Z
    (by linarith) (by linarith) ((mul_le_mul_of_nonneg_left ht (by positivity)).trans c3)
    (fun z hz => (e1 z hz).1) (fun z hz => hloc z (e1 z hz).1 (e1 z hz).2) e2 e3 e5 e4 u p hsol hu
  refine hR.trans ?_
  have f1 : T * (t * √S.g) ≤ ε / 2 * √S.g := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht hT0.le).trans c4) hs.le
  linarith only [f1]

end PlanarDrift
