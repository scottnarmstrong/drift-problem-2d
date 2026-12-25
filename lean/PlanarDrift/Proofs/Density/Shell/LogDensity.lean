module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Density.Shell.Close
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Shell

/-! Target `Density.LogDensity.Stmt` (Lemma 9.6, §9.3): the density is close to a
positive solution, with large probability. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

open DensShell in
theorem Density.LogDensity.proof_of (hE : Good.ExitDensity.Stmt) (hD : Good.Densities.Stmt)
    (hK : Killed.Adjoint.Stmt) (hG : Gauge.Density.Stmt) (hS : Density.GoodScale.Stmt) :
    Density.LogDensity.Stmt := by
  intro μ _ Q hμ
  obtain ⟨δ₀, C, hδ₀, hC, hclose⟩ := exists_close hE hD hK hG
  obtain ⟨⟨C₁, hS⟩, hmono⟩ := hS
  obtain ⟨P₀, hS⟩ := hS μ Q hμ
  have hS := hS (1 / 4) (1 / 10) 1 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hsm : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 1 * g ^ (1 / 10 : ℝ) ≤ min δ₀ 1 ∧
      C * g ^ (1 : ℝ) ≤ 1 / 2 ∧ 8 * g ^ (1 / 4 : ℝ) ≤ 1 ∧ 3 * |C₁| * g ^ (1 / 2 : ℝ) ≤ 1 ∧
        g ≤ 1 :=
    (eventually_const_mul_rpow_le 1 (by norm_num) (lt_min hδ₀ one_pos)).and <|
      (eventually_const_mul_rpow_le C one_pos (by norm_num)).and <|
      (eventually_const_mul_rpow_le 8 (by norm_num) one_pos).and <|
      (eventually_const_mul_rpow_le _ (by norm_num) one_pos).and (eventually_le one_pos)
  refine ⟨2 * C, max P₀ 1, (hS.and (UnderInduction.of_eventually (P₀ := P₀)
    hμ.nondegenerate hsm)).mono (by simp) ?_⟩
  rintro - P η R hP hη - ⟨h1, h2⟩ s S y hs hSs hSR
  have hP1 : 1 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨hg, -, c2, c3, c4, c5⟩ := h2 s
  set g := coupling η Q s with hgdef
  have hs0 : 0 < s := by linarith
  set s' := g ^ (-(1 / 4) : ℝ) * s with hs'
  have hq : 8 ≤ g ^ (-(1 / 4) : ℝ) := by
    rw [Real.rpow_neg hg.le, le_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  have hss' : 8 * s ≤ s' := mul_le_mul_of_nonneg_right hq hs0.le
  have hSs' : S = g ^ (-(1 / 4) : ℝ) * s' := by
    rw [hSs, hs', ← mul_assoc, ← Real.rpow_add hg]; norm_num
  have hs'S : s' ≤ S := by
    rw [hSs']
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hs'1 : 1 ≤ s' := by linarith
  have hg' := (h2 s').1
  have hgg : coupling η Q s' ≤ g := coupling_anti hη hμ.nondegenerate (by linarith)
  have good : ∀ r T, r ∈ Icc 1 R → r ≤ T → T ≤ g ^ (-(1 / 4) : ℝ) * r → coupling η Q r ≤ g →
      μ {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η r) r (min δ₀ 1) b y T} ≤
        ENNReal.ofReal (|C₁| * g ^ (P - 1 / 2)) := fun r T hr hT hT' hrg => by
    have hr' := (h2 r).1
    have hT2 : T ≤ 1 * coupling η Q r ^ (-(1 / 4) : ℝ) * r := by
      refine hT'.trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr' hrg (by norm_num)) (by linarith [hr.1])
    have hsub : {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η r) r (min δ₀ 1) b y T} ⊆
        {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η r) r
          (coupling η Q r ^ (1 / 10 : ℝ)) b y T} := fun b hb hb' =>
      hb (hmono _ _ _ _ _ _ _ _ (by simpa using (h2 r).2.1) (min_le_right _ _) hb')
    refine (measure_mono hsub).trans
      ((h1 r hr T hT hT2 y).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [one_pow, mul_one, show P - 2 * (1 / 4) = P - 1 / 2 by ring]
    gcongr
    · exact le_abs_self _
    · linarith
  have g₁ := good s (8 * s) ⟨hs, by linarith⟩ (by linarith)
    (mul_le_mul_of_nonneg_right hq hs0.le) le_rfl
  have g₂ := good s s' ⟨hs, by linarith⟩ (by linarith) le_rfl le_rfl
  have g₃ := good s' S ⟨hs'1, by linarith⟩ hs'S hSs'.le hgg
  have hratio : (s / S) ^ 2 = g := by
    rw [hSs, div_mul_cancel_right₀ hs0.ne', ← Real.rpow_neg hg.le, ← Real.rpow_mul_natCast hg.le]
    norm_num
  rw [Real.rpow_one] at c2
  refine (measure_mono (t := {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η s) s
      (min δ₀ 1) b y (8 * s)} ∪ ({b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η s) s
      (min δ₀ 1) b y s'} ∪ {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η s') s'
      (min δ₀ 1) b y S})) fun b hb => ?_).trans ?_
  · by_contra! h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    refine hb ?_
    have := hclose η _ _ _ s s' S _ b y hs0 hss' hs'S (min_le_left _ _) h.1 h.2.1 h.2.2
      (by rwa [hratio])
    rw [hratio] at this
    simpa only [mul_assoc] using this
  · refine (measure_union_le _ _).trans ((add_le_add g₁ ((measure_union_le _ _).trans
      (add_le_add g₂ g₃))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : g ^ (P - 1 / 2) = g ^ (1 / 2 : ℝ) * g ^ (P - 1) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    rw [e]
    calc _ = 3 * |C₁| * g ^ (1 / 2 : ℝ) * g ^ (P - 1) := by ring
      _ ≤ 1 * g ^ (P - 1) := by gcongr
      _ = _ := one_mul _

end PlanarDrift
