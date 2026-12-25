module

public import Mathlib.Analysis.Normed.Module.Connected
public import PlanarDrift.Proofs.Bg.Basic.Disk
public import PlanarDrift.Proofs.Density.Shell.Lengths
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Proofs.Closing.Model1

/-! Target `Density.ShellSup.Stmt` (`x.s910.shells`, §9.3): the suprema `Ξ_j^±` are finite,
bounded by those of Lemma 9.4, determined by the drift in the shell, and independent for the
shells of one parity. From `Density.RingSup.Stmt` and the rules for the lengths. -/

public section

open MeasureTheory Set Metric ProbabilityTheory

namespace PlanarDrift

namespace DensShell

lemma isConnected_annulus {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    IsConnected (annulus (0 : Plane) a c) := by
  have hr : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h := ((isConnected_sphere hr (0 : Plane) zero_le_one).prod
    (isConnected_Ioo hac)).image (fun p : Plane × ℝ => p.2 • p.1) (by fun_prop)
  convert h
  ext x
  simp only [annulus, dist_zero_right, mem_ofPred_eq, mem_image, mem_prod, mem_sphere, mem_Ioo,
    Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : ‖x‖ ≠ 0 := (ha.trans_lt h1).ne'
    exact ⟨‖x‖⁻¹ • x, ‖x‖, ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0], h1, h2⟩,
      by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  · rintro ⟨u, t, ⟨hu, h1, h2⟩, rfl⟩
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (ha.trans h1.le)]
    exact ⟨h1, h2⟩

lemma isBounded_annulus (y : Plane) (a c : ℝ) : Bornology.IsBounded (annulus y a c) :=
  isBounded_ball.subset fun _ hx => hx.2

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

lemma Comparable.shell_radii (j : ℕ) :
    shellCoupling η Q j ^ 2 * shellRadius η Q j ≤ shellRadius η Q j / 6 ∧
      5 / 4 * shellRadius η Q (j + 1) ≤
        shellCoupling η Q j ^ (-2 : ℝ) * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have h2 : shellCoupling η Q j ^ 2 ≤ 1 / 6 := by nlinarith
  constructor
  · nlinarith
  · rw [rpow_neg_two hg]
    gcongr
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    linarith

/-- The annulus of Lemma 9.4 lies in the shell. -/
lemma Comparable.annulus_subset (j : ℕ) :
    annulus 0 (shellRadius η Q j / 6) (5 / 4 * shellRadius η Q (j + 1)) ⊆ shell η Q j :=
  fun _ hx => ⟨(H.shell_radii j).1.trans_lt hx.1, hx.2.trans_le (H.shell_radii j).2⟩

omit H in
lemma ring_subset (j : ℕ) {t : ℝ} (h1 : shellRadius η Q j ≤ t)
    (h2 : t ≤ shellRadius η Q (j + 1)) :
    {x : Plane | 2 / 5 * t ≤ dist x 0 ∧ dist x 0 ≤ 11 / 10 * t} ⊆
      annulus 0 (shellRadius η Q j / 6) (5 / 4 * shellRadius η Q (j + 1)) := fun x hx => by
  have hr := one_le_shellRadius η Q j
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma Comparable.isConnected_shell (j : ℕ) : IsConnected (shell η Q j) := by
  have hr := one_le_shellRadius η Q j
  refine isConnected_annulus (by positivity) ?_
  linarith [(H.shell_radii j).1, (H.shell_radii j).2, H.radius_mono (Nat.le_succ j)]

end

end DensShell

open DensShell in
/-- `x.s910.shells`, §9.3. -/
theorem Density.ShellSup.proof_of (hC : Density.Coupling.Stmt) (hM : Density.CouplingLength.Stmt)
    (hS : Density.RingSup.Stmt) (hR : Density.SolutionRules.Stmt) : Density.ShellSup.Stmt := by
  obtain ⟨γ, hγ, H⟩ := exists_comparable hC hM
  refine ⟨γ, hγ, fun η Q hη hQ h σ hσ => ?_⟩
  have H := H η Q hη hQ h
  have hr := fun j => one_le_shellRadius η Q j
  have hm : ∀ j, shellRadius η Q j ≤ shellRadius η Q (j + 1) := fun j =>
    H.radius_mono (Nat.le_succ j)
  have k1 := fun j => (hS η 0 (shell η Q j) (fun t => σ * t) hη.le (isOpen_annulus _ _ _)
    (H.isConnected_shell j) (isBounded_annulus _ _ _) (by fun_prop) (fluxSols η) (Or.inr rfl)
    (shellRadius η Q (j + 1)) (by linarith [hr (j + 1)])
    ((ring_subset j (hm j) le_rfl).trans (H.annulus_subset j))).1
    (shellRadius η Q j) (by linarith [hr j])
    ((ring_subset j le_rfl (hm j)).trans (H.annulus_subset j))
  have k2 := fun j => (hS η 0 (annulus 0 (shellRadius η Q j / 6)
    (5 / 4 * shellRadius η Q (j + 1))) (fun t => |t|) hη.le (isOpen_annulus _ _ _)
    (isConnected_annulus (by linarith [hr j]) (by linarith [hr j, hm j])) (isBounded_annulus _ _ _)
    (by fun_prop) (posSols η) (Or.inl rfl) (shellRadius η Q (j + 1)) (by linarith [hr (j + 1)])
    (ring_subset j (hm j) le_rfl)).1 (shellRadius η Q j) (by linarith [hr j])
    (ring_subset j le_rfl (hm j))
  refine ⟨fun b j => ⟨fun w hw => le_csSup ((k1 j).1 b) (mem_image_of_mem _ hw), ?_⟩,
    fun j => (k1 j).2, fun μ _ hμ e => ?_⟩
  · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ posSols η b (shell η Q j) :=
        ⟨by obtain ⟨⟨p, hp, -⟩, -⟩ := hw; exact ⟨p, hp⟩, hw.2⟩
      have hw2 := (hR η b b.measurable_coe b.norm_value_le _
        (isOpen_annulus _ _ _)).2.1 _ (H.annulus_subset j) (isOpen_annulus _ _ _) w hw'
      refine le_trans ?_ (le_csSup ((k2 j).1 b) (mem_image_of_mem _ hw2))
      rcases hσ with rfl | rfl
      · simpa only [one_mul] using le_abs_self _
      · simpa only [neg_one_mul] using neg_le_abs _
    · rintro _ ⟨w, -, rfl⟩
      exact abs_nonneg _
  · have hi := (Drift.Independent.proof μ Q hμ ℕ (fun i => shell η Q (2 * i + e))
      (fun i => isOpen_annulus _ _ _) fun i i' hii x hx y hy => by
        rcases lt_or_gt_of_ne hii with h1 | h1
        · exact H.separated (by omega) hx hy
        · rw [dist_comm]; exact H.separated (by omega) hy hx).1
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le hi fun i => ((k1 (2 * i + e)).2).comap_le

end PlanarDrift
