module

public import PlanarDrift.Proofs.Bg.SpacesNew.Continuous
public import PlanarDrift.Proofs.Good.Potentials.Order
public import PlanarDrift.Proofs.Good.Potentials.Segments
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Target `Good.LevelSet` (`u.s8.level.set`, §8.4): the component of `{F > 0} ∩ ⅜□` of the
point `y` reaches the boundary of `⅜□` by the comparison principle, so one of its projections
contains an interval of length `l/20`, and `GoodPot.exists_density` applies. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Spaces

/-- On the frontier of a component of `{F > 0}` in an open set `W` the function is not positive. -/
theorem frontier_component {F : Plane → ℝ} {W : Set Plane} (hW : IsOpen W) {y x : Plane}
    (hF : ContinuousOn F W)
    (hx : x ∈ frontier (connectedComponentIn (W ∩ F ⁻¹' Ioi 0) y)) (hxW : x ∈ W) : F x ≤ 0 := by
  by_contra hcon
  rw [not_le] at hcon
  have hopen : IsOpen (W ∩ F ⁻¹' Ioi 0) := hF.isOpen_inter_preimage hW isOpen_Ioi
  have hO := hopen.connectedComponentIn (x := y)
  have hmem : x ∈ W ∩ F ⁻¹' Ioi 0 := ⟨hxW, hcon⟩
  have hOx := hopen.connectedComponentIn (x := x)
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx.1 _ hOx (mem_connectedComponentIn hmem)
  have e : connectedComponentIn (W ∩ F ⁻¹' Ioi 0) y = connectedComponentIn (W ∩ F ⁻¹' Ioi 0) x :=
    (connectedComponentIn_eq hw2).trans (connectedComponentIn_eq hw1).symm
  refine hx.2 ?_
  rw [hO.interior_eq, e]
  exact mem_connectedComponentIn hmem

/-- A connected set which contains a point of the closed square of side `2a` and whose closure is
not contained in the open square of side `2R` has a projection which contains an interval of any
length below `R - a`. -/
theorem exists_projection {Ω : Set Plane} {z y : Plane} {a R d : ℝ} (hd : d < R - a)
    (hΩ : IsPreconnected Ω) (hy : y ∈ Ω) (hya : ∀ i, |y i - z i| ≤ a)
    (hreach : ¬closure Ω ⊆ openSquare z (2 * R)) :
    ∃ (i : Fin 2) (t : ℝ), Icc t (t + d) ⊆ (fun x : Plane => x i) '' Ω := by
  obtain ⟨q, hq, hqR⟩ := not_subset.1 hreach
  simp only [openSquare, mem_ofPred_eq, not_forall, not_lt] at hqR
  obtain ⟨i, hi⟩ := hqR
  obtain ⟨p, hp, hpq⟩ := Metric.mem_closure_iff.1 hq (R - a - d) (by linarith)
  have h1 : |q i - p i| < R - a - d := by
    refine lt_of_le_of_lt ?_ hpq
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (q - p) i
  have h2 : d ≤ |p i - y i| := by
    have h3 := abs_add_three (q i - p i) (p i - y i) (y i - z i)
    rw [show q i - p i + (p i - y i) + (y i - z i) = q i - z i by ring] at h3
    have := hya i
    linarith
  have hI : ((fun x : Plane => x i) '' Ω).OrdConnected :=
    (hΩ.image _ (by fun_prop : Continuous fun x : Plane => x i).continuousOn).ordConnected
  have m1 : p i ∈ (fun x : Plane => x i) '' Ω := mem_image_of_mem _ hp
  have m2 : y i ∈ (fun x : Plane => x i) '' Ω := mem_image_of_mem _ hy
  rcases le_total (p i) (y i) with h | h
  · refine ⟨i, p i, (Icc_subset_Icc_right ?_).trans (hI.out m1 m2)⟩
    rw [abs_of_nonpos (by linarith)] at h2; linarith
  · refine ⟨i, y i, (Icc_subset_Icc_right ?_).trans (hI.out m2 m1)⟩
    rw [abs_of_nonneg (by linarith)] at h2; linarith

/-- A subsolution which is positive in an open set `Ω` cannot vanish on its frontier. -/
theorem Setting.not_subset_of_pos (hC : Good.QuotientComparison.Stmt) {U Ω : Set Plane} {η r θ : ℝ}
    {b e : Plane → Plane} {ρ k : Plane → ℝ} (h : Setting U η b ρ k e r) (hθ : 0 ≤ θ)
    (hΩ : IsOpen Ω) (hΩU : closure Ω ⊆ U) {F : Plane → ℝ} {p : Plane → Plane} (hF : IsH1 U F p)
    (hFc : ContinuousOn F U)
    (hsub : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) →
      ∫ x in U, (⟪flux ρ (-k) p x + F x • e x, ∇ φ x⟫ + θ * (ρ x * F x) * φ x) ≤ 0)
    (hpos : ∀ x ∈ Ω, 0 < F x) (h0 : ∀ x ∈ frontier Ω, F x ≤ 0) : Ω = ∅ := by
  have hΩU' := subset_closure.trans hΩU
  have hS := h.mono hΩ hΩU'
  have hF1 : IsH1 Ω F p := hF.mono hΩ hΩU'
  have hge : ∀ x ∈ closure Ω, 0 ≤ F x := fun x hx =>
    le_on_closure (f := fun _ => 0) (fun y hy => (hpos y hy).le) continuousOn_const
      (hFc.mono hΩU) hx
  have hF10 : IsH10 Ω F p := Bg.H10OfContinuous.proof Ω hΩ hS.bounded F p hF1 (hFc.mono hΩU)
    fun x hx => le_antisymm (h0 x hx) (hge x (frontier_subset_closure hx))
  have hneg := hS.comparison hC hθ (IsH1.neg hF1) (fun φ hφ hφ0 => ?_) ⟨p, hF10.congr_ae ?_ .rfl⟩
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have := nonneg_of_ae_nonneg hΩ (hFc.mono hΩU').neg hneg x hx
    have h1 := hpos x hx
    simp only [Pi.neg_apply] at this
    linarith
  · have h1 := hsub φ (IsTest.mono hφ hΩU') hφ0
    rw [← setIntegral_test_mono h.isOpen.measurableSet hΩU' hφ fun x h2 h3 => by
      simp [h2, h3]] at h1
    have h2 : ∫ x in Ω, (⟪flux ρ (-k) (-p) x + (-F) x • e x, ∇ φ x⟫ +
        θ * (ρ x * (-F) x) * φ x) =
        -∫ x in Ω, (⟪flux ρ (-k) p x + F x • e x, ∇ φ x⟫ + θ * (ρ x * F x) * φ x) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h3 : flux ρ (-k) (-p) x = -flux ρ (-k) p x := by
        simp only [flux, Pi.neg_apply, Coarse.rot_neg, smul_neg]
        abel
      simp only [h3, Pi.neg_apply, inner_add_left, inner_neg_left, real_inner_smul_left]
      ring
    rw [h2]
    linarith
  · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp [(hpos x hx).le]

end GoodPot

open GoodPot

/-- `u.s8.level.set`, §8.4. -/
theorem Good.LevelSet.proof_of (hC : Good.QuotientComparison.Stmt) :
    Good.LevelSet.Stmt := by
  obtain ⟨C, hC1, H⟩ := exists_density
  refine ⟨C, hC1, ?_⟩
  intro η b ρ k e σ r δ z l θ h hθ F p hF hFc hsub y hy hFy
  have hl := h.side_pos
  set W := openSquare z (3 / 8 * l) with hW
  have hWo : IsOpen W := Spaces.isOpen_openSquare _ _
  have hWU : closure W ⊆ openSquare z (1 / 2 * l) := closure_openSquare_subset z (by linarith)
  have hWU' : W ⊆ openSquare z (1 / 2 * l) := subset_closure.trans hWU
  have hyW : y ∈ W := closure_openSquare_subset z (by linarith) hy
  have hS : Setting (openSquare z (1 / 2 * l)) η b ρ k e r :=
    (Setting.of_square h).mono (Spaces.isOpen_openSquare _ _) (openSquare_mono z (by linarith))
  set Ω := connectedComponentIn (W ∩ F ⁻¹' Ioi 0) y with hΩ
  have hG : IsOpen (W ∩ F ⁻¹' Ioi 0) := (hFc.mono hWU').isOpen_inter_preimage hWo isOpen_Ioi
  have hΩo : IsOpen Ω := hG.connectedComponentIn
  have hΩG : Ω ⊆ W ∩ F ⁻¹' Ioi 0 := connectedComponentIn_subset _ _
  have hyΩ : y ∈ Ω := mem_connectedComponentIn ⟨hyW, hFy⟩
  have hreach : ¬closure Ω ⊆ openSquare z (2 * (3 / 16 * l)) := by
    rw [show 2 * (3 / 16 * l) = 3 / 8 * l by ring]
    intro hcl
    have := hS.not_subset_of_pos hC hθ hΩo (hcl.trans hWU') hF hFc hsub
      (fun x hx => (hΩG hx).2) fun x hx =>
        frontier_component hWo (hFc.mono hWU') hx (hcl (frontier_subset_closure hx))
    exact this.subset hyΩ
  obtain ⟨i, t, hI⟩ := exists_projection (d := l / 20) (a := 1 / 8 * l) (R := 3 / 16 * l)
    (by linarith) isPreconnected_connectedComponentIn hyΩ
    (fun i => (Basic.abs_le_of_mem_closure hy i).trans_eq (by ring)) hreach
  obtain ⟨T, f, hT, hTΩ, hf, hf0, hfT, hf1, hfn⟩ := H z l t i Ω hl hΩo
    ((hΩG.trans inter_subset_left).trans (openSquare_mono z (by linarith))) hI
  exact ⟨T, f, hT, fun x hx => ⟨(hΩG (hTΩ hx)).1, (hΩG (hTΩ hx)).2⟩, hf, hf0, hfT, hf1, hfn⟩

end PlanarDrift
