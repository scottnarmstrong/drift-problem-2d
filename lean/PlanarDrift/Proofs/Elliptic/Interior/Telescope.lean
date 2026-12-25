module

public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
public import PlanarDrift.Proofs.Bg.Dirichlet.Maximum
public import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
public import PlanarDrift.Proofs.Elliptic.Dual.DualField
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Elliptic.Interior
public import PlanarDrift.Statements.Elliptic.Lines
public import PlanarDrift.Proofs.Excess.Contraction.Tools
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `TK.Telescope` (Lemma 6.6), Concentric squares, §6.4. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.Contraction (flux_sub)

namespace PlanarDrift

namespace InteriorAux

open Norms DualAux

variable {U : Set Plane} {ρ k : Plane → ℝ}

/-- The difference of two solutions solves the homogeneous equation. -/
lemma isWeakSol_sub_iff (hc : IsCoeff U ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U)) :
    IsWeakSol U ρ k 0 0 (fun x => p x - q x) ↔ ∀ φ, IsTest U φ →
      ∫ x in U, ⟪flux ρ k p x, ∇ φ x⟫ = ∫ x in U, ⟪flux ρ k q x, ∇ φ x⟫ := by
  refine forall₂_congr fun φ hφ => ?_
  have hφ' := hφ.memLp_gradient 2 (volume.restrict U)
  have h1 := DirichletAux.integrable_inner (hc.memLp_flux hp) hφ'
  have h2 := DirichletAux.integrable_inner (hc.memLp_flux hq) hφ'
  simp only [flux_sub, inner_sub_left, Pi.zero_apply, zero_mul, inner_zero_left, sub_zero,
    integral_zero]
  rw [integral_sub h1 h2, sub_eq_zero]

/-- A solution of the homogeneous equation has a continuous version, §6.4. -/
theorem exists_continuous_version (hH : Bg.InteriorHolder.Stmt) (hU : IsOpen U)
    (hc : IsCoeff U ρ k) {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (hsol : IsWeakSol U ρ k 0 0 p) :
    ∃ v : Plane → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have hN : 0 < max M 1 := lt_max_of_lt_left hM
  obtain ⟨α, C, -, -, h⟩ := hH (max M 1)⁻¹ 3 (inv_pos.2 hN)
    (inv_le_one_of_one_le₀ (le_max_right _ _))
    (by norm_num)
  obtain ⟨v, hv, hvu, -⟩ := h U ρ k u 0 p 0 hU hc (hb.mono fun x hx => by
      rw [inv_inv]
      exact ⟨(inv_anti₀ hM (le_max_left _ _)).trans hx.1, hx.2.1.trans (le_max_left _ _),
        hx.2.2.trans (le_max_left _ _)⟩)
    (fun z l hz => hu.mono (isOpen_openSquare z l) (subset_closure.trans hz))
    (fun z l _ => ⟨MemLp.zero, MemLp.zero⟩) hsol
  exact ⟨v, hv, hvu⟩

/-- An inequality almost everywhere holds everywhere for continuous functions. -/
lemma le_of_ae_le (hU : IsOpen U) {f : Plane → ℝ} (hf : ContinuousOn f U) {M : ℝ}
    (h : ∀ᵐ x ∂volume.restrict U, f x ≤ M) : ∀ x ∈ U, f x ≤ M := by
  by_contra! hcon
  obtain ⟨x, hx, hxM⟩ := hcon
  have hpos := (hf.isOpen_inter_preimage hU isOpen_Ioi).measure_pos volume ⟨x, hx, hxM⟩
  rw [ae_restrict_iff' hU.measurableSet, ae_iff] at h
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) h)
  simp only [mem_ofPred_eq, Classical.not_imp, not_le]
  exact ⟨hy.1, hy.2⟩

/-- The maximum principle for continuous functions, §6.4: a solution with the boundary values
`b` lies between the bounds of `b` on the boundary. -/
theorem mem_Icc_of_boundary (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hc : IsCoeff U ρ k)
    {u b : Plane → ℝ} {p pb : Plane → Plane} (hu : IsH1 U u p) (hb : IsH1 U b pb)
    (hsol : IsWeakSol U ρ k 0 0 p) (hub : IsH10 U (fun x => u x - b x) (fun x => p x - pb x))
    (huc : ContinuousOn u U) (hbc : ContinuousOn b (closure U)) {m M : ℝ}
    (hbd : ∀ x ∈ frontier U, b x ∈ Icc m M) : ∀ x ∈ U, u x ∈ Icc m M := by
  have h1 := le_of_ae_le hU huc (Bg.BoundaryMaximum.proof U ρ k hU hUb hc u b p pb hu hb hsol hub
    hbc M fun x hx => (hbd x hx).2)
  have hsol' : IsWeakSol U ρ k 0 0 (-p) := by
    have := (isWeakSol_sub_iff (q := p) hc (MemLp.zero (ε := Plane)) hu.gradMemLp).2
      fun φ hφ => by
        have := hsol φ hφ
        simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at this
        rw [this]
        have h0 : ∀ x, flux ρ k 0 x = 0 := fun x => by
          simp [flux, Spaces.rot_zero]
        simp only [h0, inner_zero_left, integral_zero]
    rwa [show (fun x => (0 : Plane → Plane) x - p x) = -p from funext fun x => by simp] at this
  have hub' : IsH10 U (fun x => (-u) x - (-b) x) (fun x => (-p) x - (-pb) x) :=
    hub.neg.congr_ae (.of_forall fun x => by simp [Pi.neg_apply]; ring)
      (.of_forall fun x => by simp [Pi.neg_apply]; abel)
  have h2 := le_of_ae_le hU huc.neg (Bg.BoundaryMaximum.proof U ρ k hU hUb hc (-u) (-b) (-p) (-pb)
    hu.neg hb.neg hsol' hub' hbc.neg (-m) fun x hx => neg_le_neg (hbd x hx).1)
  exact fun x hx => ⟨neg_le_neg_iff.1 (h2 x hx), h1 x hx⟩

/-- The solutions `v_j` of the proof, §6.4, in the square with centre `x` and side `m`. The
equation is written for the difference to `f`. -/
structure IsApprox (x : Plane) (l₀ ν γ : ℝ) (ρ k f h : Plane → ℝ) (p ph : Plane → Plane) (m : ℝ)
    (v : Plane → ℝ) (q : Plane → Plane) : Prop where
  pos : 0 < m
  le : m ≤ l₀
  isH1 : IsH1 (openSquare x m) v q
  cont : ContinuousOn v (openSquare x m)
  sol : IsWeakSol (openSquare x m) ρ k 0 0 (fun y => q y - p y)
  norm : funNorm (1 / 10) x m (fun y => v y - h y) (fun y => q y - ph y) ≤
    ENNReal.ofReal (ν * (m / l₀) ^ γ)

lemma IsH1.sub' {u v : Plane → ℝ} {p q : Plane → Plane} (hu : IsH1 U u p) (hv : IsH1 U v q) :
    IsH1 U (fun x => u x - v x) (fun x => p x - q x) := hu.sub hv

/-- One step of the proof, §6.4. -/
theorem exists_next (hL : TK.LineSquare.Stmt) (hH : Bg.InteriorHolder.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (l₀ ν γ : ℝ) (ρ k f h : Plane → ℝ) (p ph : Plane → Plane),
      0 < l₀ → 0 ≤ ν → IsCoeff (openSquare x l₀) ρ k →
      IsH1 (openSquare x l₀) f p → IsH1 (openSquare x l₀) h ph →
      ContinuousOn f (openSquare x l₀) → ContinuousOn h (openSquare x l₀) →
      (∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ (v : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare x l) v q →
        IsH10 (openSquare x l) (fun y => v y - h y) (fun y => q y - ph y) →
        (∀ φ, IsTest (openSquare x l) φ → ∫ y in openSquare x l, ⟪flux ρ k q y, ∇ φ y⟫ =
          ∫ y in openSquare x l, ⟪flux ρ k p y, ∇ φ y⟫) →
        funNorm (1 / 10) x l (fun y => v y - h y) (fun y => q y - ph y) ≤
          ENNReal.ofReal (ν * (l / l₀) ^ γ)) →
      ∀ m v q, IsApprox x l₀ ν γ ρ k f h p ph m v q →
        ∃ m' v' q', IsApprox x l₀ ν γ ρ k f h p ph m' v' q' ∧ m' ≤ 2 / 3 * m ∧
          IsH10 (openSquare x m') (fun y => v' y - h y) (fun y => q' y - ph y) ∧
          |v x - v' x| ≤ C * (ν * (m / l₀) ^ γ) := by
  obtain ⟨C, hC, hL⟩ := hL (1 / 10) (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro x l₀ ν γ ρ k f h p ph hl₀ hν hc hf hh hfc hhc hyp m v q hv
  have hm := hv.pos
  have hsubm : openSquare x m ⊆ openSquare x l₀ := Hoelder.openSquare_mono x hv.le
  have hhm : IsH1 (openSquare x m) h ph := hh.mono (isOpen_openSquare _ _) hsubm
  obtain ⟨m', h1, h2, h3⟩ := hL x m hm _ _ (IsH1.sub' hv.isH1 hhm) (hv.cont.sub (hhc.mono hsubm))
  have hm' : 0 < m' := by linarith
  have hmm' : m' < m := by linarith
  have hm'0 : m' ≤ l₀ := hmm'.le.trans hv.le
  have hsub' : openSquare x m' ⊆ openSquare x l₀ := Hoelder.openSquare_mono x hm'0
  have hcl : closure (openSquare x m') ⊆ openSquare x m := closure_square_subset x hmm'
  have ho := isOpen_openSquare x m'
  have hc' := hc.mono hsub'
  have hf' : IsH1 (openSquare x m') f p := hf.mono ho hsub'
  have hh' : IsH1 (openSquare x m') h ph := hh.mono ho hsub'
  set B := C * (ν * (m / l₀) ^ γ)
  have hB : 0 ≤ B := by have := hv.le; positivity
  -- the bound on the boundary
  have hbd : ∀ y ∈ frontier (openSquare x m'), v y - h y ∈ Icc (-B) B := fun y hy => by
    have h4 := (h3 y hy).trans (mul_le_mul_right hv.norm _)
    rw [← ENNReal.ofReal_mul hC.le, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hB] at h4
    exact abs_le.1 h4
  -- the solution in the smaller square
  obtain ⟨u, q', hu, hu0, husol, -⟩ := Bg.Dirichlet.proof (openSquare x m') ρ k 0 ho
    (Spaces.isBounded_openSquare x m') hc' le_rfl h ph hh' (fun y => -flux ρ k p y) 0
    (hc'.memLp_flux hf'.gradMemLp).neg MemLp.zero
  have hueq : ∀ φ, IsTest (openSquare x m') φ →
      ∫ y in openSquare x m', ⟪flux ρ k q' y, ∇ φ y⟫ =
        ∫ y in openSquare x m', ⟪flux ρ k p y, ∇ φ y⟫ := fun φ hφ => by
    rw [husol φ hφ]; simp
  have hs' := (isWeakSol_sub_iff hc' hu.gradMemLp hf'.gradMemLp).2 hueq
  obtain ⟨w, hwc, hwu⟩ := exists_continuous_version hH ho hc' (IsH1.sub' hu hf') hs'
  have hv' : (fun y => w y + f y) =ᵐ[volume.restrict (openSquare x m')] u :=
    hwu.mono fun y hy => by simp only [hy]; ring
  have hv'1 : IsH1 (openSquare x m') (fun y => w y + f y) q' :=
    hu.congr_ae hv'.symm EventuallyEq.rfl
  have hv'0 : IsH10 (openSquare x m') (fun y => w y + f y - h y) (fun y => q' y - ph y) :=
    hu0.congr_ae (hv'.mono fun y hy => by simp only at hy ⊢; rw [hy]) EventuallyEq.rfl
  have hv'c : ContinuousOn (fun y => w y + f y) (openSquare x m') := hwc.add (hfc.mono hsub')
  refine ⟨m', fun y => w y + f y, q', ⟨hm', hm'0, hv'1, hv'c, hs',
    hyp m' hm' hm'0 _ q' hv'1 hv'0 hueq⟩, by linarith, hv'0, ?_⟩
  -- the comparison
  have hvm : IsH1 (openSquare x m') v q := hv.isH1.mono ho (Hoelder.openSquare_mono x hmm'.le)
  have hsv := isWeakSol_mono (isOpen_openSquare x m).measurableSet
      (Hoelder.openSquare_mono x hmm'.le) hv.sol
  have hsol : IsWeakSol (openSquare x m') ρ k 0 0 (fun y => q y - q' y) :=
    (isWeakSol_sub_iff hc' hvm.gradMemLp hu.gradMemLp).2 fun φ hφ =>
      ((isWeakSol_sub_iff hc' hvm.gradMemLp hf'.gradMemLp).1 hsv φ hφ).trans (hueq φ hφ).symm
  have hdiff : IsH10 (openSquare x m') (fun y => (v y - (w y + f y)) - (v y - h y))
      (fun y => (q y - q' y) - (q y - ph y)) :=
    hv'0.neg.congr_ae (.of_forall fun y => by simp only [Pi.neg_apply]; ring)
      (.of_forall fun y => by simp only [Pi.neg_apply]; abel)
  have := mem_Icc_of_boundary ho (Spaces.isBounded_openSquare x m') hc' (IsH1.sub' hvm hv'1)
    (IsH1.sub' hvm hh') hsol hdiff ((hv.cont.mono (Hoelder.openSquare_mono x hmm'.le)).sub hv'c)
    ((hv.cont.mono hcl).sub (hhc.mono (hcl.trans hsubm))) hbd x (Hoelder.self_mem_openSquare x hm')
  exact abs_le.2 this

/-- The function `v_j` is close to `h` at the centre, §6.4. -/
theorem abs_sub_le_of_boundary {x : Plane} {l₀ ν γ m ε : ℝ} {f h v : Plane → ℝ}
    {p ph q : Plane → Plane} (hc : IsCoeff (openSquare x l₀) ρ k)
    (hf : IsH1 (openSquare x l₀) f p) (hh : IsH1 (openSquare x l₀) h ph)
    (hfc : ContinuousOn f (openSquare x l₀)) (hhc : ContinuousOn h (openSquare x l₀))
    (hv : IsApprox x l₀ ν γ ρ k f h p ph m v q)
    (hv0 : IsH10 (openSquare x m) (fun y => v y - h y) (fun y => q y - ph y))
    (hcl : closure (openSquare x m) ⊆ openSquare x l₀)
    (hε : ∀ y ∈ closure (openSquare x m), |(f y - h y) - (f x - h x)| ≤ ε) :
    |v x - h x| ≤ ε := by
  have ho := isOpen_openSquare x m
  have hsub := subset_closure.trans hcl
  have hc' := hc.mono hsub
  have hf' : IsH1 (openSquare x m) f p := hf.mono ho hsub
  have hh' : IsH1 (openSquare x m) h ph := hh.mono ho hsub
  have hsol : IsWeakSol (openSquare x m) ρ k 0 0 (fun y => p y - q y) :=
    (isWeakSol_sub_iff hc' hf'.gradMemLp hv.isH1.gradMemLp).2 fun φ hφ =>
      ((isWeakSol_sub_iff hc' hv.isH1.gradMemLp hf'.gradMemLp).1 hv.sol φ hφ).symm
  have hdiff : IsH10 (openSquare x m) (fun y => (f y - v y) - (f y - h y))
      (fun y => (p y - q y) - (p y - ph y)) :=
    hv0.neg.congr_ae (.of_forall fun y => by simp only [Pi.neg_apply]; ring)
      (.of_forall fun y => by simp only [Pi.neg_apply]; abel)
  have := mem_Icc_of_boundary (m := f x - h x - ε) (M := f x - h x + ε) ho
    (Spaces.isBounded_openSquare x m) hc' (IsH1.sub' hf' hv.isH1) (IsH1.sub' hf' hh') hsol hdiff
    ((hfc.mono hsub).sub hv.cont) ((hfc.sub hhc).mono hcl)
    (fun y hy => by
      have := abs_le.1 (hε y (frontier_subset_closure hy))
      exact ⟨by linarith, by linarith⟩) x (Hoelder.self_mem_openSquare x hv.pos)
  exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩

end InteriorAux

open Norms InteriorAux

/-- Lemma 6.6, §6.4. -/
theorem TK.Telescope.proof_of (hL : TK.LineSquare.Stmt) : TK.Telescope.Stmt := by
  intro γ hγ
  obtain ⟨C, hC, hN⟩ := exists_next hL Bg.InteriorHolder.proof
  set r : ℝ := (2 / 3 : ℝ) ^ γ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have h1r : 0 < 1 - r := by linarith
  refine ⟨C * (1 - r)⁻¹, by positivity, ?_⟩
  intro x l₀ ν ρ k hl₀ hν hc f h p ph hf hh hfc hhc hfh hyp
  have hN := hN x l₀ ν γ ρ k f h p ph hl₀ hν hc hf hh hfc hhc hyp
  have key : ∀ j : ℕ, ∃ m v q, IsApprox x l₀ ν γ ρ k f h p ph m v q ∧ m ≤ (2 / 3) ^ j * l₀ ∧
      |f x - v x| ≤ C * ν * ∑ i ∈ Finset.range j, r ^ i ∧ (0 < j →
        IsH10 (openSquare x m) (fun y => v y - h y) (fun y => q y - ph y) ∧
          closure (openSquare x m) ⊆ openSquare x l₀) := by
    intro j
    induction j with
    | zero =>
      refine ⟨l₀, f, p, ⟨hl₀, le_rfl, hf, hfc, ?_, ?_⟩, by simp, by simp, by simp⟩
      · exact (isWeakSol_sub_iff hc hf.gradMemLp hf.gradMemLp).2 fun _ _ => rfl
      · rwa [div_self hl₀.ne', Real.one_rpow, mul_one]
    | succ j ih =>
      obtain ⟨m, v, q, hv, hm, hs, -⟩ := ih
      obtain ⟨m', v', q', hv', hm', h0, hd⟩ := hN m v q hv
      refine ⟨m', v', q', hv', hm'.trans ?_, ?_, fun _ => ⟨h0,
        closure_square_subset x (by linarith [hv.pos, hv.le])⟩⟩
      · rw [pow_succ]; linarith
      · have h1 : (m / l₀) ^ γ ≤ r ^ j := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm γ,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
          have := hv.pos
          exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hl₀).2 hm) hγ.le
        have h2 : C * (ν * (m / l₀) ^ γ) ≤ C * ν * r ^ j := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [Finset.sum_range_succ, mul_add]
        calc |f x - v' x| = |(f x - v x) + (v x - v' x)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs (hd.trans h2))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the continuity of `f - h` at `x`
  have hcont : ContinuousAt (fun y => f y - h y) x :=
    (hfc.sub hhc).continuousAt
        ((isOpen_openSquare x l₀).mem_nhds (Hoelder.self_mem_openSquare x hl₀))
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hcont ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (4 * l₀) by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨m, v, q, hv, hm, hs, hj0⟩ := key (j + 1)
  obtain ⟨hv0, hcl⟩ := hj0 j.succ_pos
  have hm0 := hv.pos
  have hmδ : 4 * m < δ := by
    rw [lt_div_iff₀ (by positivity)] at hj
    have h0 : 0 < (2 / 3 : ℝ) ^ j * l₀ := by positivity
    rw [pow_succ] at hm
    linarith
  have h1 : |v x - h x| ≤ ε := by
    refine abs_sub_le_of_boundary hc hf hh hfc hhc hv hv0 hcl fun y hy => ?_
    have h2 := NormsGrid.norm_sub_le_of_mem_openSquare
      (closure_square_subset x (show m < 2 * m by linarith) hy)
      (Hoelder.self_mem_openSquare x (show 0 < 2 * m by linarith))
    exact (hcont (by rw [dist_eq_norm]; linarith)).le
  have h3 : ∑ i ∈ Finset.range (j + 1), r ^ i ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun i _ => by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C * ν by positivity)
  calc |f x - h x| = |(f x - v x) + (v x - h x)| := by congr 1; ring
    _ ≤ C * ν * (1 - r)⁻¹ + ε := (abs_add_le _ _).trans (add_le_add (hs.trans h4) h1)
    _ = _ := by ring

end PlanarDrift
