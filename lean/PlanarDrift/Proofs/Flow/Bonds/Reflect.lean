module

public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Proofs.Flow.Bonds.Fn
public import PlanarDrift.Proofs.Flow.Bonds.Osc
public import PlanarDrift.Proofs.Flow.Bonds.Weights
public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import PlanarDrift.Proofs.Elliptic.NormsApi

/-! The reflection `x ↦ -x` on data, sources and bonds: the parity which replaces the Fourier
variables of §7.3 (`docs/mean-resolvent.md`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowBonds

theorem ae_neg {P : Plane → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ x : Plane, P (-x) :=
  (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving.ae h

theorem ae_add {P : Plane → Prop} (h : ∀ᵐ x, P x) (a : Plane) : ∀ᵐ x : Plane, P (x + a) :=
  (measurePreserving_add_right (volume : Measure Plane) a).quasiMeasurePreserving.ae h

theorem neg_mem_square {l : ℝ} {x : Plane} : -x ∈ openSquare 0 l ↔ x ∈ openSquare 0 l := by
  simp [openSquare]

/-! ### Sources in the space of data -/

theorem outerPart_eq_zero_iff (w : LocalSpace 3) :
    outerPart w = 0 ↔ ∀ᵐ x, x ∉ openSquare 0 2 → w.fn x = 0 := by
  have hm := (measurableSet_square 0 2).compl
  have h3 := measurableSet_square 0 3
  have h1 : outerPart w =ᵐ[(squareMeasure 0 3).restrict (openSquare 0 2)ᶜ] LocalSpace.toLp 3 w :=
    LpToLpRestrictCLM_coeFn ℝ _ _
  have h2 : ∀ P : Plane → Prop, (∀ᵐ x ∂squareMeasure 0 3, P x) ↔
      ∀ᵐ x, x ∈ openSquare 0 3 → P x := fun P => by
    rw [← ae_restrict_iff' h3]
    exact ⟨ae_restrict_of_square, Norms.ae_squareMeasure⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    have h4 := (ae_restrict_iff' hm).1 (h1.symm.trans h)
    filter_upwards [(h2 _).1 h4] with x hx hx2
    by_cases hx3 : x ∈ openSquare 0 3
    · simpa [LocalSpace.fn, hx3] using hx hx3 hx2
    · exact fn_outside w hx3
  · intro h
    refine h1.trans ((ae_restrict_iff' hm).2 ((h2 _).2 ?_))
    filter_upwards [h] with x hx hx3 hx2
    simpa [LocalSpace.fn, hx3] using hx hx2

theorem incl_fn (u : SourceSpace) : (SourceSpace.incl u).fn =ᵐ[volume] u.fn := by
  filter_upwards [(outerPart_eq_zero_iff _).1 u.2] with x hx
  by_cases h : x ∈ openSquare 0 2
  · simp [source_fn_eq, h]
  · rw [source_outside u h]; exact hx h

/-- The norm of `L¹` of a source. -/
theorem integral_abs_source_le (u : SourceSpace) : ∫ x, |u.fn x| ≤ 9 * ‖u‖ := by
  have h := integral_abs_fn_le (by norm_num : (0 : ℝ) ≤ 3) (SourceSpace.incl u)
  have e : ∫ x, |(SourceSpace.incl u).fn x| = ∫ x, |u.fn x| :=
    integral_congr_ae ((incl_fn u).mono fun x hx => congrArg abs hx)
  rw [SourceSpace.norm_incl, e] at h
  linarith

/-! ### The reflection -/

/-- The reflections of the data and of the sources. -/
structure IsReflection {ℓ : ℕ} (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ)
    (ρ : SourceSpace →L[ℝ] SourceSpace) : Prop where
  norm_s : ∀ w, ‖s w‖ = ‖w‖
  fn_s : ∀ w, (s w).fn =ᵐ[volume] fun x => w.fn (-x)
  norm_ρ : ∀ u, ‖ρ u‖ = ‖u‖
  fn_ρ : ∀ u, (ρ u).fn =ᵐ[volume] fun x => u.fn (-x)

theorem isSquareSymm_neg : IsSquareSymm (LinearIsometryEquiv.neg ℝ) := by
  ext x
  simp only [mem_image, LinearIsometryEquiv.coe_neg]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ neg_mem_square.2 hy, fun h => ⟨-x, neg_mem_square.2 h, neg_neg x⟩⟩

theorem exists_reflection (hM : Flow.SpaceMaps.Stmt) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (ρ : SourceSpace →L[ℝ] SourceSpace),
      IsReflection s ρ := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨s, hs1, hs2⟩ := (hC ℓ hℓ).2.2.2 _ isSquareSymm_neg
  have e3 : ∀ r : ℝ, r = 3 → (∃ S : LocalSpace r →L[ℝ] LocalSpace r, (∀ w, ‖S w‖ = ‖w‖) ∧
      ∀ w, (S w).fn =ᵐ[volume] w.fn ∘ (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane)) →
      ∃ S : LocalSpace 3 →L[ℝ] LocalSpace 3, (∀ w, ‖S w‖ = ‖w‖) ∧
      ∀ w, (S w).fn =ᵐ[volume] w.fn ∘ (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane) := by
    rintro r rfl h; exact h
  obtain ⟨s', hs1', hs2'⟩ := e3 _ (by norm_num) ((hC 3 le_rfl).2.2.2 _ isSquareSymm_neg)
  have h0 : ∀ u : SourceSpace, outerPart (s' (SourceSpace.incl u)) = 0 := fun u => by
    rw [outerPart_eq_zero_iff]
    filter_upwards [hs2' (SourceSpace.incl u), ae_neg (incl_fn u)] with x h1 h2 hx
    have h3 : (SourceSpace.incl u).fn (-x) = u.fn (-x) := h2
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_neg] at h1
    rw [h1]
    exact h3.trans (source_outside u fun h => hx (neg_mem_square.1 h))
  let ρ : SourceSpace →L[ℝ] SourceSpace :=
    (s'.comp SourceSpace.incl).codRestrict outerPart.toLinearMap.ker h0
  have hρ : ∀ u, SourceSpace.incl (ρ u) = s' (SourceSpace.incl u) := fun u => rfl
  refine ⟨s, ρ, hs1, hs2, fun u => ?_, fun u => ?_⟩
  · rw [← SourceSpace.norm_incl, hρ, hs1', SourceSpace.norm_incl]
  · filter_upwards [incl_fn (ρ u), hs2' (SourceSpace.incl u), ae_neg (incl_fn u)] with x h1 h2 h3
    rw [← h1, hρ, h2]
    exact h3

/-- Data are determined by their functions. -/
theorem data_ext {ℓ : ℕ} (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ)
    {w w' : LocalSpace ℓ} (e : ∀ᵐ x, x ∈ openSquare 0 (ℓ : ℝ) → w.fn x = w'.fn x) : w = w' :=
  (hB.1 ℓ (by exact_mod_cast (by omega : 0 < ℓ))).1 w w'
    ((ae_restrict_iff' (measurableSet_square 0 _)).2 e)

namespace IsReflection

variable {ℓ : ℕ} {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
  (h : IsReflection s ρ)
include h

theorem s_ofContDiff (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) {f : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (c : ℝ) (hc : ∀ x, f (-x) = c * f x) :
    s (LocalSpace.ofContDiff ℓ f hf) = c • LocalSpace.ofContDiff ℓ f hf := by
  refine data_ext hB hℓ ?_
  filter_upwards [h.fn_s (LocalSpace.ofContDiff ℓ f hf), fn_ofContDiff (l := ℓ) hf,
    ae_neg (fn_ofContDiff (l := ℓ) hf), fn_smul c (LocalSpace.ofContDiff ℓ f hf)]
    with x h1 h2 h3 h4 hx
  rw [h1, h4, h2, h3, indicator_of_mem hx, indicator_of_mem (neg_mem_square.2 hx), hc]

theorem s_one (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) :
    s (LocalSpace.one ℓ) = LocalSpace.one ℓ := by
  simpa [LocalSpace.one] using h.s_ofContDiff hB hℓ (f := fun _ => 1) contDiff_const 1 (by simp)

theorem s_coord (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) (i : Fin 2) :
    s (LocalSpace.coord ℓ i) = -LocalSpace.coord ℓ i := by
  simpa [LocalSpace.coord] using
    h.s_ofContDiff hB hℓ (f := fun x => x i) (by fun_prop) (-1) (by simp)

theorem integral_ρ (u : SourceSpace) : (ρ u).integral = u.integral := by
  rw [SourceSpace.integral, SourceSpace.integral, integral_congr_ae (h.fn_ρ u),
    integral_neg_eq_self]

theorem isOdd_iff (hB : Flow.SpaceBasic.Stmt) (u : SourceSpace) : u.IsOdd ↔ ρ u = -u := by
  have e : (-u).fn =ᵐ[volume] fun x => -u.fn x := by
    simpa using source_fn_smul (-1) u
  constructor
  · intro ho
    refine hB.2 _ _ ?_
    filter_upwards [h.fn_ρ u, ho, e] with x h1 h2 h3
    rw [h1, h2, h3]
  · intro ho
    filter_upwards [h.fn_ρ u, e] with x h1 h2
    rw [← h1, ho, h2]

theorem ρ_ρ (hB : Flow.SpaceBasic.Stmt) (u : SourceSpace) : ρ (ρ u) = u := by
  refine hB.2 _ _ ?_
  filter_upwards [h.fn_ρ (ρ u), ae_neg (h.fn_ρ u)] with x h1 h2
  rw [h1, h2, neg_neg]

/-- A mean correction commutes with the reflection. -/
theorem T_s (hB : Flow.SpaceBasic.Stmt) {A : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (hT : IsMeanCorrection ℓ A T) (w : LocalSpace ℓ) : T (s w) = ρ (T w) :=
  hB.2 _ _ ((hT.symm _ isSquareSymm_neg w (s w) (h.fn_s w)).trans (h.fn_ρ (T w)).symm)

/-- The free bond commutes with the reflection, since `yukawa` is even. -/
theorem free (hB : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ) {σ K : ℝ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hR : IsFreeBond σ K ℓ R)
    (x : Fin 2 → ℤ) (u : SourceSpace) : R (-x) (ρ u) = s (R x u) := by
  refine data_ext hB hℓ ?_
  have h1 := (ae_restrict_iff' (measurableSet_square 0 _)).1 (hR (-x) (ρ u))
  have h2 := ae_neg ((ae_restrict_iff' (measurableSet_square 0 _)).1 (hR x u))
  filter_upwards [h1, h2, h.fn_s (R x u), ae_add (h.fn_ρ u) (latticePoint (-x))]
    with y h1 h2 h3 h4 hy
  have e : -(y + latticePoint (-x)) = -y + latticePoint x := by rw [latticePoint_neg]; abel
  rw [h3, h1 hy, h2 (neg_mem_square.2 hy), h4, e, integral_congr_ae
    (g := fun y' => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (y + latticePoint (-x) - y') * u.fn (-y')) ?_]
  · congr 2
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [← Kernels.yukawa_neg, neg_neg, ← e]
    congr 3; abel
  · filter_upwards [h.fn_ρ u] with z hz
    rw [hz]

end IsReflection

/-- The mean bond commutes with the reflection. -/
theorem born_reflect {ℓ : ℕ} {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ}
    {ρ : SourceSpace →L[ℝ] SourceSpace} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : LocalSpace ℓ →L[ℝ] SourceSpace} {γ : ℝ} (hR : ∀ x u, R (-x) (ρ u) = s (R x u))
    (hT : ∀ w, T (s w) = ρ (T w)) (hsum : ∀ m x, Summable fun y =>
      ((R (x - y)).comp T).comp (bornBond γ R T m y)) (m : ℕ) (x : Fin 2 → ℤ) (u : SourceSpace) :
    bornBond γ R T m (-x) (ρ u) = s (bornBond γ R T m x u) := by
  induction m generalizing x with
  | zero => exact hR x u
  | succ m ih =>
    simp only [bornBond, smul_apply, map_smul]
    congr 1
    have h1 := (hsum m (-x)).hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) (ρ u))
    have h2 := ((hsum m x).hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)).mapL s
    refine ((Equiv.neg _).hasSum_iff.2 h1).unique ?_
    refine hasSum_congr' h2 fun y => ?_
    change R (-x - -y) (T (bornBond γ R T m (-y) (ρ u))) = s (R (x - y) (T (bornBond γ R T m y u)))
    rw [ih, hT, show -x - -y = -(x - y) by abel, hR]

theorem mean_reflect {ℓ : ℕ} {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ}
    {ρ : SourceSpace →L[ℝ] SourceSpace} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : LocalSpace ℓ →L[ℝ] SourceSpace} {γ : ℝ} (hR : ∀ x u, R (-x) (ρ u) = s (R x u))
    (hT : ∀ w, T (s w) = ρ (T w)) (hsum : ∀ m x, Summable fun y =>
      ((R (x - y)).comp T).comp (bornBond γ R T m y))
    (hs : ∀ x, Summable fun m => bornBond γ R T m x) (x : Fin 2 → ℤ) (u : SourceSpace) :
    meanBond γ R T (-x) (ρ u) = s (meanBond γ R T x u) := by
  have h1 := (hs (-x)).hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) (ρ u))
  have h2 := ((hs x).hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)).mapL s
  refine h1.unique ?_
  refine hasSum_congr' h2 fun m => ?_
  exact born_reflect hR hT hsum m x u

end PlanarDrift.FlowBonds
