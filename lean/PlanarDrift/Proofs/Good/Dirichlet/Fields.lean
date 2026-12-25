module

public import PlanarDrift.Proofs.Good.Dirichlet.Classes
public import PlanarDrift.Proofs.Good.Dirichlet.Local

/-! The terms in the proof of Proposition 4.6 (§8.2): products with the residual, the
gradient and the flux of the solution (`Good.WhitneyLocal`), and the integrals with `ρ - 1` and with
the residual. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WDir

variable {U : Set Plane}

/-- The product of a function in `L²(U)` with the residual. -/
lemma memLp_mul_residual (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) {e : Plane → Plane} {K : ℝ}
    (hK : 0 ≤ K) (he : holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal K) :
    AEStronglyMeasurable e (volume.restrict U) ∧ (∀ x ∈ U, ‖e x‖ ≤ K) ∧
      ∀ v : Plane → ℝ, MemLp v 2 (volume.restrict U) →
        MemLp (fun x => v x • e x) 2 (volume.restrict U) := by
  have h1 := (InteriorAux.holderNorm_regular one_pos (by norm_num)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)).1
  have h2 := (Norms.holderNorm_bounds one_pos hK he).1
  have h3 : AEStronglyMeasurable e (volume.restrict U) :=
    (h1.mono hU).aestronglyMeasurable hUo.measurableSet
  refine ⟨h3, fun x hx => h2 x (hU hx), fun v hv => hv.of_le_mul (c := K)
    (hv.aestronglyMeasurable.smul h3) ((ae_restrict_iff' hUo.measurableSet).2
      (.of_forall fun x hx => ?_))⟩
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h2 x (hU hx)) (norm_nonneg _)

/-- The product of `f ∈ H¹(U)` with the residual. -/
lemma exists_pb_mul_h1 (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (e : Plane → Plane) (K : ℝ) (f : Plane → ℝ) (q : Plane → Plane), 0 ≤ K →
      holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal K → IsH1 U f q →
      ∃ β, PB U (fun x => f x • e x) β ∧ l2 U (fun x => wt U x * β x) ≤
        ENNReal.ofReal (C * K) * (l2 U (fun x => ‖f x‖ₑ) + l2 U (fun x => ‖q x‖ₑ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_weight_h1 hL hU
  obtain ⟨C₂, hC₂, h2⟩ := exists_pos_mul
  obtain ⟨C₃, hC₃, h3⟩ := exists_pos_h1
  refine ⟨2 * C₂ * C₃ * (C₁ + 1), by positivity, fun e K f q hK he hf => ?_⟩
  have hqm := hf.gradMemLp.aestronglyMeasurable.enorm
  obtain ⟨β, hβ, hβ2⟩ := PB.mk_two (U := U) (Ψ := fun x => f x • e x) (a := fun x => ‖f x‖ₑ)
    (b := fun x => ds U x * ‖q x‖ₑ) (c := ENNReal.ofReal (C₂ * K * C₃)) ENNReal.ofReal_ne_top
    ((memLp_mul_residual hL.isOpen hU hK he).2.2 f hf.memLp) hf.memLp.aestronglyMeasurable.enorm
    ((measurable_ds U).aemeasurable.mul hqm) fun y l hW => by
      have hsq := hW.sub_one.trans hU
      have he' := (holderNorm_mono (by norm_num) hW.pos.le (side_le_one hW.pos hsq) hsq e).trans he
      refine (h2 y l K hW.pos e f he').trans ?_
      rw [ENNReal.ofReal_mul (p := C₂ * K) (by positivity), mul_assoc]
      refine mul_le_mul' le_rfl ((h3 y l hW.pos f q (IsH1.mono (Norms.isOpen_openSquare _ _)
        hW.sub_one hf)).1.trans (mul_le_mul' le_rfl (add_le_add (l2_mono_set hW.sub_self _) ?_)))
      exact (mul_le_mul' le_rfl (l2_mono_set hW.sub_self _)).trans (side_mul_le hW _)
  refine ⟨β, hβ, hβ2.trans ?_⟩
  set F := l2 U (fun x => ‖f x‖ₑ)
  set Q := l2 U (fun x => ‖q x‖ₑ)
  calc _ ≤ 2 * ENNReal.ofReal (C₂ * K * C₃) * (ENNReal.ofReal C₁ * (F + Q) + Q) :=
        mul_le_mul' le_rfl (add_le_add (h1 f q hf) (l2_wt_ds hL.isOpen hU _))
    _ ≤ 2 * ENNReal.ofReal (C₂ * K * C₃) * (ENNReal.ofReal C₁ * (F + Q) + (F + Q)) := by
        gcongr; exact le_add_self
    _ = _ := by
        rw [show 2 * C₂ * C₃ * (C₁ + 1) * K = 2 * (C₂ * K * C₃) * (C₁ + 1) by ring,
          ENNReal.ofReal_mul (p := 2 * (C₂ * K * C₃)) (by positivity),
          ENNReal.ofReal_mul (p := 2) (by norm_num),
          ENNReal.ofReal_add hC₁.le (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        ring

/-- The product of a function whose gradient is of the first kind with the residual. -/
lemma exists_pb_mul_nb : ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 →
    ∀ (e : Plane → Plane) (K : ℝ) (v : Plane → ℝ) (p : Plane → Plane) (α : Plane → ℝ≥0∞), 0 ≤ K →
      holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal K → IsH1 U v p → NB U p α →
      ∃ β, PB U (fun x => v x • e x) β ∧ l2 U (fun x => wt U x * β x) ≤
        ENNReal.ofReal (C * K) * (l2 U (fun x => wt U x * ‖v x‖ₑ) + l2 U α) := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_pos_mul
  obtain ⟨C₃, hC₃, h3⟩ := exists_pos_h1
  refine ⟨16 * C₂ * C₃, by positivity, fun U hUo hU e K v p α hK he hv hα => ?_⟩
  have hw := (measurable_wt U).aemeasurable (μ := volume.restrict U)
  obtain ⟨β, hβ, hβ2⟩ := PB.mk_two (U := U) (Ψ := fun x => v x • e x) (a := fun x => ‖v x‖ₑ)
    (b := fun x => ds U x * (8 * wt U x * α x)) (c := ENNReal.ofReal (C₂ * K * C₃))
    ENNReal.ofReal_ne_top
    ((memLp_mul_residual hUo hU hK he).2.2 v hv.memLp) hv.memLp.aestronglyMeasurable.enorm
    ((measurable_ds U).aemeasurable.mul ((hw.const_mul 8).mul hα.aem)) fun y l hW => by
      have hsq := hW.sub_one.trans hU
      have he' := (holderNorm_mono (by norm_num) hW.pos.le (side_le_one hW.pos hsq) hsq e).trans he
      refine (h2 y l K hW.pos e v he').trans ?_
      rw [ENNReal.ofReal_mul (p := C₂ * K) (by positivity), mul_assoc]
      refine mul_le_mul' le_rfl ((h3 y l hW.pos v p (IsH1.mono (Norms.isOpen_openSquare _ _)
        hW.sub_one hv)).2.trans (mul_le_mul' le_rfl (add_le_add (l2_mono_set hW.sub_self _) ?_)))
      exact (mul_le_mul' le_rfl (hα.bound y l hW)).trans (side_rpow_mul_le hW _)
  refine ⟨β, hβ, hβ2.trans ?_⟩
  set F := l2 U (fun x => wt U x * ‖v x‖ₑ)
  calc _ ≤ 2 * ENNReal.ofReal (C₂ * K * C₃) * (8 * F + 8 * l2 U α) :=
        mul_le_mul' le_rfl (add_le_add (le_mul_of_one_le_left' (by norm_num))
          (l2_wt_ds_wt hUo hU _))
    _ = _ := by
        rw [show 16 * C₂ * C₃ * K = 16 * (C₂ * K * C₃) by ring,
          ENNReal.ofReal_mul (p := 16) (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring

/-- The gradient of the solution of the dual problem. -/
lemma exists_pb_dual (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH10 U w q →
      ∃ (ψ : Plane → ℝ) (r : Plane → Plane) (β : Plane → ℝ≥0∞),
      IsH10 U ψ r ∧ (∀ v p, IsH10 U v p →
        ∫ x in U, ⟪r x, p x⟫ = ∫ x in U, w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) * v x) ∧
      ENNReal.ofReal (∫ x in U, w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x) =
        l2 U (fun x => wt U x * ‖w x‖ₑ) ^ 2 ∧
      l2 U (fun x => wt U x * ‖r x‖ₑ) ≤ ENNReal.ofReal C * l2 U (fun x => wt U x * ‖w x‖ₑ) ∧
      PB U r β ∧
      l2 U (fun x => wt U x * β x) ≤ ENNReal.ofReal C * l2 U (fun x => wt U x * ‖w x‖ₑ) := by
  obtain ⟨C, hC, h⟩ := exists_dual hL hU
  refine ⟨C + 2 * C * (C + 1), by positivity, fun w q hw => ?_⟩
  obtain ⟨ψ, r, hψ, he, hs, hr, hp⟩ := h w q hw
  have hwt := (measurable_wt U).aemeasurable (μ := volume.restrict U)
  have hwm := hw.memLp.aestronglyMeasurable.enorm
  obtain ⟨β, hβ, hβ2⟩ := PB.mk_two (U := U) (Ψ := r) (a := fun x => ‖r x‖ₑ)
    (b := fun x => ds U x * (wt U x ^ 2 * ‖w x‖ₑ)) (c := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top hψ.gradMemLp hψ.gradMemLp.aestronglyMeasurable.enorm
    ((measurable_ds U).aemeasurable.mul ((hwt.pow_const 2).mul hwm)) fun y l hW =>
      (hp y l hW.pos hW.sub_two).trans
        (mul_le_mul' le_rfl (add_le_add le_rfl (side_mul_le hW _)))
  set F := l2 U (fun x => wt U x * ‖w x‖ₑ)
  refine ⟨ψ, r, β, hψ, he, hs, hr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (by positivity))) le_rfl), hβ, hβ2.trans ?_⟩
  have h1 : l2 U (fun x => wt U x * (ds U x * (wt U x ^ 2 * ‖w x‖ₑ))) ≤ F := by
    refine l2_mono hL.isOpen.measurableSet fun x hx => ?_
    calc _ = ds U x * wt U x ^ 2 * (wt U x * ‖w x‖ₑ) := by ring
      _ ≤ _ := mul_le_of_le_one_left' (ds_mul_wt_sq_le hL.isOpen hU hx)
  calc _ ≤ 2 * ENNReal.ofReal C * (ENNReal.ofReal C * F + F) :=
        mul_le_mul' le_rfl (add_le_add hr h1)
    _ = ENNReal.ofReal (2 * C * (C + 1)) * F := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
          ENNReal.ofReal_add hC.le (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC.le)) le_rfl

/-! ### The solution -/

/-- `Good.WhitneyLocal` in all Whitney squares of `U`. -/
lemma exists_nb_sol (hW : Good.WhitneyLocal.Stmt) : ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (U : Set Plane), IsOpen U → U ⊆ openSquare 0 1 → ∀ (η : ℝ) (b : Plane → Plane)
      (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 →
      δ ≤ δ₀ → ∀ (u f : Plane → ℝ) (p q : Plane → Plane), IsH1 U u p → IsH1 U f q →
      IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) p →
      ∃ α, NB U p α ∧ NB U (flux ρ k p) α ∧
        NB U (fun x => flux ρ k p x - σ • p x) (fun x => ENNReal.ofReal δ * α x) ∧
        l2 U α ≤ ENNReal.ofReal C * (ENNReal.ofReal (energyNorm U ρ p) + h1Norm U f q) := by
  obtain ⟨δ₀, C, hδ₀, hC, hW⟩ := hW
  refine ⟨δ₀, 3 * C, hδ₀, by positivity,
    fun U hUo hU η b ρ k e σ r δ hg hδ u f p q hu hf hsol => ?_⟩
  have hδ0 := hg.delta_pos
  have hc := hg.gauge.isCoeff.mono hU
  obtain ⟨m, hm, hb⟩ := hc.bounds
  have hρ : ∀ᵐ x ∂volume.restrict U, 0 ≤ ρ x := hb.mono fun x hx => (inv_nonneg.2 hm.le).trans hx.1
  set P : Plane → Plane := fun x => √(ρ x) • p x with hP
  have hPm : MemLp P 2 (volume.restrict U) := by
    refine Norms.memLp_mul_of_bound (M := √m)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hc.aestronglyMeasurable_rho)
      (hb.mono fun x hx => ?_) hu.gradMemLp
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hx.2.1
  have hE : ∀ V ⊆ U, ENNReal.ofReal (energyNorm V ρ p) = l2 V (fun x => ‖P x‖ₑ) := fun V hV => by
    rw [l2_enorm_eq (hPm.mono_measure (Measure.restrict_mono_set volume hV)), energyNorm]
    congr 2
    have hρ' : ∀ᵐ x ∂volume.restrict V, 0 ≤ ρ x := ae_mono (Measure.restrict_mono_set volume hV) hρ
    refine integral_congr_ae (hρ'.mono fun x hx => ?_)
    simp only [hP, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]
  set α₀ : Plane → ℝ≥0∞ := fun x => ‖P x‖ₑ + (‖f x‖ₑ + ‖q x‖ₑ) with hα₀
  have hfm := hf.memLp.aestronglyMeasurable.enorm
  have hqm := hf.gradMemLp.aestronglyMeasurable.enorm
  have hPe := hPm.aestronglyMeasurable.enorm
  have hαm : AEMeasurable α₀ (volume.restrict U) := hPe.add (hfm.add hqm)
  have key : ∀ y l, IsWh U y l →
      ENNReal.ofReal l * negNorm (1 / 10) y l (fun x => flux ρ k p x - σ • p x) ≤
        ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) * l2 (openSquare y (2 * l))
          (fun x => ENNReal.ofReal δ * (ENNReal.ofReal (3 * C) * α₀ x)) ∧
      ENNReal.ofReal l * (negNorm (1 / 10) y l p + negNorm (1 / 10) y l (flux ρ k p)) ≤
        ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) * l2 (openSquare y (2 * l))
          (fun x => ENNReal.ofReal (3 * C) * α₀ x) := by
    intro y l hWh
    have hs := hWh.sub_one
    have ho := Norms.isOpen_openSquare y l
    have hms := Measure.restrict_mono_set volume hs
    have hf' := IsH1.mono ho hs hf
    obtain ⟨h1, h2⟩ := hW η b ρ k e σ r δ hg hδ y l hWh.pos (hs.trans hU) u f p q _
      (IsH1.mono ho hs hu) hf' (hsol.mono hUo.measurableSet hs) rfl
    set M := energyNorm (openSquare y l) ρ p + √(∫ x in openSquare y l, f x ^ 2) +
      l * √(∫ x in openSquare y l, ‖q x‖ ^ 2) with hM
    have hM0 : 0 ≤ M := add_nonneg (add_nonneg (Norms.energyNorm_nonneg _ _ _)
      (Real.sqrt_nonneg _)) (mul_nonneg hWh.pos.le (Real.sqrt_nonneg _))
    have hMle : ENNReal.ofReal M ≤ 3 * l2 (openSquare y (2 * l)) α₀ := by
      have m1 : ENNReal.ofReal (energyNorm (openSquare y l) ρ p) ≤
          l2 (openSquare y (2 * l)) α₀ := by
        rw [hE _ hs]
        exact (l2_mono_set hWh.sub_self _).trans (l2_mono_ae (.of_forall fun x => le_self_add))
      have m2 : ENNReal.ofReal √(∫ x in openSquare y l, f x ^ 2) ≤
          l2 (openSquare y (2 * l)) α₀ := by
        have := l2_enorm_eq hf'.memLp
        simp only [Real.norm_eq_abs, sq_abs] at this
        rw [← this]
        exact (l2_mono_set hWh.sub_self _).trans (l2_mono_ae (.of_forall fun x =>
          le_self_add.trans le_add_self))
      have m3 : ENNReal.ofReal (l * √(∫ x in openSquare y l, ‖q x‖ ^ 2)) ≤
          l2 (openSquare y (2 * l)) α₀ := by
        refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.sqrt_nonneg _)
          (side_le_one hWh.pos (hs.trans hU)))).trans ?_
        rw [← l2_enorm_eq hf'.gradMemLp]
        exact (l2_mono_set hWh.sub_self _).trans (l2_mono_ae (.of_forall fun x =>
          le_add_self.trans le_add_self))
      refine (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add m1 m2)) m3)).trans (le_of_eq ?_)
      ring
    have hl0 : 0 ≤ l ^ (-(1 / 48) : ℝ) := Real.rpow_nonneg hWh.pos.le _
    have e3 : ENNReal.ofReal (3 * C) = 3 * ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    constructor
    · refine h1.trans ?_
      rw [l2_const_mul ENNReal.ofReal_ne_top, l2_const_mul ENNReal.ofReal_ne_top,
        show C * δ * l ^ (-(1 / 48) : ℝ) * M = l ^ (-(1 / 48) : ℝ) * (δ * (C * M)) by ring,
        ENNReal.ofReal_mul hl0, ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_mul hC.le, e3,
        mul_comm 3, mul_assoc (ENNReal.ofReal C)]
      gcongr
    · refine h2.trans ?_
      rw [l2_const_mul ENNReal.ofReal_ne_top,
        show C * l ^ (-(1 / 48) : ℝ) * M = l ^ (-(1 / 48) : ℝ) * (C * M) by ring,
        ENNReal.ofReal_mul hl0, ENNReal.ofReal_mul hC.le, e3,
        mul_comm 3, mul_assoc (ENNReal.ofReal C)]
      gcongr
  have hfl := hc.memLp_flux hu.gradMemLp
  have hα := hαm.const_mul (ENNReal.ofReal (3 * C))
  refine ⟨fun x => ENNReal.ofReal (3 * C) * α₀ x,
    ⟨hu.gradMemLp, hα, fun y l h => le_trans (mul_le_mul' le_rfl le_self_add) (key y l h).2⟩,
    ⟨hfl, hα, fun y l h => le_trans (mul_le_mul' le_rfl le_add_self) (key y l h).2⟩,
    ⟨hfl.sub (hu.gradMemLp.const_smul σ), hα.const_mul _, fun y l h => (key y l h).1⟩, ?_⟩
  rw [l2_const_mul ENNReal.ofReal_ne_top, hE U Subset.rfl, h1Norm,
    eLpNorm_eq_l2 hf.memLp.aestronglyMeasurable, eLpNorm_eq_l2 hf.gradMemLp.aestronglyMeasurable]
  exact mul_le_mul' le_rfl ((l2_add_le hPe (hfm.add hqm)).trans
    (add_le_add le_rfl (l2_add_le hfm hqm)))

end PlanarDrift.WDir
