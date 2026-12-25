module

public import PlanarDrift.Proofs.Flow.CouplingA.Terms
public import PlanarDrift.Proofs.Flow.AssemblyTwoLengths
public import PlanarDrift.Proofs.Flow.Diffusivity.Weights
public import PlanarDrift.Proofs.Flow.Series.Data

/-! The data of Proposition 7.10 with one constant `Λ = logs C g` (§7.6): the functional `Ψ_0`,
the function `x̂₁`, the mean bond, and their differences between `K` and `K'`, from
`Flow.MeanBond.Stmt`, `Flow.MeanDot.Stmt`, `Flow.MeanSum.Stmt` and `Flow.MeanCorrection.Stmt`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le_norm)
open PlanarDrift.FlowDiff (norm_lattice_le)
open PlanarDrift.FlowSeries (exists_mean norm_coord_le)

namespace PlanarDrift.FlowCoup

/-! ### The class `Λ` -/

/-- `F` is of the class `Λ`: at most `logs C g` for some `C`. -/
def LogBd (F : ℝ → ℝ) : Prop := ∃ C : ℕ, ∀ g ∈ Ioo (0 : ℝ) 1, 0 ≤ F g ∧ F g ≤ logs C g

theorem one_le_lam {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) : 1 ≤ 1 + Real.log g⁻¹ := by
  have := Real.log_nonneg ((one_le_inv₀ hg.1).2 hg.2.le)
  linarith

namespace LogBd

variable {F G : ℝ → ℝ}

theorem logs (C : ℕ) : LogBd (logs C) :=
  ⟨C, fun _ hg => ⟨logs_nonneg hg.1 hg.2.le, le_rfl⟩⟩

theorem const {a : ℝ} (ha : 0 ≤ a) : LogBd fun _ => a := by
  refine ⟨⌈a⌉₊, fun g hg => ⟨ha, (Nat.le_ceil a).trans ?_⟩⟩
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_le_lam hg))

theorem add (hF : LogBd F) (hG : LogBd G) : LogBd fun g => F g + G g := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨a + b, fun g hg => ⟨add_nonneg (ha g hg).1 (hb g hg).1,
    (add_le_add (ha g hg).2 (hb g hg).2).trans ?_⟩⟩
  have h1 := one_le_lam hg
  unfold PlanarDrift.logs
  push_cast
  rw [add_mul]
  gcongr <;> first | exact h1 | omega

theorem mul (hF : LogBd F) (hG : LogBd G) : LogBd fun g => F g * G g := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨a * b + a + b, fun g hg => ⟨mul_nonneg (ha g hg).1 (hb g hg).1,
    (mul_le_mul (ha g hg).2 (hb g hg).2 (hb g hg).1 (logs_nonneg hg.1 hg.2.le)).trans ?_⟩⟩
  have h1 := one_le_lam hg
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h3 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc PlanarDrift.logs a g * PlanarDrift.logs b g
      = (a * b : ℝ) * (1 + Real.log g⁻¹) ^ (a + b) := by unfold PlanarDrift.logs; ring
    _ ≤ (a * b + a + b : ℝ) * (1 + Real.log g⁻¹) ^ (a * b + a + b) := by
        gcongr
        · linarith
        · exact Nat.le_add_left _ _
    _ = _ := by unfold PlanarDrift.logs; push_cast; ring

theorem pow (hF : LogBd F) (n : ℕ) : LogBd fun g => F g ^ n := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, LogBd (F i)) :
    LogBd fun g => ∑ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end LogBd

/-! ### The data -/

/-- The data of Proposition 7.10 with their bounds. `N = Λ`, `e = ε` and `t = K⁻²`. -/
structure Env (N e t K K' : ℝ) (ℓ : ℕ) (A : ℝ) (Rm Rm' : Bond ℓ) (h h' : LocalSpace ℓ)
    (D : Drift → Op ℓ) (μ : Measure Drift) (Ψ Ψ' I : SourceSpace →L[ℝ] ℝ) : Prop where
  Ψ_eq : ∀ u, Ψ u = meanFunctional K Rm u
  Ψ_eq' : ∀ u, Ψ' u = meanFunctional K' Rm' u
  I_eq : ∀ u, I u = u.integral
  norm_Ψ : ‖Ψ‖ ≤ N
  norm_Ψ' : ‖Ψ'‖ ≤ N
  norm_I : ‖I‖ ≤ N
  sub_Ψ : ‖Ψ' - Ψ‖ ≤ e * t * N
  sub_I : ‖Ψ - I‖ ≤ e * N
  osc_h : h.osc ≤ N
  osc_h' : h'.osc ≤ N
  osc_coord : (LocalSpace.coord ℓ 0).osc ≤ N
  sub_h : (h' - h).osc ≤ e * t * N
  sub_coord : (h - LocalSpace.coord ℓ 0).osc ≤ e * N
  bond : ∀ x u, (Rm x u).osc ≤ N * Bg.weight 1 (1 / 10) (K + ℓ) x * ‖u‖
  bond' : ∀ x u, (Rm' x u).osc ≤ N * Bg.weight 1 (1 / 10) (K' + ℓ) x * ‖u‖
  sub_bond : Short (Rm' - Rm) (t * N)
  cor : IsCor μ ℓ A D
  one_le_N : 1 ≤ N
  side_le : (ℓ : ℝ) ≤ N
  size_le : A ≤ N * e
  one_le_K : 1 ≤ K
  t_eq : t = (K ^ 2)⁻¹
  e_pos : 0 < e
  e_le : e ≤ 1
  eK_le : e * K ≤ 1
  one_le_side : 1 ≤ ℓ
  prob : IsProbabilityMeasure μ

theorem exists_meanFunctional {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (K : ℝ) (R : Bond ℓ)
    (hs : ∀ u, Summable fun x => R x u) (I : SourceSpace →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ u, |meanFunctional K R u - I u| ≤ a * ‖u‖) :
    ∃ Ψ : SourceSpace →L[ℝ] ℝ, (∀ u, Ψ u = meanFunctional K R u) ∧ ‖Ψ - I‖ ≤ a := by
  obtain ⟨J, hJ, -⟩ := exists_mean (l := ℓ) (by exact_mod_cast hℓ)
  have h1 (u) : meanFunctional K R u = (K ^ 2)⁻¹ * J (∑' x, R x u) := by
    rw [meanFunctional, J.map_tsum (hs u)]
    simp only [hJ]
  let f : SourceSpace →ₗ[ℝ] ℝ :=
    { toFun := meanFunctional K R
      map_add' := fun u v => by
        simp only [h1, map_add]
        rw [(hs u).tsum_add (hs v), map_add]
        ring
      map_smul' := fun c u => by
        simp only [h1, map_smul, RingHom.id_apply, smul_eq_mul]
        rw [(hs u).tsum_const_smul, map_smul, smul_eq_mul]
        ring }
  refine ⟨f.mkContinuous (a + ‖I‖) fun u => ?_, fun u => rfl, ?_⟩
  · have h2 := h u
    have h3 := I.le_opNorm u
    rw [Real.norm_eq_abs] at h3 ⊢
    change |meanFunctional K R u| ≤ _
    calc |meanFunctional K R u| = |(meanFunctional K R u - I u) + I u| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · exact ContinuousLinearMap.opNorm_le_bound _ ha fun u => h u

/-- The sum of a bond over all positions, without its constant part, as a bounded operator. -/
theorem exists_sum {ℓ : ℕ} (K : ℝ) (R : Bond ℓ) (Ψ : SourceSpace →L[ℝ] ℝ)
    (hs : ∀ u, Summable fun x => R x u) {a : ℝ}
    (h : ∀ u, ‖∑' x, R x u - (K ^ 2 * Ψ u) • LocalSpace.one ℓ‖ ≤ a * ‖u‖) :
    ∃ S : SourceSpace →L[ℝ] LocalSpace ℓ,
      ∀ u, S u = ∑' x, R x u - (K ^ 2 * Ψ u) • LocalSpace.one ℓ := by
  let f : SourceSpace →ₗ[ℝ] LocalSpace ℓ :=
    { toFun := fun u => ∑' x, R x u - (K ^ 2 * Ψ u) • LocalSpace.one ℓ
      map_add' := fun u v => by
        simp only [map_add]
        rw [(hs u).tsum_add (hs v)]
        module
      map_smul' := fun c u => by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        rw [(hs u).tsum_const_smul]
        module }
  exact ⟨f.mkContinuous a h, fun u => rfl⟩

theorem eventually_eK : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 3 * g ^ (49 / 100 - 1 / 3 : ℝ) ≤ 1 :=
  eventually_const_mul_rpow_le 3 (by norm_num) one_pos

/-- The data of Proposition 7.10 exist, with one constant. -/
theorem exists_env (H1 : Flow.MeanBond.Stmt) (H2 : Flow.MeanDot.Stmt) (H3 : Flow.MeanSum.Stmt)
    (H4 : Flow.MeanCorrection.Stmt) (L : ℕ) : ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧
    ∀ (g σ K K' A : ℝ) (ℓ : ℕ) (R R' : Bond ℓ) (D : Drift → Op ℓ)
      (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
      IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
      ∃ Ψ Ψ' I, Env (logs C g) (g ^ (49 / 100 : ℝ)) (K ^ 2)⁻¹ K K' ℓ A (lawBond μ K R D)
        (lawBond μ K' R' D) (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)
        (linearHat K' (lawBond μ K' R' D) (∫ b, D b ∂μ) 0) D μ Ψ Ψ' I := by
  obtain ⟨C₁, g₁, hg₁, H1⟩ := H1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := H2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := H3 L
  obtain ⟨g₄, hg₄, H5⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 eventually_eK
  obtain ⟨I, hI⟩ := exists_integral
  obtain ⟨C, hC⟩ : LogBd fun g => 1 + ‖I‖ + 2 * logs L g + logs C₁ g +
      logs C₂ g * (1 + 8 * logs L g) + 2 * logs C₃ g :=
    (((((LogBd.const zero_le_one).add (.const (norm_nonneg I))).add
      ((LogBd.const zero_le_two).mul (.logs L))).add (.logs C₁)).add
      ((LogBd.logs C₂).mul ((LogBd.const zero_le_one).add ((LogBd.const (by norm_num)).mul
        (.logs L))))).add ((LogBd.const zero_le_two).mul (.logs C₃))
  refine ⟨C, min (min g₁ g₂) (min g₃ g₄), by
    have h4 : 0 < g₄ := hg₄
    positivity, fun g σ K K' A ℓ R R' D μ _ Q hg hr hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  have hg0 := hr.range.g_mem
  have hK := hr.range.length_mem.1
  have hK' := hK.trans hr.le
  have hℓ : 1 ≤ ℓ := by have := hr.range.three_le; omega
  obtain ⟨-, hN⟩ := hC g hg0
  have l0 := logs_nonneg (C := L) hg0.1 hg0.2.le
  have l1 := logs_nonneg (C := C₁) hg0.1 hg0.2.le
  have l2 := logs_nonneg (C := C₂) hg0.1 hg0.2.le
  have l3 := logs_nonneg (C := C₃) hg0.1 hg0.2.le
  have nI := norm_nonneg I
  have l2' : 0 ≤ logs C₂ g * (1 + 8 * logs L g) := by positivity
  set N := logs C g with hNdef
  set e := g ^ (49 / 100 : ℝ) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hg0.1 _
  have he1 : e ≤ 1 := Real.rpow_le_one hg0.1.le hg0.2.le (by norm_num)
  set t := (K ^ 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hT := (H4 μ Q hμ ℓ A D hℓ hD).1.2
  have hK'K' : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨hr.range', hr.range', le_rfl, by linarith, hr.free', hr.free'⟩
  have B1 := (H1 g σ K A ℓ R _ hg.1.1 hr.range hr.free hT).2.2.2.2.1
  have B1' := (H1 g σ K' A ℓ R' _ hg.1.1 hr.range' hr.free' hT).2.2.2.2.1
  have B2 := H2 g σ K K' A ℓ R R' _ hg.1.2 hr hT
  obtain ⟨S1, S2, -, S4⟩ := H3 g σ K K' A ℓ R R' _ _ _ hg.2.1 hr hT rfl rfl
  obtain ⟨S1', -⟩ := H3 g σ K' K' A ℓ R' R' _ _ _ hg.2.1 hK'K' hT rfl rfl
  have w1 (M : ℝ) (x : Fin 2 → ℤ) := weight_nonneg 1 (1 / 10) M x
  obtain ⟨Ψ, hΨ, dΨ⟩ := exists_meanFunctional hℓ K (lawBond μ K R D) (fun u => (S1 u).1) I
    (a := logs C₃ g * e) (by positivity) fun u => by rw [hI]; exact (S2 u).2.1
  have he3 : logs C₃ g * e ≤ logs C₃ g := mul_le_of_le_one_right l3 he1
  have het : logs C₃ g * e * t ≤ logs C₃ g * e := mul_le_of_le_one_right (by positivity) ht1
  obtain ⟨Ψ', hΨ', dΨ'⟩ := exists_meanFunctional hℓ K' (lawBond μ K' R' D) (fun u => (S1' u).1) Ψ
    (a := logs C₃ g * e * t) (by positivity) fun u => by rw [hΨ]; exact (S2 u).2.2.1
  have hNΨ : ‖Ψ‖ ≤ ‖I‖ + logs C₃ g := by
    calc ‖Ψ‖ = ‖(Ψ - I) + I‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hNΨ' : ‖Ψ'‖ ≤ ‖I‖ + 2 * logs C₃ g := by
    calc ‖Ψ'‖ = ‖(Ψ' - Ψ) + Ψ‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  set h := linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0 with hh
  set h' := linearHat K' (lawBond μ K' R' D) (∫ b, D b ∂μ) 0 with hh'
  set x₁ := LocalSpace.coord ℓ 0 with hx
  have nx : ‖x₁‖ ≤ 2 * logs L g :=
    (norm_coord_le (by exact_mod_cast hℓ) 0).trans (by linarith [hr.range.side_le])
  have d1 : ‖h - x₁‖ ≤ logs C₃ g * e := (S4 0).1
  have d2 : ‖h' - h‖ ≤ logs C₃ g * e * t := (S4 0).2.1
  have nh : ‖h‖ ≤ 2 * logs L g + logs C₃ g := by
    calc ‖h‖ = ‖(h - x₁) + x₁‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have nh' : ‖h'‖ ≤ 2 * logs L g + 2 * logs C₃ g := by
    calc ‖h'‖ = ‖(h' - h) + h‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hN3 : logs C₃ g ≤ N := by linarith
  have e1 : logs C₃ g * e ≤ e * N := by rw [mul_comm]; gcongr
  have e2 : logs C₃ g * e * t ≤ e * t * N := by
    calc logs C₃ g * e * t = e * t * logs C₃ g := by ring
      _ ≤ _ := by gcongr
  refine ⟨Ψ, Ψ', I, ⟨hΨ, hΨ', hI, by linarith, by linarith, by linarith, dΨ'.trans e2, dΨ.trans e1,
    (osc_le_norm _).trans (by linarith), (osc_le_norm _).trans (by linarith),
    (osc_le_norm _).trans (by linarith), (osc_le_norm _).trans (d2.trans e2),
    (osc_le_norm _).trans (d1.trans e1), fun x u => ?_, fun x u => ?_, fun x u hx => ?_,
    isCor_of H4 hμ hℓ hD, by linarith, by linarith [hr.range.side_le], ?_, hK, rfl, he0, he1, ?_,
    hℓ, inferInstance⟩⟩
  · have h1 := w1 (K + ℓ) x
    refine (B1.osc_le x u).trans ?_
    gcongr
    linarith
  · have h1 := w1 (K' + ℓ) x
    refine (B1'.osc_le x u).trans ?_
    gcongr
    linarith
  · refine (B2 x u).1.trans ?_
    have h1 : Bg.weight 0 (1 / 10) (K' + ℓ) x ≤ 1 := by
      unfold Bg.weight
      rw [pow_zero, div_one, Real.exp_le_one_iff, neg_nonpos]
      positivity
    have h2 : 1 + ‖latticePoint x‖ ≤ 1 + 8 * logs L g := by
      linarith [norm_lattice_le x, hr.range.side_le]
    calc logs C₂ g * t * ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖
        ≤ logs C₂ g * t * ((1 + 8 * logs L g) * 1) * ‖u‖ := by
          have := weight_nonneg 0 (1 / 10) (K' + ℓ) x
          gcongr
      _ = t * (logs C₂ g * (1 + 8 * logs L g)) * ‖u‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · refine hr.range.size_le.trans ?_
    gcongr
    linarith
  · have h1 : 3 * g ^ (49 / 100 - 1 / 3 : ℝ) ≤ 1 := H5 ⟨hg0.1, hg.2.2⟩
    calc e * K ≤ e * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr; exact hr.range.length_mem.2
      _ = 3 * g ^ (49 / 100 - 1 / 3 : ℝ) := by
          rw [he, sub_eq_add_neg, Real.rpow_add hg0.1]; ring
      _ ≤ 1 := h1

end PlanarDrift.FlowCoup
