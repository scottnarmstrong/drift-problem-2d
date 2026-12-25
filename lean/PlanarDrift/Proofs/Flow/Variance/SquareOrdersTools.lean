module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Flow.CouplingA.Env

/-! Tools for `Flow.SquareOrders.Stmt` (§7.10): the covariance of two chains for the form `𝖡`
vanishes if the chains are not linked or if a correction is isolated, and it is bounded by the norm
of the form times the weights of the bonds. For two corrections the form is replaced by the product
of the integrals. The data are those of `FlowCoup.Env`, with the same length twice. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.SquareOrders

open FlowCoup

variable {N e t K K' G B : ℝ} {ℓ : ℕ} {A : ℝ} {Rm Rm' : Bond ℓ} {h h' : LocalSpace ℓ}
  {D : Drift → Op ℓ} {μ : Measure Drift} {Ψ Ψ' I : SourceSpace →L[ℝ] ℝ}

/-- A bounded bilinear form in place of `𝖡`. -/
theorem abs_cov_le [IsProbabilityMeasure μ] (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ)
    (hF : ‖F‖ ≤ B) {X Y : Drift → SourceSpace} {a a' : ℝ} (hX : ∀ b, ‖X b‖ ≤ a)
    (hY : ∀ b, ‖Y b‖ ≤ a') :
    |∫ b, F (X b) (Y b) ∂μ - F (∫ b, X b ∂μ) (∫ b, Y b ∂μ)| ≤ 2 * (B * a * a') := by
  have key {u u' : SourceSpace} (hu : ‖u‖ ≤ a) (hu' : ‖u'‖ ≤ a') : ‖F u u'‖ ≤ B * a * a' := by
    have h1 := (norm_nonneg F).trans hF
    have h2 := (norm_nonneg u).trans hu
    refine (F.le_opNorm₂ u u').trans ?_
    gcongr
  have i1 := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hX)
  have i2 := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hY)
  have i3 := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun b => key (hX b) (hY b))
  rw [probReal_univ, mul_one] at i1 i2 i3
  have i4 := key i1 i2
  rw [Real.norm_eq_abs] at i3 i4
  exact (abs_sub _ _).trans (by linarith)

/-- The weighted bound of the covariance of two chains. -/
theorem abs_chainProduct_le (H : Flow.ChainBound.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) {m m' : ℕ} (p : Pos m m')
    (hB : ∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
      (∀ u u', F u u' = bondProduct Rm Rm (p.2 0) u u') ∧ ‖F‖ ≤ B) :
    |chainProduct μ Rm D h p| ≤ 2 * B * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 2) *
      (bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.fst *
        bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.2) := by
  have := E.prob
  obtain ⟨F, hF, hFB⟩ := hB
  have hA := mul_nonneg zero_le_two E.cor.nonneg
  have hN : 0 ≤ N := zero_le_one.trans E.one_le_N
  have w0 (x : Fin 2 → ℤ) := weight_nonneg 1 (1 / 10) (K + ℓ) x
  have key {n : ℕ} (z : Fin (n + 1) → Fin 2 → ℤ) (b : Drift) :
      ‖chainAt (fun _ => centredAt μ D b) (fun _ => Rm) z h‖ ≤
        (2 * A) ^ (n + 1) * (N ^ n * bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) z) * N := by
    refine (norm_chain_le H hA (fun j => E.cor.bound b (z j)) (fun _ => Rm) z _
      (fun j u => E.bond _ u) (fun j => mul_nonneg hN (w0 _)) h).trans ?_
    rw [prod_bond]
    have : 0 ≤ bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) z := Finset.prod_nonneg fun _ _ => w0 _
    gcongr
    exact E.osc_h
  have h1 := abs_cov_le (μ := μ) F hFB (key p.fst) (key p.2)
  simp only [chainProduct, productCov, ← hF]
  refine h1.trans (le_of_eq ?_)
  rw [pow_add _ (m + m') 2, pow_add _ (m + m') 2, pow_add _ m m', pow_add _ m m']
  ring

/-- The covariance vanishes for an isolated correction, and for chains without a link. -/
theorem chainProduct_eq_zero [IsProbabilityMeasure μ] (HI : Flow.IsolatedProduct.Stmt) {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D) {m m' : ℕ} (p : Pos m m')
    (hB : ∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
      (∀ u u', F u u' = bondProduct Rm Rm (p.2 0) u u') ∧ ‖F‖ ≤ B)
    (hp : ¬NoIsolated ℓ (Sum.elim p.fst p.2) ∨ ¬IsLinked ℓ p.fst p.2) :
    chainProduct μ Rm D h p = 0 := by
  obtain ⟨F, hF, -⟩ := hB
  simp only [chainProduct, productCov, ← hF]
  exact sub_eq_zero.2 (HI μ Q hμ ℓ A D hℓ hD m m' (fun _ => Rm) (fun _ => Rm) F h h p.fst p.2 hp)

/-! ### Two corrections -/

/-- Two points at a distance larger than `ℓ` are not linked. -/
theorem not_linked {z : Fin 2 → ℤ} (hz : ¬‖z‖ ≤ ℓ) :
    ¬IsLinked ℓ (fun _ : Fin (0 + 1) => (0 : Fin 2 → ℤ)) fun _ : Fin (0 + 1) => z := by
  rintro ⟨i, i', h⟩
  exact hz (by simpa using h)

theorem centred_apply [IsProbabilityMeasure μ] (hc : IsCor μ ℓ A D) (z : Fin 2 → ℤ)
    (w : LocalSpace ℓ) : ∫ b, centredAt μ D b z w ∂μ = 0 := by
  have h1 := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ SourceSpace w)
    (Integrable.of_bound (hc.meas z).aestronglyMeasurable _
      (.of_forall fun b => (hc.bound b z).1) : Integrable (fun b => centredAt μ D b z) μ)
  rw [hc.mean z, map_zero] at h1
  exact h1

theorem norm_centred_le (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (b : Drift)
    (z : Fin 2 → ℤ) {w : LocalSpace ℓ} {O : ℝ} (hw : w.osc ≤ O) :
    ‖centredAt μ D b z w‖ ≤ 2 * A * O := by
  have hA := mul_nonneg zero_le_two hc.nonneg
  have h1 := norm_chain_le (m := 0) H hA (D := fun _ => centredAt μ D b z)
    (fun _ => hc.bound b z) (fun j => j.elim0) (fun _ => z) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) w
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_add, pow_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hw hA)

theorem integrable_form [IsProbabilityMeasure μ] (hc : IsCor μ ℓ A D)
    (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ) (z z' : Fin 2 → ℤ) (w : LocalSpace ℓ) :
    Integrable (fun b => F (centredAt μ D b z w) (centredAt μ D b z' w)) μ := by
  have m1 := apply_stronglyMeasurable (hc.meas z) w
  have m2 := apply_stronglyMeasurable (hc.meas z') w
  have hA := mul_nonneg zero_le_two hc.nonneg
  have n1 (b : Drift) (z) : ‖centredAt μ D b z w‖ ≤ 2 * A * ‖w‖ :=
    (centredAt μ D b z).le_of_opNorm_le (hc.bound b z).1 w
  refine Integrable.of_bound (F.continuous₂.comp_stronglyMeasurable
    (m1.prodMk m2)).aestronglyMeasurable (‖F‖ * (2 * A * ‖w‖) * (2 * A * ‖w‖))
    (.of_forall fun b => (F.le_opNorm₂ _ _).trans ?_)
  gcongr <;> exact n1 _ _

/-- The two corrections at `0` and at `z`: the form may be replaced by the product of the
integrals, and `x̂₁` by `x₁`. -/
theorem abs_pair_le (H : Flow.ChainBound.Stmt) (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I)
    (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ) (hF : ‖F‖ ≤ B) {κ r : ℝ} (hr : 0 ≤ r)
    (hκ : ∀ u u', |F u u' - κ * (I u * I u')| ≤ r * (‖u‖ * ‖u'‖)) (z : Fin 2 → ℤ) :
    |∫ b, F (centredAt μ D b 0 h) (centredAt μ D b z h) ∂μ -
        κ * ∫ b, I (centredAt μ D b 0 (LocalSpace.coord ℓ 0)) *
          I (centredAt μ D b z (LocalSpace.coord ℓ 0)) ∂μ| ≤
      (2 * A * N) ^ 2 * (2 * B * e + r) := by
  have := E.prob
  have hA := mul_nonneg zero_le_two E.cor.nonneg
  have hN : 0 ≤ N := zero_le_one.trans E.one_le_N
  have he := E.e_pos.le
  have hB := (norm_nonneg F).trans hF
  set c := LocalSpace.coord ℓ 0
  have i1 := integrable_form E.cor F 0 z h
  have i2 : Integrable (fun b => I (centredAt μ D b 0 c) * I (centredAt μ D b z c)) μ :=
    integrable_form E.cor (I.smulRight I) 0 z c
  rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul κ)]
  have h1 := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun b => F (centredAt μ D b 0 h) (centredAt μ D b z h) -
      κ * (I (centredAt μ D b 0 c) * I (centredAt μ D b z c)))
    (C := (2 * A * N) ^ 2 * (2 * B * e + r)) (.of_forall fun b => ?_)
  · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  set X := centredAt μ D b 0
  set Y := centredAt μ D b z
  have a1 : ‖X (h - c)‖ ≤ 2 * A * (e * N) := norm_centred_le H E.cor b 0 E.sub_coord
  have a2 : ‖Y (h - c)‖ ≤ 2 * A * (e * N) := norm_centred_le H E.cor b z E.sub_coord
  have a3 : ‖X c‖ ≤ 2 * A * N := norm_centred_le H E.cor b 0 E.osc_coord
  have a4 : ‖Y c‖ ≤ 2 * A * N := norm_centred_le H E.cor b z E.osc_coord
  have a5 : ‖Y h‖ ≤ 2 * A * N := norm_centred_le H E.cor b z E.osc_h
  have b1 : ‖F (X (h - c)) (Y h)‖ ≤ B * (2 * A * (e * N)) * (2 * A * N) :=
    (F.le_opNorm₂ _ _).trans (by gcongr)
  have b2 : ‖F (X c) (Y (h - c))‖ ≤ B * (2 * A * N) * (2 * A * (e * N)) :=
    (F.le_opNorm₂ _ _).trans (by gcongr)
  have b3 : ‖F (X c) (Y c) - κ * (I (X c) * I (Y c))‖ ≤ r * (2 * A * N * (2 * A * N)) :=
    (hκ _ _).trans (by gcongr)
  have e1 : F (X h) (Y h) - κ * (I (X c) * I (Y c)) = F (X (h - c)) (Y h) +
      F (X c) (Y (h - c)) + (F (X c) (Y c) - κ * (I (X c) * I (Y c))) := by
    simp only [map_sub, _root_.sub_apply]
    ring
  rw [e1]
  refine (norm_add₃_le.trans (add_le_add_three b1 b2 b3)).trans (le_of_eq ?_)
  ring

/-- `Z₀/(4πσ)` is the term with two corrections, §7.10. -/
theorem abs_two_le (H : Flow.ChainBound.Stmt) (HI : Flow.IsolatedProduct.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hD : IsCorrection ℓ A D)
    (hB : ∀ x : Fin 2 → ℤ, ∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
      (∀ u u', F u u' = bondProduct Rm Rm x u u') ∧ ‖F‖ ≤ B) {κ r : ℝ} (hr : 0 ≤ r)
    (hκ : ∀ (x : Fin 2 → ℤ) (u u' : SourceSpace), ‖x‖ ≤ ℓ →
      |bondProduct Rm Rm x u u' - κ * (u.integral * u'.integral)| ≤ r * (‖u‖ * ‖u'‖)) :
    |∑' p : Pos 0 0, chainProduct μ Rm D h p - κ * leadingStrength μ D| ≤
      (2 * ℓ + 1) ^ 2 * ((2 * A * N) ^ 2 * (2 * B * e + r)) := by
  have := E.prob
  have hℓ := E.one_le_side
  let f : Pos 0 0 ≃ (Fin 2 → ℤ) := (Equiv.uniqueProd _ _).trans (Equiv.funUnique (Fin 1) _)
  let φ : (Fin 2 → ℤ) → ℝ := fun z => ∫ b, (centredAt μ D b 0 (LocalSpace.coord ℓ 0)).integral *
    (centredAt μ D b z (LocalSpace.coord ℓ 0)).integral ∂μ
  let ψ : (Fin 2 → ℤ) → ℝ := fun z => productCov μ Rm z (fun b => centredAt μ D b 0 h)
    fun b => centredAt μ D b z h
  have e1 : ∑' p : Pos 0 0, chainProduct μ Rm D h p = ∑' z, ψ z := by
    rw [← f.tsum_eq]
    rfl
  have e2 (z) (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ)
      (hF : ∀ u u', F u u' = bondProduct Rm Rm z u u') :
      ψ z = ∫ b, F (centredAt μ D b 0 h) (centredAt μ D b z h) ∂μ := by
    simp only [ψ, productCov, ← hF, centred_apply E.cor, map_zero, sub_zero]
  have far (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ) (w : LocalSpace ℓ) {z : Fin 2 → ℤ}
      (hz : ¬‖z‖ ≤ ℓ) : ∫ b, F (centredAt μ D b 0 w) (centredAt μ D b z w) ∂μ = 0 := by
    have h1 := HI μ Q hμ ℓ A D hℓ hD 0 0 (fun j => j.elim0) (fun j => j.elim0) F w w
      (fun _ => 0) (fun _ => z) (Or.inr (not_linked hz))
    refine Eq.trans h1 ?_
    have h2 : ∫ b, chainAt (m := 0) (fun _ => centredAt μ D b) (fun j => j.elim0)
        (fun _ => 0) w ∂μ = 0 := centred_apply E.cor 0 w
    rw [h2, map_zero, _root_.zero_apply]
  obtain ⟨s, hs, hcard⟩ := exists_box ℓ
  have z1 (z) (hz : z ∉ s) : ψ z = 0 := by
    obtain ⟨F, hF, -⟩ := hB z
    rw [e2 z F hF]
    exact far F h fun h1 => hz ((hs z).2 h1)
  have z2 (z) (hz : z ∉ s) : φ z = 0 := by
    have h1 := far (I.smulRight I) (LocalSpace.coord ℓ 0) fun h1 => hz ((hs z).2 h1)
    simp only [φ, ← E.I_eq]
    exact h1
  have s1 : Summable ψ := summable_of_ne_finset_zero z1
  have s2 : Summable φ := summable_of_ne_finset_zero z2
  have hB0 : 0 ≤ B := by
    obtain ⟨F, -, hF⟩ := hB 0
    exact (norm_nonneg F).trans hF
  have he := E.e_pos.le
  have key := AbsLe.of_finite (F := fun z => ψ z - κ * φ z) s
    (b := (2 * A * N) ^ 2 * (2 * B * e + r)) (by positivity)
    (fun z hz => by simp only [z1 z hz, z2 z hz, mul_zero, sub_zero]) fun z hz => by
      obtain ⟨F, hF, hFB⟩ := hB z
      have h1 := abs_pair_le H E F hFB (κ := κ) hr (fun u u' => by
        rw [hF, E.I_eq, E.I_eq]; exact hκ z u u' ((hs z).1 hz)) z
      rw [← e2 z F hF] at h1
      simpa only [φ, ← E.I_eq] using h1
  have e3 : leadingStrength μ D = ∑' z, φ z := rfl
  rw [e1, e3, ← tsum_mul_left, ← s1.tsum_sub (s2.mul_left κ)]
  refine key.abs_tsum_le.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring

end PlanarDrift.SquareOrders
