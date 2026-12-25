module

public import PlanarDrift.Proofs.Flow.Diffusivity.Paired
public import PlanarDrift.Proofs.Flow.CouplingB.KitOsc

/-! Tools for `Flow.FourReturn.Stmt` and `Flow.FourAlternating.Stmt` (§7.6): the expectation
of a chain of four corrections with two letters, for three bonds which may be different, at two
lengths `K`, `K'`, each bond with a leading part. The errors have the form of `CouplingB.Approx`:
`S` is the size, `δ` the relative error of the leading part, and `ρ` the relative change between `K`
and `K'`. A bond which is kept as it is, is its own leading part (`oscApprox_self`). The last
theorem is the bound for `secondMoment`: up to `S δ ρ`, its change between `K` and `K'` is that for
the leading parts. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (osc_zero)

namespace PlanarDrift.FourKit

open CouplingB (Approx OscApprox)
open FlowDiff (Oper OscBd Cor Level Levels)

/-- A bond which is its own leading part. -/
theorem oscApprox_self {ℓ : ℕ} {S δ ρ : ℝ} {X X' : SourceSpace →L[ℝ] LocalSpace ℓ} (hS : 0 ≤ S)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (h : ∀ u, (X u).osc ≤ S * ‖u‖) (h' : ∀ u, (X' u).osc ≤ S * ‖u‖)
    (hd : ∀ u, (X' u - X u).osc ≤ S * ρ * ‖u‖) : OscApprox S δ ρ X X' X X' := by
  refine ⟨h, h', h, h', fun u => ?_, fun u => ?_, hd, hd, fun u => ?_⟩ <;>
    simp only [sub_self, osc_zero] <;> positivity

/-- The bounds of `Approx` are stable under expectations. -/
theorem approx_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S δ ρ : ℝ} {a a' l l' : Ω → E}
    (h : ∀ ω, Approx S δ ρ (a ω) (a' ω) (l ω) (l' ω)) (i1 : Integrable a P) (i2 : Integrable a' P)
    (i3 : Integrable l P) (i4 : Integrable l' P) :
    Approx S δ ρ (∫ ω, a ω ∂P) (∫ ω, a' ω ∂P) (∫ ω, l ω ∂P) (∫ ω, l' ω ∂P) := by
  have key : ∀ {f : Ω → E} {B : ℝ}, (∀ ω, ‖f ω‖ ≤ B) → ‖∫ ω, f ω ∂P‖ ≤ B := fun {f B} hf => by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hf)
  refine ⟨key fun ω => (h ω).val, key fun ω => (h ω).val', key fun ω => (h ω).main,
    key fun ω => (h ω).main', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← integral_sub i1 i3]; exact key fun ω => (h ω).err
  · rw [← integral_sub i2 i4]; exact key fun ω => (h ω).err'
  · rw [← integral_sub i2 i1]; exact key fun ω => (h ω).dval
  · rw [← integral_sub i4 i3]; exact key fun ω => (h ω).dmain
  · rw [← integral_sub i2 i4, ← integral_sub i1 i3]
    refine (congrArg norm (integral_sub (i2.sub i4) (i1.sub i3))).symm.trans_le ?_
    exact key fun ω => (h ω).derr

section

variable {ℓ : ℕ} {S δ ρ : ℝ}

theorem norm_comp_le' (x : SourceSpace →L[ℝ] SourceSpace) (y : Oper ℓ) :
    ‖ContinuousLinearMap.compL ℝ (LocalSpace ℓ) SourceSpace SourceSpace x y‖ ≤ ‖x‖ * ‖y‖ :=
  x.opNorm_comp_le y

/-- A chain of four operators with three bonds, all with leading parts. -/
theorem approx_chain_three {E : Fin 4 → Oper ℓ} {N : ℝ} (hE : ∀ j, ‖E j‖ ≤ N)
    (h1 : ∀ j, E j (LocalSpace.one ℓ) = 0) {S : Fin 3 → ℝ} (hS : ∀ j, 0 ≤ S j) (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) {β β' Y Y' : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : ∀ j, OscApprox (S j) δ ρ (β j) (β' j) (Y j) (Y' j)) :
    Approx (16 * N ^ 4 * (S 0 * S 1 * S 2)) δ ρ (chain 3 E β) (chain 3 E β') (chain 3 E Y)
      (chain 3 E Y') := by
  have hN := (norm_nonneg _).trans (hE 0)
  have a (j : Fin 4) (k : Fin 3) := (h k).comp (hS k) hδ hρ (hE j) (h1 j)
  have b1 := (a 2 2).map ((ContinuousLinearMap.compL ℝ (LocalSpace ℓ) SourceSpace SourceSpace).flip
    (E 3)) (M := N) (fun x => (x.opNorm_comp_le (E 3)).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hE 3) (norm_nonneg x))) hN
  have b2 := (a 1 1).bilin _ norm_comp_le' b1 hδ hρ
  have b3 := (a 0 0).bilin _ norm_comp_le' b2 hδ hρ
  have e : 4 * (N * S 0 * (4 * (N * S 1 * (N * (N * S 2))))) =
      16 * N ^ 4 * (S 0 * S 1 * S 2) := by ring
  rw [e] at b3
  exact b3

end

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

/-- The expectation of a chain of four corrections at the points `z` for two independent copies of
the drift, with any three operators as bonds; `c` gives the letters. -/
@[expose] noncomputable def pairedChain (μ : Measure Drift) (D : Drift → Oper ℓ)
    (c : Fin 4 → Bool) (z : Fin 4 → Fin 2 → ℤ) (β : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ) :
    Oper ℓ :=
  ∫ q : Drift × Drift, chain 3 (fun j => pairedAt μ D q.1 q.2 c j (z j)) β ∂(μ.prod μ)

theorem integrable_pairedChain (hc : Cor μ ℓ A D) (c : Fin 4 → Bool) (z : Fin 4 → Fin 2 → ℤ)
    (β : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ) : Integrable (fun q : Drift × Drift =>
      chain 3 (fun j => pairedAt μ D q.1 q.2 c j (z j)) β) (μ.prod μ) := by
  have hA := hc.two_nonneg
  exact FlowDiff.integrable_of_oscBd (N := (2 * A) ^ 4 * ∏ j, ‖β j‖)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => norm_nonneg _))
    (FlowDiff.measurable_chain 3 _ _ fun j => hc.measurable_pairedAt c j (z j)) fun q =>
      FlowDiff.oscBd_chain hA (fun j => hc.pairedAt_oscBd c q j (z j)) (fun j => norm_nonneg _)
        fun j u => (FlowBonds.osc_le_norm _).trans ((β j).le_opNorm u)

theorem pairedChain_one (hc : Cor μ ℓ A D) (c : Fin 4 → Bool) (z : Fin 4 → Fin 2 → ℤ)
    (β : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ) :
    pairedChain μ D c z β (LocalSpace.one ℓ) = 0 := by
  rw [pairedChain, ContinuousLinearMap.integral_apply (integrable_pairedChain hc c z β)]
  refine integral_eq_zero_of_ae (.of_forall fun q => ?_)
  have h := (hc.pairedAt_oscBd c q 3 (z 3)).one
  simp only [FlowDiff.chain_three, ContinuousLinearMap.comp_apply, h, map_zero, Pi.zero_apply]

/-- `meanPaired` is a `pairedChain` with the bonds `𝖱̄`. -/
theorem meanPaired_eq (hc : Cor μ ℓ A D) {G K : ℝ} {T : Oper ℓ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) : FlowDiff.meanPaired μ D Rm c p =
      pairedChain μ D c (Fin.cons 0 p) ![Rm (0 - p 0), Rm (p 0 - p 1), Rm (p 1 - p 2)] := by
  rw [FlowDiff.meanPaired_eq_prod hc h, pairedChain]
  rfl

/-- The expectation of a chain with two letters: the change between `K` and `K'` is that of the
leading part, up to the error `S δ ρ`. -/
theorem approx_pairedChain (hc : Cor μ ℓ A D) (c : Fin 4 → Bool) (z : Fin 4 → Fin 2 → ℤ)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) {S : Fin 3 → ℝ} (hS : ∀ j, 0 ≤ S j)
    {β β' Y Y' : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : ∀ j, OscApprox (S j) δ ρ (β j) (β' j) (Y j) (Y' j)) :
    Approx (16 * (2 * A) ^ 4 * (S 0 * S 1 * S 2)) δ ρ (pairedChain μ D c z β)
      (pairedChain μ D c z β') (pairedChain μ D c z Y) (pairedChain μ D c z Y') :=
  approx_integral (fun q => approx_chain_three
    (fun j => (hc.pairedAt_oscBd c q j (z j)).norm_le hc.two_nonneg)
    (fun j => (hc.pairedAt_oscBd c q j (z j)).one) hS hδ hρ h)
    (integrable_pairedChain hc c z β) (integrable_pairedChain hc c z β')
    (integrable_pairedChain hc c z Y) (integrable_pairedChain hc c z Y')

end

/-- The change of `secondMoment` between `K` and `K'` is that for the leading part. -/
theorem abs_second_approx {G ε K K' : ℝ} {ℓ : ℕ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}
    (h : Levels G ε K K' ℓ Rm Rm' T) (hε1 : ε ≤ 1) {O O' L L' : Oper ℓ} {S δ ρ : ℝ}
    (hA : Approx S δ ρ O O' L L') (o1 : O (LocalSpace.one ℓ) = 0)
    (o2 : O' (LocalSpace.one ℓ) = 0) (o3 : L (LocalSpace.one ℓ) = 0)
    (o4 : L' (LocalSpace.one ℓ) = 0) (hδ : 0 ≤ δ) (hρ : (K ^ 2)⁻¹ ≤ ρ) (w : Fin 2 → ℤ) :
    |(secondMoment K' Rm' T O' w - secondMoment K Rm T O w) -
        (secondMoment K' Rm' T L' w - secondMoment K Rm T L w)| ≤
      27 * G ^ 2 * ((1 + ‖latticePoint w‖) * (S * δ * ρ)) := by
  obtain ⟨Φ, hΦ⟩ := h.fst.exists_second w
  obtain ⟨Φ', hΦ'⟩ := h.snd.exists_second w
  have hS := hA.nonneg
  have hG := h.fst.one_le
  have hK : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have b1 : OscBd (O' - L') (S * δ) := .of_norm hA.err' (by rw [sub_apply, o2, o4, sub_zero])
  have b2 : OscBd ((O' - L') - (O - L)) (S * δ * ρ) :=
    .of_norm hA.derr (by simp only [sub_apply, o1, o2, o3, o4, sub_zero])
  have c1 := h.abs_second_sub_le hε1 (by positivity) b1 w
  have c2 := h.fst.abs_second_le (by have := hK.trans hρ; positivity) b2 w
  rw [← hΦ, ← hΦ'] at c1
  rw [← hΦ] at c2
  simp only [← hΦ, ← hΦ']
  have e : Φ' O' - Φ O - (Φ' L' - Φ L) =
      (Φ' (O' - L') - Φ (O' - L')) + Φ ((O' - L') - (O - L)) := by
    simp only [map_sub]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add c1 c2).trans ?_)
  calc _ ≤ 18 * G ^ 2 * ρ * ((1 + ‖latticePoint w‖) * (S * δ)) +
        9 * G ^ 2 * ((1 + ‖latticePoint w‖) * (S * δ * ρ)) := by gcongr
    _ = _ := by ring

end PlanarDrift.FourKit
