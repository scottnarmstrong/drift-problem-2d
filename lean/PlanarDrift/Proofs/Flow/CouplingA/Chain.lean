module

public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Statements.Flow.Clusters
public import PlanarDrift.Proofs.Bg.CondOp.Operator
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Flow.CouplingA.Space

/-! The chains of Section 7 (§7.5) as functions of each correction and of each bond: they are
linear in each of them, strongly measurable, and bounded (`Flow.ChainBound.Stmt`). The expectation
of the product of two chains for two independent copies of the drift, `pairE`, vanishes if two
corrections with the same letter are at a distance larger than `ℓ` and no other correction has
their letter (§7.5). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace PlanarDrift.FlowCoup

/-- An operator from data to sources. -/
abbrev Op (ℓ : ℝ) := LocalSpace ℓ →L[ℝ] SourceSpace

/-- A bond. -/
abbrev Bond (ℓ : ℝ) := (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ

section algebra

variable {ℓ : ℝ}

/-- A chain is linear in each correction. -/
theorem chain_slot : ∀ (m : ℕ) (D : Fin (m + 1) → Op ℓ) (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ)
    (i : Fin (m + 1)), ∃ (P : SourceSpace →L[ℝ] SourceSpace) (Q : LocalSpace ℓ →L[ℝ] LocalSpace ℓ),
      ∀ X, chain m (update D i X) β = (P.comp X).comp Q
  | 0, D, β, i => ⟨.id ℝ _, .id ℝ _, fun X => by
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simp [chain]⟩
  | m + 1, D, β, i => by
      induction i using Fin.cases with
      | zero =>
        refine ⟨.id ℝ _, (β 0).comp (chain m (Fin.tail D) (Fin.tail β)), fun X => ?_⟩
        simp only [chain, update_self, Fin.tail_update_zero]
        rfl
      | succ i =>
        obtain ⟨P, Q, h⟩ := chain_slot m (Fin.tail D) (Fin.tail β) i
        refine ⟨((D 0).comp (β 0)).comp P, Q, fun X => ?_⟩
        simp only [chain, Fin.tail_update_succ, h, update_of_ne (Fin.succ_ne_zero i).symm]
        rfl

/-- A chain is linear in each bond. -/
theorem chain_bond_slot : ∀ (m : ℕ) (D : Fin (m + 1) → Op ℓ)
    (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ) (j : Fin m), ∃ P Q : Op ℓ,
      ∀ X, chain m D (update β j X) = (P.comp X).comp Q
  | 0, _, _, j => j.elim0
  | m + 1, D, β, j => by
      induction j using Fin.cases with
      | zero =>
        refine ⟨D 0, chain m (Fin.tail D) (Fin.tail β), fun X => ?_⟩
        simp only [chain, update_self, Fin.tail_update_zero]
      | succ j =>
        obtain ⟨P, Q, h⟩ := chain_bond_slot m (Fin.tail D) (Fin.tail β) j
        refine ⟨((D 0).comp (β 0)).comp P, Q, fun X => ?_⟩
        simp only [chain, Fin.tail_update_succ, h, update_of_ne (Fin.succ_ne_zero j).symm]
        rfl

theorem chain_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] : ∀ (m : ℕ)
    (D : Ω → Fin (m + 1) → Op ℓ) (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ),
    (∀ i, StronglyMeasurable fun ω => D ω i) → StronglyMeasurable fun ω => chain m (D ω) β
  | 0, D, β, h => h 0
  | m + 1, D, β, h => by
      have h1 := chain_stronglyMeasurable m (fun ω => Fin.tail (D ω)) (Fin.tail β)
        fun i => h i.succ
      have h2 : Continuous fun q : Op ℓ × Op ℓ => (q.1.comp (β 0)).comp q.2 :=
        (continuous_fst.clm_comp continuous_const).clm_comp continuous_snd
      exact h2.comp_stronglyMeasurable ((h 0).prodMk h1)

end algebra

variable {ℓ : ℕ} {m m' : ℕ}

/-- Two functionals, the bonds of two chains, and two data. -/
structure Cfg (ℓ m m' : ℕ) where
  /-- The functional of the first chain. -/
  ν : SourceSpace →L[ℝ] ℝ
  /-- The bonds of the first chain. -/
  β : Fin m → Bond ℓ
  /-- The datum of the first chain. -/
  h : LocalSpace ℓ
  /-- The functional of the second chain. -/
  ν' : SourceSpace →L[ℝ] ℝ
  /-- The bonds of the second chain. -/
  β' : Fin m' → Bond ℓ
  /-- The datum of the second chain. -/
  h' : LocalSpace ℓ

/-- The product of the values of two chains. -/
noncomputable def val (k : Cfg ℓ m m') (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ)
    (D : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ) : ℝ :=
  k.ν (chain m (D ∘ Sum.inl) (fun j => k.β j (z j.castSucc - z j.succ)) k.h) *
    k.ν' (chain m' (D ∘ Sum.inr) (fun j => k.β' j (z' j.castSucc - z' j.succ)) k.h')

/-- The corrections at the points of two chains, for the letters `c` and two drifts. -/
noncomputable def ops (μ : Measure Drift) (D : Drift → Op ℓ)
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (z : Fin (m + 1) → Fin 2 → ℤ)
    (z' : Fin (m' + 1) → Fin 2 → ℤ) (q : Drift × Drift) (s : Fin (m + 1) ⊕ Fin (m' + 1)) : Op ℓ :=
  centredAt μ D (if c s then q.2 else q.1) (Sum.elim z z' s)

/-- The expectation of the product of two chains, for the letters `c`. -/
noncomputable def pairE (μ : Measure Drift) (D : Drift → Op ℓ)
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (k : Cfg ℓ m m') (z : Fin (m + 1) → Fin 2 → ℤ)
    (z' : Fin (m' + 1) → Fin 2 → ℤ) : ℝ :=
  ∫ q, val k z z' (ops μ D c z z' q) ∂(μ.prod μ)

theorem val_slot (k : Cfg ℓ m m') (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ)
    (D : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ) (s : Fin (m + 1) ⊕ Fin (m' + 1)) :
    ∃ Φ : Op ℓ →L[ℝ] ℝ, ∀ X, val k z z' (update D s X) = Φ X := by
  rcases s with i | i
  · obtain ⟨P, Q, h⟩ := chain_slot m (D ∘ Sum.inl) (fun j => k.β j (z j.castSucc - z j.succ)) i
    refine ⟨(k.ν' (chain m' (D ∘ Sum.inr) (fun j => k.β' j (z' j.castSucc - z' j.succ)) k.h')) •
      (k.ν.comp P).comp (ContinuousLinearMap.apply ℝ SourceSpace (Q k.h)), fun X => ?_⟩
    have h1 : update D (Sum.inl i) X ∘ Sum.inl = update (D ∘ Sum.inl) i X :=
      update_comp_eq_of_injective _ Sum.inl_injective _ _
    have h2 : update D (Sum.inl i) X ∘ Sum.inr = D ∘ Sum.inr := by
      funext j; simp
    rw [val, h1, h2, h]
    simp [mul_comm]
  · obtain ⟨P, Q, h⟩ := chain_slot m' (D ∘ Sum.inr)
      (fun j => k.β' j (z' j.castSucc - z' j.succ)) i
    refine ⟨(k.ν (chain m (D ∘ Sum.inl) (fun j => k.β j (z j.castSucc - z j.succ)) k.h)) •
      (k.ν'.comp P).comp (ContinuousLinearMap.apply ℝ SourceSpace (Q k.h')), fun X => ?_⟩
    have h1 : update D (Sum.inr i) X ∘ Sum.inr = update (D ∘ Sum.inr) i X :=
      update_comp_eq_of_injective _ Sum.inr_injective _ _
    have h2 : update D (Sum.inr i) X ∘ Sum.inl = D ∘ Sum.inl := by
      funext j; simp
    rw [val, h1, h2, h]
    simp

theorem apply_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Op ℓ}
    (hF : StronglyMeasurable F) (h : LocalSpace ℓ) : StronglyMeasurable fun ω => F ω h :=
  (ContinuousLinearMap.apply ℝ SourceSpace h).continuous.comp_stronglyMeasurable hF

theorem val_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] (k : Cfg ℓ m m')
    (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ)
    {D : Ω → Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ} (h : ∀ s, StronglyMeasurable fun ω => D ω s) :
    StronglyMeasurable fun ω => val k z z' (D ω) := by
  have h1 := chain_stronglyMeasurable m (fun ω => D ω ∘ Sum.inl)
    (fun j => k.β j (z j.castSucc - z j.succ)) fun i => h (Sum.inl i)
  have h2 := chain_stronglyMeasurable m' (fun ω => D ω ∘ Sum.inr)
    (fun j => k.β' j (z' j.castSucc - z' j.succ)) fun i => h (Sum.inr i)
  exact (k.ν.continuous.comp_stronglyMeasurable (apply_stronglyMeasurable h1 k.h)).mul
    (k.ν'.continuous.comp_stronglyMeasurable (apply_stronglyMeasurable h2 k.h'))

/-- The bound of one chain, for bonds which are bounded for the given positions. -/
theorem norm_chain_le (H : Flow.ChainBound.Stmt) {A : ℝ} (hA : 0 ≤ A) {D : Fin (m + 1) → Op ℓ}
    (hD : ∀ j, ‖D j‖ ≤ A ∧ D j (LocalSpace.one ℓ) = 0) (β : Fin m → Bond ℓ)
    (z : Fin (m + 1) → Fin 2 → ℤ) (w : Fin m → ℝ)
    (hw : ∀ j u, (β j (z j.castSucc - z j.succ) u).osc ≤ w j * ‖u‖) (hw0 : ∀ j, 0 ≤ w j)
    (h : LocalSpace ℓ) :
    ‖chain m D (fun j => β j (z j.castSucc - z j.succ)) h‖ ≤ A ^ (m + 1) * (∏ j, w j) * h.osc := by
  exact H ℓ m A (fun j _ => D j) (fun j _ => β j (z j.castSucc - z j.succ)) (fun j _ => w j) hA
    (fun j _ => hD j) (fun j _ => hw0 j) (fun j _ u => hw j u) z h

theorem abs_val_le (H : Flow.ChainBound.Stmt) {A : ℝ} (hA : 0 ≤ A)
    {D : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ}
    (hD : ∀ j, ‖D j‖ ≤ A ∧ D j (LocalSpace.one ℓ) = 0) (k : Cfg ℓ m m')
    (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ) (w : Fin m → ℝ) (w' : Fin m' → ℝ)
    (hw : ∀ j u, (k.β j (z j.castSucc - z j.succ) u).osc ≤ w j * ‖u‖) (hw0 : ∀ j, 0 ≤ w j)
    (hw' : ∀ j u, (k.β' j (z' j.castSucc - z' j.succ) u).osc ≤ w' j * ‖u‖) (hw0' : ∀ j, 0 ≤ w' j)
    {N O N' O' : ℝ} (hN : ‖k.ν‖ ≤ N) (hO : k.h.osc ≤ O) (hN' : ‖k.ν'‖ ≤ N') (hO' : k.h'.osc ≤ O') :
    |val k z z' D| ≤ A ^ (m + m' + 2) * ((∏ j, w j) * ∏ j, w' j) * (N * O * N' * O') := by
  have h1 := norm_chain_le H hA (fun j => hD (Sum.inl j)) k.β z w hw hw0 k.h
  have h2 := norm_chain_le H hA (fun j => hD (Sum.inr j)) k.β' z' w' hw' hw0' k.h'
  have p1 : 0 ≤ ∏ j, w j := Finset.prod_nonneg fun j _ => hw0 j
  have p2 : 0 ≤ ∏ j, w' j := Finset.prod_nonneg fun j _ => hw0' j
  have o1 := osc_nonneg k.h
  have o2 := osc_nonneg k.h'
  have n1 := (norm_nonneg _).trans hN
  have n2 := (norm_nonneg _).trans hN'
  have O0 := o1.trans hO
  have O0' := o2.trans hO'
  have h3 := (k.ν.le_opNorm _).trans (mul_le_mul hN (h1.trans
    (mul_le_mul_of_nonneg_left hO (by positivity))) (norm_nonneg _) n1)
  have h4 := (k.ν'.le_opNorm _).trans (mul_le_mul hN' (h2.trans
    (mul_le_mul_of_nonneg_left hO' (by positivity))) (norm_nonneg _) n2)
  rw [Real.norm_eq_abs] at h3 h4
  rw [val, abs_mul]
  refine (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end PlanarDrift.FlowCoup
