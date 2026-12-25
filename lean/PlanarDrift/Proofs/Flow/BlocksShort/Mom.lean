module

public import PlanarDrift.Proofs.Flow.Diffusivity.Reflect

/-! For `Flow.BlocksShort.Stmt`, §7.6: families of operators with a position, which are
absolutely summable with the weight `1 + |e|`, where `e` is the change of the position. Their sum
and their first moments obey the product rule under composition. So the sum over all positions of a
chain of blocks is the composition of the sums over the positions in the blocks and in the bonds. -/

public section

open Set

namespace PlanarDrift.FlowBlocks

section

variable {ι κ E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

/-- The composition of two absolutely convergent series of operators. -/
theorem hasSum_comp {f : ι → F →L[ℝ] F'} {g : κ → E →L[ℝ] F} {S : F →L[ℝ] F'} {T : E →L[ℝ] F}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun y => ‖g y‖) (hS : HasSum f S)
    (hT : HasSum g T) : HasSum (fun p : ι × κ => (f p.1).comp (g p.2)) (S.comp T) := by
  have h1 : Summable fun p : ι × κ => (f p.1).comp (g p.2) :=
    .of_norm_bounded (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
      fun p => (f p.1).opNorm_comp_le _
  have h2 (x : ι) : HasSum (fun y => (f x).comp (g y)) ((f x).comp T) :=
    (ContinuousLinearMap.compL ℝ E F F' (f x)).hasSum hT
  have h3 : HasSum (fun x => (f x).comp T) (S.comp T) :=
    ((ContinuousLinearMap.compL ℝ E F F').flip T).hasSum hS
  have h4 := h1.hasSum.prod_fiberwise h2
  rw [← h4.unique h3]
  exact h1.hasSum

/-- The family `f` of operators with the changes `e` of the position has the sum `S` and the first
moments `S'`, and it converges absolutely with the weight `1 + |e|`. -/
structure Mom (f : ι → E →L[ℝ] F) (e : ι → Fin 2 → ℤ) (S : E →L[ℝ] F) (S' : Fin 2 → E →L[ℝ] F) :
    Prop where
  summ : Summable fun x => (1 + ‖e x‖) * ‖f x‖
  sum : HasSum f S
  mom : ∀ i, HasSum (fun x => (e x i : ℝ) • f x) (S' i)

theorem abs_int_le_norm (x : Fin 2 → ℤ) (i : Fin 2) : |(x i : ℝ)| ≤ ‖x‖ := by
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x i

theorem Mom.norm {f : ι → E →L[ℝ] F} {e : ι → Fin 2 → ℤ} {S : E →L[ℝ] F}
    {S' : Fin 2 → E →L[ℝ] F} (h : Mom f e S S') : Summable fun x => ‖f x‖ :=
  h.summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (e x)])

theorem Mom.norm_mom {f : ι → E →L[ℝ] F} {e : ι → Fin 2 → ℤ} {S : E →L[ℝ] F}
    {S' : Fin 2 → E →L[ℝ] F} (h : Mom f e S S') (i : Fin 2) :
    Summable fun x => ‖(e x i : ℝ) • f x‖ :=
  h.summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    linarith [abs_int_le_norm (e x) i]

/-- The product rule. -/
theorem Mom.comp {f : ι → F →L[ℝ] F'} {e : ι → Fin 2 → ℤ} {S : F →L[ℝ] F'}
    {S' : Fin 2 → F →L[ℝ] F'} (h : Mom f e S S') {g : κ → E →L[ℝ] F} {e' : κ → Fin 2 → ℤ}
    {T : E →L[ℝ] F} {T' : Fin 2 → E →L[ℝ] F} (h' : Mom g e' T T') :
    Mom (fun p : ι × κ => (f p.1).comp (g p.2)) (fun p => e p.1 + e' p.2) (S.comp T)
      fun i => (S' i).comp T + S.comp (T' i) where
  summ := by
    refine (h.summ.mul_of_nonneg h'.summ (fun _ => by positivity)
      fun _ => by positivity).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    have h1 := norm_add_le (e p.1) (e' p.2)
    have h2 := mul_nonneg (norm_nonneg (e p.1)) (norm_nonneg (e' p.2))
    calc _ ≤ ((1 + ‖e p.1‖) * (1 + ‖e' p.2‖)) * (‖f p.1‖ * ‖g p.2‖) := by
          gcongr
          · nlinarith
          · exact (f p.1).opNorm_comp_le _
      _ = _ := by ring
  sum := hasSum_comp h.norm h'.norm h.sum h'.sum
  mom i := by
    refine ((hasSum_comp (h.norm_mom i) h'.norm (h.mom i) h'.sum).add
      (hasSum_comp h.norm (h'.norm_mom i) h.sum (h'.mom i))).congr_fun fun p => ?_
    ext v
    simp only [Pi.add_apply, Int.cast_add, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      map_smul]
    module

/-- A change of the index set. -/
theorem Mom.equiv {f : ι → E →L[ℝ] F} {e : ι → Fin 2 → ℤ} {S : E →L[ℝ] F}
    {S' : Fin 2 → E →L[ℝ] F} (h : Mom f e S S') (φ : κ ≃ ι) :
    Mom (fun x => f (φ x)) (fun x => e (φ x)) S S' where
  summ := h.summ.comp_injective φ.injective
  sum := (φ.hasSum_iff (f := f)).2 h.sum
  mom i := (φ.hasSum_iff (f := fun x => (e x i : ℝ) • f x)).2 (h.mom i)

/-- A family with finite support. -/
theorem Mom.of_finset {f : ι → E →L[ℝ] F} (e : ι → Fin 2 → ℤ) (s : Finset ι)
    (h : ∀ x ∉ s, f x = 0) :
    Mom f e (∑ x ∈ s, f x) fun i => ∑ x ∈ s, (e x i : ℝ) • f x where
  summ := summable_of_ne_finset_zero (s := s) fun x hx => by simp [h x hx]
  sum := hasSum_sum_of_ne_finset_zero h
  mom i := hasSum_sum_of_ne_finset_zero fun x hx => by simp [h x hx]

end

end PlanarDrift.FlowBlocks
