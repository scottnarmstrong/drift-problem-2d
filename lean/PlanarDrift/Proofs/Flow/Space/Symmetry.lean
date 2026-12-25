module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Proofs.Bg.FracNorms.Cells
public import PlanarDrift.Proofs.Elliptic.NormsApi

/-! The symmetries of the square permute the cells of each generation, so they preserve the norm of
`H^{9/10}` (`b.s7.localspace`, §7.2). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowSpace

variable {O : Plane ≃ₗᵢ[ℝ] Plane} {l : ℝ}

/-- A symmetry of the square is a permutation of the coordinates with signs. -/
theorem exists_signed_perm (hO : IsSquareSymm O) : ∃ (τ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x i, O x i = ε i * x (τ i) := by
  set v : Fin 2 → Plane := fun i => O.symm (EuclideanSpace.single i 1) with hv
  have h1 (x : Plane) (i : Fin 2) : O x i = x 0 * v i 0 + x 1 * v i 1 := by
    have h : ⟪O x, EuclideanSpace.single i (1 : ℝ)⟫ = ⟪x, v i⟫ := by
      have h5 : O (v i) = EuclideanSpace.single i 1 := O.apply_symm_apply _
      rw [← h5, O.inner_map_map]
    have h0 : ⟪O x, EuclideanSpace.single i (1 : ℝ)⟫ = O x i := by
      simp [EuclideanSpace.inner_single_right]
    rw [← h0, h, PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have h2 (i : Fin 2) : v i 0 ^ 2 + v i 1 ^ 2 = 1 := by
    have h : ‖v i‖ = 1 := by simp [hv]
    have h' := EuclideanSpace.norm_sq_eq (v i)
    rw [h, Fin.sum_univ_two] at h'
    simp only [Real.norm_eq_abs, sq_abs] at h'
    linarith
  have h3 : v 0 0 * v 1 0 + v 0 1 * v 1 1 = 0 := by
    have h : ⟪v 0, v 1⟫ = 0 := by
      change ⟪O.symm _, O.symm _⟫ = _
      rw [O.symm.inner_map_map, EuclideanSpace.inner_single_right]
      simp
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  -- one of the coordinates of each row vanishes
  have h4 (i : Fin 2) : v i 0 * v i 1 = 0 := by
    have hs : |v i 0| + |v i 1| ≤ 1 := by
      refine le_of_forall_lt_imp_le_of_dense fun s hs => ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 ≤ t * (|v i 0| + |v i 1|) := by
        have hpos : 0 < |v i 0| + |v i 1| := by linarith
        refine ⟨(|v i 0| + |v i 1|)⁻¹, inv_pos.2 hpos, inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
        rw [inv_mul_cancel₀ hpos.ne']
      have habs (c : ℝ) : |SignType.sign c * t| ≤ t := by
        rw [abs_mul, abs_of_pos ht0]
        refine mul_le_of_le_one_left ht0.le ?_
        rcases lt_trichotomy c 0 with h | h | h <;> simp [h]
      have hmem : (!₂[SignType.sign (v i 0) * t, SignType.sign (v i 1) * t] : Plane) ∈
          openSquare 0 2 := by
        intro j
        fin_cases j
        · simpa using (habs (v i 0)).trans_lt ht1
        · simpa using (habs (v i 1)).trans_lt ht1
      have h5 : O !₂[SignType.sign (v i 0) * t, SignType.sign (v i 1) * t] ∈ openSquare 0 2 := by
        rw [← hO]; exact mem_image_of_mem _ hmem
      have h6 := h5 i
      rw [h1] at h6
      have e : (SignType.sign (v i 0) * t : ℝ) * v i 0 + SignType.sign (v i 1) * t * v i 1 =
          t * (|v i 0| + |v i 1|) := by
        rw [← sign_mul_self (v i 0), ← sign_mul_self (v i 1)]; ring
      have h7 := (le_abs_self _).trans_lt h6
      simp only [PiLp.zero_apply, sub_zero] at h7
      change (SignType.sign (v i 0) * t : ℝ) * v i 0 + SignType.sign (v i 1) * t * v i 1 < _ at h7
      rw [e] at h7
      linarith
    have h5 := h2 i
    have h6 := mul_nonneg (abs_nonneg (v i 0)) (abs_nonneg (v i 1))
    have h7 : |v i 0| * |v i 1| = 0 := by
      nlinarith [sq_abs (v i 0), sq_abs (v i 1), abs_nonneg (v i 0), abs_nonneg (v i 1)]
    rwa [← abs_mul, abs_eq_zero] at h7
  have hsq (c : ℝ) (h : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
    have h' : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases mul_eq_zero.1 (h4 0) with ha | ha
  · -- the coordinates are exchanged
    have hb := hsq (v 0 1) (by have := h2 0; rw [ha] at this; linarith)
    have hc : v 1 1 = 0 := by
      rw [ha, zero_mul, zero_add] at h3
      rcases mul_eq_zero.1 h3 with h | h
      · rcases hb with hb | hb <;> rw [hb] at h <;> norm_num at h
      · exact h
    have hd := hsq (v 1 0) (by have := h2 1; rw [hc] at this; linarith)
    refine ⟨Equiv.swap 0 1, ![v 0 1, v 1 0], fun i => ?_, fun x i => ?_⟩
    · fin_cases i
      · exact hb
      · exact hd
    · rw [h1]
      fin_cases i
      · simp [ha, mul_comm]
      · simp [hc, mul_comm]
  · have hb := hsq (v 0 0) (by have := h2 0; rw [ha] at this; linarith)
    have hc : v 1 0 = 0 := by
      rw [ha, zero_mul, add_zero] at h3
      rcases mul_eq_zero.1 h3 with h | h
      · rcases hb with hb | hb <;> rw [hb] at h <;> norm_num at h
      · exact h
    have hd := hsq (v 1 1) (by have := h2 1; rw [hc] at this; linarith)
    refine ⟨Equiv.refl _, ![v 0 0, v 1 1], fun i => ?_, fun x i => ?_⟩
    · fin_cases i
      · exact hb
      · exact hd
    · rw [h1]
      fin_cases i
      · simp [ha, mul_comm]
      · simp [hc, mul_comm]

theorem preimage_square (hO : IsSquareSymm O) (c : Plane) (t : ℝ) :
    O ⁻¹' openSquare (O c) t = openSquare c t := by
  obtain ⟨τ, ε, hε, h⟩ := exists_signed_perm hO
  ext x
  have e (i : Fin 2) : |O x i - O c i| = |x (τ i) - c (τ i)| := by
    rw [h, h, ← mul_sub, abs_mul]
    rcases hε i with h | h <;> simp [h]
  simp only [mem_preimage, openSquare, mem_ofPred_eq, e]
  exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => h (τ i)⟩

theorem preimage_square_zero (hO : IsSquareSymm O) (t : ℝ) :
    O ⁻¹' openSquare 0 t = openSquare 0 t := by
  have h := preimage_square hO 0 t
  rwa [map_zero] at h

/-- A symmetry permutes the cells. -/
theorem exists_cell_preimage (hO : IsSquareSymm O) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    ∃ k', O ⁻¹' cell 0 l i k' = cell 0 l i k := by
  obtain ⟨τ, ε, hε, h⟩ := exists_signed_perm hO
  refine ⟨fun j => if ε j = 1 then k (τ j) else (k (τ j)).rev, ?_⟩
  have e : subCentre 0 l (3 ^ i) (fun j => if ε j = 1 then k (τ j) else (k (τ j)).rev) =
      O (subCentre 0 l (3 ^ i) k) := by
    ext j
    rw [h]
    simp only [subCentre, PiLp.zero_apply]
    rcases hε j with h1 | h1
    · simp [h1]
    · have hk : ((k (τ j)).rev : ℝ) = 3 ^ i - 1 - (k (τ j) : ℝ) := by
        have h2 := Fin.val_rev (k (τ j))
        have h3 := (k (τ j)).isLt
        have h4 : ((k (τ j)).rev : ℕ) + (k (τ j) : ℕ) + 1 = 3 ^ i := by omega
        have h5 : (((k (τ j)).rev : ℕ) : ℝ) + ((k (τ j) : ℕ) : ℝ) + 1 = 3 ^ i := by
          exact_mod_cast h4
        linarith
      rw [h1, ite_eq_right (by norm_num), hk]
      push_cast
      field_simp
      ring
  rw [cell, e, preimage_square hO, cell]

variable {E : Type} [NormedAddCommGroup E]

theorem symm_isSquareSymm (hO : IsSquareSymm O) : IsSquareSymm O.symm := by
  have h := congrArg (fun S => O.symm '' S) hO
  simp only [← image_comp] at h
  have e : (O.symm ∘ O : Plane → Plane) = id := funext O.symm_apply_apply
  rw [e, image_id] at h
  exact h.symm

theorem measurePreserving_square (hO : IsSquareSymm O) :
    MeasurePreserving O (squareMeasure 0 l) (squareMeasure 0 l) := by
  have h := O.measurePreserving.restrict_preimage_emb O.toHomeomorph.measurableEmbedding
    (openSquare 0 l)
  rw [preimage_square_zero hO] at h
  exact h.smul_measure _

theorem avgNorm_comp (hO : IsSquareSymm O) (p : ℝ≥0∞) (f : Plane → E) :
    avgNorm p 0 l (fun x => f (O x)) = avgNorm p 0 l f := by
  have h := measurePreserving_square (l := l) hO
  have h1 := O.toHomeomorph.measurableEmbedding.eLpNorm_map_measure (μ := squareMeasure 0 l)
    (p := p) (g := f)
  change eLpNorm f p ((squareMeasure 0 l).map O) = _ at h1
  rw [h.map_eq] at h1
  exact h1.symm

variable [InnerProductSpace ℝ E]

theorem cellMean_comp (hO : IsSquareSymm O) (hl : 0 < l) (i : ℕ) (f : Plane → E) :
    cellMean 0 l i (fun x => f (O x)) =ᵐ[volume.restrict (openSquare 0 l)]
      fun x => cellMean 0 l i f (O x) := by
  have h0 := ((Bg.Cells.proof 0 l hl).1 (3 ^ i) (by positivity)).2.2
  have h1 : ∀ᵐ x ∂volume.restrict (openSquare 0 l), ∃ k, x ∈ cell 0 l i k := by
    rw [ae_restrict_iff' (Norms.isOpen_openSquare 0 l).measurableSet]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_exists] at hx
    refine ⟨hx.1, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    refine hx.2 k ?_
    simpa [cell] using hk
  filter_upwards [h1] with x ⟨k, hk⟩
  obtain ⟨k', hk'⟩ := exists_cell_preimage (l := l) hO i k
  have h2 : O x ∈ cell 0 l i k' := by rw [← hk'] at hk; exact hk
  rw [FracNorms.cellMean_of_mem Bg.Cells.proof hl hk,
    FracNorms.cellMean_of_mem Bg.Cells.proof hl h2,
    setAverage_eq, setAverage_eq, FracNorms.volume_real_cell Bg.Cells.proof hl,
    FracNorms.volume_real_cell Bg.Cells.proof hl, ← hk',
    O.measurePreserving.setIntegral_preimage_emb O.toHomeomorph.measurableEmbedding]

theorem posNorm_comp (hO : IsSquareSymm O) (hl : 0 < l) (s : ℝ) (f : Plane → E) :
    posNorm s 0 l (fun x => f (O x)) = posNorm s 0 l f := by
  have h (i : ℕ) : avgNorm 2 0 l (fun x => f (O x) - cellMean 0 l i (fun x => f (O x)) x) =
      avgNorm 2 0 l (fun x => f x - cellMean 0 l i f x) := by
    rw [← avgNorm_comp hO 2 fun x => f x - cellMean 0 l i f x]
    refine Norms.avgNorm_congr ?_
    filter_upwards [cellMean_comp hO hl i f] with x hx
    rw [hx]
  simp only [posNorm, fracSq, h, avgNorm_comp hO]

end PlanarDrift.FlowSpace
