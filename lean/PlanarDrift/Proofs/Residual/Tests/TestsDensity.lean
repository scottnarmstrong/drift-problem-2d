module

public import PlanarDrift.Proofs.Residual.Tests.TestPieces
public import PlanarDrift.Proofs.Residual.Tests.TestsField

/-! `Residual.TestsDensity`, Lemma 11.2 (ii), §11.1, by the scalar equation. For
`ψ = (σ⁻¹-Δ)⁻¹ φ` the field `∇ψ` satisfies `𝓑∇ψ = σ∇φ`, so the pairing of `𝐟` with `∇ψ` is
`-σ ∫ (ρ-1) φ`; and `∇ψ` is the sum of its slices of scales `≥ 2⁻ⁿ`, `τ ≤ 2⁻ⁿ < 2τ`, and of the
part with the times below `4⁻ⁿ`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-- The dyadic scale just above `τ`. -/
theorem exists_scale {τ : ℝ} (h1 : τ ≤ 1) {m : ℕ} (hm : (1 / 2 : ℝ) ^ (m + 1) < τ) :
    ∃ n ≤ m, τ ≤ (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ 2 * τ := by
  classical
  have hex : ∃ n, (1 / 2 : ℝ) ^ (n + 1) < τ := ⟨m, hm⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hm, ?_, ?_⟩
  · rcases h : Nat.find hex with _ | n
    · simpa using h1
    · exact not_lt.1 (Nat.find_min hex (by omega : n < Nat.find hex))
  · have := Nat.find_spec hex
    rw [pow_succ] at this
    linarith

theorem opComp_grad {σ : ℝ} (hσ : 0 < σ) {φ : Plane → ℝ} (hφ : UDecay (3 / 10) fun _ : Unit => φ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) (kconv σ⁻¹ φ)) (i : Fin 2) (y : Plane) :
    opComp σ i (pd i (kconv σ⁻¹ φ)) (pd 0 (kconv σ⁻¹ φ)) (pd 1 (kconv σ⁻¹ φ)) y =
      σ * pd i φ y := by
  have h1 : lap (kconv σ⁻¹ φ) = fun x => σ⁻¹ * kconv σ⁻¹ φ x + -1 * φ x := by
    funext x
    rw [lap_kconv_eq (inv_pos.2 hσ) (by norm_num) hφ]
    ring
  have cφ := hφ.contDiff ()
  have h2 : pd i (lap (kconv σ⁻¹ φ)) y = σ⁻¹ * pd i (kconv σ⁻¹ φ) y + -1 * pd i φ y := by
    rw [h1, pd_add (contDiff_const.mul hk) (contDiff_const.mul cφ), pd_const_mul hk,
      pd_const_mul cφ]
  rw [opComp, lap_pd hk i]
  change _ + -1 * _ + -(σ - 1) * pd i (lap (kconv σ⁻¹ φ)) y = _
  rw [h2]
  field_simp
  ring

/-- Integration by parts against a field of class `C¹`. -/
theorem integral_inner_pd {u : Plane → Plane} (hu : ContDiff ℝ 1 u) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∫ y, (u y 0 * pd 0 φ y + u y 1 * pd 1 φ y) = -∫ y, divergence u y * φ y := by
  have hi (i : Fin 2) : ContDiff ℝ 1 fun y => u y i :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp hu
  have hd (i : Fin 2) (y v : Plane) : fderiv ℝ (fun y => u y i) y v = fderiv ℝ u y v i := by
    have h := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y
      (hu.differentiable one_ne_zero y).hasFDerivAt).fderiv
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) h
  have cd (i : Fin 2) : Continuous fun y => fderiv ℝ (fun y => u y i) y
      (EuclideanSpace.single i 1) :=
    ((hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpc (i : Fin 2) : HasCompactSupport (pd i φ) := by
    refine (hc.fderiv (𝕜 := ℝ)).mono fun y hy h => hy ?_
    simp only [pd, h, zero_apply]
  have i1 (i : Fin 2) : Integrable fun y => fderiv ℝ (fun y => u y i) y
      (EuclideanSpace.single i 1) * φ y :=
    ((cd i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i2 (i : Fin 2) : Integrable fun y => u y i * pd i φ y :=
    ((hi i).continuous.mul (contDiff_pd hφ i).continuous).integrable_of_hasCompactSupport
      (hpc i).mul_left
  have key (i : Fin 2) : ∫ y, u y i * pd i φ y =
      -∫ y, fderiv ℝ (fun y => u y i) y (EuclideanSpace.single i 1) * φ y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i)
      (((hi i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun y _ => (hi i).differentiable one_ne_zero y)
      (fun y _ => hφ.differentiable (by simp) y)
  rw [integral_add (i2 0) (i2 1), key, key, ← neg_add, ← integral_add (i1 0) (i1 1)]
  congr 2; funext y
  rw [hd, hd, divergence]
  ring

theorem divergence_rescale {v : Plane → Plane} (hv : ContDiff ℝ 1 v) (r : ℝ) (y : Plane) :
    divergence (rescale 0 r (r • v)) y = r ^ 2 * divergence v (0 + r • y) := by
  have h : HasFDerivAt (rescale 0 r (r • v))
      (r • (fderiv ℝ v (0 + r • y)).comp (r • ContinuousLinearMap.id ℝ Plane)) y :=
    ((hv.differentiable one_ne_zero (0 + r • y)).hasFDerivAt.comp y
      (((hasFDerivAt_id y).const_smul r).const_add 0)).const_smul r
  simp only [divergence, h.fderiv]
  simp
  ring

end PlanarDrift.ResidualTests

namespace PlanarDrift

open ResidualTests Kernels

theorem Residual.TestsDensity.proof : Residual.TestsDensity.Stmt := by
  obtain ⟨C₂, hC₂, hB⟩ := Residual.SliceBound.proof
  have hB' : IsSliceConst C₂ := hB
  obtain ⟨Cs, hCs, hs⟩ := exists_slice_piece
  obtain ⟨Cm, hCm, hm⟩ := exists_small_piece
  refine ⟨4 * C₂ * (4 * Cm + Cs), by positivity,
    fun η r σ b A m τ hη hr hσ hτ hτ1 hτm hA x φ h => ?_⟩
  obtain ⟨H, u, q, B, hu, hL, mH, mq, cu, hb, hw⟩ := rescaled_equation (σ := σ) hη hr b
  have hb' : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B := fun x => ⟨(hb x).1, (hb x).2.1⟩
  rw [hL] at hA
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hθ : 1 / 2 ≤ σ⁻¹ := (inv_mem hσ).1
  have hθ0 : 0 < σ⁻¹ := inv_pos.2 hσ0
  have hφc := IsTestAt.compact' h
  have hφb := IsTestAt.bdd' h
  have dφ := uDecay_of_compact h.contDiff hφc (3 / 10)
  have dk := dφ.kconv hθ0 (by norm_num) (by
    have : (3 / 5 : ℝ) < √σ⁻¹ := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith)
  set k := kconv σ⁻¹ φ with hk
  set F := fieldOf (pd 0 k) (pd 1 k) with hFdef
  -- the identity
  have ident : pairing H q F = -(σ * ∫ y, (rescale 0 r (density η b r) y - 1) * φ y) := by
    obtain ⟨cv, dv⟩ := Gauge.Divergence.proof η r b hη.le hr b.measurable_coe b.norm_value_le
    have cu1 : ContDiff ℝ 1 u := by
      rw [hu]
      exact (cv.const_smul r).comp (contDiff_const.add (contDiff_const_smul r))
    have e1 := integral_inner_pd cu1 h.contDiff hφc
    have e2 : ∀ y, divergence u y = rescale 0 r (density η b r) y - 1 := fun y => by
      rw [hu, divergence_rescale cv, dv]; rfl
    simp only [e2] at e1
    rw [← weak_decay (by norm_num) mH mq cu.measurable hb hw (dk.pd 0) (dk.pd 1), ← mul_neg, ← e1,
      ← integral_const_mul]
    congr 1; funext y
    rw [inner_resolventOp ((dk.pd 0).contDiff ()) ((dk.pd 1).contDiff ()),
      opComp_grad hσ0 dφ (dk.contDiff ()), opComp_grad hσ0 dφ (dk.contDiff ())]
    ring
  -- the pieces
  obtain ⟨n, hnm, hn1, hn2⟩ := exists_scale hτ1 hτm
  set I : Option ℕ → Set ℝ := fun o => o.elim (Ioc 0 ((1 / 4 : ℝ) ^ n)) sliceTimes with hI
  set P : Option ℕ → Plane → Plane := fun o =>
    fieldOf (tconv σ⁻¹ 0 (I o) φ) (tconv σ⁻¹ 1 (I o) φ) with hP
  have hI0 : ∀ o, I o ⊆ Ioi 0 := by
    rintro (_ | j)
    · exact Ioc_subset_Ioi_self
    · exact (sliceTimes_subset j).trans (Ioi_subset_Ioi (quarter_pow_pos j).le)
  have cT (o : Option ℕ) (l : Fin 2) := contDiff_tconv hθ0 l (hI0 o) hφb
  have cP : ∀ o, ContDiff ℝ (⊤ : ℕ∞) (P o) := fun o => contDiff_fieldOf (cT o 0) (cT o 1)
  have hsum : F = fun y => ∑ o ∈ Finset.insertNone (Finset.range (n + 1)), P o y := by
    have e (l : Fin 2) (y : Plane) : pd l k y =
        ∑ o ∈ Finset.insertNone (Finset.range (n + 1)), tconv σ⁻¹ l (I o) φ y := by
      rw [Finset.sum_insertNone, hk, ← tconv_Ioi hθ0 l hφb, tconv_split hθ0 l hφb n]
      rfl
    funext y
    ext i
    fin_cases i
    · simpa [hFdef, hP, fieldOf] using e 0 y
    · simpa [hFdef, hP, fieldOf] using e 1 y
  have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have two {o : Option ℕ} {j : ℕ} {M : ℝ} (hM : ∀ l, ∀ i ≤ 10, ∀ y,
      ‖iteratedFDeriv ℝ i (tconv σ⁻¹ l (I o) φ) y‖ ≤
        M * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) :
      ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i (P o) y‖ ≤
        2 * M * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := fun i hi y =>
    (norm_iteratedFDeriv_fieldOf_le (cT o 0) (cT o 1) i y).trans
      (by linarith [hM 0 i hi y, hM 1 i hi y])
  have p0 := two (o := none) (j := n) fun l i hi y => hm σ⁻¹ l τ x φ hθ hτ h n hn1 hn2 i hi y
  have p1 : ∀ j ≤ n, ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i (P (some j)) y‖ ≤
      2 * (Cs * τ ^ 2 * 2 ^ j) * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) :=
    fun j hj => two (o := some j) fun l i hi y => hs σ⁻¹ l τ x φ hθ hτ h j (by
      calc (2 : ℝ) ^ j * τ ≤ 2 ^ n * (1 / 2 : ℝ) ^ n := by gcongr; norm_num
        _ = 1 := h2n) i hi y
  have int : ∀ o ∈ Finset.insertNone (Finset.range (n + 1)), Integrable (pint H q (P o)) := by
    rintro (_ | j) ho
    · exact integrable_pint_kernel mH mq hb' x (cP none) p0
    · exact integrable_pint_kernel mH mq hb' x (cP (some j)) (p1 j (by
        have := Finset.mem_range.1 (Finset.some_mem_insertNone.1 ho); omega))
  have hpair : pairing H q F = pairing H q (P none) +
      ∑ j ∈ Finset.range (n + 1), pairing H q (P (some j)) := by
    rw [← Finset.sum_insertNone fun o => pairing H q (P o)]
    simp only [pairing_eq]
    rw [← integral_finsetSum _ int]
    congr 1; funext y
    rw [← pint_sum H q _ fun o => (cP o).of_le (by exact_mod_cast le_top), hsum]
  -- the bounds
  set E := Real.exp (‖x‖ / 8) with hE
  have hA0 : ∀ j ≤ m, 0 ≤ A j := fun j hj => SeminormLE.nonneg (hA j hj)
  set Q := ∑ j ∈ Finset.range (m + 1), 2 ^ j * A j with hQ
  have hmono : ∑ j ∈ Finset.range (n + 1), 2 ^ j * A j ≤ Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j hj _ =>
      mul_nonneg (by positivity) (hA0 j (by have := Finset.mem_range.1 hj; omega))
  have hsingle : 2 ^ n * A n ≤ Q :=
    Finset.single_le_sum (f := fun j => 2 ^ j * A j) (fun j hj =>
      mul_nonneg (by positivity) (hA0 j (by have := Finset.mem_range.1 hj; omega)))
      (Finset.mem_range.2 (by omega))
  have b0 : |pairing H q (P none)| ≤ 2 * C₂ * (4 * Cm) * τ ^ 2 * E * Q := by
    refine (slice_bound_mul hB' mH mq hb' (hA n hnm) (by positivity) x (cP none) p0).trans ?_
    have hT : (1 / 2 : ℝ) ^ n ≤ 4 * τ ^ 2 * 2 ^ n := by
      have h5 : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (2 * τ) ^ 2 := by gcongr
      calc (1 / 2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 * 2 ^ n := by
            rw [sq, mul_assoc, mul_comm (_ ^ n) (2 ^ n), h2n, mul_one]
        _ ≤ (2 * τ) ^ 2 * 2 ^ n := by gcongr
        _ = _ := by ring
    have := hA0 n hnm
    calc _ ≤ C₂ * (2 * (Cm * (4 * τ ^ 2 * 2 ^ n))) * A n * E := by gcongr
      _ = 2 * C₂ * (4 * Cm) * τ ^ 2 * E * (2 ^ n * A n) := by ring
      _ ≤ _ := by gcongr
  have b1 : |∑ j ∈ Finset.range (n + 1), pairing H q (P (some j))| ≤
      2 * C₂ * Cs * τ ^ 2 * E * Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range (n + 1), 2 * C₂ * Cs * τ ^ 2 * E * (2 ^ j * A j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
          exact (slice_bound_mul hB' mH mq hb' (hA j (hjn.trans hnm)) (by positivity) x
            (cP (some j)) (p1 j hjn)).trans_eq (by ring)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have h6 : |pairing H q F| ≤ 2 * C₂ * (4 * Cm + Cs) * τ ^ 2 * E * Q := by
    rw [hpair]
    exact (abs_add_le _ _).trans ((add_le_add b0 b1).trans_eq (by ring))
  rw [ident, abs_neg, abs_mul, abs_of_pos hσ0] at h6
  have h7 := abs_nonneg (∫ y, (rescale 0 r (density η b r) y - 1) * φ y)
  have h8 : 1 / 2 * |∫ y, (rescale 0 r (density η b r) y - 1) * φ y| ≤
      2 * C₂ * (4 * Cm + Cs) * τ ^ 2 * E * Q :=
    (mul_le_mul_of_nonneg_right hσ.1 h7).trans h6
  linarith

end PlanarDrift
