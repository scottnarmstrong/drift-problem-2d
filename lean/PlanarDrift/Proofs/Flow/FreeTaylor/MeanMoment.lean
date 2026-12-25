module

public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.FreeTaylor.Main

/-! Proof of `Flow.MeanMoment.Stmt` (§7.6): the contribution of the mean correction `T` is an
affine function of `θ = K⁻²` up to `Λ ε² θ²`.

Let `E` be the bounded part of `∑ R x`, and `N` the first moments of `T R` on the odd sources; they
have expansions by `Flow.FreeTaylor.Stmt`. As `T` vanishes on constants, `v = T ∑ R̄ x u` solves
`v = T E u + γ T E v`, and `w = T ∑ x_i R̄ x u` solves `w = N u + γ N v + γ T E w`. So `v` and `w`
have expansions, and the functionals `Ψ`, `Ψ_i` are given by `FlowBonds.functional_eq`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

namespace FreeTaylor

open FlowBonds

section calculus

variable {κ E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {θ : κ → ℝ} {M : ℝ}

/-- The values of a family of operators at one vector. -/
theorem IsTaylor.eval {L : κ → E →L[ℝ] V} (h : IsTaylor θ M L) {u : E} {m : ℝ} (hu : ‖u‖ ≤ m) :
    IsTaylor θ (M * m) fun k => L k u := by
  have hM := h.nonneg
  obtain ⟨A, B, hA, hB, hL⟩ := h
  refine ⟨A u, B u, (A.le_of_opNorm_le hA u).trans (by gcongr),
    (B.le_of_opNorm_le hB u).trans (by gcongr), fun k => ?_⟩
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hL k) u).trans ?_
  calc _ ≤ M * θ k ^ 2 * m := by gcongr
    _ = _ := by ring

/-- An expansion of a family of operators from the bounds of the remainders. -/
theorem isTaylor_of_bound {L : κ → E →L[ℝ] V} (A B : E →L[ℝ] V) (hM : 0 ≤ M)
    (hA : ∀ u, ‖A u‖ ≤ M * ‖u‖) (hB : ∀ u, ‖B u‖ ≤ M * ‖u‖)
    (hL : ∀ k u, ‖L k u - A u - θ k • B u‖ ≤ M * θ k ^ 2 * ‖u‖) : IsTaylor θ M L :=
  ⟨A, B, A.opNorm_le_bound hM hA, B.opNorm_le_bound hM hB, fun k =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hL k)⟩

end calculus

/-- The data at one length: the relations of `SumPair` in terms of the expanded operators. -/
theorem moment_equations {ℓ : ℕ} {K F γ a : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} {J : Fin 2 → SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ}
    {S Sm : SourceSpace →L[ℝ] LocalSpace ℓ} {Z Zm : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hf : SumFrame a T s ρ I J m) (h : SumPair K F γ T s ρ I m S Sm Z Zm) :
    (∀ u, T (Sm u) = T (freeError K I S u) + γ • T (freeError K I S (T (Sm u)))) ∧
    ∀ i u, T (Zm i u) = T (Z i u) + γ • T (Z i (T (Sm u))) +
      γ • T (freeError K I S (T (Zm i u))) := by
  constructor
  · intro u
    have e := congrArg T (h.bounded_eq hf u)
    rwa [map_add, map_smul, ← SumPair.T_bounded hf] at e
  · intro i u
    have e := congrArg T (h.eq_Z i u)
    rw [map_add, map_smul, map_add, S_eq (K := K) (I := I) (S := S) (T (Zm i u)),
      hf.T_add_const, smul_add, ← add_assoc] at e
    exact e

end FreeTaylor

open FreeTaylor FlowBonds

theorem Flow.MeanMoment.proof_of (hB : Flow.SpaceBasic.Stmt) (hM : Flow.SpaceMaps.Stmt)
    (hF : Flow.FreeBond.Stmt) (hFS : Flow.FreeSum.Stmt) (hFT : Flow.FreeTaylor.Stmt) :
    Flow.MeanMoment.Stmt := by
  obtain ⟨Ds, hDs⟩ := hFS
  obtain ⟨Dt, hDt⟩ := hFT
  obtain ⟨n₀, C₀, hS⟩ := exists_small hF
  intro L
  set D := Ds + Dt + 1 with hD
  obtain ⟨C, g₀, Z, hg₀, hZ⟩ := hS L (D + 6804) (D + 5)
  refine ⟨C, g₀, hg₀, fun g σ A ℓ T hg hT => ?_⟩
  let κ : Type := {k : Ici (1 : ℝ) × ((Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) //
    IsRange L g σ k.1 ℓ A ∧ IsFreeBond σ k.1 ℓ k.2}
  let θ : κ → ℝ := fun k => th k.1.1
  suffices H : Nonempty κ → ∃ c₀ c₁ : ℝ, ∀ k : κ,
      |meanMoment (k.1.1 : ℝ) k.1.2 T - c₀ - c₁ * θ k| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 * θ k ^ 2 by
    by_cases hκ : Nonempty κ
    · obtain ⟨c₀, c₁, hc⟩ := H hκ
      refine ⟨c₀, c₁, fun K R hK hR => ?_⟩
      have h1 := hc ⟨(⟨K, hK.length_mem.1⟩, R), hK, hR⟩
      have e : ((K ^ 2)⁻¹) ^ 2 = (K ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
      rw [← e]
      exact h1
    · exact ⟨0, 0, fun K R hK hR => (hκ ⟨⟨(⟨K, hK.length_mem.1⟩, R), hK, hR⟩⟩).elim⟩
  rintro ⟨k₀⟩
  have hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1 := fun k => th_mem' _
  have hr₀ := k₀.2.1
  obtain ⟨dZ, -, hΛ, hsm, -⟩ := hZ g σ _ A ℓ hg hr₀
  have hσ := hr₀.sigma_mem
  have hℓ := hr₀.three_le
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hA := hr₀.size_nonneg
  have hε : 0 < g ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hr₀.g_mem.1 _
  set ε := g ^ (49 / 100 : ℝ) with hεdef
  -- the constants
  have hZ2 := dZ.two_le
  have hZ1 : 1 ≤ Z g := by linarith only [hZ2]
  have hZc : 6804 ≤ Z g := by
    have := dZ.const_le
    push_cast at this
    linarith only [this, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hZ0 : 0 ≤ Z g := by linarith only [hZ1]
  set F := Z g ^ D with hFdef
  have hF1 : 1 ≤ F := one_le_pow₀ hZ1
  have hF0 : 0 ≤ F := by linarith only [hF1]
  have hDs' : Ds * (ℓ : ℝ) ^ Ds ≤ F :=
    (dZ.const_mul_le (by omega)).trans (pow_le_pow_right₀ hZ1 (by omega))
  have hDt' : Dt * (ℓ : ℝ) ^ Dt ≤ F :=
    (dZ.const_mul_le (by omega)).trans (pow_le_pow_right₀ hZ1 (by omega))
  have hsm' : Z g ^ (D + 5) * ε ≤ 1 := by
    refine le_trans ?_ hsm
    have : ε ≤ ε * k₀.1.1 := le_mul_of_one_le_right hε.le k₀.1.1.2
    gcongr
  have hAF : 24 * (A * F) ≤ 1 := by
    calc _ ≤ Z g * (Z g * ε * F) :=
          mul_le_mul (by linarith only [hZc]) (mul_le_mul_of_nonneg_right dZ.size_le hF0)
            (mul_nonneg hA hF0) hZ0
      _ = Z g ^ (D + 2) * ε := by rw [hFdef]; ring
      _ ≤ Z g ^ (D + 5) * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by omega)) hε.le
      _ ≤ 1 := hsm'
  have hAF0 : 0 ≤ A * F := mul_nonneg hA hF0
  set q := A * (3 * (ℓ : ℝ) ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hfin : 2268 * (A * F * q) ≤ logs C g * ε ^ 2 := by
    have hZε : 0 ≤ Z g * ε := mul_nonneg hZ0 hε.le
    have hℓ2 : (ℓ : ℝ) ^ 2 ≤ Z g ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) dZ.side_le 2
    calc _ = 6804 * (A * F * (A * (ℓ : ℝ) ^ 2)) := by rw [hq]; ring
      _ ≤ Z g * (Z g * ε * F * (Z g * ε * Z g ^ 2)) :=
        mul_le_mul hZc (mul_le_mul (mul_le_mul_of_nonneg_right dZ.size_le hF0)
          (mul_le_mul dZ.size_le hℓ2 (sq_nonneg _) hZε) (mul_nonneg hA (sq_nonneg _))
          (mul_nonneg hZε hF0)) (mul_nonneg hAF0 (mul_nonneg hA (sq_nonneg _))) hZ0
      _ = Z g ^ (D + 5) * ε ^ 2 := by rw [hFdef]; ring
      _ ≤ _ := by gcongr
  -- the frame
  obtain ⟨s, ρ, hr⟩ := exists_reflection hM hℓ
  have hTs := hr.T_s hB hT
  obtain ⟨I, hI, hI9⟩ := exists_integralCLM
  choose J hJ hJ9 using exists_sourceMomentCLM
  have hℓ0 : (0 : ℝ) < ℓ := by linarith only [hℓ']
  obtain ⟨m, hm, -⟩ := exists_meanCLM (l := (ℓ : ℝ)) hℓ0.le
  choose n hn _ using fun i => exists_momentCLM (l := (ℓ : ℝ)) hℓ0.le i
  have hf : SumFrame A T s ρ I J m :=
    { a_nonneg := hA
      T_le := fun w => (norm_apply_le_osc T hT.one w).trans
        (mul_le_mul_of_nonneg_right hT.norm_le (osc_nonneg w))
      T_one := hT.one
      T_s := hTs
      s_one := hr.s_one hB hℓ
      norm_ρ := hr.norm_ρ
      ρ_ρ := hr.ρ_ρ hB
      I_ρ := fun u => by rw [hI, hI, hr.integral_ρ]
      I_le := abs_apply_le hI9
      J_le := fun i => abs_apply_le (hJ9 i)
      m_one := by rw [hm, mean_one hℓ] }
  -- the relations at every length
  let Rm : κ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ := fun k =>
    meanBond (1 - ((k.1.1 : ℝ) ^ 2)⁻¹) k.1.2 T
  have rel : ∀ k : κ, SumPair (k.1.1 : ℝ) F (1 - θ k) T s ρ I m (sumBond k.1.2) (sumBond (Rm k))
      (firstBond k.1.2) (firstBond (Rm k)) ∧
      (∀ u, meanFunctional (k.1.1 : ℝ) (Rm k) u = I u + (1 - θ k) * I (T (sumBond (Rm k) u))) ∧
      ∀ i u, momentFunctional (k.1.1 : ℝ) (Rm k) i u = u.moment i + (1 - θ k) *
        (J i (T (sumBond (Rm k) u)) + I (T (firstBond (Rm k) i u))) := fun k => by
    obtain ⟨hrk, hR⟩ := k.2
    have hK : (1 : ℝ) ≤ k.1.1 := k.1.1.2
    have hSm := (hZ g σ _ A ℓ hg hrk).2.2.2.2 k.1.2 T hR hT
    have c1 := fun u => hDs σ k.1.1 k.1.1 ℓ k.1.2 k.1.2 hσ hK le_rfl (by linarith only [hK])
      hℓ hR hR u
    have up : ∀ u : SourceSpace, Ds * (ℓ : ℝ) ^ Ds * ‖u‖ ≤ F * ‖u‖ := fun u =>
      mul_le_mul_of_nonneg_right hDs' (norm_nonneg u)
    have hp := sumPair_of hℓ hK hF1 hr hTs hI hm hSm hR
      (fun u => (c1 u).1.2.1.trans (up u)) (fun u hu i => ((c1 u).2.1 hu i).2.1.trans (up u))
      fun u => (c1 u).2.2.1
    obtain ⟨e1, e2⟩ := functional_eq hK hJ hm hn hSm hp fun i u => (c1 u).2.2.2 i
    exact ⟨hp, fun u => (e1 u).trans (psi_apply u), e2⟩
  have hsum : ∀ k : κ, IsSummableBond k.1.2 := fun k =>
    isSummableBond_of_free hF hσ k.1.1.2 hℓ k.2.2
  -- the expansions of the operators
  obtain ⟨S₀, S₁, O₀, O₁, ⟨hS₀, hS₁, hO⟩, hexp⟩ := hDt σ ℓ hσ hℓ
  have eθ : ∀ k, (((k.1.1 : ℝ)) ^ 4)⁻¹ = θ k ^ 2 := fun k => by
    change _ = (((k.1.1 : ℝ) ^ 2)⁻¹) ^ 2
    rw [inv_pow, ← pow_mul]
  let E : κ → SourceSpace →L[ℝ] SourceSpace := fun k =>
    T.comp (freeError (k.1.1 : ℝ) I (sumBond k.1.2))
  have TE : IsTaylor θ (A * F) E := by
    refine isTaylor_of_bound (T.comp S₀) (T.comp S₁) hAF0 (fun u => ?_) (fun u => ?_)
      fun k u => ?_
    · rw [mul_assoc]
      exact T.le_of_opNorm_le_of_le hT.norm_le (S₀.le_of_opNorm_le (hS₀.trans hDt') u)
    · rw [mul_assoc]
      exact T.le_of_opNorm_le_of_le hT.norm_le (S₁.le_of_opNorm_le (hS₁.trans hDt') u)
    · have h1 := ((hexp k.1.1 k.1.2 k.1.1.2 k.2.2 u).1).trans (c := F * θ k ^ 2 * ‖u‖)
        (by
          rw [eθ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDt' (sq_nonneg _))
            (norm_nonneg _))
      rw [((hsum k).hasSum u).tsum_eq, ← hI, ← freeError_apply] at h1
      have e : E k u - (T.comp S₀) u - θ k • (T.comp S₁) u =
          T (freeError (k.1.1 : ℝ) I (sumBond k.1.2) u - S₀ u - ((k.1.1 : ℝ) ^ 2)⁻¹ • S₁ u) := by
        rw [T.map_sub, T.map_sub, T.map_smul]; rfl
      rw [e]
      exact (T.le_of_opNorm_le_of_le hT.norm_le h1).trans_eq (by ring)
  let Lo : κ → SourceSpace →L[ℝ] SourceSpace := fun k => (1 - θ k) • E k
  have TL : IsTaylor θ (3 * (A * F)) Lo := TE.gamma_smul hθ
  have hq8 : 3 * (A * F) ≤ 1 / 8 := by linarith only [hAF]
  -- the projection on the odd sources
  let Po : SourceSpace →L[ℝ] SourceSpace := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - ρ)
  have Pa : ∀ u, Po u = (1 / 2 : ℝ) • (u - ρ u) := fun u => rfl
  have Pn : ∀ u, ‖Po u‖ ≤ ‖u‖ := fun u => by
    rw [Pa, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_sub_le u (ρ u), hr.norm_ρ u]
  have Podd : ∀ u, (Po u).IsOdd := fun u => by
    rw [hr.isOdd_iff hB, Pa, map_smul, map_sub, hr.ρ_ρ hB]; module
  have Pid : ∀ u, ρ u = -u → Po u = u := fun u hu => by rw [Pa, hu]; module
  let N : Fin 2 → κ → SourceSpace →L[ℝ] SourceSpace := fun i k =>
    T.comp ((firstBond k.1.2 i).comp Po)
  have TN : ∀ i, IsTaylor θ (A * F) (N i) := fun i => by
    have b1 : ∀ O : SourceSpace →L[ℝ] LocalSpace ℓ, ‖O‖ ≤ Dt * (ℓ : ℝ) ^ Dt → ∀ u,
        ‖(T.comp (O.comp Po)) u‖ ≤ A * F * ‖u‖ := fun O hO u => by
      rw [mul_assoc]
      exact T.le_of_opNorm_le_of_le hT.norm_le
        (O.le_of_opNorm_le_of_le (hO.trans hDt') (Pn u))
    refine isTaylor_of_bound (T.comp ((O₀ i).comp Po)) (T.comp ((O₁ i).comp Po)) hAF0
      (b1 _ (hO i).1) (b1 _ (hO i).2) fun k u => ?_
    have h1 := ((hexp k.1.1 k.1.2 k.1.1.2 k.2.2 (Po u)).2 (Podd u) i).trans
      (c := F * θ k ^ 2 * ‖u‖) (by
        rw [eθ]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hDt' (sq_nonneg _)) (Pn u) (norm_nonneg _)
          (mul_nonneg hF0 (sq_nonneg _)))
    rw [((hsum k).hasSum_first i (Po u)).tsum_eq] at h1
    have e : N i k u - (T.comp ((O₀ i).comp Po)) u - θ k • (T.comp ((O₁ i).comp Po)) u =
        T (firstBond k.1.2 i (Po u) - O₀ i (Po u) - ((k.1.1 : ℝ) ^ 2)⁻¹ • O₁ i (Po u)) := by
      rw [T.map_sub, T.map_sub, T.map_smul]; rfl
    rw [e]
    exact (hf.T_le _).trans ((mul_le_mul_of_nonneg_left h1 hA).trans_eq (by ring))
  -- the sources `T x_i` and `T |x|²`
  have hTq : ∀ w : LocalSpace ℓ, ‖w‖ ≤ 3 * (ℓ : ℝ) ^ 2 → ‖T w‖ ≤ q := fun w hw =>
    (hf.T_norm_le w).trans (mul_le_mul_of_nonneg_left hw hA)
  have hv : ∀ i, ‖T (LocalSpace.coord ℓ i)‖ ≤ q := fun i =>
    hTq _ ((FlowSeries.norm_coord_le hℓ0 i).trans
      (by linarith only [hℓ', le_self_pow₀ (by linarith only [hℓ'] : (1 : ℝ) ≤ ℓ) two_ne_zero]))
  have hw := hTq _ (FlowSeries.norm_sq_le hℓ0)
  have ho : ∀ i, ρ (T (LocalSpace.coord ℓ i)) = -T (LocalSpace.coord ℓ i) := fun i => by
    rw [← hTs, hr.s_coord hB hℓ, map_neg]
  set Q := A * F * q with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hAF0 hq0
  -- the solutions
  have TS : ∀ u : SourceSpace, ‖u‖ ≤ q → IsTaylor θ (4 * Q) fun k => T (sumBond (Rm k) u) :=
    fun u hu => TL.solve hθ hq8 (TE.eval hu) fun k => (moment_equations hf (rel k).1).1 u
  have TZ : ∀ i, IsTaylor θ (16 * Q) fun k =>
      T (firstBond (Rm k) i (T (LocalSpace.coord ℓ i))) := fun i => by
    have h1 := (((TN i).apply hθ (TS _ (hv i))).gamma_smul hθ)
    have h2 : IsTaylor θ (4 * Q) _ := (((TN i).eval (hv i)).add h1).mono (by
      have : A * F * Q ≤ 1 / 24 * Q :=
        mul_le_mul_of_nonneg_right (by linarith only [hAF]) hQ0
      linarith only [this, hQ0])
    refine (TL.solve hθ hq8 h2 fun k => ?_).mono (le_of_eq (by ring))
    have hp := (rel k).1
    have e := (moment_equations hf hp).2 i (T (LocalSpace.coord ℓ i))
    have e1 := Pid _ (ho i)
    have e2 := Pid _ (hp.T_Sm_odd hf (ho i))
    refine e.trans ?_
    congr 2
    · change _ = T (firstBond k.1.2 i (Po _))
      rw [e1]
    · change _ = (1 - θ k) • T (firstBond k.1.2 i (Po _))
      rw [e2]
  -- the functionals
  have t1 := (((TS _ hw).map I hI9).gamma_smul hθ)
  have t2 : ∀ i, IsTaylor θ (540 * Q) fun k => (1 - θ k) •
      (J i (T (sumBond (Rm k) (T (LocalSpace.coord ℓ i)))) +
        I (T (firstBond (Rm k) i (T (LocalSpace.coord ℓ i))))) := fun i =>
    ((((TS _ (hv i)).map (J i) (hJ9 i)).add ((TZ i).map I hI9)).gamma_smul hθ).mono
      (by linarith only [hQ0])
  have t3 := t1.sub (((t2 0).add (t2 1)).smul (c := 2) (q := 2) (by norm_num))
  obtain ⟨a, b, -, -, hab⟩ := t3
  refine ⟨I (T (LocalSpace.sq ℓ)) - 2 * ∑ i, (T (LocalSpace.coord ℓ i)).moment i + a, b,
    fun k => ?_⟩
  obtain ⟨-, e1, e2⟩ := rel k
  have e : meanMoment (k.1.1 : ℝ) k.1.2 T -
      (I (T (LocalSpace.sq ℓ)) - 2 * ∑ i, (T (LocalSpace.coord ℓ i)).moment i + a) - b * θ k =
      (1 - θ k) • I (T (sumBond (Rm k) (T (LocalSpace.sq ℓ)))) - (2 : ℝ) •
        ((1 - θ k) • (J 0 (T (sumBond (Rm k) (T (LocalSpace.coord ℓ 0)))) +
          I (T (firstBond (Rm k) 0 (T (LocalSpace.coord ℓ 0))))) +
        (1 - θ k) • (J 1 (T (sumBond (Rm k) (T (LocalSpace.coord ℓ 1)))) +
          I (T (firstBond (Rm k) 1 (T (LocalSpace.coord ℓ 1)))))) - a - θ k • b := by
    have e0 : meanMoment (k.1.1 : ℝ) k.1.2 T =
        meanFunctional (k.1.1 : ℝ) (Rm k) (T (LocalSpace.sq ℓ)) -
          2 * ∑ i, momentFunctional (k.1.1 : ℝ) (Rm k) i (T (LocalSpace.coord ℓ i)) := rfl
    rw [e0, e1, Fin.sum_univ_two, Fin.sum_univ_two, e2, e2]
    simp only [smul_eq_mul]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (hab k).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact le_trans (by linarith only [hQ0]) hfin

/-- §7.6, the contribution of the mean correction. -/
theorem Flow.MeanMoment.proof : Flow.MeanMoment.Stmt :=
  Flow.MeanMoment.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
    (Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof) Flow.FreeSum.proof
    Flow.FreeTaylor.proof

end PlanarDrift
