module

public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.FreeSum.Main
public import PlanarDrift.Proofs.Flow.FreeTaylor.Second
public import PlanarDrift.Statements.Flow.ThreeShort

/-! Proof of `Flow.FreeTaylor.Stmt` (§7.6): the sums of the free bond over all positions are affine
functions of `θ = K⁻²` up to `θ²`.

The formulas of `Proofs/Flow/FreeSum/Sums.lean` express `∑ R x u` and `∑ x_i R x u` by the periodic
functions of `u`, `x_i u` and `ω p_i`, for which `exists_second_taylor` gives the expansions. The
families of operators are indexed by a length together with a free bond, so the coefficients do not
depend on them. For the first moments we compose with the projection on the odd sources and with the
subtraction of the mean. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

namespace FreeTaylor

open FreeSum FlowBonds

/-- A length together with its free bond. -/
@[expose] def Bonded (σ : ℝ) (ℓ : ℕ) : Type :=
  {k : Ici (1 : ℝ) × ((Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) // IsFreeBond σ k.1 ℓ k.2}

theorem isSummableBond_of_free (hF : Flow.FreeBond.Stmt) {σ K : ℝ} {ℓ : ℕ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K)
    (hℓ : 3 ≤ ℓ) (hR : IsFreeBond σ K ℓ R) : IsSummableBond R := by
  obtain ⟨C, hC⟩ := hF
  have h1 := ((hC σ K ℓ hσ hK hℓ).2 R hR).1.norm_le
  have hM : (1 : ℝ) ≤ K + ℓ := le_add_of_le_of_nonneg hK (Nat.cast_nonneg ℓ)
  have hD : 0 ≤ C * (ℓ : ℝ) ^ C * (1 + Real.log K) := by
    have := Real.log_nonneg hK; positivity
  exact isSummableBond_of_isBond hM fun x => (h1 x).trans (mul_le_mul_of_nonneg_left
    (weight_mono le_rfl (by norm_num) (by norm_num) (zero_lt_one.trans_le hM) le_rfl x) hD)

/-- The sum of the periodic parts in `first_formula`. -/
theorem isTaylor_three {κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : κ → ℝ} {B B' : E →L[ℝ] F} {q m σ : ℝ}
    (hB : ‖B‖ ≤ q) (hB' : ‖B'‖ ≤ q) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) {X Y Z : κ → E}
    (hX : IsTaylor θ m X) (hY : IsTaylor θ m Y) (hZ : IsTaylor θ m Z) :
    IsTaylor θ (6 * (q * m)) fun k => B (X k) - (2 * σ) • B (Y k) - B' (Z k) := by
  have h1 := (hY.map B hB).smul (c := 2 * σ) (q := 4)
    (by rw [abs_of_nonneg] <;> linarith [hσ.1, hσ.2])
  exact (((hX.map B hB).sub h1).sub (hZ.map B' hB')).mono (by linarith)

end FreeTaylor

open FreeTaylor FreeSum FlowBonds

theorem Flow.FreeTaylor.proof_of (hB : Flow.SpaceBasic.Stmt) (hM : Flow.SpaceMaps.Stmt)
    (hF : Flow.FreeBond.Stmt) : Flow.FreeTaylor.Stmt := by
  obtain ⟨Ca, hCa⟩ := exists_box hM
  obtain ⟨Cb, hCb⟩ := exists_extension hM
  obtain ⟨ω, hω⟩ := exists_isWindow
  obtain ⟨b, hb⟩ := hω.test.contDiff.continuous.bounded_above_of_compact_support hω.test.compact
  obtain ⟨Cx, hCx, hT⟩ := exists_second_taylor hω hb
  obtain ⟨I, hI, hI9⟩ := exists_integralCLM
  set o := ‖LocalSpace.one 3‖ with ho
  have o0 : 0 ≤ o := norm_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + o) * (1 + 54 * Cx) + 9 * o)
  set C := Ca + Cb + 2 with hC
  refine ⟨N * C ^ 3 + 3 * C, fun σ ℓ hσ hℓ => ?_⟩
  have σ0 : 0 < σ := by linarith [hσ.1]
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  set q := (C : ℝ) * (ℓ : ℝ) ^ C with hq
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have q2 : (ℓ : ℝ) ^ 2 ≤ q := (pow_le_pow_right₀ l1 (by omega)).trans
    (le_mul_of_one_le_left (by positivity) hC1)
  have q1 : 1 ≤ q := (one_le_pow₀ l1).trans q2
  have q0 : 0 ≤ q := by linarith
  have mono : ∀ c : ℕ, c ≤ C → (c : ℝ) * (ℓ : ℝ) ^ c ≤ q := fun c hc =>
    mul_le_mul (Nat.cast_le.2 hc) (pow_le_pow_right₀ l1 hc) (pow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _)
  have fin : ∀ t : ℝ, t ≤ N →
      t * q ^ 3 ≤ ((N * C ^ 3 + 3 * C : ℕ) : ℝ) * (ℓ : ℝ) ^ (N * C ^ 3 + 3 * C) := by
    intro t ht
    have hc : (N * C ^ 3 : ℝ) ≤ ((N * C ^ 3 + 3 * C : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    calc _ ≤ N * q ^ 3 := mul_le_mul_of_nonneg_right ht (pow_nonneg q0 3)
      _ = (N * C ^ 3 : ℝ) * (ℓ : ℝ) ^ (3 * C) := by rw [hq]; ring
      _ ≤ _ := mul_le_mul hc (pow_le_pow_right₀ l1 (Nat.le_add_left _ _))
        (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  set G := ((N * C ^ 3 + 3 * C : ℕ) : ℝ) * (ℓ : ℝ) ^ (N * C ^ 3 + 3 * C) with hG
  have G0 : 0 ≤ G := by positivity
  obtain ⟨A, A₁, hA, hA₁, hAb⟩ := hCa ℓ hℓ
  obtain ⟨B, B₁, hBn, hB₁, hE⟩ := hCb ℓ hℓ
  replace hA := hA.trans (mono Ca (by omega))
  replace hA₁ := fun i => (hA₁ i).trans (mono Ca (by omega))
  replace hBn := hBn.trans (mono Cb (by omega))
  replace hB₁ := fun i => (hB₁ i).trans (mono Cb (by omega))
  have one_le : ‖LocalSpace.one (ℓ : ℝ)‖ ≤ q * o := by
    have e : B (LocalSpace.one 3) = LocalSpace.one ℓ := by
      refine data_ext hB hℓ ?_
      filter_upwards [hE (LocalSpace.one 3) (fun _ => 1) (fun _ _ => rfl) (fn_one 3),
        fn_one (ℓ : ℝ)] with y q1 q2 hy
      rw [(q1 hy).1, q2 hy]
    rw [← e]; exact apply_le hBn le_rfl
  -- the parameter
  set θ : Bonded σ ℓ → ℝ := fun k => th k.1.1 with hθ
  have hθm : ∀ k, θ k ∈ Icc (0 : ℝ) 1 := fun k => th_mem' _
  have hθs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k, θ k = s := fun s hs => by
    obtain ⟨K, hK⟩ := th_surj s hs
    obtain ⟨C', hC'⟩ := hF
    obtain ⟨R, hR⟩ := (hC' σ K ℓ hσ K.2 hℓ).1
    exact ⟨⟨(K, R), hR⟩, hK⟩
  have hsum : ∀ k : Bonded σ ℓ, IsSummableBond k.1.2 := fun k =>
    isSummableBond_of_free hF hσ k.1.1.2 hℓ k.2
  have K0 : ∀ k : Bonded σ ℓ, (0 : ℝ) < k.1.1 := fun k => zero_lt_one.trans_le k.1.1.2
  -- (i) the sums
  have T1 : IsTaylor θ G fun k => freeError (k.1.1 : ℝ) I (sumBond k.1.2) := by
    refine isTaylor_operator hθs G0 fun u => ?_
    have n0 := norm_nonneg u
    obtain ⟨X, _, _, hX, hXt, -⟩ := hT σ u.fn hσ (FreeSum.isLocalFun_source u)
    have b : Cx * nrm u.fn ≤ 3 * Cx * ‖u‖ :=
      (mul_le_mul_of_nonneg_left (nrm_source_le u) hCx).trans_eq (by ring)
    have t1 := (((hXt.mono b).reindex fun k : Bonded σ ℓ => k.1.1).map B hBn).gamma_smul hθm
    have t2 : ‖A u‖ ≤ q * ‖u‖ := apply_le hA le_rfl
    have t3 : ‖u.integral • LocalSpace.one ℓ‖ ≤ 9 * ‖u‖ * (q * o) := by
      rw [norm_smul, ← hI]
      exact mul_le_mul (apply_le hI9 le_rfl) one_le (norm_nonneg _) (by positivity)
    refine (((IsTaylor.const θ t2).add t1).sub (.const θ t3)).mono ?_ |>.congr fun k => ?_
    · calc _ = (1 + 9 * Cx + 9 * o) * q * ‖u‖ := by ring
        _ ≤ (1 + 9 * Cx + 9 * o) * q ^ 3 * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ q1 three_ne_zero)
            (by positivity)) n0
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (fin _ (by linarith only [hN, hCx, o0, mul_nonneg o0 hCx])) n0
    · rw [freeError_apply, hI, ← ((hsum k).hasSum u).tsum_eq]
      exact sum_formula hB hℓ σ0 (K0 k) k.2 hAb hE u ((hsum k).hasSum u).summable
        (hX k.1.1).2.1
  -- the odd part of a source, and a datum minus its mean
  obtain ⟨s, ρ, hr⟩ := exists_reflection hM hℓ
  obtain ⟨m, hm, hmn⟩ := exists_meanCLM (l := (ℓ : ℝ)) (Nat.cast_nonneg _)
  set Q : LocalSpace ℓ →L[ℝ] LocalSpace ℓ :=
    ContinuousLinearMap.id ℝ _ - m.smulRight (LocalSpace.one ℓ) with hQ
  have Qa : ∀ w, Q w = w - m w • LocalSpace.one ℓ := fun w => by simp [hQ]
  have Q1 : ∀ c : ℝ, Q (c • LocalSpace.one ℓ) = 0 := fun c => by
    rw [Qa, map_smul, hm, mean_one hℓ]; simp
  have Qn : ‖Q‖ ≤ (1 + o) * q ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [Qa]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖m w • LocalSpace.one (ℓ : ℝ)‖ ≤ (ℓ : ℝ) ^ 2 * ‖w‖ * (q * o) := by
      rw [norm_smul]
      exact mul_le_mul (apply_le hmn le_rfl) one_le (norm_nonneg _) (by positivity)
    have h2 : (ℓ : ℝ) ^ 2 * ‖w‖ * (q * o) ≤ q * ‖w‖ * (q * o) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q2 (norm_nonneg w))
        (mul_nonneg q0 o0)
    have h3 : ‖w‖ ≤ q ^ 2 * ‖w‖ := le_mul_of_one_le_left (norm_nonneg w) (one_le_pow₀ q1)
    linarith only [h1, h2, h3]
  set Po : SourceSpace →L[ℝ] SourceSpace :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - ρ) with hPo
  have Pa : ∀ u, Po u = (1 / 2 : ℝ) • (u - ρ u) := fun u => rfl
  have Pn : ∀ u, ‖Po u‖ ≤ ‖u‖ := fun u => by
    rw [Pa, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le u (ρ u), hr.norm_ρ u]
  have Podd : ∀ u, (Po u).IsOdd := fun u => by
    rw [hr.isOdd_iff hB, Pa, map_smul, map_sub, hr.ρ_ρ hB]; module
  -- (ii) the first moments
  have T2 : ∀ i, IsTaylor θ G fun k => Q.comp ((firstBond k.1.2 i).comp Po) := fun i => by
    refine isTaylor_operator hθs G0 fun u => ?_
    have n0 := norm_nonneg u
    set v := Po u with hv
    have hvn := Pn u
    have hv0 : v.integral = 0 := by
      have h1 := hr.integral_ρ v
      rw [(hr.isOdd_iff hB v).1 (Podd u), ← hI, map_neg, hI] at h1
      linarith
    obtain ⟨X, Y, p, hX, hXt, hYt⟩ := hT σ v.fn hσ (FreeSum.isLocalFun_source v)
    obtain ⟨X₁, _, _, hX₁, hX₁t, -⟩ := hT σ _ hσ (isLocalFun_coord v i)
    have h3 : Cx * (3 * ‖v‖) ≤ 3 * Cx * ‖u‖ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn zero_le_three) hCx).trans_eq
        (by ring)
    have b1 : Cx * nrm v.fn ≤ 3 * Cx * ‖u‖ :=
      (mul_le_mul_of_nonneg_left (nrm_source_le v) hCx).trans h3
    have b2 : Cx * nrm (fun x => x i * v.fn x) ≤ 3 * Cx * ‖u‖ :=
      (mul_le_mul_of_nonneg_left (nrm_coord_le v i) hCx).trans h3
    have t1 := ((isTaylor_three hBn (hB₁ i) hσ (hX₁t.mono b2) ((hYt i).mono b1)
      (hXt.mono b1)).reindex fun k : Bonded σ ℓ => k.1.1).gamma_smul hθm
    have t2 : ‖A₁ i v‖ ≤ q * ‖u‖ := apply_le (hA₁ i) hvn
    refine (((IsTaylor.const θ t2).add t1).map Q Qn).mono ?_ |>.congr fun k => ?_
    · calc _ = ((1 + o) * (1 + 54 * Cx)) * q ^ 3 * ‖u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (fin _ (by linarith)) n0
    · have hs := (hsum k).hasSum_first i v
      obtain ⟨c, hc⟩ := first_formula hB hℓ σ0 (K0 k) k.2 hAb hE v hv0 i hs.summable
        (hX k.1.1).1 hω (window_mul hω hb (hX k.1.1).1.gradMemLp i).1.integrable
        (hX k.1.1).2.1 (hX₁ k.1.1).2.1 ((hX k.1.1).2.2 i)
      rw [hs.tsum_eq] at hc
      change Q (firstBond k.1.2 i v) = _
      rw [hc, map_add, Q1, add_zero]
      rfl
  obtain ⟨S₀, S₁, hS₀, hS₁, hS⟩ := T1
  choose O₀ O₁ hO₀ hO₁ hO using T2
  refine ⟨S₀, S₁, O₀, O₁, ⟨hS₀, hS₁, fun i => ⟨hO₀ i, hO₁ i⟩⟩, fun K R hK hR u => ?_⟩
  set k : Bonded σ ℓ := ⟨(⟨K, hK⟩, R), hR⟩ with hk
  have ek : θ k ^ 2 = (K ^ 4)⁻¹ := by
    change ((K ^ 2)⁻¹) ^ 2 = _
    rw [inv_pow, ← pow_mul]
  refine ⟨?_, fun hodd i => ?_⟩
  · have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hS k) u
    rw [ek] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [((hsum k).hasSum u).tsum_eq, ← hI, ← freeError_apply]
    rfl
  · have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hO i k) u
    rw [ek] at h1
    have hu : Po u = u := by
      rw [Pa, (hr.isOdd_iff hB u).1 hodd]; module
    rw [((hsum k).hasSum_first i u).tsum_eq]
    refine le_trans ?_ h1
    have e : firstBond R i u - O₀ i u - (K ^ 2)⁻¹ • O₁ i u =
        (Q (firstBond R i (Po u)) - O₀ i u - (K ^ 2)⁻¹ • O₁ i u) +
          m (firstBond R i u) • LocalSpace.one ℓ := by rw [hu, Qa]; abel
    change (firstBond R i u - O₀ i u - (K ^ 2)⁻¹ • O₁ i u).osc ≤ _
    rw [e, osc_add_const]
    exact osc_le_norm _

/-- §7.6, for the free bond. -/
theorem Flow.FreeTaylor.proof : Flow.FreeTaylor.Stmt :=
  Flow.FreeTaylor.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
    (Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof)

end PlanarDrift
