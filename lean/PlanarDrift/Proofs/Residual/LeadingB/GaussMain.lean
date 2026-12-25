module

public import PlanarDrift.Proofs.Residual.LeadingB.Tests
public import PlanarDrift.Proofs.Residual.LeadingB.Numbers
public import PlanarDrift.Proofs.Bg.Mean.TestExpansion

/-! Proof of Lemma 11.9, §11.4, from (11.12). -/

public section

open MeasureTheory Set

namespace PlanarDrift

namespace LeadingB

variable {S : Scales} {C D K : ℝ} {ω : Plane → ℝ} {e : (Fin 2 → ℤ) × Bool → Plane → ℝ}

/-- The bad event with the index `p`, §11.4. -/
@[expose] noncomputable def bad (S : Scales) (ω : Plane → ℝ) (D : ℝ)
    (e : (Fin 2 → ℤ) × Bool → Plane → ℝ) (K T : ℝ) (p : Ind) : Set Drift :=
  {b | S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ p.1 ∧
    K * (T + size p) * √S.g * (1 / 2 : ℝ) ^ p.1 < |S.leading ω b (tst (nrm D e p.2.2.1)
      ((1 / 2 : ℝ) ^ p.1) (((1 / 2 : ℝ) ^ p.1 / 4) • latticePoint p.2.1) p.2.2.2)|}

/-- Outside the bad events the seminorms are bounded. -/
lemma seminormLE_of_not_bad (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h)
    (hh1 : S.h ≤ 1) (E : Expansion D e) (hK : 0 ≤ K) {T : ℝ} (hT : 1 ≤ T) {b : Drift}
    (hb : ∀ p, b ∉ bad S ω D e K T p) (j : ℕ) (hj : S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j) :
    SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j)
      (16 * D ^ 2 * K * (∑' m : (Fin 2 → ℤ) × Bool, ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹) *
        (T + j) * √S.g * (1 / 2 : ℝ) ^ j) := by
  intro x φ hφ
  set t := (1 / 2 : ℝ) ^ j with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := exists_grid_point ht0 x
  set x' := (t / 4) • latticePoint k with hx'
  have hnx : ‖x'‖ = t / 4 * ‖latticePoint k‖ := by
    rw [hx', norm_smul, Real.norm_of_nonneg (by positivity)]
  set W₅ := ∑' m : (Fin 2 → ℤ) × Bool, ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹
  have hW₅ : 0 ≤ W₅ := tsum_nonneg fun _ => by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 := leading_test_le hω F hh hh1 E ht0 ht1 hk hφ b (L := K * √S.g * t)
    (Y := T + j + ‖x'‖) (by positivity) (by linarith [norm_nonneg x']) fun m i => by
      have h2 := hb (j, k, m, i)
      simp only [bad, mem_ofPred_eq, not_and, not_lt] at h2
      refine (h2 hj).trans_eq ?_
      simp only [size, hnx, ht]
      ring
  refine h1.trans ?_
  have h3 : ‖x'‖ ≤ ‖x‖ + 1 := by
    have h4 : ‖x'‖ ≤ ‖x‖ + ‖x - x'‖ := by
      calc ‖x'‖ = ‖x - (x - x')‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have h5 : T + j + ‖x'‖ ≤ (T + j) * (8 * Real.exp (‖x‖ / 8)) := by
    have h6 := Real.add_one_le_exp (‖x‖ / 8)
    have h7 : 1 + ‖x'‖ ≤ 8 * Real.exp (‖x‖ / 8) := by linarith
    calc _ ≤ (T + j) * (1 + ‖x'‖) := by nlinarith [norm_nonneg x']
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * (D ^ 2 * (K * √S.g * t) * ((T + j) * (8 * Real.exp (‖x‖ / 8))) * W₅) := by gcongr
    _ = _ := by ring

/-- The probability of the bad events, §11.4. -/
lemma measure_bad_le (E : Expansion D e) {Cb c : ℝ} (hCb : 0 < Cb)
    (hc : 0 < c) (hK : 1 ≤ K) (hcK : 4 ≤ c * K) (hg : 0 < S.g) (hg1 : S.g ≤ 1)
    (hB : ∀ (t : ℝ) (x : Plane) (φ : Plane → Plane), S.g ^ (1 / 40 : ℝ) ≤ t → t ≤ 1 →
        IsCkTest 4 t (Metric.ball x (2 * t)) 1 φ → ∀ l : ℝ, 1 ≤ l →
        S.μ {b | l * √S.g * t < |S.leading ω b φ|} ≤
          ENNReal.ofReal (Cb * Real.exp (-(c * min (l ^ 2) (S.g ^ (-(1 / 20) : ℝ) * l)))))
    {T : ℝ} (hT : 1 ≤ T) (p : Ind) :
    S.μ (bad S ω D e K T p) ≤ ENNReal.ofReal (|Cb| * (Real.exp (-(c * T ^ 2)) +
      Real.exp (-(c * K * S.g ^ (-(1 / 20) : ℝ)))) * Real.exp (-(4 * size p))) := by
  have hs := size_nonneg p
  have hw : 1 ≤ S.g ^ (-(1 / 20) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  by_cases hj : S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ p.1
  · have ht0 : (0 : ℝ) < (1 / 2) ^ p.1 := by positivity
    have h1 := hB _ _ _ hj (pow_le_one₀ (by norm_num) (by norm_num))
      (E.isCkTest p.2.2.1 ht0 (((1 / 2 : ℝ) ^ p.1 / 4) • latticePoint p.2.1) p.2.2.2)
      (K * (T + size p)) (by nlinarith)
    refine (measure_mono fun b hb => hb.2).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [abs_of_pos hCb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_split hc hK hcK hT hs hw) hCb.le
  · have : bad S ω D e K T p = ∅ := by
      exact eq_empty_of_forall_notMem fun b hb => hj hb.1
    rw [this, measure_empty]
    exact bot_le

end LeadingB

open LeadingB in
/-- Lemma 11.9, §11.4. -/
theorem Residual.Gauss.proof_of (hsp : Residual.SmallPower.Stmt) (hpar : Residual.Params.Stmt)
    (hF : Residual.LocalField.Stmt) (hB : Residual.Bernstein.Stmt) : Residual.Gauss.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, hC, hF⟩ := localFacts hF
  obtain ⟨D, e, E⟩ := exists_expansion Bg.TestExpansion.proof
  obtain ⟨Cb, c, A₁, hCb, hc, hB⟩ := hB ω hω μ Q hμ
  obtain ⟨W, hW0, hW⟩ := exists_union_bound Cb
  set K := max 1 (4 / c) with hKd
  have hK : 1 ≤ K := le_max_left _ _
  have hcK : 4 ≤ c * K := by
    have := le_max_right 1 (4 / c)
    rw [div_le_iff₀ hc] at this
    linarith
  set W₅ := ∑' m : (Fin 2 → ℤ) × Bool, ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹ with hW₅d
  have hW₅ : 0 ≤ W₅ := tsum_nonneg fun _ => by positivity
  have hK' : 1 ≤ 1 + W := by linarith
  refine ⟨16 * D ^ 2 * K * W₅ + W + 1, c, max 100 A₁, by positivity, hc, fun A hA => ?_⟩
  refine standing_mono hμ (standing_and (standing_numbers hsp hpar hμ hK'
    ((le_max_left _ _).trans hA)) (hB A ((le_max_right _ _).trans hA))) ?_
  rintro S hSμ - hS ⟨N, hB⟩ T hT
  have : IsProbabilityMeasure S.μ := by rw [hSμ]; infer_instance
  have hr0 : 0 < S.r₀ := by linarith [N.one_le_r₀]
  have F := hF S N.eta_mem.1 hr0 N.four_le N.δ_nonneg N.sigma
  have hg := N.g_pos
  have hg1 := N.g_le_one hK'
  have hh1 : S.h ≤ 1 := N.h_le.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  have hw : 1 ≤ S.g ^ (-(1 / 20) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have h1 := hW S.μ (bad S ω D e K T) _ (by positivity)
    (measure_bad_le E hCb hc hK hcK hg hg1 hB hT)
  refine (measure_mono fun b hb => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hb'
    refine hb fun j hj x φ hφ => ?_
    refine (seminormLE_of_not_bad hω F N.h_pos hh1 E (by linarith) hT
      (fun p hp => hb' (mem_iUnion.2 ⟨p, hp⟩)) j hj x φ hφ).trans ?_
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    gcongr
    linarith
  · have h2 : Real.exp (-(c * K * S.g ^ (-(1 / 20) : ℝ))) ≤
        Real.exp (-((1 + W)⁻¹ * S.g ^ (-(1 / 20) : ℝ))) := by
      gcongr
      exact (inv_le_one_of_one_le₀ hK').trans (by linarith)
    have h3 := N.tail
    have h4 : 0 ≤ 16 * D ^ 2 * K * W₅ := by positivity
    calc _ = W * Real.exp (-(c * T ^ 2)) + W * Real.exp (-(c * K * S.g ^ (-(1 / 20) : ℝ))) := by
          ring
      _ ≤ (16 * D ^ 2 * K * W₅ + W + 1) * Real.exp (-(c * T ^ 2)) +
          (1 + W) * Real.exp (-((1 + W)⁻¹ * S.g ^ (-(1 / 20) : ℝ))) := by
          gcongr <;> linarith
      _ ≤ _ := by gcongr

end PlanarDrift
