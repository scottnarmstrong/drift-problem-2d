module

public import PlanarDrift.Proofs.Residual.AssemblyShift
public import PlanarDrift.Proofs.Residual.AssemblyScales
public import PlanarDrift.Statements.Bg.Elementary
public import PlanarDrift.Statements.Residual.Main
public import PlanarDrift.Statements.Residual.Tests

/-! Assembly of Proposition 4.10, §11.5, and Proposition 11.11, §11.5.

The paper takes a geometric mean of the two bounds of Lemma 11.10 for `t ≤ g^{P/8}`. Here the first
one is used for `t ≥ g^{P/5}`, and the second one for `t ≤ g^{P/5}`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-! ### Powers of `g` -/

lemma nat_mul_rpow_le (j : ℕ) : (j : ℝ) * ((1 / 2 : ℝ) ^ j) ^ (1 / 100 : ℝ) ≤ 200 := by
  have h2 := Real.log_two_gt_d9
  have e : ((1 / 2 : ℝ) ^ j) ^ (1 / 100 : ℝ) = Real.exp (-(j * Real.log 2 / 100)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, one_div 2, Real.log_inv]
    congr 1; ring
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have := Real.add_one_le_exp ((j : ℝ) * Real.log 2 / 100)
  nlinarith

/-- `t ≥ g^{1/40}`, §11.5. -/
lemma scale_large {g C T lam : ℝ} {j : ℕ} (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hlam : lam * g ^ (1 / 4000 : ℝ) ≤ 1)
    (hj : g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j) :
    C * (T + j) * √g * (1 / 2 : ℝ) ^ j + lam * g ^ (3 / 5 : ℝ) ≤
      (201 * C + 1) * T * √g * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ) := by
  set t : ℝ := (1 / 2 : ℝ) ^ j with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs : 0 ≤ √g := Real.sqrt_nonneg _
  have hta : 0 < t ^ (99 / 100 : ℝ) := by positivity
  have et : t = t ^ (99 / 100 : ℝ) * t ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add ht0]; norm_num
  have h1 : (T + j) * t ^ (1 / 100 : ℝ) ≤ 201 * T := by
    have h3 := nat_mul_rpow_le j
    have h4 : t ^ (1 / 100 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
    rw [← ht] at h3
    nlinarith
  have h2 : C * (T + j) * √g * t ≤ 201 * C * T * √g * t ^ (99 / 100 : ℝ) := by
    calc C * (T + j) * √g * t
        = C * √g * t ^ (99 / 100 : ℝ) * ((T + j) * t ^ (1 / 100 : ℝ)) := by
          nth_rewrite 1 [et]; ring
      _ ≤ C * √g * t ^ (99 / 100 : ℝ) * (201 * T) := by gcongr
      _ = _ := by ring
  have h5 : lam * g ^ (3 / 5 : ℝ) ≤ √g * t ^ (99 / 100 : ℝ) := by
    have e1 : g ^ (3 / 5 : ℝ) = √g * (g ^ (1 / 4000 : ℝ) * g ^ (399 / 4000 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg, ← Real.rpow_add hg]; norm_num
    have e2 : g ^ (399 / 4000 : ℝ) ≤ t ^ (99 / 100 : ℝ) := by
      calc g ^ (399 / 4000 : ℝ) ≤ g ^ (1 / 40 * (99 / 100) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
        _ = (g ^ (1 / 40 : ℝ)) ^ (99 / 100 : ℝ) := Real.rpow_mul hg.le _ _
        _ ≤ _ := by gcongr
    calc lam * g ^ (3 / 5 : ℝ)
        = √g * (lam * g ^ (1 / 4000 : ℝ)) * g ^ (399 / 4000 : ℝ) := by rw [e1]; ring
      _ ≤ √g * 1 * t ^ (99 / 100 : ℝ) := by gcongr
      _ = _ := by ring
  have h6 : √g * t ^ (99 / 100 : ℝ) ≤ T * √g * t ^ (99 / 100 : ℝ) := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hT
  linarith

/-- `t ≤ g^{1/40}`, §11.5. -/
lemma scale_small {g P t C lam B : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 2000 ≤ P) (ht : 0 < t)
    (hC : C * g ^ (1 / 4000 : ℝ) ≤ 1) (hC0 : 0 ≤ C)
    (hlam : lam * g ^ (1 / 4000 : ℝ) ≤ 1) (hlam0 : 0 ≤ lam) (htg : t ≤ g ^ (1 / 40 : ℝ))
    (h1 : B ≤ lam * √g * scaleWeight (g ^ (P / 8)) t)
    (h2 : B ≤ C * g ^ (-(P / 1000)) * t ^ (1 - 1 / 1000 : ℝ)) :
    B ≤ √g * t ^ (99 / 100 : ℝ) := by
  have hs : 0 ≤ √g := Real.sqrt_nonneg _
  have key : scaleWeight (g ^ (P / 8)) t ≤ t ^ (99 / 100 : ℝ) * g ^ (1 / 4000 : ℝ) →
      B ≤ √g * t ^ (99 / 100 : ℝ) := fun h => by
    calc B ≤ lam * √g * scaleWeight (g ^ (P / 8)) t := h1
      _ ≤ lam * √g * (t ^ (99 / 100 : ℝ) * g ^ (1 / 4000 : ℝ)) := by gcongr
      _ = √g * t ^ (99 / 100 : ℝ) * (lam * g ^ (1 / 4000 : ℝ)) := by ring
      _ ≤ √g * t ^ (99 / 100 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  rcases le_or_gt (g ^ (P / 8)) t with h | h
  · refine key ?_
    calc scaleWeight (g ^ (P / 8)) t = t ^ (99 / 100 : ℝ) * t ^ (1 / 100 : ℝ) := by
          rw [scaleWeight, max_eq_left h, ← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
      _ ≤ t ^ (99 / 100 : ℝ) * (g ^ (1 / 40 : ℝ)) ^ (1 / 100 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hg.le]; norm_num
  rcases le_or_gt (g ^ (P / 5)) t with h' | h'
  · refine key ?_
    have e : t ^ (49 / 50 : ℝ) = t ^ (99 / 100 : ℝ) * t ^ (-(1 / 100) : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    calc scaleWeight (g ^ (P / 8)) t
        = t ^ (99 / 100 : ℝ) * (t ^ (-(1 / 100) : ℝ) * g ^ (P / 8 * (1 / 50))) := by
          rw [scaleWeight, max_eq_right h.le, e, Real.rpow_mul hg.le, mul_assoc]
      _ ≤ t ^ (99 / 100 : ℝ) *
            ((g ^ (P / 5)) ^ (-(1 / 100) : ℝ) * g ^ (P / 8 * (1 / 50))) := by
          have := Real.rpow_le_rpow_of_nonpos (by positivity) h'
            (by norm_num : (-(1 / 100) : ℝ) ≤ 0)
          gcongr
      _ = t ^ (99 / 100 : ℝ) * g ^ (P / 2000) := by
          rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)) (by positivity)
  · have e : t ^ (1 - 1 / 1000 : ℝ) = t ^ (99 / 100 : ℝ) * t ^ (9 / 1000 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    calc B ≤ C * g ^ (-(P / 1000)) * t ^ (1 - 1 / 1000 : ℝ) := h2
      _ ≤ C * g ^ (-(P / 1000)) * (t ^ (99 / 100 : ℝ) * (g ^ (P / 5)) ^ (9 / 1000 : ℝ)) := by
          rw [e]; gcongr
      _ = C * g ^ (P / 1250) * t ^ (99 / 100 : ℝ) := by
          have : g ^ (P / 1250) = g ^ (-(P / 1000)) * (g ^ (P / 5)) ^ (9 / 1000 : ℝ) := by
            rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]; ring_nf
          rw [this]; ring
      _ ≤ C * (g ^ (1 / 4000 : ℝ) * √g) * t ^ (99 / 100 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]
          have : g ^ (P / 1250) ≤ g ^ (1 / 4000 + 1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
          gcongr
      _ = C * g ^ (1 / 4000 : ℝ) * (√g * t ^ (99 / 100 : ℝ)) := by ring
      _ ≤ 1 * (√g * t ^ (99 / 100 : ℝ)) := by gcongr
      _ = _ := one_mul _

/-! ### One realization -/

/-- On the events of Lemma 11.10 and Lemma 11.9, `[𝐟]_t ≤ C T g^{1/2} t^{99/100}` for all dyadic
`t`. -/
lemma seminorm_le_rpow {S : Scales} {ω : Plane → ℝ} {C C' T lam : ℝ} {b : Drift} (hg : 0 < S.g)
    (hg1 : S.g ≤ 1) (hP : 2000 ≤ S.P) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hC1 : C' * S.g ^ (1 / 4000 : ℝ) ≤ 1) (hlam : lam * S.g ^ (1 / 4000 : ℝ) ≤ 1)
    (hlam0 : 0 ≤ lam) (hT : 1 ≤ T) (hb : S.Controlled ω C' lam b)
    (hG : ∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j →
      SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j) (C * (T + j) * √S.g * (1 / 2 : ℝ) ^ j))
    (j : ℕ) : SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j)
      ((201 * C + 1) * T * √S.g * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ)) := by
  rcases le_or_gt (S.g ^ (1 / 40 : ℝ)) ((1 / 2 : ℝ) ^ j) with h | h
  · exact (hb.large j h _ (hG j h)).mono (scale_large hg hg1 hC hT hlam h)
  · have hle : min (lam * √S.g * S.weight ((1 / 2 : ℝ) ^ j))
        (C' * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ)) ≤
        √S.g * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ) :=
      scale_small hg hg1 hP (by positivity) hC1 hC' hlam hlam0 h.le (min_le_left _ _)
        (min_le_right _ _)
    have hmin : SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j)
        (min (lam * √S.g * S.weight ((1 / 2 : ℝ) ^ j))
          (C' * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ))) := by
      rcases min_choice (lam * √S.g * S.weight ((1 / 2 : ℝ) ^ j))
          (C' * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ)) with e | e <;>
        rw [e]
      · exact hb.all j
      · exact hb.crude j
    refine hmin.mono (hle.trans ?_)
    have h1 : 1 ≤ (201 * C + 1) * T := one_le_mul_of_one_le_of_one_le (by linarith) hT
    rw [mul_assoc ((201 * C + 1) * T)]
    exact le_mul_of_one_le_left (by positivity) h1

/-- The bounds of the residual in the unit disk, §11.5. -/
lemma field_le {C K M η r σ : ℝ} {b : Drift} (hC : 0 < C) (hη : 0 < η) (hr : 0 < r)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hM : 0 ≤ M)
    (hT : ∀ (η r σ : ℝ) (b : Drift) (A : ℕ → ℝ), 0 < η → 0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 →
      (∀ j, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j) (A j)) → Summable A →
      ∀ x y : Plane, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖rescale 0 r (r • residual η b r) x‖ ≤ C * ∑' j, A j ∧
        ‖rescale 0 r (r • residual η b r) x - rescale 0 r (r • residual η b r) y‖ ≤
          C * ∑' j, min 1 (‖x - y‖ * 2 ^ j) * A j)
    (hK : ∀ l : ℝ, 0 < l → l ≤ 2 → Summable (scaleGap l) ∧ ∑' j, scaleGap l j ≤ K)
    (h : ∀ j, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j)
      (M * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ))) (u u' : Plane) (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    ‖rescale 0 r (r • residual η b r) u‖ ≤ C * M * K ∧
      ‖rescale 0 r (r • residual η b r) u - rescale 0 r (r • residual η b r) u'‖ ≤
        C * M * K * ‖u - u'‖ ^ (99 / 100 : ℝ) := by
  have h1 : ∀ j : ℕ, ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ) ≤ scaleGap 1 j := fun j => by
    have := min_mul_rpow_le one_pos j
    rwa [Real.one_rpow, one_mul, one_mul, min_eq_left (one_le_pow₀ (by norm_num)), one_mul] at this
  obtain ⟨hs1, hK1⟩ := hK 1 one_pos (by norm_num)
  have hs : Summable fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ) :=
    Summable.of_nonneg_of_le (fun j => by positivity) h1 hs1
  have hT := fun y hy => hT η r σ b _ hη hr hσ h (hs.mul_left M) u y hu hy
  refine ⟨(hT u' hu').1.trans ?_, ?_⟩
  · rw [tsum_mul_left, ← mul_assoc]
    gcongr
    exact (hs.tsum_le_tsum h1 hs1).trans hK1
  · rcases eq_or_ne u u' with rfl | hne
    · simp
    have hl : 0 < ‖u - u'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hl2 : ‖u - u'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    obtain ⟨hs2, hK2⟩ := hK _ hl hl2
    refine (hT u' hu').2.trans ?_
    have h3 : ∀ j : ℕ, min 1 (‖u - u'‖ * 2 ^ j) * (M * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ)) ≤
        M * ‖u - u'‖ ^ (99 / 100 : ℝ) * scaleGap ‖u - u'‖ j := fun j => by
      have := mul_le_mul_of_nonneg_left (min_mul_rpow_le hl j) hM
      linarith
    have h4 : ∑' j : ℕ, min 1 (‖u - u'‖ * 2 ^ j) * (M * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ)) ≤
        M * ‖u - u'‖ ^ (99 / 100 : ℝ) * K := by
      refine ((Summable.of_nonneg_of_le (fun j => by positivity) h3
        (hs2.mul_left _)).tsum_le_tsum h3 (hs2.mul_left _)).trans ?_
      rw [tsum_mul_left]
      gcongr
    calc _ ≤ C * (M * ‖u - u'‖ ^ (99 / 100 : ℝ) * K) := by gcongr
      _ = _ := by ring

/-! ### Proposition 4.10 -/

/-- **Proposition 4.10**, §11.5. -/
theorem Residual.NextScale.proof_of (hω : Bg.LatticePartition.Stmt) (hA : Gauge.Affine.Stmt)
    (hsp : Residual.SmallPower.Stmt) (hpar : Residual.Params.Stmt) (hT : Residual.TestsField.Stmt)
    (hG : Residual.Gauss.Stmt) (hS : Residual.AllScales.Stmt) : Residual.NextScale.Stmt := by
  obtain ⟨ω, hω1, hω2, hω3, -⟩ := hω
  have hprof : IsLatticeProfile ω := ⟨hω1, hω2, hω3⟩
  obtain ⟨Ct, hCt, hT⟩ := hT
  obtain ⟨K, hK0, hK⟩ := exists_sum_scaleGap_le
  intro μ _ Q hμ
  obtain ⟨Cg, c, Ag, hCg, hc, hG⟩ := hG ω hprof μ Q hμ
  obtain ⟨k, Cs, As, hCs, hS⟩ := hS ω hprof μ Q hμ
  obtain ⟨Cp, hCp, hpar⟩ := hpar μ Q hμ
  set A : ℝ := max 100 (max Ag As) with hAdef
  obtain ⟨P1, hG⟩ := hG A ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨P2, hS⟩ := hS A ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨P3, hpar⟩ := hpar A (1 / 1000) (le_max_left _ _) (by norm_num)
  set D : ℝ := max 1 (2 * (Ct * (201 * Cg + 1) * K)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := one_pos.trans_le hD1
  refine ⟨max Cg (Real.exp c), c / D ^ 2, max 2000 (max P1 (max P2 P3)),
    hCg.trans_le (le_max_left _ _), by positivity,
    (by norm_num : (1 : ℝ) ≤ 2000).trans (le_max_left _ _), fun Cst P hCst hP => ?_⟩
  have hP0 : 2000 ≤ P := (le_max_left _ _).trans hP
  have hP' := (le_max_right _ _).trans hP
  have hP'' := (le_max_right _ _).trans hP'
  obtain ⟨L1, e1, hL1, he1, hG⟩ := hG Cst P hCst ((le_max_left _ _).trans hP')
  obtain ⟨L2, e2, hL2, he2, hS⟩ := hS Cst P hCst ((le_max_left _ _).trans hP'')
  obtain ⟨L3, e3, hL3, he3, hpar⟩ := hpar Cst P hCst ((le_max_right _ _).trans hP'')
  obtain ⟨e4, he4, h4⟩ := hsp Q (1 / 4000) L2 k hμ.nondegenerate (by norm_num)
  obtain ⟨e5, he5, h5⟩ := hsp Q (1 / 4000) Cs 0 hμ.nondegenerate (by norm_num)
  refine ⟨min (min e1 e2) (min e3 (min e4 e5)), by positivity, ?_⟩
  intro η hη R hR hInd r hr x T hT0
  have hη' : ∀ e, min (min e1 e2) (min e3 (min e4 e5)) ≤ e → η ∈ Ioc 0 e :=
    fun e he => ⟨hη.1, hη.2.trans he⟩
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ with hSdef
  have hG : ∀ T : ℝ, 1 ≤ T → μ {b | ¬∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j →
      SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j) (Cg * (T + j) * √S.g * (1 / 2 : ℝ) ^ j)} ≤
      ENNReal.ofReal (Cg * Real.exp (-(c * T ^ 2)) + S.g ^ (4 * P)) :=
    hG η (hη' _ (by simp)) R hR hInd r hr
  have hS : μ {b | ¬S.Controlled ω Cs (S.lam k L2) b} ≤ ENNReal.ofReal (S.g ^ (3 * P) / 2) :=
    hS η (hη' _ (by simp)) R hR hInd r hr
  have hreg : Residual.IsRegular S Cp (1 / 1000) := hpar η (hη' _ (by simp)) R hR hInd r hr
  have h4 := h4 η (hη' _ (by simp)) r
  have h5 := (h5 η (hη' _ (by simp)) r).2.2
  rw [pow_zero, mul_one] at h5
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hη.1 _).trans_le (hR.trans hr.1)
  have hg : 0 < S.g := hreg.g_pos
  have hg2 : S.g ≤ 1 / 1000 := hreg.g_le
  have hg1 : S.g ≤ 1 := hg2.trans (by norm_num)
  change _ ≤ ENNReal.ofReal (max Cg (Real.exp c) * Real.exp (-(c / D ^ 2 * T ^ 2)) + S.g ^ (3 * P))
  rcases lt_or_ge T D with hTD | hTD
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : c / D ^ 2 * T ^ 2 ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
    have h2 : 1 ≤ max Cg (Real.exp c) * Real.exp (-(c / D ^ 2 * T ^ 2)) := by
      calc (1 : ℝ) = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add]; simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have h3 : 0 ≤ S.g ^ (3 * P) := by positivity
    linarith
  have hT1 : 1 ≤ T / D := (one_le_div hD0).2 hTD
  have hlog0 : 0 ≤ Real.log S.g⁻¹ := (inv_nonneg.2 (by norm_num)).trans hreg.le_log
  have hlam0 : 0 ≤ S.lam k L2 := mul_nonneg (by linarith) (pow_nonneg hlog0 _)
  obtain ⟨z, hz⟩ := exists_near_lattice x
  have hsub : {b : Drift | ENNReal.ofReal (T * √S.g) < residualNorm η r x b} ⊆
      Drift.shift (latticePoint z) ⁻¹' ({b | ¬S.Controlled ω Cs (S.lam k L2) b} ∪
        {b | ¬∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j →
          SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j)
            (Cg * (T / D + j) * √S.g * (1 / 2 : ℝ) ^ j)}) := by
    intro b hb
    by_contra hnot
    simp only [mem_preimage, mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    have hsemi := seminorm_le_rpow hg hg1 hP0 hCg.le hCs.le h5 h4.2.2 hlam0 hT1 hnot.1 hnot.2
    have hfield := field_le hCt hη.1 hr0 hreg.σ_mem (M := (201 * Cg + 1) * (T / D) * √S.g)
      (by positivity) hT hK hsemi
    have hnorm := residualNorm_le hA hη.1.le (hreg.three_le hr0) (by positivity) hz b hfield
    refine absurd (hb.trans_le hnorm) (not_lt.2 (ENNReal.ofReal_le_ofReal ?_))
    have h6 : 2 * (Ct * (201 * Cg + 1) * K) * (T / D) ≤ T := by
      calc _ ≤ D * (T / D) := by gcongr; exact le_max_right _ _
        _ = T := by field_simp
    calc 2 * (Ct * ((201 * Cg + 1) * (T / D) * √S.g) * K)
        = 2 * (Ct * (201 * Cg + 1) * K) * (T / D) * √S.g := by ring
      _ ≤ T * √S.g := by gcongr
  refine (measure_mono hsub).trans ((measure_shift_le hμ z _).trans ((measure_union_le _ _).trans
    ((add_le_add hS (hG _ hT1)).trans ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : S.g ^ (4 * P) ≤ S.g ^ (3 * P) / 2 := by
    calc S.g ^ (4 * P) = S.g ^ (3 * P) * S.g ^ P := by rw [← Real.rpow_add hg]; ring_nf
      _ ≤ S.g ^ (3 * P) * S.g ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
      _ ≤ S.g ^ (3 * P) * (1 / 2) := by
          rw [Real.rpow_one]; gcongr; linarith
      _ = _ := by ring
  have h8 : Cg * Real.exp (-(c * (T / D) ^ 2)) ≤
      max Cg (Real.exp c) * Real.exp (-(c / D ^ 2 * T ^ 2)) := by
    have : c * (T / D) ^ 2 = c / D ^ 2 * T ^ 2 := by rw [div_pow]; ring
    rw [this]
    gcongr
    exact le_max_left _ _
  linarith

/-! ### Proposition 11.11 -/

/-- The increments of the residual in the unit disk, §11.5. -/
lemma increment_le {C K lam g P η r σ : ℝ} {b : Drift} (hC : 0 < C) (hη : 0 < η) (hr : 0 < r)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hM : 0 ≤ lam) (hg : 0 < g) (hg1 : g ≤ 1) (hP : 0 ≤ P)
    (hT : ∀ (η r σ : ℝ) (b : Drift) (A : ℕ → ℝ), 0 < η → 0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 →
      (∀ j, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j) (A j)) → Summable A →
      ∀ x y : Plane, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖rescale 0 r (r • residual η b r) x‖ ≤ C * ∑' j, A j ∧
        ‖rescale 0 r (r • residual η b r) x - rescale 0 r (r • residual η b r) y‖ ≤
          C * ∑' j, min 1 (‖x - y‖ * 2 ^ j) * A j)
    (hK : ∀ l : ℝ, 0 < l → l ≤ 2 → Summable (scaleGap l) ∧ ∑' j, scaleGap l j ≤ K)
    (h : ∀ j, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j)
      (lam * √g * scaleWeight (g ^ (P / 8)) ((1 / 2 : ℝ) ^ j))) (u u' : Plane) (hu : ‖u‖ ≤ 1)
    (hu' : ‖u'‖ ≤ 1) (hne : u ≠ u') :
    ‖rescale 0 r (r • residual η b r) u - rescale 0 r (r • residual η b r) u'‖ ≤
      C * (K + 1 + P / 4 * Real.log g⁻¹) * lam * √g * scaleWeight (g ^ (P / 8)) ‖u - u'‖ := by
  set θ : ℝ := g ^ (P / 8) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hg.le hg1 (by positivity)
  have hw : ∀ {t : ℝ}, 0 < t → 0 < scaleWeight θ t := fun ht => ht.trans_le (le_scaleWeight ht)
  obtain ⟨hcs, hc⟩ := sum_scales_le hθ0 hθ1
  have hterm : ∀ l : ℝ, 0 < l → l ≤ 2 →
      Summable (fun j : ℕ => min 1 (l * 2 ^ j) * scaleWeight θ ((1 / 2 : ℝ) ^ j)) ∧
      ∑' j : ℕ, min 1 (l * 2 ^ j) * scaleWeight θ ((1 / 2 : ℝ) ^ j) ≤
        scaleWeight θ l * (K + 1 + P / 4 * Real.log g⁻¹) := by
    intro l hl hl2
    obtain ⟨hs2, hK2⟩ := hK l hl hl2
    have hsum := (hs2.mul_left (scaleWeight θ l)).add (hcs.mul_left (scaleWeight θ l))
    have hs : Summable fun j : ℕ => min 1 (l * 2 ^ j) * scaleWeight θ ((1 / 2 : ℝ) ^ j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hw (by positivity)).le)
        (min_mul_scaleWeight_le hl) hsum
    refine ⟨hs, (hs.tsum_le_tsum (min_mul_scaleWeight_le hl) hsum).trans ?_⟩
    rw [(hs2.mul_left _).tsum_add (hcs.mul_left _), tsum_mul_left, tsum_mul_left, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw hl).le
    have e : Real.log θ⁻¹ = P / 8 * Real.log g⁻¹ := by
      rw [hθ, ← Real.inv_rpow hg.le, Real.log_rpow (by positivity)]
    rw [e] at hc
    linarith
  have hs1 : Summable fun j : ℕ => scaleWeight θ ((1 / 2 : ℝ) ^ j) := by
    refine (hterm 1 one_pos (by norm_num)).1.congr fun j => ?_
    rw [one_mul, min_eq_left (one_le_pow₀ (by norm_num)), one_mul]
  have hl : 0 < ‖u - u'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hl2 : ‖u - u'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  refine (hT η r σ b _ hη hr hσ h (hs1.mul_left _) u u' hu hu').2.trans ?_
  have e : ∀ j : ℕ, min 1 (‖u - u'‖ * 2 ^ j) * (lam * √g * scaleWeight θ ((1 / 2 : ℝ) ^ j)) =
      lam * √g * (min 1 (‖u - u'‖ * 2 ^ j) * scaleWeight θ ((1 / 2 : ℝ) ^ j)) := fun j => by ring
  simp_rw [e]
  rw [tsum_mul_left]
  calc _ ≤ C * (lam * √g * (scaleWeight θ ‖u - u'‖ * (K + 1 + P / 4 * Real.log g⁻¹))) := by
        have := (hterm _ hl hl2).2
        gcongr
    _ = _ := by ring

/-- **Proposition 11.11**, §11.5. -/
theorem Residual.Increments.proof_of (hω : Bg.LatticePartition.Stmt) (hA : Gauge.Affine.Stmt)
    (hpar : Residual.Params.Stmt) (hT : Residual.TestsField.Stmt)
    (hS : Residual.AllScales.Stmt) : Residual.Increments.Stmt := by
  obtain ⟨ω, hω1, hω2, hω3, -⟩ := hω
  have hprof : IsLatticeProfile ω := ⟨hω1, hω2, hω3⟩
  obtain ⟨Ct, hCt, hT⟩ := hT
  obtain ⟨K, hK0, hK⟩ := exists_sum_scaleGap_le
  intro μ _ Q hμ
  obtain ⟨k, Cs, As, hCs, hS⟩ := hS ω hprof μ Q hμ
  obtain ⟨Cp, hCp, hpar⟩ := hpar μ Q hμ
  obtain ⟨P2, hS⟩ := hS (max 100 As) (le_max_right _ _)
  obtain ⟨P3, hpar⟩ := hpar (max 100 As) (1 / 1000) (le_max_left _ _) (by norm_num)
  refine ⟨k + 1, max 1 (max P2 P3), le_max_left _ _, fun Cst P hCst hP => ?_⟩
  have hP0 : 1 ≤ P := (le_max_left _ _).trans hP
  have hP' := (le_max_right _ _).trans hP
  obtain ⟨L2, e2, hL2, he2, hS⟩ := hS Cst P hCst ((le_max_left _ _).trans hP')
  obtain ⟨L3, e3, hL3, he3, hpar⟩ := hpar Cst P hCst ((le_max_right _ _).trans hP')
  refine ⟨Ct * (K + 1 + P / 4) * L2, min e2 e3, by positivity, by positivity, ?_⟩
  intro η hη R hR hInd r hr x
  set S : Scales := ⟨μ, inferInstance, Q, η, max 100 As, Cst, P, r⟩ with hSdef
  have hS : μ {b | ¬S.Controlled ω Cs (S.lam k L2) b} ≤ ENNReal.ofReal (S.g ^ (3 * P) / 2) :=
    hS η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hInd r hr
  have hreg : Residual.IsRegular S Cp (1 / 1000) :=
    hpar η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ R hR hInd r hr
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hη.1 _).trans_le (hR.trans hr.1)
  have hg : 0 < S.g := hreg.g_pos
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hlog1 : 1 ≤ Real.log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  have hlam0 : 0 ≤ S.lam k L2 := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  obtain ⟨z, hz⟩ := exists_near_lattice x
  change μ {b | ¬∀ y ∈ openSquare x r, ∀ y' ∈ openSquare x r,
    r * ‖residual η b r y - residual η b r y'‖ ≤
      Ct * (K + 1 + P / 4) * L2 * Real.log S.g⁻¹ ^ (k + 1) * √S.g *
        scaleWeight (S.g ^ (P / 8)) (‖y - y'‖ / r)} ≤ ENNReal.ofReal (S.g ^ (3 * P))
  have hsub : {b : Drift | ¬∀ y ∈ openSquare x r, ∀ y' ∈ openSquare x r,
      r * ‖residual η b r y - residual η b r y'‖ ≤
        Ct * (K + 1 + P / 4) * L2 * Real.log S.g⁻¹ ^ (k + 1) * √S.g *
          scaleWeight (S.g ^ (P / 8)) (‖y - y'‖ / r)} ⊆
      Drift.shift (latticePoint z) ⁻¹' {b | ¬S.Controlled ω Cs (S.lam k L2) b} := by
    intro b hb hnot
    refine hb fun y hy y' hy' => ?_
    rcases eq_or_ne y y' with rfl | hne
    · have : 0 ≤ scaleWeight (S.g ^ (P / 8)) (‖y - y‖ / r) := by unfold scaleWeight; positivity
      rw [sub_self, norm_zero, mul_zero]
      positivity
    have e2 : r⁻¹ • (y - latticePoint z) - r⁻¹ • (y' - latticePoint z) = r⁻¹ • (y - y') := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have hne' : r⁻¹ • (y - latticePoint z) ≠ r⁻¹ • (y' - latticePoint z) := by
      rw [← sub_ne_zero, e2]
      exact smul_ne_zero (inv_ne_zero hr0.ne') (sub_ne_zero.2 hne)
    have h3r := hreg.three_le hr0
    have h1 := increment_le hCt hη.1 hr0 hreg.σ_mem hlam0 hg hg1 (by linarith) hT hK hnot.all
      _ _ (norm_sub_lattice_le h3r hz hy) (norm_sub_lattice_le h3r hz hy') hne'
    rw [← smul_residual_eq hA hη.1.le hr0, ← smul_residual_eq hA hη.1.le hr0, e2, ← smul_sub,
      norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div] at h1
    refine h1.trans ?_
    have hw : 0 ≤ scaleWeight (S.g ^ (P / 8)) (‖y - y'‖ / r) := by unfold scaleWeight; positivity
    have h2 : (K + 1 + P / 4 * Real.log S.g⁻¹) ≤ (K + 1 + P / 4) * Real.log S.g⁻¹ := by
      nlinarith
    calc _ ≤ Ct * ((K + 1 + P / 4) * Real.log S.g⁻¹) * S.lam k L2 * √S.g *
          scaleWeight (S.g ^ (P / 8)) (‖y - y'‖ / r) := by gcongr
      _ = _ := by rw [Scales.lam, pow_succ]; ring
  refine (measure_mono hsub).trans ((measure_shift_le hμ z _).trans (hS.trans ?_))
  refine ENNReal.ofReal_le_ofReal (half_le_self (by positivity))

end PlanarDrift
