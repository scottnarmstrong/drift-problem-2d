module

public import PlanarDrift.Proofs.Excess.Transfer.Step
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.GaugeRatio`: Step 1 of Lemma 12.3, (12.15), §12.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace TransferPf

open Norms

/-- The rotation is bounded in the weak norms. -/
lemma exists_rot_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ G : Plane → Plane,
    negNorm (1 / 10) z l (fun x => rot (G x)) ≤ ENNReal.ofReal C * negNorm (1 / 10) z l G := by
  obtain ⟨C, hC, H⟩ := TK.Product.proof (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine ⟨C * 2, by positivity, fun z l hl G => ?_⟩
  have h1 : ‖Spaces.rotL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [Spaces.rotL_apply, Spaces.norm_rot, one_mul]
  have h2 : holderNorm 1 z l (fun _ => Spaces.rotL) ≤ ENNReal.ofReal (2 * 1) :=
    holder_of_bounds one_pos hl zero_le_one (fun _ _ => h1) fun x _ y _ => by
      rw [sub_self, norm_zero, one_mul, Real.rpow_one]; positivity
  rw [mul_one] at h2
  have h3 := (H Plane Plane z l 2 hl (fun _ => Spaces.rotL) h2 G).2
  simpa only [Spaces.rotL_apply] using h3

lemma rot_rot (a : Plane) : rot (rot a) = -a := by
  ext i; fin_cases i <;> simp [rot]

/-- A field with a small rotation is small. -/
lemma negNorm_of_rot {C : ℝ} {z : Plane} {l : ℝ} {G : Plane → Plane}
    (h : ∀ G : Plane → Plane,
      negNorm (1 / 10) z l (fun x => rot (G x)) ≤ ENNReal.ofReal C * negNorm (1 / 10) z l G) :
    negNorm (1 / 10) z l G ≤ ENNReal.ofReal C * negNorm (1 / 10) z l (fun x => rot (G x)) := by
  have h1 := h fun x => rot (G x)
  simp only [rot_rot] at h1
  rwa [negNorm_neg] at h1

lemma negNorm_le_sup {z : Plane} {l M : ℝ} {G : Plane → Plane} (hl : 0 < l)
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) (h : ∀ x ∈ openSquare z l, ‖G x‖ ≤ M) :
    negNorm (1 / 10) z l G ≤ ENNReal.ofReal M :=
  (negNorm_le_avgNorm hl _ hG).trans (avgNorm_le_sup hl 2 hG.aestronglyMeasurable h)

variable {σ s r : ℝ} {x : Plane} {β e e' : Plane → Plane} {ρ k ρ' k' : Plane → ℝ}

/-- One step between concentric squares, §12.3. -/
lemma step_square {C ε t t' c A : ℝ} {f : Plane → ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : 0 < c)
    (hct : c ≤ t) (htt : t' + c ≤ t) (hA : 0 ≤ A)
    (h : ∀ y, openSquare y c ⊆ openSquare x t →
      ENNReal.ofReal |f y| ≤ ENNReal.ofReal (C * ε) * (1 + avgNorm 2 y c f))
    (hf : avgNorm 2 x t f ≤ ENNReal.ofReal A) :
    ∀ y ∈ openSquare x t', |f y| ≤ C * ε * (1 + t / c * A) := by
  intro y hy
  have ht : 0 < t := hc.trans_le hct
  have hsub := square_subset_of_mem hy htt
  have h1 := h y hsub
  have h2 : avgNorm 2 y c f ≤ ENNReal.ofReal (t / c * A) := by
    refine (avgNorm_restrict ht hc hsub f).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  have h3 : ENNReal.ofReal |f y| ≤ ENNReal.ofReal (C * ε * (1 + t / c * A)) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * ε), ENNReal.ofReal_add zero_le_one
      (by positivity), ENNReal.ofReal_one]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- The iteration of §12.3: the bound `ε^{-K}` becomes one in `2I`. -/
lemma iterate_step {C ε : ℝ} (K : ℕ) {f : Plane → ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hs : 0 < s) (hq : 3 * (K + 1) * C * ε ≤ 1 / 4)
    (hq' : (3 * (K + 1) * C) ^ (K + 1) * ε ≤ 1 / 4)
    (hfc : ContinuousOn f (openSquare x (3 * s)))
    (h : ∀ y, openSquare y (s / (K + 1)) ⊆ openSquare x (3 * s) →
      ENNReal.ofReal |f y| ≤ ENNReal.ofReal (C * ε) * (1 + avgNorm 2 y (s / (K + 1)) f))
    (hf : avgNorm 2 x (3 * s) f ≤ ENNReal.ofReal (2 * (ε ^ K)⁻¹)) :
    avgNorm 2 x (2 * s) f ≤ ENNReal.ofReal 1 := by
  set N : ℝ := K + 1 with hN
  have hN1 : 1 ≤ N := by simp [hN]
  set Q := 3 * N * C with hQ
  have hQ0 : 0 < Q := by positivity
  have key : ∀ n : ℕ, n ≤ K + 1 → avgNorm 2 x ((3 - n / N) * s) f ≤
      ENNReal.ofReal (2 * (Q * ε) + (Q * ε) ^ n * (2 * (ε ^ K)⁻¹)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, sub_zero, pow_zero, one_mul]
      refine hf.trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 < Q * ε := by positivity
      linarith only [this]
    | succ n ih =>
      intro hn
      have hnN : ((n + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one (by positivity), hN]; exact_mod_cast hn
      push_cast at hnN ⊢
      have e1 : ((n : ℝ) + 1) / N = n / N + 1 / N := add_div _ _ _
      have hn0 : 0 ≤ (n : ℝ) / N := by positivity
      have hN0 : 0 < 1 / N := by positivity
      have hN2 : 1 / N ≤ 1 := (div_le_one (by positivity)).2 hN1
      have e2 : s / N = 1 / N * s := by ring
      set A := 2 * (Q * ε) + (Q * ε) ^ n * (2 * (ε ^ K)⁻¹)
      have hA : 0 ≤ A := by positivity
      have st := step_square (t := (3 - n / N) * s) (t' := (3 - (n + 1) / N) * s) (c := s / N)
        hC.le hε.le (by positivity)
        (e2.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hnN, e1, hn0]) hs.le))
        (le_of_eq (by rw [e2, e1]; ring)) hA
        (fun y hy => h y (hy.trans (Hoelder.openSquare_mono x
          (mul_le_mul_of_nonneg_right (sub_le_self _ hn0) hs.le)))) (ih (by omega))
      have ht' : 0 < (3 - ((n : ℝ) + 1) / N) * s := mul_pos (by linarith only [hnN]) hs
      have ht3 : (3 - ((n : ℝ) + 1) / N) * s ≤ 3 * s :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hs.le
      refine (avgNorm_le_sup ht' 2 ((hfc.mono (Hoelder.openSquare_mono x ht3)
        ).aestronglyMeasurable (isOpen_openSquare _ _).measurableSet) st).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have e3 : (3 - n / N) * s / (s / N) ≤ 3 * N := by
        rw [mul_div_assoc, div_div_cancel₀ hs.ne']
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hn0) (by positivity)
      have e4 : C * ε * (1 + (3 - n / N) * s / (s / N) * A) ≤ Q * ε * (1 + A) := by
        have hCε : 0 ≤ C * ε := mul_nonneg hC.le hε.le
        calc _ ≤ C * ε * (1 + 3 * N * A) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right e3 hA)) hCε
          _ ≤ C * ε * (3 * N * 1 + 3 * N * A) :=
              mul_le_mul_of_nonneg_left (add_le_add (by linarith only [hN1]) le_rfl) hCε
          _ = _ := by rw [hQ]; ring
      refine e4.trans ?_
      have e5 : 0 ≤ (Q * ε) ^ n * (2 * (ε ^ K)⁻¹) := by positivity
      have e6 : 0 < Q * ε := by positivity
      have e7 : Q * ε * (2 * (Q * ε)) ≤ Q * ε * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hq]) e6.le
      rw [pow_succ]
      simp only [A]
      linarith only [e7]
  have h1 := key (K + 1) le_rfl
  have e1 : ((K + 1 : ℕ) : ℝ) / N = 1 := by
    rw [hN]; push_cast; exact div_self (by positivity)
  have e2 : (3 - 1 : ℝ) = 2 := by norm_num
  rw [e1, e2] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have e3 : (Q * ε) ^ (K + 1) * (2 * (ε ^ K)⁻¹) = 2 * (Q ^ (K + 1) * ε) := by
    rw [mul_pow, pow_succ ε]; field_simp
  rw [e3]
  linarith only [hq, hq']

/-- The bound for `κ` from those for its gradient and its integral against the weight. -/
lemma exists_stream_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l B : ℝ) (f : Plane → ℝ)
    (Df : Plane → Plane), 0 < l → 0 ≤ B → IsH1 (openSquare z l) f Df →
    ENNReal.ofReal l * negNorm (1 / 10) z l Df ≤ ENNReal.ofReal B →
    |∫ y in openSquare z l, weight z l y * f y| ≤ B * l ^ 2 →
    funNorm (1 / 10) z l f Df ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨C, hC, H⟩ := TK.NormsGradient.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨m, hm, Hm⟩ := exists_mass
  refine ⟨C + (1 + C) / m + 1, by positivity, ?_⟩
  intro z l B f Df hl hB hf hD hw
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  set c := ⨍ y in openSquare z l, f y with hc
  have hfc : MemLp (fun y => f y - c) 2 (volume.restrict (openSquare z l)) :=
    hf.memLp.sub (memLp_const c)
  have h1 : avgNorm 2 z l (fun y => f y - c) ≤ ENNReal.ofReal (C * B) := by
    refine (H z l hl f Df hf).2.1.trans ?_
    rw [ENNReal.ofReal_mul hC.le, mul_assoc, ENNReal.ofReal_mul hC.le]
    gcongr
  have hT := isTest_weight (y := z) hl
  -- the mean against the weight
  have h2 : |∫ y in openSquare z l, weight z l y * (f y - c)| ≤ C * B * l ^ 2 := by
    have a1 : (1 : ℝ) ≤ 2 := by norm_num
    have a2 : |⨍ y in openSquare z l, ⟪f y - c, weight z l y⟫| ≤ C * B * 1 := by
      have b1 : ENNReal.ofReal (⨍ y in openSquare z l, ‖f y - c‖) ≤ avgNorm 2 z l
          (fun y => f y - c) := by
        have hP := isProbabilityMeasure_squareMeasure (z := z) hl
        have hM := (memLp_squareMeasure_iff hl).2 hfc
        rw [setAverage_eq_integral, ofReal_integral_norm_eq_lintegral_enorm
          (hM.integrable one_le_two), ← eLpNorm_one_eq_lintegral_enorm hM.aestronglyMeasurable]
        exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      have b2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (b1.trans h1)
      refine le_trans ?_ (b2.trans_eq (mul_one _).symm)
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (.of_forall fun _ => abs_nonneg _) (hfc.integrable one_le_two).norm
        (.of_forall fun y => ?_))
      change |⟪f y - c, weight z l y⟫| ≤ ‖f y - c‖
      have a4 : ⟪f y - c, weight z l y⟫ = weight z l y * (f y - c) := by simp
      rw [a4, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le z l y)
    rw [setAverage_eq, FracNorms.volume_real_square hl, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at a2
    have a3 : ∫ y in openSquare z l, ⟪f y - c, weight z l y⟫ =
        ∫ y in openSquare z l, weight z l y * (f y - c) :=
      integral_congr_ae (.of_forall fun y => by simp)
    rw [a3] at a2
    linarith only [a2]
  have h3 : ∫ y in openSquare z l, weight z l y * (f y - c) =
      (∫ y in openSquare z l, weight z l y * f y) - m * l ^ 2 * c := by
    rw [← Hm z l hl, ← integral_mul_const, ← integral_sub]
    · simp only [mul_sub]
    · exact (hT.memLp 2 _).integrable_mul hf.memLp
    · exact (hT.memLp 2 _).integrable_mul (q := 2) (memLp_const c)
  have h4 : |c| ≤ (1 + C) / m * B := by
    rw [h3] at h2
    have a1 : |m * l ^ 2 * c| ≤ (1 + C) * B * l ^ 2 := by
      have := abs_sub_abs_le_abs_sub (m * l ^ 2 * c) (∫ y in openSquare z l, weight z l y * f y)
      rw [abs_sub_comm] at this
      linarith only [this, h2, hw]
    rw [abs_mul, abs_of_pos (by positivity : 0 < m * l ^ 2)] at a1
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < l ^ 2)
    linarith only [a1]
  have h5 : avgNorm 2 z l f ≤ ENNReal.ofReal (C * B) + ENNReal.ofReal ((1 + C) / m * B) := by
    have a1 : avgNorm 2 z l f ≤ avgNorm 2 z l (fun y => f y - c) + avgNorm 2 z l fun _ => c := by
      have := eLpNorm_add_le (μ := squareMeasure z l) (f := fun y => f y - c) (g := fun _ => c)
        (p := 2) one_le_two
      have e : ((fun y => f y - c) + fun _ => c) = f := by funext y; simp
      rwa [e] at this
    exact a1.trans (add_le_add h1 (avgNorm_le_sup hl 2 aestronglyMeasurable_const fun _ _ => h4))
  refine (add_le_add h5 hD).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hB]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TransferPf

open Norms TransferPf in
/-- (12.15), §12.3, from the step (12.16). -/
theorem Excess.GaugeRatio.proof_of (hQ : Excess.QuotientStep.Stmt) : Excess.GaugeRatio.Stmt := by
  obtain ⟨C₆, ε₆, h₆, hε₆, H₆⟩ := hQ (1 / 6) (by norm_num)
  obtain ⟨D, hD, HD⟩ := exists_small_data (ℓ := 1 / 2) (by norm_num)
  obtain ⟨C₂, h₂, H₂⟩ := TK.Interior.proof 1
  obtain ⟨C₃, h₃, H₃⟩ := exists_weight_bound'
  obtain ⟨C₄, h₄, H₄⟩ := exists_rot_bound
  obtain ⟨C₅, h₅, H₅⟩ := exists_stream_bound
  set B₁ := 5 * C₆ + D
  set B₂ := C₂ * B₁
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  set B₃ := C₄ * (6 + 5 * C₆ + 4 * B₂) + 2 * C₃
  have hB₃ : 0 < B₃ := by positivity
  refine ⟨5 * C₆ + B₂ + C₅ * B₃, by positivity, fun K => ?_⟩
  have hK : (0 : ℝ) < 3 * K + 3 := by positivity
  obtain ⟨C₁, ε₁, h₁, hε₁, H₁⟩ := hQ (1 / (3 * K + 3))
    ⟨by positivity, (div_le_one hK).2 (by linarith only [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])⟩
  set Q := 3 * ((K : ℝ) + 1) * C₁
  have hQ0 : 0 < Q := by positivity
  refine ⟨min (min (min ε₆ ε₁) (min 1 D⁻¹)) (min (min (1 / (4 * Q)) (1 / (4 * Q ^ (K + 1))))
    B₂⁻¹), by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hK0
  have hε0 := hε.1
  obtain ⟨⟨⟨e6, e1⟩, e2, eD⟩, ⟨eQ, eQ'⟩, eB⟩ := by simpa only [mem_Ioc, le_min_iff] using hε.2
  have hDε : D * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left eD hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at this
  have hBε : B₂ * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left eB hB₂.le
    rwa [mul_inv_cancel₀ hB₂.ne'] at this
  have hQε : Q * ε ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at eQ; linarith only [eQ]
  have hQε' : Q ^ (K + 1) * ε ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at eQ'; linarith only [eQ']
  set f : Plane → ℝ := fun y => ρ y / ρ' y - 1 with hf
  have hO := isOpen_openSquare x (3 * s)
  have hfc : ContinuousOn f (openSquare x (3 * s)) := (continuousOn_quot h).sub continuousOn_const
  -- the iteration
  have a0 : avgNorm 2 x (3 * s) f ≤ ENNReal.ofReal (2 * (ε ^ K)⁻¹) := by
    have b1 : avgNorm 2 x (3 * s) f ≤ avgNorm 2 x (3 * s) (fun y => ρ y / ρ' y) +
        avgNorm 2 x (3 * s) (fun _ => (1 : ℝ)) :=
      eLpNorm_sub_le one_le_two
    have b2 : avgNorm 2 x (3 * s) (fun _ => (1 : ℝ)) ≤ ENNReal.ofReal 1 :=
      avgNorm_le_sup (by positivity) 2 aestronglyMeasurable_const fun _ _ => by simp
    refine (b1.trans (add_le_add hK0 b2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ (ε ^ K)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hε0.le e2)
    linarith only [this]
  have a1 : avgNorm 2 x (2 * s) f ≤ ENNReal.ofReal 1 := by
    refine iterate_step K h₁ hε0 hs hQε hQε' hfc (fun y hy => ?_) a0
    have e0 : s / ((K : ℝ) + 1) = 3 * (1 / (3 * K + 3) * s) := by field_simp
    rw [e0] at hy ⊢
    exact H₁ ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e1⟩ hσ hs hsr h y hy
  have a2 : ∀ y ∈ openSquare x (3 / 2 * s), |f y| ≤ 5 * C₆ * ε := by
    have b1 := step_square (x := x) (t := 2 * s) (t' := 3 / 2 * s) (c := s / 2) (f := f) h₆.le
      hε0.le (by positivity) (by linarith only [hs]) (le_of_eq (by ring)) zero_le_one
      (fun y hy => by
        have e0 : s / 2 = 3 * (1 / 6 * s) := by ring
        rw [e0] at hy ⊢
        exact H₆ ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e6⟩ hσ hs hsr h y
          (hy.trans (Hoelder.openSquare_mono x (by linarith only [hs])))) a1
    intro y hy
    refine (b1 y hy).trans (le_of_eq ?_)
    field_simp; norm_num
  -- the interior estimate
  have n3 : 3 * (1 / 2 * s) = 3 / 2 * s := by ring
  have n2 : 2 * (1 / 2 * s) = s := by ring
  have hy : openSquare x (3 * (1 / 2 * s)) ⊆ openSquare x (3 * s) :=
      Hoelder.openSquare_mono x (by linarith only [hs])
  have hsub : openSquare x s ⊆ openSquare x (3 * s) :=
    Hoelder.openSquare_mono x (by linarith only [hs])
  have hsub' : openSquare x s ⊆ openSquare x (3 / 2 * s) :=
    Hoelder.openSquare_mono x (by linarith only [hs])
  obtain ⟨d1, d2, d3⟩ := HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h x hy
  obtain ⟨Dχ, Dκ, q1, q2, q3, q4⟩ := quotient_data hs h
  have hO3 := isOpen_openSquare x (3 * (1 / 2 * s))
  have c3 := q1.mono hO3 hy
  have hcoef := (h.short.isCoeff.mono hy).neg
  have a3 : avgNorm 2 x (3 * (1 / 2 * s)) f ≤ ENNReal.ofReal (5 * C₆ * ε) := by
    refine avgNorm_le_sup (by positivity) 2 c3.memLp.aestronglyMeasurable fun y hy' => ?_
    rw [n3] at hy'; exact a2 y hy'
  obtain ⟨i1, i2⟩ := H₂ x (1 / 2 * s) σ (D * ε) ρ' (-k') e' (by positivity) hcoef hσ (by positivity)
    hDε d1 (d2.trans (ENNReal.ofReal_le_ofReal hDε)) 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun y => e' y - e y) f Dχ (B₁ * ε) (by positivity)
    (fun z l hz => c3.mono (isOpen_openSquare z l) (subset_closure.trans hz))
    (weakSol_mono hO hy q4) (by
      have e : B₁ * ε = 5 * C₆ * ε + D * ε := by ring
      rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]; exact add_le_add a3 d3)
  rw [n2] at i1 i2
  have j1 : funNorm (1 / 10) x s f Dχ ≤ ENNReal.ofReal (B₂ * ε) :=
    (le_add_right le_add_self).trans (i1.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
  have j2 : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => flux ρ' (-k') Dχ y - σ • Dχ y) ≤
      ENNReal.ofReal (2 * (B₂ * ε)) := by
    have b1 : ENNReal.ofReal s = ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 * s) := by
      rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    rw [b1, mul_assoc, ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul_right (i2.trans (ENNReal.ofReal_le_ofReal ?_)) _
    calc C₂ * (D * ε) * (B₁ * ε) ≤ C₂ * 1 * (B₁ * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDε h₂.le)
            (mul_nonneg hB₁.le hε0.le)
      _ = B₂ * ε := by ring
  have hOs := isOpen_openSquare x s
  have c1 := q1.mono hOs hsub
  have c2 := q2.mono hOs hsub
  have hcl : closure (openSquare x s) ⊆ openSquare x (3 * s) :=
    closure_square_subset x (by linarith only [hs])
  have me : MemLp e 2 (volume.restrict (openSquare x s)) :=
    memLp_of_continuousOn hcl h.long.contDiffOn.continuousOn 2
  have me' : MemLp e' 2 (volume.restrict (openSquare x s)) :=
    memLp_of_continuousOn hcl h.short.contDiffOn.continuousOn 2
  have mf : ∀ᵐ y ∂volume.restrict (openSquare x s), |f y| ≤ 5 * C₆ * ε := by
    filter_upwards [ae_restrict_mem hOs.measurableSet] with y hy
    exact a2 y (hsub' hy)
  have mfe : MemLp (fun y => f y • e' y) 2 (volume.restrict (openSquare x s)) :=
    memLp_mul_of_bound c1.memLp.aestronglyMeasurable mf me'
  have mfl : MemLp (fun y => flux ρ' (-k') Dχ y - σ • Dχ y) 2 (volume.restrict (openSquare x s)) :=
    ((h.short.isCoeff.mono hsub).neg.memLp_flux c1.gradMemLp).sub (c1.gradMemLp.const_smul σ)
  have mD : MemLp (fun y => σ • Dχ y) 2 (volume.restrict (openSquare x s)) :=
    c1.gradMemLp.const_smul σ
  -- the gradient of the stream function
  have j3 : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => rot (Dκ y)) ≤
      ENNReal.ofReal ((6 + 5 * C₆ + 4 * B₂) * ε) := by
    have b0 : (fun y => rot (Dκ y)) =ᵐ[volume.restrict (openSquare x s)] fun y =>
        ((e y - e' y) - f y • e' y) - ((flux ρ' (-k') Dχ y - σ • Dχ y) + σ • Dχ y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub q3] with y hy
      rw [hy, hf]
      simp only [sub_smul, one_smul]
      abel
    have b1 : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => e y - e' y) ≤
        ENNReal.ofReal (6 * ε) := by
      have w := (holderNorm_bounds (by positivity) (by positivity)
        (source_holder h hε0.le hs hsr)).1
      have w1 := negNorm_le_sup (z := x) (l := s) (M := 6 * ε / s) hs (me.sub me') fun y hy => by
        change ‖e y - e' y‖ ≤ _
        rw [le_div_iff₀ hs, mul_comm, norm_sub_rev]
        have := w y (hsub hy)
        rwa [norm_smul, Real.norm_of_nonneg hs.le] at this
      refine (mul_le_mul_right w1 _).trans ?_
      rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    have b2 : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => f y • e' y) ≤
        ENNReal.ofReal (5 * C₆ * ε) := by
      have w := (short_bounds h hε0.le hs).1
      have w1 := negNorm_le_sup (z := x) (l := s) (M := 5 * C₆ * ε / s) hs mfe fun y hy => by
        have w2 := w y (hsub hy)
        rw [norm_smul, Real.norm_of_nonneg hs.le] at w2
        rw [le_div_iff₀ hs, norm_smul, mul_assoc]
        calc ‖f y‖ * (‖e' y‖ * s) ≤ 5 * C₆ * ε * 1 :=
              mul_le_mul (a2 y (hsub' hy)) ((mul_comm _ _).trans_le (w2.trans e2)) (by positivity)
                (by positivity)
          _ = _ := mul_one _
      refine (mul_le_mul_right w1 _).trans ?_
      rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    have b3 : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => σ • Dχ y) ≤
        ENNReal.ofReal (2 * (B₂ * ε)) := by
      have hσ0 : 0 ≤ σ := by linarith only [hσ.1]
      refine (mul_le_mul_right (negNorm_const_smul_le hs _ σ Dχ) _).trans ?_
      rw [mul_left_comm, Real.enorm_eq_ofReal hσ0, ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hσ.2) (le_add_self.trans j1)
    rw [negNorm_congr _ b0]
    refine (mul_le_mul_right ((negNorm_sub_le _ ((me.sub me').sub mfe) (mfl.add mD)).trans
      (add_le_add (negNorm_sub_le _ (me.sub me') mfe) (negNorm_add_le _ mfl mD))) _).trans ?_
    rw [mul_add, mul_add, mul_add]
    refine (add_le_add (add_le_add b1 b2) (add_le_add j2 b3)).trans ?_
    have n1 : 0 ≤ 6 * ε := mul_nonneg (by norm_num) hε0.le
    have n2 : 0 ≤ 5 * C₆ * ε := mul_nonneg (mul_nonneg (by norm_num) h₆.le) hε0.le
    have n3 : 0 ≤ 2 * (B₂ * ε) := mul_nonneg zero_le_two (mul_nonneg hB₂.le hε0.le)
    rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add n3 n3,
      ← ENNReal.ofReal_add (add_nonneg n1 n2) (add_nonneg n3 n3)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have j4 : ENNReal.ofReal s * negNorm (1 / 10) x s Dκ ≤ ENNReal.ofReal (B₃ * ε) := by
    refine (mul_le_mul_right (negNorm_of_rot (H₄ x s hs)) _).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_right j3 _).trans ?_
    rw [← ENNReal.ofReal_mul h₄.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 2 * C₃ * ε := by positivity
    simp only [B₃]
    linarith only [this]
  have j5 : |∫ y in openSquare x s, weight x s y * (k y - ρ y / ρ' y * k' y)| ≤
      B₃ * ε * s ^ 2 := by
    have w := (H₃ ε σ s r 1 1 x x β e e' Dχ ρ k ρ' k' f hε0 hs one_pos (by norm_num) zero_le_one h
      (by rwa [one_mul]) (by rwa [one_mul]) (by
        rw [one_mul]; exact j1.trans (ENNReal.ofReal_le_ofReal hBε))).2
    rw [one_mul] at w
    rw [setIntegral_congr_fun hOs.measurableSet (g := fun y => weight x s y *
      (curl (diffField r s x e e') y - f y * (s ^ 2 * curl e' y))) fun y hy => by
        simp only [hf]; rw [stream_quot h (hsub hy)]]
    refine w.trans ?_
    have : 0 ≤ C₄ * (6 + 5 * C₆ + 4 * B₂) * (ε * s ^ 2) := by positivity
    simp only [B₃]
    linarith only [this]
  have j6 := H₅ x s (B₃ * ε) _ Dκ hs (by positivity) c2 j4 j5
  refine ⟨fun y hy => (a2 y hy).trans ?_, ⟨Dχ, c1, j1.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    ⟨Dκ, c2, j6.trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hB₂, mul_pos h₅ hB₃]) hε0.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [h₆, mul_pos h₅ hB₃]) hε0.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₆, hB₂]) hε0.le

end PlanarDrift
