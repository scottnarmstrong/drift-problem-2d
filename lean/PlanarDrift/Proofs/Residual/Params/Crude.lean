module

public import PlanarDrift.Proofs.Bg.Kernels.Radial
public import PlanarDrift.Proofs.Residual.Params.CrudeDet
public import PlanarDrift.Proofs.Residual.Params.Params
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Residual.AllScales

/-! `Residual.Crude`, (a) of Step 1 of Lemma 11.10, §11.5: Markov's inequality for the third
power of `Y^{2000}`, whose expectation is finite by Proposition 4.9 of order `6000`. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace ResParams

lemma add_four_pow_le (a b c d : ℝ≥0∞) (n : ℕ) :
    (a + b + c + d) ^ n ≤ 4 ^ n * (a ^ n + b ^ n + c ^ n + d ^ n) := by
  obtain ⟨m, hm, ha, hb, hc, hd⟩ : ∃ m, m ^ n ≤ a ^ n + b ^ n + c ^ n + d ^ n ∧
      a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m := by
    refine ⟨max (max a b) (max c d), ?_, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
    rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
    · rcases max_choice a b with h' | h' <;> rw [h']
      · exact le_add_right (le_add_right (le_add_right le_rfl))
      · exact le_add_right (le_add_right (le_add_left le_rfl))
    · rcases max_choice c d with h' | h' <;> rw [h']
      · exact le_add_right (le_add_left le_rfl)
      · exact le_add_left le_rfl
  have h4 : a + b + c + d ≤ 4 * m := by
    refine (add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq ?_
    ring
  calc (a + b + c + d) ^ n ≤ (4 * m) ^ n := pow_le_pow_left' h4 n
    _ = 4 ^ n * m ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_right hm _

/-- The moment of `F` at one point, from p.moments. -/
lemma crudeF_moment {μ : Measure Drift} [IsProbabilityMeasure μ] {η r g B : ℝ} (hr : 0 < r)
    {n : ℕ} (y : Plane)
    (hM : ∫⁻ b : Drift, (ENNReal.ofReal (density η b r (r • y) ^ (n : ℝ)) +
        ENNReal.ofReal (density η b r (r • y) ^ (-(n : ℝ))) +
        ENNReal.ofReal (|stream η b r (r • y)| ^ (n : ℝ)) +
        residualNorm η r (r • y) b ^ (n : ℝ)) ∂μ ≤ ENNReal.ofReal (g ^ (-B))) :
    ∫⁻ b : Drift, ENNReal.ofReal (crudeF η r b y) ^ n ∂μ ≤
      4 ^ n * (ENNReal.ofReal (g ^ (-B)) + 1) := by
  have hpt : ∀ b : Drift, ENNReal.ofReal (crudeF η r b y) ^ n ≤
      4 ^ n * ((ENNReal.ofReal (density η b r (r • y) ^ (n : ℝ)) +
        ENNReal.ofReal (density η b r (r • y) ^ (-(n : ℝ))) +
        ENNReal.ofReal (|stream η b r (r • y)| ^ (n : ℝ)) +
        residualNorm η r (r • y) b ^ (n : ℝ)) + 1) := by
    intro b
    have hρ := density_nonneg' η b r (r • y)
    have hsup : ‖r • residual η b r (r • y)‖ₑ ≤ residualNorm η r (r • y) b := by
      refine le_trans ?_ le_self_add
      refine le_iSup₂ (f := fun x (_ : x ∈ openSquare (r • y) r) => ‖r • residual η b r x‖ₑ)
        (r • y) ?_
      intro i
      simpa using half_pos hr
    have e : ENNReal.ofReal (crudeF η r b y) = ENNReal.ofReal (density η b r (r • y)) + 1 +
        ENNReal.ofReal |stream η b r (r • y)| + ‖r • residual η b r (r • y)‖ₑ := by
      rw [crudeF, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ENNReal.ofReal_add hρ zero_le_one, ENNReal.ofReal_one, ofReal_norm]
    rw [e]
    refine (add_four_pow_le _ _ _ _ n).trans (mul_le_mul_right ?_ _)
    rw [one_pow, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← rpow_natCast, ← rpow_natCast]
    have h1 : ‖r • residual η b r (r • y)‖ₑ ^ n ≤ residualNorm η r (r • y) b ^ (n : ℝ) := by
      rw [ENNReal.rpow_natCast]; exact pow_le_pow_left' hsup n
    set a := ENNReal.ofReal (density η b r (r • y) ^ (n : ℝ))
    set a' := ENNReal.ofReal (density η b r (r • y) ^ (-(n : ℝ)))
    set c := ENNReal.ofReal (|stream η b r (r • y)| ^ (n : ℝ))
    calc a + 1 + c + ‖r • residual η b r (r • y)‖ₑ ^ n
        ≤ a + 1 + c + residualNorm η r (r • y) b ^ (n : ℝ) := add_le_add le_rfl h1
      _ = (a + c + residualNorm η r (r • y) b ^ (n : ℝ)) + 1 := by ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_self_add le_rfl) le_rfl) le_rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),
    lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  exact mul_le_mul_right (add_le_add hM le_rfl) _

/-- The third power of `Y^n` has a finite expectation. -/
lemma crudeI_moment {μ : Measure Drift} [IsProbabilityMeasure μ] {η r : ℝ} {n : ℕ} {K : ℝ≥0∞}
    (hF : Measurable fun q : Drift × Plane => crudeF η r q.1 q.2)
    (hK : ∀ y, ∫⁻ b : Drift, ENNReal.ofReal (crudeF η r b y) ^ (3 * n) ∂μ ≤ K) :
    ∫⁻ b : Drift, crudeI n η r b ^ 3 ∂μ ≤
      (∫⁻ y : Plane, ENNReal.ofReal (exp (-(‖y‖ / 16))) ^ n) ^ 3 * K := by
  set W : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (exp (-(‖y‖ / 16))) ^ n with hWdef
  have hW : Measurable W := by fun_prop
  have hf : ∀ b : Drift, Measurable fun y => ENNReal.ofReal (crudeF η r b y) := fun b =>
    (hF.comp measurable_prodMk_left).ennreal_ofReal
  have hjoint : Measurable fun q : Drift × Plane =>
      W q.2 * ENNReal.ofReal (crudeF η r q.1 q.2) ^ (3 * n) :=
    (hW.comp measurable_snd).mul (hF.ennreal_ofReal.pow_const _)
  have hpt : ∀ b : Drift, crudeI n η r b ^ 3 ≤
      (∫⁻ y, W y) ^ 2 * ∫⁻ y, W y * ENNReal.ofReal (crudeF η r b y) ^ (3 * n) := by
    intro b
    set f := fun y => ENNReal.ofReal (crudeF η r b y) with hfdef
    have hfm : Measurable f := hf b
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
      (f := fun y => W y * f y ^ (3 * n)) (g := W) (p := 1 / 3) (q := 2 / 3)
      (hW.mul (hfm.pow_const _)).aemeasurable hW.aemeasurable
      (by norm_num) (by norm_num) (by norm_num)
    have e : ∀ y, (W y * f y ^ (3 * n)) ^ (1 / 3 : ℝ) * W y ^ (2 / 3 : ℝ) =
        (ENNReal.ofReal (exp (-(‖y‖ / 16))) * f y) ^ n := by
      intro y
      have h3 : (f y ^ (3 * n)) ^ (1 / 3 : ℝ) = f y ^ n := by
        have e3 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
        rw [mul_comm, pow_mul, e3, ENNReal.pow_rpow_inv_natCast three_ne_zero]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h3, mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), mul_pow]
      norm_num [hWdef]
    rw [lintegral_congr e] at h
    have h3 := pow_le_pow_left' h 3
    have e2 : ∀ (X : ℝ≥0∞) (k : ℕ), (X ^ ((k : ℝ) / 3)) ^ 3 = X ^ k := fun X k => by
      rw [← ENNReal.rpow_natCast (X ^ ((k : ℝ) / 3)) 3, ← ENNReal.rpow_mul,
        show (k : ℝ) / 3 * ((3 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, ENNReal.rpow_natCast]
    have e3 := e2 (∫⁻ y, W y * f y ^ (3 * n)) 1
    have e4 := e2 (∫⁻ y, W y) 2
    rw [Nat.cast_one, pow_one] at e3
    rw [Nat.cast_ofNat] at e4
    rw [mul_pow, e3, e4, mul_comm] at h3
    exact h3
  refine (lintegral_mono hpt).trans ?_
  have hm : Measurable fun b : Drift =>
      ∫⁻ y, W y * ENNReal.ofReal (crudeF η r b y) ^ (3 * n) := hjoint.lintegral_prod_right'
  rw [lintegral_const_mul _ hm, lintegral_lintegral_swap hjoint.aemeasurable]
  have h1 : ∫⁻ y, ∫⁻ b : Drift, W y * ENNReal.ofReal (crudeF η r b y) ^ (3 * n) ∂μ ≤
      (∫⁻ y, W y) * K := by
    rw [← lintegral_mul_const _ hW]
    refine lintegral_mono fun y => ?_
    have hm2 : Measurable fun b : Drift => ENNReal.ofReal (crudeF η r b y) ^ (3 * n) :=
      (hF.comp measurable_prodMk_right).ennreal_ofReal.pow_const _
    rw [lintegral_const_mul _ hm2]
    exact mul_le_mul_right (hK y) _
  refine (mul_le_mul_right h1 _).trans_eq ?_
  ring

lemma weight_ne_top {m : ℕ} (hm : m ≠ 0) :
    ∫⁻ y : Plane, ENNReal.ofReal (exp (-(‖y‖ / 16))) ^ m ≠ ∞ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := Kernels.integrable_norm_rpow_mul_exp (a := 0) (c := (m : ℝ) / 16) two_pos
    (by positivity)
  have e : ∀ y : Plane, ENNReal.ofReal (exp (-(‖y‖ / 16))) ^ m =
      ENNReal.ofReal (‖y‖ ^ (-(0 : ℝ)) * exp (-((m : ℝ) / 16 * ‖y‖))) := by
    intro y
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, neg_zero, rpow_zero, one_mul]
    congr 2
    ring
  rw [lintegral_congr e]
  exact h.lintegral_lt_top.ne

end ResParams

open ResParams in
/-- `u.CU.crude`, (a) of Step 1, from Proposition 4.9 of order `6000`, Proposition 4.3, (11.1) and
the
continuity of the gauge in the drift and the point. -/
theorem Residual.Crude.proof_of (hF : Flow.Running.Stmt) (hM : Density.Moments.Stmt)
    (hFl : Residual.Flux.Stmt) (hC : Model.Continuous.Stmt) : Residual.Crude.Stmt := by
  intro μ _ Q hμ
  obtain ⟨Cp, -, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2000 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) = 2000 := by rw [hm]; norm_num
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 3 * m := ⟨_, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  obtain ⟨B, PM, hB, hM⟩ := hM μ Q hμ n hn1
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞,
      K = (∫⁻ y : Plane, ENNReal.ofReal (exp (-(‖y‖ / 16))) ^ m) ^ 3 * 4 ^ n := ⟨_, rfl⟩
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (weight_ne_top hm0))
      (ENNReal.pow_ne_top (by norm_num))
  refine ⟨32, by norm_num, fun A hA => ?_⟩
  obtain ⟨P1, hpar⟩ := hpar A (1 / 1000) hA (by norm_num)
  refine ⟨max 1 (max B (max P1 PM)), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP, hPB, hP1, hPM⟩ := hP
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  obtain ⟨e2, he2, hM⟩ := hM Cst P hCst hPM
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 0 < g ∧ g ≤ 1 ∧ 2 * K.toReal * g ≤ 1 := by
    refine eventually_pos.and ((eventually_le one_pos).and ?_)
    exact (eventually_const_mul_rpow_le (2 * K.toReal) one_pos one_pos).mono fun g h => by
      rwa [rpow_one] at h
  obtain ⟨e3, he3, h3⟩ := exists_eta_of_eventually ev hμ.nondegenerate
  refine ⟨1, min 1 (min e1 (min e2 e3)), le_rfl,
    lt_min one_pos (lt_min he1 (lt_min he2 he3)), ?_⟩
  intro η hη R hR hInd r hr
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, n1, n2, n3⟩ := hη
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 n0 (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith
  have hreg := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  have hM := hM η ⟨hη0, n2⟩ R hR1 hInd r ⟨hr1, hr.2⟩
  obtain ⟨hg0, hg1, hgK⟩ := h3 η ⟨hη0, n3⟩ r
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : S.g = coupling η Q r := by rw [hS]; rfl
  have eμ : S.μ = μ := by rw [hS]
  have eη : S.η = η := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS] at hreg ⊢
  clear hS
  rw [eμ, eg, eP]
  set g : ℝ := coupling η Q r with hg
  obtain ⟨hcρ, hce, hck, -, -⟩ := hC η r hη0.le hr0
  have hjoint : Continuous fun q : Drift × Plane => crudeF η r q.1 q.2 := by
    have hmap : Continuous fun q : Drift × Plane => (q.1, r • q.2) :=
      continuous_fst.prodMk (continuous_snd.const_smul r)
    have h1 := hcρ.comp hmap
    have h2 := hce.comp hmap
    have h3 := hck.comp hmap
    exact ((h1.add continuous_const).add h3.abs).add (h2.const_smul r).norm
  -- the event
  have hsub : {b : Drift | ¬S.CrudeBounds 32 b} ⊆
      {b : Drift | (ENNReal.ofReal (g ^ (-(P / 1000))) ^ m) ^ 3 ≤ crudeI m η r b ^ 3} := by
    intro b hb
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    have h1 : crudeI m η r b ≤ ENNReal.ofReal (g ^ (-(P / 1000))) ^ m :=
      (lt_of_pow_lt_pow_left' 3 hnot).le
    have hsec : Continuous fun y : Plane => (b, y) := continuous_const.prodMk continuous_id
    have hρ : Continuous fun y : Plane => density η b r y := by
      have := hcρ.comp hsec
      exact this
    have hFm : Measurable fun y : Plane => crudeF η r b y := by
      have := hjoint.comp hsec
      exact this.measurable
    subst eη er
    exact hb (crudeBounds_of_le hm hη0 hr0 hreg.g_pos hreg.σ_mem hFl hρ hFm
      (by rw [eg, eP]; exact h1))
  have hmom : ∫⁻ b : Drift, crudeI m η r b ^ 3 ∂μ ≤ K * (ENNReal.ofReal (g ^ (-B)) + 1) := by
    refine (crudeI_moment hjoint.measurable (K := 4 ^ n * (ENNReal.ofReal (g ^ (-B)) + 1))
      fun y => ?_).trans_eq (by rw [hK]; ring)
    rw [← hn]
    exact crudeF_moment hr0 y (hM (r • y) (r • y))
  have hImeas : Measurable fun b : Drift => crudeI m η r b ^ 3 := by
    have h1 : Measurable fun q : Drift × Plane =>
        (ENNReal.ofReal (exp (-(‖q.2‖ / 16))) * ENNReal.ofReal (crudeF η r q.1 q.2)) ^ m := by
      have h2 := hjoint.measurable.ennreal_ofReal
      have h3 : Measurable fun q : Drift × Plane => ENNReal.ofReal (exp (-(‖q.2‖ / 16))) := by
        fun_prop
      exact (h3.mul h2).pow_const _
    exact (h1.lintegral_prod_right').pow_const _
  set Y : ℝ := g ^ (-(P / 1000)) with hY
  have hY0 : 0 < Y := rpow_pos_of_pos hg0 _
  have eY : (ENNReal.ofReal Y ^ m) ^ 3 = ENNReal.ofReal (g ^ (-(6 * P))) := by
    rw [← pow_mul, ← ENNReal.ofReal_pow hY0.le, hY, ← rpow_mul_natCast hg0.le]
    congr 2
    rw [Nat.cast_mul, hmR]
    push_cast
    ring
  rw [eY] at hsub
  have hε : ENNReal.ofReal (g ^ (-(6 * P))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (rpow_pos_of_pos hg0 _)).ne'
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div hImeas.aemeasurable hε ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hmom _).trans ?_
  rw [← ENNReal.ofReal_toReal hKtop, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (rpow_nonneg hg0.le _) zero_le_one,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos hg0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_neg hg0.le (6 * P), div_inv_eq_mul]
  have h1 : g ^ (-B) + 1 ≤ 2 * g ^ (-P) := by
    have a1 : g ^ (-B) ≤ g ^ (-P) := rpow_le_rpow_of_exponent_ge hg0 hg1 (by linarith)
    have a2 : 1 ≤ g ^ (-P) := one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by linarith)
    linarith
  have hgP : g ^ P ≤ g := by
    refine (rpow_le_rpow_of_exponent_ge hg0 hg1 hP).trans_eq (rpow_one g)
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  calc K.toReal * (g ^ (-B) + 1) * g ^ (6 * P)
      ≤ K.toReal * (2 * g ^ (-P)) * g ^ (6 * P) := by
        have := rpow_nonneg hg0.le (6 * P)
        gcongr
    _ = g ^ (4 * P) * (2 * K.toReal * g ^ P) := by
        have e : g ^ (-P) * g ^ (6 * P) = g ^ (4 * P) * g ^ P := by
          rw [← rpow_add hg0, ← rpow_add hg0]; ring_nf
        linear_combination (2 * K.toReal) * e
    _ ≤ g ^ (4 * P) * 1 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hgK) (rpow_nonneg hg0.le _)
        exact mul_le_mul_of_nonneg_left hgP (by positivity)
    _ = _ := mul_one _

end PlanarDrift
