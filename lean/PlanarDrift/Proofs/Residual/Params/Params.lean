module

public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Statements.Flow.Main

/-! `Residual.Params`, §11.4 (`u.CU.params`): the inequalities between the parameters of
Section 11. Proposition 4.3 (`Flow.Running`) is used for the running diffusivity. -/

public section

open Filter Topology Set Real MeasureTheory

namespace PlanarDrift

namespace ResParams

/-- All conditions on the number `g` which are used: they hold for all small `g > 0`. -/
structure Small (C A Cst P ε g : ℝ) : Prop where
  pos : 0 < g
  le_one : g ≤ 1
  le_eps : g ≤ ε
  eps_log : ε⁻¹ ≤ log g⁻¹
  one_log : 1 ≤ log g⁻¹
  length : (ε⁻¹ + 2) * C ^ (1 / 5 : ℝ) * g ^ (1 / 10 : ℝ) ≤ 1
  half : 2 * g ^ (1 / 40 : ℝ) ≤ 1
  delta : A * Cst * (A * P + 2) ^ 2 * √P / ε * log g⁻¹ ^ 3 * g ^ (1 / 2 : ℝ) ≤ 1
  sigma : C * g ^ (3 / 5 : ℝ) ≤ 1 / 2
  diff : C * g ^ (1 / 10 : ℝ) ≤ 1
  ratio : P ^ 2 * log g⁻¹ * g ≤ 1
  count : 2 * (A * P + 2) * log g⁻¹ * g ≤ 1
  r₀ : 2 * g ^ (3 / 20 : ℝ) ≤ 1

lemma eventually_small (C A Cst P : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), Small C A Cst P ε g := by
  have h1 : ∀ (c : ℝ) (k : ℕ) {a : ℝ}, 0 < a →
      ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), c * log g⁻¹ ^ k * g ^ a ≤ 1 := fun c k a ha =>
    (eventually_log_pow_mul_rpow_le c k ha).mono fun g h => by rwa [rpow_zero] at h
  filter_upwards [eventually_pos, eventually_le one_pos, eventually_le hε,
    eventually_le_log_inv ε⁻¹, eventually_le_log_inv 1,
    eventually_const_mul_rpow_le ((ε⁻¹ + 2) * C ^ (1 / 5 : ℝ)) (a := 1 / 10) (by norm_num)
      one_pos,
    eventually_const_mul_rpow_le 2 (a := 1 / 40) (by norm_num) one_pos,
    h1 (A * Cst * (A * P + 2) ^ 2 * √P / ε) 3 (a := 1 / 2) (by norm_num),
    eventually_const_mul_rpow_le C (a := 3 / 5) (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_const_mul_rpow_le C (a := 1 / 10) (by norm_num) one_pos,
    h1 (P ^ 2) 1 (a := 1) one_pos, h1 (2 * (A * P + 2)) 1 (a := 1) one_pos,
    eventually_const_mul_rpow_le 2 (a := 3 / 20) (by norm_num) one_pos]
    with g a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  rw [pow_one, rpow_one] at a11 a12
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩

/-- `g⁻¹ = g₀⁻¹ + log r ≤ C r⁵` for `r ≥ η^{-2/5}`, §11.4. -/
lemma inv_coupling_le {η Q r C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hQ : 0 < Q)
    (hr : η ^ (-(2 / 5) : ℝ) ≤ r) (hC : 4 * π / Q + 1 ≤ C) :
    1 ≤ r ∧ (coupling η Q r)⁻¹ ≤ C * r ^ 5 := by
  have hr1 : 1 ≤ r := (one_le_rpow_of_pos_of_le_one_of_nonpos hη hη1 (by norm_num)).trans hr
  refine ⟨hr1, ?_⟩
  have h2 : (η ^ 2)⁻¹ ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (rpow_nonneg hη.le _) hr 5
    have e : (η ^ (-(2 / 5) : ℝ)) ^ 5 = (η ^ 2)⁻¹ := by
      rw [← rpow_natCast (η ^ (-(2 / 5) : ℝ)) 5, ← rpow_mul hη.le,
        show (-(2 / 5) : ℝ) * ((5 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hη.le,
        rpow_natCast]
    rwa [e] at h
  have h3 : log r ≤ r ^ 5 :=
    (log_le_self (zero_le_one.trans hr1)).trans (le_self_pow₀ hr1 (by norm_num))
  have h4 : (η ^ 2 * Q / (4 * π))⁻¹ ≤ 4 * π / Q * r ^ 5 := by
    have : (η ^ 2 * Q / (4 * π))⁻¹ = 4 * π / Q * (η ^ 2)⁻¹ := by
      rw [inv_div, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg zero_le_four pi_pos.le) hQ.le)
  rw [coupling_inv hr1]
  calc (η ^ 2 * Q / (4 * π))⁻¹ + log r ≤ 4 * π / Q * r ^ 5 + r ^ 5 := add_le_add h4 h3
    _ = (4 * π / Q + 1) * r ^ 5 := by ring
    _ ≤ C * r ^ 5 := mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hr1) 5)

/-- `g^{1/10} r ≥ ε⁻¹ + 2`. -/
lemma le_length {g C r ε : ℝ} (hg : 0 < g) (hC : 0 < C) (hr : 0 ≤ r)
    (h : g⁻¹ ≤ C * r ^ 5) (hs : (ε⁻¹ + 2) * C ^ (1 / 5 : ℝ) * g ^ (1 / 10 : ℝ) ≤ 1) :
    ε⁻¹ + 2 ≤ g ^ (1 / 10 : ℝ) * r := by
  have h5 : g ^ (-(1 / 5) : ℝ) ≤ C ^ (1 / 5 : ℝ) * r := by
    have := rpow_le_rpow (inv_nonneg.2 hg.le) h (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    rw [inv_rpow hg.le, ← rpow_neg hg.le, mul_rpow hC.le (by positivity), ← rpow_natCast r 5,
      ← rpow_mul hr] at this
    rwa [show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, rpow_one] at this
  have e : g ^ (1 / 10 : ℝ) * g ^ (1 / 10 : ℝ) * g ^ (-(1 / 5) : ℝ) = 1 := by
    rw [← rpow_add hg, ← rpow_add hg]; norm_num
  have hC5 : 0 < C ^ (1 / 5 : ℝ) := rpow_pos_of_pos hC _
  have h6 : 1 ≤ C ^ (1 / 5 : ℝ) * g ^ (1 / 10 : ℝ) * (g ^ (1 / 10 : ℝ) * r) := by
    calc (1 : ℝ) = g ^ (1 / 10 : ℝ) * g ^ (1 / 10 : ℝ) * g ^ (-(1 / 5) : ℝ) := e.symm
      _ ≤ g ^ (1 / 10 : ℝ) * g ^ (1 / 10 : ℝ) * (C ^ (1 / 5 : ℝ) * r) := by gcongr
      _ = _ := by ring
  have h7 : (ε⁻¹ + 2) * (C ^ (1 / 5 : ℝ) * g ^ (1 / 10 : ℝ)) ≤
      g ^ (1 / 10 : ℝ) * r * (C ^ (1 / 5 : ℝ) * g ^ (1 / 10 : ℝ)) := by
    rw [mul_comm (g ^ (1 / 10 : ℝ) * r), ← mul_assoc]
    exact hs.trans h6
  exact le_of_mul_le_mul_right h7 (by positivity)

/-- `g ≤ g_s ≤ 2g` and `g_s^P ≤ 2 g^P` for `g^{P/4} r ≤ s ≤ r`, §11.4. -/
lemma coupling_compare {η Q r s P : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hr : 1 ≤ r) (hs1 : 1 ≤ s)
    (hsr : s ≤ r) (hP : 1 ≤ P) (hs : coupling η Q r ^ (P / 4) * r ≤ s)
    (hx : P ^ 2 * log (coupling η Q r)⁻¹ * coupling η Q r ≤ 1)
    (hl : 0 ≤ log (coupling η Q r)⁻¹) :
    coupling η Q r ≤ coupling η Q s ∧ coupling η Q s ≤ 2 * coupling η Q r ∧
      coupling η Q s ^ P ≤ 2 * coupling η Q r ^ P := by
  have hg := coupling_pos hη hQ r
  have hgs := coupling_pos hη hQ s
  have hmono := coupling_anti hη hQ hsr
  set g := coupling η Q r with hgdef
  set x : ℝ := P / 4 * log g⁻¹ * g with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hPx : P * x ≤ 1 / 4 := by
    rw [show P * x = P ^ 2 * log g⁻¹ * g / 4 by rw [hxdef]; ring]
    exact div_le_div_of_nonneg_right hx zero_le_four
  have hx4 : x ≤ 1 / 4 := (le_mul_of_one_le_left hx0 hP).trans hPx
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 (hx4.trans (by norm_num))
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlow : g⁻¹ * (1 - x) ≤ (coupling η Q s)⁻¹ := by
    have h1 : log (g ^ (P / 4) * r) ≤ log s :=
      log_le_log (mul_pos (rpow_pos_of_pos hg _) hr0) hs
    rw [log_mul (rpow_pos_of_pos hg _).ne' hr0.ne', log_rpow hg] at h1
    have h2 : g⁻¹ = (η ^ 2 * Q / (4 * π))⁻¹ + log r := coupling_inv hr
    have h3 : g⁻¹ * (1 - x) = g⁻¹ - P / 4 * log g⁻¹ := by
      rw [hxdef, mul_sub, mul_one, mul_comm (P / 4 * log g⁻¹), inv_mul_cancel_left₀ hg.ne']
    rw [h3, coupling_inv hs1, log_inv]
    refine le_of_eq_of_le ?_ (add_le_add le_rfl h1)
    rw [h2]; ring
  have hup : coupling η Q s * (1 - x) ≤ g := by
    have := mul_le_mul_of_nonneg_left hlow (mul_nonneg hg.le hgs.le)
    have e1 : g * coupling η Q s * (g⁻¹ * (1 - x)) = coupling η Q s * (1 - x) := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hg.ne', one_mul]
    have e2 : g * coupling η Q s * (coupling η Q s)⁻¹ = g := mul_inv_cancel_right₀ hgs.ne' g
    rwa [e1, e2] at this
  refine ⟨hmono, ?_, ?_⟩
  · have h34 : coupling η Q s * (3 / 4) ≤ g :=
      (mul_le_mul_of_nonneg_left (le_sub_comm.1 (hx4.trans (by norm_num))) hgs.le).trans hup
    linear_combination (4 / 3 : ℝ) * h34 + (2 / 3 : ℝ) * hg.le
  · have hb : 1 + P * -x ≤ (1 + -x) ^ P :=
      one_add_mul_self_le_rpow_one_add (neg_le_neg (hx4.trans (by norm_num))) hP
    have hb' : 3 / 4 ≤ (1 - x) ^ P := by
      rw [sub_eq_add_neg]
      refine le_trans ?_ hb
      rw [mul_neg, ← sub_eq_add_neg]
      exact le_sub_comm.1 (hPx.trans (by norm_num))
    have h4 : coupling η Q s ^ P * (1 - x) ^ P ≤ g ^ P := by
      rw [← mul_rpow hgs.le h1x]
      exact rpow_le_rpow (mul_nonneg hgs.le h1x) hup (zero_le_one.trans hP)
    have h5 : coupling η Q s ^ P * (3 / 4) ≤ g ^ P :=
      (mul_le_mul_of_nonneg_left hb' (rpow_nonneg hgs.le _)).trans h4
    have := rpow_nonneg hg.le P
    linear_combination (4 / 3 : ℝ) * h5 + (2 / 3 : ℝ) * this

end ResParams

open ResParams in
/-- `u.CU.params`, §11.4, from p.flow. -/
theorem Residual.Params.proof_of (hF : Flow.Running.Stmt) : Residual.Params.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨CF, PF, hF⟩ := hF μ Q hμ
  obtain ⟨C, hC1, hC2⟩ : ∃ C : ℝ, 4 * π / Q + 1 ≤ C ∧ 2 * max CF 0 ≤ C :=
    ⟨max (4 * π / Q + 1) (2 * max CF 0), le_max_left _ _, le_max_right _ _⟩
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
  refine ⟨C, hC0, fun A ε hA hε => ⟨max 1 PF, fun Cst P hCst hP => ?_⟩⟩
  have hP1 : 1 ≤ P := (le_max_left _ _).trans hP
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst ((le_max_right _ _).trans hP)
  obtain ⟨η₂, hη₂, hsm⟩ := exists_eta_of_eventually (eventually_small C A Cst P hε) hQ
  refine ⟨1, min 1 (min η₁ η₂), le_rfl, lt_min one_pos (lt_min hη₁ hη₂), ?_⟩
  intro η hη R hR hInd r hr
  obtain ⟨hη0, hηle⟩ := hη
  simp only [le_min_iff] at hηle
  obtain ⟨hη1, hη1', hη2⟩ := hηle
  have G := hsm η ⟨hη0, hη2⟩ r
  have G0 := hsm η ⟨hη0, hη2⟩ 1
  have GR := hsm η ⟨hη0, hη2⟩ R
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  obtain ⟨hr1, hinv⟩ := inv_coupling_le hη0 hη1 hQ (hR.trans hr.1) hC1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hF := hF η ⟨hη0, hη1'⟩ R hR1 hInd
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : S.g = coupling η Q r := by rw [hS]; rfl
  have eμ : S.μ = μ := by rw [hS]
  have eη : S.η = η := by rw [hS]
  have eQ : S.Q = Q := by rw [hS]
  have eA : S.A = A := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have eC : S.Cst = Cst := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS]
  clear hS
  set g : ℝ := coupling η Q r with hg
  have hg0 : 0 < g := G.pos
  have hg1 : g ≤ 1 := G.le_one
  -- the length `r₀`
  have hlen : ε⁻¹ + 2 ≤ g ^ (1 / 10 : ℝ) * r :=
    le_length hg0 hC0 hr0.le hinv G.length
  have eN : S.N = 2 * ⌈(A * P * log g⁻¹ - 1) / 2⌉₊ + 1 := by
    rw [Scales.N, eg, eA, eP]
  have er₀ : S.r₀ = (⌊g ^ (1 / 10 : ℝ) * r⌋₊ : ℝ) := by rw [Scales.r₀, eg, er]
  have hfl1 : S.r₀ ≤ g ^ (1 / 10 : ℝ) * r := by
    rw [er₀]; exact Nat.floor_le (mul_nonneg (rpow_nonneg hg0.le _) hr0.le)
  have hfl2 : g ^ (1 / 10 : ℝ) * r - 1 ≤ S.r₀ := by
    rw [er₀]; exact (Nat.sub_one_lt_floor _).le
  have hε0 : 0 < ε⁻¹ := inv_pos.2 hε
  have h1X : 1 ≤ g ^ (1 / 10 : ℝ) * r / 2 := by linear_combination (1 / 2 : ℝ) * hlen + hε0.le / 2
  have hhalf : g ^ (1 / 10 : ℝ) * r / 2 ≤ S.r₀ := by linear_combination hfl2 + h1X
  have h140 : g ^ (1 / 40 : ℝ) ≤ 1 / 2 := by linear_combination (1 / 2 : ℝ) * G.half
  have hl0 : 0 ≤ log g⁻¹ := zero_le_one.trans G.one_log
  -- the lengths `s`
  have hrange : ∀ s : ℝ, max 1 (g ^ (P / 4) * r) ≤ s → s ≤ g ^ (1 / 40 : ℝ) * r →
      1 ≤ s ∧ 2 * s ≤ r ∧ s ≤ R := fun s h1 h2 => by
    have h3 : g ^ (1 / 40 : ℝ) * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right h140 hr0.le
    have h4 : 2 * s ≤ r := by linear_combination 2 * h2 + 2 * h3
    exact ⟨(le_max_left _ _).trans h1, h4, by linear_combination (1 / 2 : ℝ) * (h4.trans hr.2)⟩
  have hRg : R ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R :=
    le_mul_of_one_le_left (zero_le_one.trans hR1)
      (one_le_rpow_of_pos_of_le_one_of_nonpos GR.pos GR.le_one (by norm_num))
  have hcomp : ∀ s : ℝ, max 1 (g ^ (P / 4) * r) ≤ s → s ≤ g ^ (1 / 40 : ℝ) * r →
      g ≤ coupling η Q s ∧ coupling η Q s ≤ 2 * g ∧ coupling η Q s ^ P ≤ 2 * g ^ P :=
    fun s h1 h2 => by
      obtain ⟨hs1, hs2, -⟩ := hrange s h1 h2
      exact coupling_compare hη0 hQ hr1 hs1
        ((le_mul_of_one_le_left (zero_le_one.trans hs1) one_le_two).trans hs2) hP1
        ((le_max_right _ _).trans h1) G.ratio hl0
  -- the diffusivity
  have hCF : CF ≤ C := (le_max_left CF 0).trans
    ((le_mul_of_one_le_left (le_max_right _ _) one_le_two).trans hC2)
  have hdiff : ∀ s : ℝ, 1 ≤ s → s ≤ R → |runningDiffusivity μ η s - 1| ≤
      C * coupling η Q 1 ^ (3 / 5 : ℝ) := fun s h1 h2 => by
    refine ((hF s s h1 le_rfl (h2.trans hRg)).2.2.2).trans ?_
    exact mul_le_mul_of_nonneg_right hCF (rpow_nonneg G0.pos.le _)
  have hmem : ∀ s : ℝ, 1 ≤ s → s ≤ R → runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2 :=
    fun s h1 h2 => by
      have := abs_sub_le_iff.1 ((hdiff s h1 h2).trans G0.sigma)
      exact ⟨(by norm_num : (1 / 2 : ℝ) = 1 - 1 / 2).le.trans (sub_le_comm.1 this.2),
        (sub_le_iff_le_add.1 this.1).trans (by norm_num)⟩
  have hr₀mem : max 1 (g ^ (P / 4) * r) ≤ S.r₀ ∧ S.r₀ ≤ g ^ (1 / 40 : ℝ) * r := by
    refine ⟨max_le (h1X.trans hhalf) (le_trans ?_ hhalf), hfl1.trans ?_⟩
    · have h1 : g ^ (P / 4) ≤ g ^ (1 / 10 : ℝ) * g ^ (3 / 20 : ℝ) := by
        rw [← rpow_add hg0]
        exact rpow_le_rpow_of_exponent_ge hg0 hg1
          ((by norm_num : (1 / 10 : ℝ) + 3 / 20 = 1 / 4).le.trans
            (div_le_div_of_nonneg_right hP1 zero_le_four))
      have h2 : g ^ (3 / 20 : ℝ) ≤ 1 / 2 := (le_div_iff₀' two_pos).2 G.r₀
      calc g ^ (P / 4) * r ≤ g ^ (1 / 10 : ℝ) * (1 / 2) * r := by
            refine mul_le_mul_of_nonneg_right (h1.trans ?_) hr0.le
            exact mul_le_mul_of_nonneg_left h2 (rpow_nonneg hg0.le _)
        _ = _ := by ring
    · exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num)) hr0.le
  obtain ⟨hr₀1, -, hr₀R⟩ := hrange _ hr₀mem.1 hr₀mem.2
  have eσ : S.σ = runningDiffusivity μ η S.r₀ := by rw [Scales.σ, eμ, eη]
  -- `N`
  have hA0 : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 100).trans hA
  have hAP : 100 ≤ A * P :=
    (mul_one _).symm.le.trans (mul_le_mul hA hP1 zero_le_one hA0)
  have hAPl : 100 ≤ A * P * log g⁻¹ :=
    (mul_one _).symm.le.trans
      (mul_le_mul hAP G.one_log zero_le_one (le_trans (by norm_num) hAP))
  have hx : 0 ≤ (A * P * log g⁻¹ - 1) / 2 :=
    div_nonneg (sub_nonneg.2 (le_trans (by norm_num) hAPl)) zero_le_two
  have hN1 : A * P * log g⁻¹ ≤ S.N := by
    have := Nat.le_ceil ((A * P * log g⁻¹ - 1) / 2)
    rw [eN]; push_cast
    exact sub_le_iff_le_add.1 ((div_le_iff₀' two_pos).1 this)
  have hN2 : (S.N : ℝ) ≤ A * P * log g⁻¹ + 2 := by
    have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx).le zero_le_two
    rw [mul_add, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    rw [eN]; push_cast
    exact (add_le_add this le_rfl).trans_eq (by ring)
  have hN3 : (S.N : ℝ) ≤ (A * P + 2) * log g⁻¹ :=
    hN2.trans ((add_le_add le_rfl (le_mul_of_one_le_right zero_le_two G.one_log)).trans_eq
      (by ring))
  have hN0 : (1 : ℝ) ≤ S.N := le_trans (by norm_num) (hAPl.trans hN1)
  -- `δ`
  have eδ : S.δ = A * Cst * S.N ^ 2 * √(P * g) * log g⁻¹ := by
    rw [Scales.δ, eg, eA, eC, eP]
  have hsg : 0 < √g := sqrt_pos.2 hg0
  have hδlow : √g ≤ S.δ := by
    have h1 : 1 ≤ A * Cst := one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) hA) hCst
    have h2 : 1 ≤ A * Cst * (S.N : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hN0)
    have h3 : √g ≤ √(P * g) := sqrt_le_sqrt (le_mul_of_one_le_left hg0.le hP1)
    have h4 : √g ≤ A * Cst * S.N ^ 2 * √(P * g) :=
      h3.trans (le_mul_of_one_le_left (sqrt_nonneg _) h2)
    rw [eδ]
    exact h4.trans (le_mul_of_one_le_right (le_trans (sqrt_nonneg _) h4) G.one_log)
  have hδup : S.δ ≤ ε := by
    have h1 : S.δ ≤ A * Cst * ((A * P + 2) * log g⁻¹) ^ 2 * √(P * g) * log g⁻¹ := by
      have hCst0 : 0 ≤ Cst := zero_le_one.trans hCst
      rw [eδ]
      gcongr
    have h2 : A * Cst * ((A * P + 2) * log g⁻¹) ^ 2 * √(P * g) * log g⁻¹ =
        A * Cst * (A * P + 2) ^ 2 * √P / ε * log g⁻¹ ^ 3 * g ^ (1 / 2 : ℝ) * ε := by
      rw [sqrt_mul (zero_le_one.trans hP1), ← sqrt_eq_rpow, div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne']
      ring
    refine h1.trans (h2.le.trans ?_)
    exact mul_le_of_le_one_left hε.le G.delta
  have h35 : C * g ^ (3 / 5 : ℝ) ≤ √g := by
    have e : g ^ (3 / 5 : ℝ) = g ^ (1 / 10 : ℝ) * √g := by
      rw [sqrt_eq_rpow, ← rpow_add hg0]; norm_num
    rw [e, ← mul_assoc]
    exact mul_le_of_le_one_left hsg.le G.diff
  have hdiffσ : ∀ s : ℝ, max 1 (g ^ (P / 4) * r) ≤ s → s ≤ g ^ (1 / 40 : ℝ) * r →
      |runningDiffusivity μ η s - S.σ| ≤ C * g ^ (3 / 5 : ℝ) := fun s h1 h2 => by
    obtain ⟨hs1, -, hsR⟩ := hrange s h1 h2
    have hm1 : max 1 (g ^ (P / 4) * r) ≤ min s S.r₀ := le_min h1 hr₀mem.1
    have hm2 : min s S.r₀ ≤ g ^ (1 / 40 : ℝ) * r := (min_le_left _ _).trans h2
    have hm := (hF (min s S.r₀) (max s S.r₀) ((le_max_left _ _).trans hm1) min_le_max
      ((max_le hsR hr₀R).trans hRg)).2.2.1
    have habs : |runningDiffusivity μ η s - S.σ| =
        |runningDiffusivity μ η (max s S.r₀) - runningDiffusivity μ η (min s S.r₀)| := by
      rcases le_total s S.r₀ with h | h
      · rw [max_eq_right h, min_eq_left h, eσ, abs_sub_comm]
      · rw [max_eq_left h, min_eq_right h, eσ]
    rw [habs]
    refine hm.trans ?_
    have hgm := (hcomp _ hm1 hm2).2.1
    have hgm0 := coupling_pos hη0 hQ (min s S.r₀)
    have h2g : coupling η Q (min s S.r₀) ^ (3 / 5 : ℝ) ≤ 2 * g ^ (3 / 5 : ℝ) := by
      refine (rpow_le_rpow hgm0.le hgm (by norm_num)).trans ?_
      rw [mul_rpow (by norm_num) hg0.le]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hg0.le _)
      exact (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
        (rpow_one _)
    calc CF * coupling η Q (min s S.r₀) ^ (3 / 5 : ℝ)
        ≤ max CF 0 * (2 * g ^ (3 / 5 : ℝ)) :=
          mul_le_mul (le_max_left _ _) h2g (rpow_nonneg hgm0.le _) (le_max_right _ _)
      _ = (2 * max CF 0) * g ^ (3 / 5 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (rpow_nonneg hg0.le _)
  refine
    { g_pos := by rw [eg]; exact hg0
      g_le := by rw [eg]; exact G.le_eps
      le_log := by rw [eg]; exact G.eps_log
      inv_le := by rw [eg, er]; exact hinv
      le_r₀ := by linear_combination hlen + hfl2
      le_h := ?_
      h_le := ?_
      odd_N := ⟨_, eN⟩
      le_N := by rw [eA, eP, eg]; exact hN1
      N_le := by rw [eA, eP, eg]; exact hN2
      δ_pos := lt_of_lt_of_le hsg hδlow
      δ_le := hδup
      σ_mem := by rw [eσ]; exact hmem _ hr₀1 hr₀R
      σ_le := by rw [eσ, eη, eQ]; exact hdiff _ hr₀1 hr₀R
      lengths := ?_ }
  · rw [eg, Scales.h, er, le_div_iff₀ hr0]
    exact (div_mul_eq_mul_div _ _ _).le.trans hhalf
  · rw [eg, Scales.h, er, div_le_iff₀ hr0]
    exact hfl1
  · intro s h1 h2
    rw [eg, eP, er] at h1
    rw [eg, er] at h2
    rw [er, eg, eη, eQ, eP, eμ]
    obtain ⟨hs1, hs2, hsR⟩ := hrange s h1 h2
    obtain ⟨c1, c2, c3⟩ := hcomp s h1 h2
    have hgs0 := coupling_pos hη0 hQ s
    have hd := hdiffσ s h1 h2
    refine ⟨hs2, c1, c2, c3, hmem s hs1 hsR, hd, hd.trans (h35.trans hδlow), ?_, ?_⟩
    · have h3 : (S.N : ℝ) * (2 * g) ≤ 1 := by
        have h4 := mul_le_mul_of_nonneg_right hN3 (mul_nonneg zero_le_two hg0.le)
        exact h4.trans ((show _ = 2 * (A * P + 2) * log g⁻¹ * g by ring).le.trans G.count)
      have h6 : (S.N : ℝ) * coupling η Q s ≤ 1 :=
        (mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg _)).trans h3
      rwa [inv_eq_one_div, le_div_iff₀ hgs0]
    · have h3 : log (coupling η Q s)⁻¹ ≤ log g⁻¹ :=
        log_le_log (inv_pos.2 hgs0) (inv_anti₀ hg0 c1)
      have hP0 : 0 ≤ P := zero_le_one.trans hP1
      calc 100 * P * log (coupling η Q s)⁻¹ ≤ A * P * log g⁻¹ :=
            (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hP0)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hP0) hl0)
        _ ≤ _ := hN1

end PlanarDrift
