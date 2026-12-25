module

public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Residual.Params.Params
public import PlanarDrift.Statements.Residual.AllScales
public import PlanarDrift.Statements.Residual.Completion
public import PlanarDrift.Statements.Residual.LocallyGood
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! `Residual.FewBad`, (b) and (c) of Step 1 of Lemma 11.10, §11.5: Lemma 11.4 (ii) with
`m = 4` for the finitely many families of squares, and a union bound. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace ResParams

/-- The points of `ℤ²` within `B` of `c`. -/
noncomputable def box (c : Fin 2 → ℤ) (B : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun l => Finset.Icc (c l - B) (c l + B)

lemma mem_box {c k : Fin 2 → ℤ} {B : ℕ} : k ∈ box c B ↔ ∀ l, |k l - c l| ≤ (B : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun l => ⟨fun h => by omega, fun h => by omega⟩

lemma card_box (c : Fin 2 → ℤ) (B : ℕ) : (box c B).card = (2 * B + 1) ^ 2 := by
  have h : ∀ l : Fin 2, (Finset.Icc (c l - (B : ℤ)) (c l + B)).card = 2 * B + 1 := fun l => by
    rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma mem_box_of_norm {c k : Fin 2 → ℤ} {B : ℕ} {a R : ℝ} (ha : 0 < a)
    (h : ‖a • latticePoint k - a • latticePoint c‖ < R) (hR : R ≤ a * B) : k ∈ box c B := by
  refine mem_box.2 fun l => ?_
  have h1 := (PiLp.norm_apply_le (a • latticePoint k - a • latticePoint c) l).trans_lt
    (h.trans_le hR)
  have e : (a • latticePoint k - a • latticePoint c) l = a * ((k l : ℝ) - c l) := by
    simp [latticePoint]; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos ha] at h1
  have h2 := (mul_lt_mul_iff_right₀ ha).1 h1
  have h3 : ((|k l - c l| : ℤ) : ℝ) < ((B : ℤ) : ℝ) := by push_cast; exact h2
  exact (Int.cast_lt.1 h3).le

/-- `δ` is large enough for Lemma 11.4 at the lengths `s`. -/
lemma delta_good {S : Scales} {C gs : ℝ} (hA : 2 * C ≤ S.A) (hC : 0 ≤ C) (hCst : 1 ≤ S.Cst)
    (hP : 0 ≤ S.P) (hg : 0 < S.g) (hgs : S.g ≤ gs) (hgs2 : gs ≤ 2 * S.g) (hgs1 : gs ≤ 1) :
    C * S.Cst * S.N ^ 2 * √(S.P * gs) * log gs⁻¹ ≤ S.δ := by
  have hgs0 : 0 < gs := hg.trans_le hgs
  have h1 : log gs⁻¹ ≤ log S.g⁻¹ := log_le_log (inv_pos.2 hgs0) (inv_anti₀ hg hgs)
  have h2 : 0 ≤ log gs⁻¹ := log_nonneg (by rw [one_le_inv₀ hgs0]; exact hgs1)
  have h3 : √(S.P * gs) ≤ 2 * √(S.P * S.g) := by
    have : √(S.P * gs) ≤ √(2 ^ 2 * (S.P * S.g)) := by
      refine sqrt_le_sqrt ?_
      have h4 : (2 : ℝ) * S.g ≤ 2 ^ 2 * S.g := mul_le_mul_of_nonneg_right (by norm_num) hg.le
      exact (mul_le_mul_of_nonneg_left (hgs2.trans h4) hP).trans_eq (mul_left_comm _ _ _)
    have e : √(2 ^ 2 * (S.P * S.g)) = 2 * √(S.P * S.g) := by
      rw [sqrt_mul (sq_nonneg (2 : ℝ)), sqrt_sq (zero_le_two (α := ℝ))]
    rwa [e] at this
  have hCst0 : 0 ≤ S.Cst := zero_le_one.trans hCst
  have hA0 : 0 ≤ S.A := (mul_nonneg zero_le_two hC).trans hA
  calc C * S.Cst * S.N ^ 2 * √(S.P * gs) * log gs⁻¹
      ≤ C * S.Cst * S.N ^ 2 * (2 * √(S.P * S.g)) * log S.g⁻¹ := by gcongr
    _ = (2 * C) * S.Cst * S.N ^ 2 * √(S.P * S.g) * log S.g⁻¹ := by ring
    _ ≤ S.A * S.Cst * S.N ^ 2 * √(S.P * S.g) * log S.g⁻¹ := by
        have : 0 ≤ log S.g⁻¹ := h2.trans h1
        gcongr
    _ = S.δ := rfl

/-- The arithmetic of §11.5. -/
lemma fewbad_sum {g P L Xb Xc q1 q2 : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 2 ≤ P) (hL : 1 ≤ L)
    (hXb : 0 ≤ Xb) (hXc : 0 ≤ Xc) (h1 : q1 ≤ Xb * L ^ 43 * g ^ (4 * P))
    (h2 : q2 ≤ Xc * L ^ 10 * g ^ (4 * P))
    (hsmall : (Xb + Xc) * L ^ 43 * g ^ (1 / 2 : ℝ) ≤ 1) : q1 + q2 ≤ g ^ (7 / 2 * P) := by
  have h3 : g ^ (4 * P) ≤ g ^ (1 / 2 : ℝ) * g ^ (7 / 2 * P) := by
    have h : (1 / 2 : ℝ) ≤ 1 / 2 * P :=
      le_mul_of_one_le_right one_half_pos.le (one_le_two.trans hP)
    rw [← rpow_add hg]
    exact rpow_le_rpow_of_exponent_ge hg hg1 ((add_le_add h le_rfl).trans_eq (by ring))
  have h4 : L ^ 10 ≤ L ^ 43 := pow_le_pow_right₀ hL (by norm_num)
  have h5 : q2 ≤ Xc * L ^ 43 * g ^ (4 * P) := h2.trans (by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hXc)
      (rpow_nonneg hg.le _))
  have h6 : 0 ≤ (Xb + Xc) * L ^ 43 :=
    mul_nonneg (add_nonneg hXb hXc) (pow_nonneg (zero_le_one.trans hL) _)
  calc q1 + q2 ≤ Xb * L ^ 43 * g ^ (4 * P) + Xc * L ^ 43 * g ^ (4 * P) := add_le_add h1 h5
    _ = (Xb + Xc) * L ^ 43 * g ^ (4 * P) := by ring
    _ ≤ (Xb + Xc) * L ^ 43 * (g ^ (1 / 2 : ℝ) * g ^ (7 / 2 * P)) :=
        mul_le_mul_of_nonneg_left h3 h6
    _ = ((Xb + Xc) * L ^ 43 * g ^ (1 / 2 : ℝ)) * g ^ (7 / 2 * P) := by ring
    _ ≤ 1 * g ^ (7 / 2 * P) := mul_le_mul_of_nonneg_right hsmall (rpow_nonneg hg.le _)
    _ = _ := one_mul _

/-- The probability bound for one family of squares: at most `n g_s^{9P/10}` to the fifth. -/
lemma family_le {g gs P X : ℝ} {n : ℕ} (hg : 0 < g) (hgs : 0 < gs)
    (h : gs ^ P ≤ 2 * g ^ P) (hn : (n : ℝ) ≤ X) :
    ((n : ℝ) * gs ^ (9 * P / 10)) ^ 5 ≤ (2 * X) ^ 5 * g ^ (9 / 2 * P) := by
  have h1 : gs ^ (9 * P / 10) ≤ 2 * g ^ (9 / 10 * P) := by
    have e : gs ^ (9 * P / 10) = (gs ^ P) ^ (9 / 10 : ℝ) := by
      rw [← rpow_mul hgs.le]; congr 1; ring
    rw [e]
    refine (rpow_le_rpow (rpow_nonneg hgs.le _) h (by norm_num)).trans ?_
    rw [mul_rpow (by norm_num) (rpow_nonneg hg.le _), ← rpow_mul hg.le, mul_comm P]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hg.le _)
    exact (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans_eq
      (rpow_one 2)
  have hX : 0 ≤ X := n.cast_nonneg.trans hn
  have h2 : (n : ℝ) * gs ^ (9 * P / 10) ≤ (2 * X) * g ^ (9 / 10 * P) := by
    refine (mul_le_mul hn h1 (rpow_nonneg hgs.le _) hX).trans_eq (by ring)
  refine (pow_le_pow_left₀ (mul_nonneg n.cast_nonneg (rpow_nonneg hgs.le _)) h2 5).trans_eq ?_
  rw [mul_pow, ← rpow_mul_natCast hg.le]
  congr 2
  push_cast
  ring

/-- The families of (b) and (c): the number of bad squares exceeds `M` only if Lemma 11.4 (ii)
fails, and the union of these events has probability at most `g^{7P/2}`. -/
lemma fewbad_prob {S : Scales} {Cp C : ℝ} (hreg : Residual.IsRegular S Cp (1 / 1000))
    (hr : 0 < S.r) (hC : 0 < C) (hA : 100 ≤ S.A) (hAC : 4 * C ≤ S.A) (hCst : 1 ≤ S.Cst)
    (hP : 2 ≤ S.P) {κ m : ℕ} (hκm : S.IsDyadic κ m) {B : ℕ} (hB : B = 8 * S.N * 2 ^ m)
    (hsmall : (578 * S.P * (2 * S.A * S.P) ^ 2 * (5000 * (4 * S.A ^ 3 * S.P ^ 2) ^ 4) ^ 5 +
      (242 * (2 * S.A * S.P) ^ 2) ^ 5) * log S.g⁻¹ ^ 43 * S.g ^ (1 / 2 : ℝ) ≤ 1)
    (hcount : ∀ s : ℝ, 1 ≤ s → ∀ N : ℕ, N = S.N → coupling S.η S.Q s ≤ (N : ℝ)⁻¹ →
      max 1 (S.g ^ (S.P / 4) * S.r) ≤ s → s ≤ S.g ^ (1 / 40 : ℝ) * S.r →
      C * S.Cst * N ^ 2 * √(S.P * coupling S.η S.Q s) * log (coupling S.η S.Q s)⁻¹ ≤ S.δ →
      ∀ T : Finset (Fin 2 → ℤ),
        S.μ {b | C * (4 : ℕ) * S.N ^ 2 < ({k | k ∈ T ∧
            ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ s ((s / 4) • latticePoint k) b}.ncard : ℝ)} ≤
          ENNReal.ofReal ((T.card * coupling S.η S.Q s ^ (9 * S.P / 10)) ^ (4 + 1)))
    (hη : 0 < S.η) (hQ : 0 < S.Q)
    (hae : ∀ᵐ b ∂S.μ, (∀ (j : ℕ) (k : Fin 2 → ℤ),
        coupling S.η S.Q ((1 / 2 : ℝ) ^ (j + κ) * S.r) ^ 2 < 1 →
        IsLocallyGood S.μ S.Q S.η S.P S.N S.δ ((1 / 2 : ℝ) ^ (j + κ) * S.r)
          ((((1 / 2 : ℝ) ^ (j + κ) * S.r) / 4) • latticePoint k) b →
        ∃ d, IsCompletion S.μ S.Q S.η S.P S.N S.δ ((1 / 2 : ℝ) ^ (j + κ) * S.r)
          ((((1 / 2 : ℝ) ^ (j + κ) * S.r) / 4) • latticePoint k) b d) ∧
      ∀ z : Fin 2 → ℤ, ∀ᵐ d ∂Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b),
        Drift.AgreeOn (S.haloAt z) b d) :
    S.μ {b | ¬S.FewBad κ m b} ≤ ENNReal.ofReal (S.g ^ (7 / 2 * S.P)) := by
  set g := S.g with hgdef
  have hg : 0 < g := hreg.g_pos
  have hg2 : g ≤ 1 / 1000 := hreg.g_le
  have hg1 : g ≤ 1 := hg2.trans (by norm_num)
  set L := log g⁻¹ with hLdef
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  have hP1 : 1 ≤ S.P := one_le_two.trans hP
  have hA0 : 0 ≤ S.A := (by norm_num : (0 : ℝ) ≤ 100).trans hA
  have hP0 : 0 ≤ S.P := zero_le_one.trans hP1
  have hAP : 100 ≤ S.A * S.P := (mul_one _).symm.le.trans (mul_le_mul hA hP1 zero_le_one hA0)
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hreg.odd_N.pos
  have hN : (S.N : ℝ) ≤ 2 * S.A * S.P * L := by
    have h1 := hreg.N_le
    have h2 : 100 ≤ S.A * S.P * L :=
      (mul_one _).symm.le.trans (mul_le_mul hAP hL zero_le_one (mul_nonneg hA0 hP0))
    calc (S.N : ℝ) ≤ S.A * S.P * L + 2 := h1
      _ ≤ 2 * S.A * S.P * L := by linear_combination h2
  have hr₀ : max 1 (g ^ (S.P / 4) * S.r) ≤ S.r₀ ∧ S.r₀ ≤ g ^ (1 / 40 : ℝ) * S.r := by
    have h1 : (1000 : ℝ) ≤ S.r₀ :=
      (by norm_num : (1000 : ℝ) = (1 / 1000)⁻¹).le.trans hreg.le_r₀
    have h2 : g ^ (1 / 10 : ℝ) / 2 ≤ S.r₀ / S.r := hreg.le_h
    have h3 : S.r₀ / S.r ≤ g ^ (1 / 10 : ℝ) := hreg.h_le
    rw [le_div_iff₀ hr] at h2
    rw [div_le_iff₀ hr] at h3
    have h4 : g ^ (S.P / 4) ≤ g ^ (1 / 10 : ℝ) / 2 := by
      have a1 : g ^ (S.P / 4) ≤ g ^ (1 / 10 : ℝ) * g ^ (3 / 20 : ℝ) := by
        rw [← rpow_add hg]
        exact rpow_le_rpow_of_exponent_ge hg hg1 (by linear_combination (1 / 4 : ℝ) * hP)
      have a2 : g ^ (3 / 20 : ℝ) ≤ 1 / 2 := by
        have a3 : g ≤ (1 / 2 : ℝ) ^ (9 : ℕ) := hg2.trans (by norm_num)
        have a4 := rpow_le_rpow hg.le a3 (show (0 : ℝ) ≤ 3 / 20 by norm_num)
        rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at a4
        refine a4.trans ?_
        refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by norm_num : (1 : ℝ) ≤ ((9 : ℕ) : ℝ) * (3 / 20))).trans_eq (rpow_one _)
      refine a1.trans ?_
      refine (mul_le_mul_of_nonneg_left a2 (rpow_nonneg hg.le _)).trans_eq (by ring)
    refine ⟨max_le (le_trans (by norm_num) h1) ((mul_le_mul_of_nonneg_right h4 hr.le).trans h2), ?_⟩
    exact h3.trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)) hr.le)
  -- the lengths
  have h2g : 2 * g ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hg2 zero_le_two).trans (by norm_num)
  have hlen : ∀ s : ℝ, max 1 (g ^ (S.P / 4) * S.r) ≤ s → s ≤ g ^ (1 / 40 : ℝ) * S.r →
      1 ≤ s ∧ 0 < coupling S.η S.Q s ∧ coupling S.η S.Q s ^ S.P ≤ 2 * g ^ S.P ∧
      coupling S.η S.Q s ^ 2 < 1 ∧ ∀ T : Finset (Fin 2 → ℤ),
        S.μ {b | C * (4 : ℕ) * S.N ^ 2 < ({k | k ∈ T ∧
            ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ s ((s / 4) • latticePoint k) b}.ncard : ℝ)} ≤
          ENNReal.ofReal ((T.card * coupling S.η S.Q s ^ (9 * S.P / 10)) ^ (4 + 1)) := by
    intro s h1 h2
    have hs1 : 1 ≤ s := (le_max_left _ _).trans h1
    obtain ⟨-, c1, c2, c3, -, -, -, c4, -⟩ := hreg.lengths s h1 h2
    have hgs := coupling_pos hη hQ s
    have hgs1 : coupling S.η S.Q s ≤ 1 := c2.trans (h2g.trans (by norm_num))
    refine ⟨hs1, hgs, c3, ?_, ?_⟩
    · exact pow_lt_one₀ hgs.le ((c2.trans h2g).trans_lt (by norm_num)) two_ne_zero
    · have h2C : 2 * C ≤ S.A := (mul_le_mul_of_nonneg_right (by norm_num) hC.le).trans hAC
      refine hcount s hs1 S.N rfl ?_ h1 h2 (delta_good h2C hC.le hCst hP0 hg c1 c2 hgs1)
      rw [le_inv_comm₀ hgs (by positivity)]
      exact c4
  -- the families of (b)
  set K : ℕ := 2 ^ κ with hK
  set Bx : ℕ × (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun p =>
    box (fun l => (K : ℤ) * p.2 l) (12 * K) with hBx
  set Ebad : ℕ × (Fin 2 → ℤ) → Set Drift := fun p =>
    {b | p.1 + κ ≤ m ∧ (1 / 2 : ℝ) ^ p.1 ≤ g ^ (1 / 40 : ℝ) ∧
      C * (4 : ℕ) * S.N ^ 2 < ({k | k ∈ Bx p ∧ ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ
        ((1 / 2 : ℝ) ^ (p.1 + κ) * S.r)
        ((((1 / 2 : ℝ) ^ (p.1 + κ) * S.r) / 4) • latticePoint k) b}.ncard : ℝ)} with hEbad
  set pairs : Finset (ℕ × (Fin 2 → ℤ)) := Finset.range (m + 1) ×ˢ box 0 B with hpairs
  set Bc : ℕ := ⌈4 * S.N * g ^ (-(1 / 10) : ℝ)⌉₊ with hBc
  set Tc : Finset (Fin 2 → ℤ) := (box 0 Bc).image fun z => (4 : ℤ) • z with hTc
  set Ec : Set Drift := {b | C * (4 : ℕ) * S.N ^ 2 < ({k | k ∈ Tc ∧
    ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀ ((S.r₀ / 4) • latticePoint k) b}.ncard : ℝ)}
    with hEc
  have hM : C * (4 : ℕ) * S.N ^ 2 ≤ S.M := by
    have : C * (4 : ℕ) ≤ S.A := by push_cast; exact (mul_comm _ _).trans_le hAC
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hτ : ∀ j : ℕ, j + κ ≤ m → max (g ^ (S.P / 4)) S.r⁻¹ ≤ (1 / 2 : ℝ) ^ (j + κ) :=
    fun j hj => hκm.le_tau.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
  have hs : ∀ j : ℕ, j + κ ≤ m → (1 / 2 : ℝ) ^ j ≤ g ^ (1 / 40 : ℝ) →
      max 1 (g ^ (S.P / 4) * S.r) ≤ (1 / 2 : ℝ) ^ (j + κ) * S.r ∧
      (1 / 2 : ℝ) ^ (j + κ) * S.r ≤ g ^ (1 / 40 : ℝ) * S.r := by
    intro j hj hjg
    have h := hτ j hj
    rw [max_le_iff] at h
    refine ⟨max_le ?_ (mul_le_mul_of_nonneg_right h.1 hr.le), ?_⟩
    · have := mul_le_mul_of_nonneg_right h.2 hr.le
      rwa [inv_mul_cancel₀ hr.ne'] at this
    · refine mul_le_mul_of_nonneg_right (le_trans ?_ hjg) hr.le
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hsub : {b : Drift | ¬S.FewBad κ m b} ≤ᵐ[S.μ] ((⋃ p ∈ pairs, Ebad p) ∪ Ec : Set Drift) := by
    filter_upwards [hae] with b hb hbad
    by_contra hnot
    change b ∉ (⋃ p ∈ pairs, Ebad p) ∪ Ec at hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨hnb, hnc⟩ := hnot
    refine hbad ⟨fun j hj hjg i hi => ?_, ?_⟩
    · obtain ⟨hs1, hs2⟩ := hs j hj hjg
      obtain ⟨-, -, -, hsq, -⟩ := hlen _ hs1 hs2
      have hjm : j ≤ m := (Nat.le_add_right _ _).trans hj
      have hp : (j, i) ∈ pairs := by
        rw [hpairs, Finset.mem_product, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le hjm, ?_⟩
        refine mem_box_of_norm (a := (1 / 2 : ℝ) ^ j / 4) (R := 2 * S.N) (by positivity) ?_ ?_
        · have e : latticePoint (0 : Fin 2 → ℤ) = 0 := by
            ext l; simp [latticePoint]
          rw [e, smul_zero, sub_zero]
          exact hi
        · have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ j * 2 ^ m := by
            rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
            exact pow_le_pow_right₀ one_le_two hjm
          have h2 : (1 / 2 : ℝ) ^ j / 4 * (B : ℝ) = 2 * S.N * ((1 / 2 : ℝ) ^ j * 2 ^ m) := by
            rw [hB]; push_cast; ring
          rw [h2]
          exact le_mul_of_one_le_right (by positivity) h1
      have hnb' : b ∉ Ebad (j, i) := fun h => hnb (mem_biUnion hp h)
      have hcard : ({k | k ∈ Bx (j, i) ∧ ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ
          ((1 / 2 : ℝ) ^ (j + κ) * S.r)
          ((((1 / 2 : ℝ) ^ (j + κ) * S.r) / 4) • latticePoint k) b}.ncard : ℝ) ≤
          C * (4 : ℕ) * S.N ^ 2 := by
        by_contra h
        exact hnb' ⟨hj, hjg, not_le.1 h⟩
      refine le_trans (Nat.cast_le.2 (ncard_le_ncard ?_ ?_)) (hcard.trans hM)
      · rintro i' ⟨hi', hno⟩
        refine ⟨?_, fun hlg => hno ?_⟩
        · refine mem_box_of_norm (a := (1 / 2 : ℝ) ^ (j + κ) / 4) (R := 3 * (1 / 2 : ℝ) ^ j)
            (by positivity) ?_ (le_of_eq ?_)
          · have e : ((1 / 2 : ℝ) ^ (j + κ) / 4) • latticePoint (fun l => (K : ℤ) * i l) =
                ((1 / 2 : ℝ) ^ j / 4) • latticePoint i := by
              have e1 : latticePoint (fun l => (K : ℤ) * i l) = (K : ℝ) • latticePoint i := by
                ext l; simp [latticePoint]
              rw [e1, smul_smul]
              congr 1
              rw [hK, pow_add]; push_cast
              have : (1 / 2 : ℝ) ^ κ * 2 ^ κ = 1 := by
                rw [← mul_pow]; norm_num
              linear_combination ((1 / 2 : ℝ) ^ j / 4) * this
            rw [e]; exact hi'
          · have : (1 / 2 : ℝ) ^ κ * 2 ^ κ = 1 := by
              rw [← mul_pow]; norm_num
            rw [hK, pow_add]; push_cast
            linear_combination (-(3 * (1 / 2 : ℝ) ^ j)) * this
        · have e : S.r • ((1 / 2 : ℝ) ^ (j + κ) / 4) • latticePoint i' =
              (((1 / 2 : ℝ) ^ (j + κ) * S.r) / 4) • latticePoint i' := by
            rw [smul_smul]; congr 1; ring
          rw [e]
          exact hb.1 j i' hsq hlg
      · exact (Bx (j, i)).finite_toSet.subset fun k hk => hk.1
    · set f : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun z => (4 : ℤ) • z with hf
      have hfinj : Function.Injective f := smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0)
      have hcard : ({k | k ∈ Tc ∧ ¬IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀
          ((S.r₀ / 4) • latticePoint k) b}.ncard : ℝ) ≤ C * (4 : ℕ) * S.N ^ 2 :=
        not_lt.1 hnc
      refine le_trans (Nat.cast_le.2 ?_) (hcard.trans hM)
      rw [← ncard_image_of_injective _ hfinj]
      refine ncard_le_ncard ?_ (Tc.finite_toSet.subset fun k hk => hk.1)
      rintro _ ⟨z, ⟨hz, hno⟩, rfl⟩
      have hzbox : z ∈ box 0 Bc := by
        refine mem_box_of_norm (a := g ^ (1 / 10 : ℝ) / 2) (R := 2 * S.N)
          (div_pos (rpow_pos_of_pos hg _) two_pos) ?_ ?_
        · have e : latticePoint (0 : Fin 2 → ℤ) = 0 := by
            ext l; simp [latticePoint]
          rw [e, smul_zero, sub_zero]
          refine lt_of_le_of_lt ?_ hz
          rw [norm_smul, norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Real.norm_of_nonneg (div_nonneg (rpow_nonneg hg.le _) two_pos.le)]
          exact hreg.le_h.trans (le_abs_self _)
        · have h1 := Nat.le_ceil (4 * S.N * g ^ (-(1 / 10) : ℝ))
          have h2 : g ^ (1 / 10 : ℝ) * g ^ (-(1 / 10) : ℝ) = 1 := by
            rw [← rpow_add hg]; norm_num
          calc (2 : ℝ) * S.N = g ^ (1 / 10 : ℝ) / 2 * (4 * S.N * g ^ (-(1 / 10) : ℝ)) := by
                linear_combination (-(2 * (S.N : ℝ))) * h2
            _ ≤ _ := mul_le_mul_of_nonneg_left h1
                (div_nonneg (rpow_nonneg hg.le _) two_pos.le)
      refine ⟨Finset.mem_image_of_mem _ hzbox, fun hlg => hno ?_⟩
      have e : (S.r₀ / 4) • latticePoint (f z) = S.r₀ • latticePoint z := by
        have e1 : latticePoint (f z) = (4 : ℝ) • latticePoint z := by
          ext l; simp [latticePoint, hf]
        rw [e1, smul_smul]; congr 1; ring
      rw [e] at hlg
      exact ⟨hlg, hb.2 z⟩
  -- the probabilities
  set Xb : ℝ := 578 * S.P * (2 * S.A * S.P) ^ 2 * (5000 * (4 * S.A ^ 3 * S.P ^ 2) ^ 4) ^ 5
    with hXb
  set Xc : ℝ := (242 * (2 * S.A * S.P) ^ 2) ^ 5 with hXc
  have hXb0 : 0 ≤ Xb := by positivity
  have hXc0 : 0 ≤ Xc := by positivity
  have hsM : S.M ≤ 4 * S.A ^ 3 * S.P ^ 2 * L ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 2) hA0).trans_eq ?_
    ring
  set M₀ : ℝ := 4 * S.A ^ 3 * S.P ^ 2 with hM₀
  set qb : ℝ := (5000 * (M₀ * L ^ 2) ^ 4) ^ 5 * g ^ (9 / 2 * S.P) with hqb
  have hqb0 : 0 ≤ qb := by
    have := rpow_nonneg hg.le (9 / 2 * S.P)
    positivity
  have hEb : ∀ p ∈ pairs, S.μ (Ebad p) ≤ ENNReal.ofReal qb := by
    rintro ⟨j, i⟩ -
    by_cases hc : j + κ ≤ m ∧ (1 / 2 : ℝ) ^ j ≤ g ^ (1 / 40 : ℝ)
    swap
    · have : Ebad (j, i) = ∅ := by
        refine eq_empty_of_forall_notMem fun b hb => hc ⟨hb.1, hb.2.1⟩
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨hs1, hs2⟩ := hs j hc.1 hc.2
    obtain ⟨-, hgs, hgsP, -, hprob⟩ := hlen _ hs1 hs2
    refine (measure_mono fun b hb => hb.2.2).trans ((hprob (Bx (j, i))).trans
      (ENNReal.ofReal_le_ofReal ?_))
    refine family_le hg hgs hgsP (X := 2500 * (M₀ * L ^ 2) ^ 4) ?_ |>.trans_eq ?_
    · have hKM : (K : ℝ) ≤ 2 * S.M ^ 2 := by
        have := hκm.K_lt
        rw [hK]; push_cast; exact this.le
      have hK1 : (1 : ℝ) ≤ K := by
        have : 1 ≤ K := Nat.one_le_two_pow
        exact_mod_cast this
      have hM0 : 0 ≤ S.M := mul_nonneg hA0 (by positivity)
      have hcard : ((Bx (j, i)).card : ℝ) = (24 * (K : ℝ) + 1) ^ 2 := by
        rw [hBx, card_box]; push_cast; ring
      rw [hcard]
      calc (24 * (K : ℝ) + 1) ^ 2 ≤ (25 * (K : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linear_combination hK1) 2
        _ ≤ (25 * (2 * S.M ^ 2)) ^ 2 := by gcongr
        _ = 2500 * S.M ^ 4 := by ring
        _ ≤ 2500 * (M₀ * L ^ 2) ^ 4 := by gcongr
    · rw [hqb]; ring
  have hcount_b : (pairs.card : ℝ) ≤ 578 * S.P * L * S.N ^ 2 * g ^ (-(S.P / 2)) := by
    have hτm : (2 : ℝ) ^ m ≤ g ^ (-(S.P / 4)) := by
      have h1 := (le_max_left _ _).trans hκm.le_tau
      rw [one_div, inv_pow] at h1
      rw [rpow_neg hg.le]
      exact (le_inv_comm₀ (by positivity) (rpow_pos_of_pos hg _)).2 h1
    have hmP : (m : ℝ) ≤ S.P * L := by
      have h1 := log_le_log (by positivity) hτm
      rw [log_pow, log_rpow hg] at h1
      have h2 : -(S.P / 4) * log g = S.P / 4 * L := by rw [hLdef, log_inv]; ring
      have h4 : (m : ℝ) * (1 / 4) ≤ (m : ℝ) * log 2 :=
        mul_le_mul_of_nonneg_left (le_trans (by norm_num) log_two_gt_d9.le) m.cast_nonneg
      rw [h2] at h1
      linear_combination 4 * h4 + 4 * h1
    have hPL : 1 ≤ S.P * L := one_le_mul_of_one_le_of_one_le hP1 hL
    have hcard : (pairs.card : ℝ) = ((m : ℝ) + 1) * (2 * (B : ℝ) + 1) ^ 2 := by
      rw [hpairs, Finset.card_product, Finset.card_range, card_box]; push_cast; ring
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hB1 : 2 * (B : ℝ) + 1 ≤ 17 * S.N * 2 ^ m := by
      have h1 : (1 : ℝ) ≤ S.N * 2 ^ m := one_le_mul_of_one_le_of_one_le hN1 h2m
      rw [hB]; push_cast; linear_combination h1
    have e : (g ^ (-(S.P / 4))) ^ 2 = g ^ (-(S.P / 2)) := by
      rw [← rpow_mul_natCast hg.le]; congr 1; push_cast; ring
    rw [hcard, ← e]
    calc ((m : ℝ) + 1) * (2 * (B : ℝ) + 1) ^ 2
        ≤ (2 * (S.P * L)) * (17 * S.N * g ^ (-(S.P / 4))) ^ 2 := by
          refine mul_le_mul (by linear_combination hmP + hPL) ?_ (by positivity) (by positivity)
          refine pow_le_pow_left₀ (by positivity) (hB1.trans ?_) 2
          exact mul_le_mul_of_nonneg_left hτm (by positivity)
      _ = _ := by ring
  have hUb : S.μ (⋃ p ∈ pairs, Ebad p) ≤ ENNReal.ofReal (pairs.card * qb) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hEb).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hb_le : (pairs.card : ℝ) * qb ≤ Xb * L ^ 43 * g ^ (4 * S.P) := by
    have hN2 : (S.N : ℝ) ^ 2 ≤ (2 * S.A * S.P * L) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
    have hg92 : g ^ (-(S.P / 2)) * g ^ (9 / 2 * S.P) = g ^ (4 * S.P) := by
      rw [← rpow_add hg]; congr 1; ring
    have hgn := rpow_nonneg hg.le (-(S.P / 2))
    refine (mul_le_mul_of_nonneg_right hcount_b hqb0).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN2 (by positivity)) hgn) hqb0).trans_eq ?_
    rw [hXb, hqb, ← hg92]
    ring
  have hcprob : S.μ Ec ≤ ENNReal.ofReal (Xc * L ^ 10 * g ^ (4 * S.P)) := by
    obtain ⟨-, hgs, hgsP, -, hprob⟩ := hlen _ hr₀.1 hr₀.2
    refine (hprob Tc).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (family_le hg hgs hgsP (X := 121 * (2 * S.A * S.P * L) ^ 2 * g ^ (-(1 / 5) : ℝ))
      ?_).trans ?_
    · have hg10 : 1 ≤ g ^ (-(1 / 10) : ℝ) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
      have hBc1 : (Bc : ℝ) ≤ 4 * S.N * g ^ (-(1 / 10) : ℝ) + 1 := by
        rw [hBc]
        exact (Nat.ceil_lt_add_one (by
          have := rpow_nonneg hg.le (-(1 / 10) : ℝ); positivity)).le
      have h1 : (1 : ℝ) ≤ S.N * g ^ (-(1 / 10) : ℝ) :=
        one_le_mul_of_one_le_of_one_le hN1 hg10
      have h2 : (Tc.card : ℝ) ≤ (2 * (Bc : ℝ) + 1) ^ 2 := by
        have := (Finset.card_image_le (s := box 0 Bc) (f := fun z => (4 : ℤ) • z))
        rw [card_box] at this
        exact_mod_cast this
      have e : (g ^ (-(1 / 10) : ℝ)) ^ 2 = g ^ (-(1 / 5) : ℝ) := by
        rw [← rpow_mul_natCast hg.le]; norm_num
      refine h2.trans ?_
      calc (2 * (Bc : ℝ) + 1) ^ 2 ≤ (11 * (S.N * g ^ (-(1 / 10) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linear_combination 2 * hBc1 + 3 * h1) 2
        _ = 121 * (S.N : ℝ) ^ 2 * (g ^ (-(1 / 10) : ℝ)) ^ 2 := by ring
        _ ≤ _ := by rw [e]; gcongr
    · have h1 : (g ^ (-(1 / 5) : ℝ)) ^ 5 * g ^ (9 / 2 * S.P) ≤ g ^ (4 * S.P) := by
        rw [← rpow_mul_natCast hg.le, ← rpow_add hg]
        refine rpow_le_rpow_of_exponent_ge hg hg1 ?_
        push_cast; linear_combination (1 / 2 : ℝ) * hP
      have e : (2 * (121 * (2 * S.A * S.P * L) ^ 2 * g ^ (-(1 / 5) : ℝ))) ^ 5 *
          g ^ (9 / 2 * S.P) = Xc * L ^ 10 * ((g ^ (-(1 / 5) : ℝ)) ^ 5 * g ^ (9 / 2 * S.P)) := by
        rw [hXc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hUb hcprob).trans ?_))
  have hXcL : 0 ≤ Xc * L ^ 10 * g ^ (4 * S.P) := by
    have := rpow_nonneg hg.le (4 * S.P)
    positivity
  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hqb0) hXcL]
  exact ENNReal.ofReal_le_ofReal
    (fewbad_sum hg hg1 hP hL hXb0 hXc0 hb_le le_rfl hsmall)

end ResParams

open ResParams in
/-- `u.CU.event`, (b) and (c) of Step 1, from Lemma 11.4 (ii), the existence of completions and
Proposition 4.3 (through `Residual.Params`). -/
theorem Residual.FewBad.proof_of (hF : Flow.Running.Stmt) (hG : Residual.GoodCount.Stmt)
    (hE : Residual.CompletionExists.Stmt) : Residual.FewBad.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C, hC, hG⟩ := hG
  obtain ⟨PG, hG⟩ := hG μ Q hμ
  obtain ⟨Cp, -, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  refine ⟨max 100 (4 * C), fun A hA => ?_⟩
  rw [max_le_iff] at hA
  obtain ⟨hA, hAC⟩ := hA
  obtain ⟨P1, hpar⟩ := hpar A (1 / 1000) hA (by norm_num)
  refine ⟨max 2 (max P1 PG), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP, hP1, hPG⟩ := hP
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  obtain ⟨e2, he2, hG⟩ := hG Cst P hCst hPG
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 578 * P * (2 * A * P) ^ 2 *
      (5000 * (4 * A ^ 3 * P ^ 2) ^ 4) ^ 5 + (242 * (2 * A * P) ^ 2) ^ 5 := ⟨_, rfl⟩
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), X * log g⁻¹ ^ 43 * g ^ (1 / 2 : ℝ) ≤ 1 :=
    (eventually_log_pow_mul_rpow_le X 43 (a := 1 / 2) (b := 0) (by norm_num)).mono
      fun g h => by rwa [rpow_zero] at h
  obtain ⟨e3, he3, h3⟩ := exists_eta_of_eventually ev hQ
  refine ⟨1, min 1 (min e1 (min e2 e3)), le_rfl,
    lt_min one_pos (lt_min he1 (lt_min he2 he3)), ?_⟩
  intro η hη R hR hInd r hr κ m hκm
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, n1, n2, n3⟩ := hη
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 n0 (by norm_num)).trans hR
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (hR1.trans hr.1)
  have hreg := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  have hG := hG η ⟨hη0, n2⟩ R hR1 hInd
  have h3 := h3 η ⟨hη0, n3⟩ r
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : S.g = coupling η Q r := by rw [hS]; rfl
  have eμ : S.μ = μ := by rw [hS]
  have eη : S.η = η := by rw [hS]
  have eQ : S.Q = Q := by rw [hS]
  have eA : S.A = A := by rw [hS]
  have eC : S.Cst = Cst := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS] at hreg hκm ⊢
  refine fewbad_prob (Cp := Cp) (C := C) hreg (er ▸ hr0) hC (eA ▸ hA) (eA ▸ hAC) (eC ▸ hCst)
    (eP ▸ hP) hκm rfl (by rw [eA, eP, eg, ← hX]; exact h3) ?_ (eη ▸ hη0) (eQ ▸ hQ) ?_
  · intro s hs1 N hN hgN _ hsr hδ T
    have hsR : s ≤ R := by
      have h2 := (hreg.lengths s ‹_› hsr).1
      rw [er] at h2
      linear_combination (1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * hr.2
    have hN3 : 3 ≤ N := by
      have h1 : (100 : ℝ) ≤ S.A * S.P * log S.g⁻¹ := by
        have a1 : 100 ≤ S.A := by rw [eA]; exact hA
        have a2 : 1 ≤ S.P := by rw [eP]; exact one_le_two.trans hP
        have a3 : 1 ≤ log S.g⁻¹ :=
          (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
        have a4 : 100 * 1 ≤ S.A * S.P :=
          mul_le_mul a1 a2 zero_le_one (le_trans (by norm_num) a1)
        have a5 : 100 * 1 * 1 ≤ S.A * S.P * log S.g⁻¹ :=
          mul_le_mul a4 a3 zero_le_one (le_trans (by norm_num) a4)
        exact le_trans (by norm_num) a5
      have h2 : (3 : ℝ) ≤ S.N := ((by norm_num : (3 : ℝ) ≤ 100).trans h1).trans hreg.le_N
      rw [hN]; exact_mod_cast h2
    have h := hG s ⟨hs1, hsR⟩ N S.δ (hN ▸ hreg.odd_N) hN3 ?_ ?_ 0 4 T
    · simp only [zero_add] at h
      rw [hN] at h
      subst hS
      exact h
    · rw [eη, eQ] at hgN
      rw [le_inv_comm₀ (by exact_mod_cast (hN ▸ hreg.odd_N.pos : 0 < N)) (coupling_pos hη0 hQ s)]
      exact hgN
    · rw [eη, eQ, eC, eP] at hδ
      exact hδ
  · have h1 := (hE S.μ).1
    have h2 := (hE S.μ).2
    refine Filter.Eventually.and ?_ ?_
    · refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
      by_cases h : coupling S.η S.Q ((1 / 2 : ℝ) ^ (j + κ) * S.r) ^ 2 < 1
      · exact (h2 S.Q S.η S.P S.δ _ S.N _ h).mono fun b hb _ => hb
      · exact Eventually.of_forall fun b h' => absurd h' h
    · exact ae_all_iff.2 fun z => h1 _ (Norms.isOpen_openSquare _ _).measurableSet

end PlanarDrift

