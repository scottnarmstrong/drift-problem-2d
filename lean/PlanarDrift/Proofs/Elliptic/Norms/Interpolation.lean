module

public import PlanarDrift.Proofs.Elliptic.Norms.Components
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! `TK.Interpolation` (6.13), §6.3. A field `Ψ` with `P_{s'}(Ψ) ≤ 1` is the
sum of `Ψ - Ψ_i`, which is small in `P_s`, of `Ψ_i - Φ` with the cut-off `Φ` of `TK.StepCutoff`,
which is small in `P_s` for small `t`, and of the test field `Φ`, for which one integrates by
parts. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace NormsPf

open NormsGrid

variable {z : Plane} {l : ℝ}

/-- The choice of the generation `i` and of the width `t`. -/
lemma exists_params {a β M : ℝ} (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (i : ℕ) (t : ℝ), 0 < t ∧ t ≤ 1 ∧
      M * ((3 : ℝ) ^ (-(a * i)) + 3 ^ i * t ^ β) ≤ ε ∧ M * (3 ^ i / √t) ≤ C * ε ^ (-C) := by
  set γ : ℝ := 1 / (2 * β) with hγ
  have hγ0 : 0 < γ := by positivity
  set e : ℝ := 1 / a + (1 / a + 1) * γ with he
  have he0 : 0 < e := by positivity
  set A : ℝ := M * (3 * 3 ^ γ * (2 * M + 1) ^ e) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A + e, by positivity, fun ε hε hε1 => ?_⟩
  set δ : ℝ := ε / (2 * M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  set L : ℝ := Real.logb 3 (1 / δ) / a with hL
  have hL0 : 0 ≤ L := by
    refine div_nonneg (Real.logb_nonneg (by norm_num) ?_) ha.le
    exact (one_le_div hδ0).2 hδ1
  have h3L : (3 : ℝ) ^ L = δ ^ (-(1 / a)) := by
    rw [hL, div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
      (by norm_num) (by positivity), one_div δ, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le]
  set i : ℕ := ⌈L⌉₊ with hi
  have hi1 : (3 : ℝ) ^ i ≤ 3 * δ ^ (-(1 / a)) := by
    rw [← h3L, ← Real.rpow_natCast]
    calc (3 : ℝ) ^ (i : ℝ) ≤ 3 ^ (1 + L) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          linarith [Nat.ceil_lt_add_one hL0]
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hi2 : (3 : ℝ) ^ (-(a * i)) ≤ δ := by
    calc (3 : ℝ) ^ (-(a * i)) ≤ 3 ^ (L * (-a)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith [Nat.le_ceil L]
      _ = δ := by
          rw [Real.rpow_mul (by norm_num), h3L, ← Real.rpow_mul hδ0.le]
          rw [show -(1 / a) * -a = 1 by field_simp, Real.rpow_one]
  have h3i : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
  have h3i0 : (0 : ℝ) < 3 ^ i := by positivity
  set t : ℝ := (δ / 3 ^ i) ^ (1 / β) with ht
  have hq0 : 0 < δ / 3 ^ i := by positivity
  have ht0 : 0 < t := by positivity
  have htβ : t ^ β = δ / 3 ^ i := by
    rw [ht, ← Real.rpow_mul hq0.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hts : (√t)⁻¹ = (3 ^ i / δ) ^ γ := by
    rw [Real.sqrt_eq_rpow, ht, ← Real.rpow_mul hq0.le, ← Real.inv_rpow hq0.le, inv_div]
    congr 1
    rw [hγ]; field_simp
  refine ⟨i, t, ht0, ?_, ?_, ?_⟩
  · refine Real.rpow_le_one hq0.le ?_ (by positivity)
    rw [div_le_one h3i0]; linarith
  · rw [htβ, mul_div_cancel₀ _ h3i0.ne']
    calc M * ((3 : ℝ) ^ (-(a * i)) + δ) ≤ M * (δ + δ) := by gcongr
      _ ≤ (2 * M + 1) * δ := by nlinarith
      _ = ε := by rw [hδ]; field_simp
  · have h4 : (3 ^ i / δ) ^ γ ≤ 3 ^ γ * δ ^ (-((1 / a + 1) * γ)) := by
      have h5 : 3 ^ i / δ ≤ 3 * δ ^ (-(1 / a + 1)) := by
        rw [div_le_iff₀ hδ0, mul_assoc, ← Real.rpow_add_one hδ0.ne']
        convert hi1 using 3
        ring
      refine (Real.rpow_le_rpow (by positivity) h5 hγ0.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ0.le, neg_mul]
    have h6 : δ ^ (-e) = (2 * M + 1) ^ e * ε ^ (-e) := by
      rw [hδ, Real.div_rpow hε.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * M + 1)]
      field_simp
    calc M * (3 ^ i / √t) = M * (3 ^ i * (3 ^ i / δ) ^ γ) := by rw [div_eq_mul_inv, hts]
      _ ≤ M * (3 * δ ^ (-(1 / a)) * (3 ^ γ * δ ^ (-((1 / a + 1) * γ)))) := by gcongr
      _ = M * (3 * 3 ^ γ * (δ ^ (-(1 / a)) * δ ^ (-((1 / a + 1) * γ)))) := by ring
      _ = A * ε ^ (-e) := by
        rw [← Real.rpow_add hδ0, show -(1 / a) + -((1 / a + 1) * γ) = -e by rw [he]; ring, h6, hA]
        ring
      _ ≤ (A + e) * ε ^ (-(A + e)) :=
        mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith))
          (by positivity) (by positivity)

/-- `P_s(Ψ - Ψ_i)` is small if `P_{s'}(Ψ) ≤ 1`, `s < s'`. -/
lemma posNorm_sub_cellMean_le {s b : ℝ} (hs : 0 < s) (hsb : s < b) (hb1 : b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s' : ℝ), b < s' → ∀ (z : Plane) (l : ℝ), 0 < l → ∀ Ψ : Plane → Plane,
      MemLp Ψ 2 (volume.restrict (openSquare z l)) → posNorm s' z l Ψ ≤ 1 → ∀ i : ℕ,
      posNorm s z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
        ENNReal.ofReal (C * 3 ^ (-((s' - b) * i))) := by
  obtain ⟨C, hC, h⟩ := TK.PosOfDecay.proof s b hs hsb hb1
  refine ⟨1 + C, by positivity, fun s' hbs z l hl Ψ hΨ hΨ1 i => ?_⟩
  have hb0 : 0 < b := hs.trans hsb
  have hd : ∀ j : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l j Ψ x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(s' * j))) := fun j => by
    have h1 := (Norms.avgNorm_sub_cellMean_le s' j Ψ).trans
      ((Norms.fracSemi_le_posNorm s' Ψ).trans hΨ1)
    rw [Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.le_inv_iff_mul_le.2 ((mul_comm _ _).trans_le h1)
  have hmi : MemLp (cellMean z l i Ψ) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean _ _ _ _ _ _
  have hm : MemLp (fun x => Ψ x - cellMean z l i Ψ x) 2 (volume.restrict (openSquare z l)) :=
    hΨ.sub hmi
  have hdec : ∀ j : ℕ, avgNorm 2 z l (fun x => (Ψ x - cellMean z l i Ψ x) -
      cellMean z l j (fun x => Ψ x - cellMean z l i Ψ x) x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((s' - b) * i)) * 3 ^ (-(b * j))) := by
    intro j
    rw [← Real.rpow_add (by norm_num)]
    rcases le_total j i with hij | hij
    · have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
      refine (avgNorm_sub_cellMean_le hl j hm).trans ((hd i).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)))
      nlinarith
    · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      refine le_trans (le_of_eq (Norms.avgNorm_congr ?_)) ((hd j).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)))
      · filter_upwards [cellMean_eq_of_isStep hl (isStep_cellMean hl i Ψ) hij] with x hx
        rw [cellMean_sub hl j hΨ hmi, hx]
        abel
      · nlinarith
  refine (posNorm_le_add s _).trans ((add_le_add (hd i) ((h Plane z l hl _).1 _ hdec)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, one_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (0 : ℝ) ≤ i := by positivity
  nlinarith

/-- `P_s(D - Φ)` for the cut-off `Φ` of a field `D` which is constant on cells. -/
lemma posNorm_cutoff_le (hM : Bg.MultiscalePoincare.Stmt) {s b : ℝ} (hs : 0 < s) (hsb : s < b)
    (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (i : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ D : Plane → Plane, IsStep z l i D → avgNorm 2 z l D ≤ 1 → ∃ φ₀ φ₁ : Plane → ℝ,
      IsTest (openSquare z l) φ₀ ∧ IsTest (openSquare z l) φ₁ ∧
      posNorm s z l (fun x => D x - field φ₀ φ₁ x) ≤
        ENNReal.ofReal (C * (3 ^ i * t ^ (1 / 2 - b))) ∧
      avgNorm 2 z l (∇ φ₀) + avgNorm 2 z l (∇ φ₁) ≤ ENNReal.ofReal (C * (3 ^ i / √t) / l) := by
  obtain ⟨C₁, hC₁, h⟩ := TK.PosOfDecay.proof s b hs hsb (by linarith)
  obtain ⟨C₂, hC₂, hK⟩ := exists_cutoff
  obtain ⟨C₃, hC₃, hP⟩ := poincare_cells hM
  have hb0 : 0 < b := hs.trans hsb
  set K : ℝ := C₂ * (1 + C₃) with hKdef
  have hK0 : 0 < K := by positivity
  have hKC : C₂ ≤ K := by rw [hKdef]; nlinarith [mul_pos hC₂ hC₃]
  clear_value K
  refine ⟨(1 + C₁) * K, by positivity, fun z l hl i t ht ht1 D hD hD1 => ?_⟩
  obtain ⟨φ₀, φ₁, h0, h1, a, g⟩ := hK z l hl i t ht ht1 D hD
  have hst0 : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have h3i : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
  have a' := a.trans (mul_le_of_le_one_right' hD1)
  have g' := g.trans (mul_le_of_le_one_right' hD1)
  have hDm := hD.memLp hl
  have hΦ := memLp_field h0 h1
  have hum : MemLp (fun x => D x - field φ₀ φ₁ x) 2 (volume.restrict (openSquare z l)) :=
    hDm.sub hΦ
  refine ⟨φ₀, φ₁, h0, h1, ?_, g'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  swap
  · calc C₂ / (√t * l) * 3 ^ i = C₂ * (3 ^ i / √t) / l := by field_simp
      _ ≤ (1 + C₁) * K * (3 ^ i / √t) / l := by
        gcongr
        nlinarith [mul_pos hC₁ hK0]
  set T : ℝ := 3 ^ i * t ^ (1 / 2 - b) with hT
  have hsT : √t ≤ T := by
    rw [hT, Real.sqrt_eq_rpow]
    have e1 := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show 1 / 2 - b ≤ 1 / 2 by linarith)
    have e2 : 0 ≤ t ^ (1 / 2 - b) := by positivity
    nlinarith
  have hT0 : 0 < T := hst0.trans_le hsT
  have hdec : ∀ j : ℕ, avgNorm 2 z l (fun x => (D x - field φ₀ φ₁ x) -
      cellMean z l j (fun x => D x - field φ₀ φ₁ x) x) ≤
      ENNReal.ofReal (K * T * 3 ^ (-(b * j))) := by
    intro j
    have e1 := (avgNorm_sub_cellMean_le hl j hum).trans a'
    rcases le_total j i with hij | hij
    · refine e1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
      have e2 : t ^ (1 / 2 - b) ≤ T * 3 ^ (-(b * j)) := by
        have e3 : (1 : ℝ) ≤ 3 ^ i * 3 ^ (-(b * j)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
          refine Real.one_le_rpow (by norm_num) ?_
          have : (0 : ℝ) ≤ j := by positivity
          nlinarith
        have e4 : 0 ≤ t ^ (1 / 2 - b) := by positivity
        rw [hT]; nlinarith
      have e5 : √t ≤ t ^ (1 / 2 - b) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      calc C₂ * √t ≤ K * (T * 3 ^ (-(b * j))) := by gcongr; exact e5.trans e2
        _ = _ := by ring
    · -- the averages of `D` do not change
      have e2 : avgNorm 2 z l (fun x => (D x - field φ₀ φ₁ x) -
          cellMean z l j (fun x => D x - field φ₀ φ₁ x) x) ≤
          ENNReal.ofReal (C₃ * C₂ * (3 ^ i * 3 ^ (-(j : ℝ)) / √t)) := by
        have e3 : avgNorm 2 z l (fun x => (D x - field φ₀ φ₁ x) -
            cellMean z l j (fun x => D x - field φ₀ φ₁ x) x) =
            avgNorm 2 z l (fun x => (-1 : ℝ) • (field φ₀ φ₁ x -
              cellMean z l j (field φ₀ φ₁) x)) := by
          refine Norms.avgNorm_congr ?_
          filter_upwards [cellMean_eq_of_isStep hl hD hij] with x hx
          rw [cellMean_sub hl j hDm hΦ, hx, neg_one_smul]
          abel
        rw [e3, Norms.avgNorm_const_smul, enorm_neg, enorm_one, one_mul]
        refine (avgNorm_sub_cellMean_le_components hl j hΦ).trans ?_
        have h0' := (hP z l hl φ₀ (∇ φ₀)).1 h0.isH10.toIsH1 j
        have h1' := (hP z l hl φ₁ (∇ φ₁)).1 h1.isH10.toIsH1 j
        refine (add_le_add h0' h1').trans ?_
        rw [← mul_add]
        refine (mul_le_mul' le_rfl g').trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top e1
      rw [← ENNReal.ofReal_toReal hf] at e1 e2 ⊢
      set d := (avgNorm 2 z l (fun x => (D x - field φ₀ φ₁ x) -
        cellMean z l j (fun x => D x - field φ₀ φ₁ x) x)).toReal
      have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at e1 e2
      refine ENNReal.ofReal_le_ofReal ?_
      have e1' : d ≤ K * √t := e1.trans (by gcongr)
      have e2' : d ≤ K * (3 ^ i * 3 ^ (-(j : ℝ)) / √t) := e2.trans (by
        gcongr
        rw [hKdef]; nlinarith)
      have hb1 : 0 ≤ 1 - b := by linarith
      calc d = d ^ (1 - b) * d ^ b := by rw [← Real.rpow_add' hd0 (by simp)]; simp
        _ ≤ (K * √t) ^ (1 - b) * (K * (3 ^ i * 3 ^ (-(j : ℝ)) / √t)) ^ b := by gcongr
        _ = K * t ^ (1 / 2 - b) * ((3 : ℝ) ^ i) ^ b * 3 ^ (-(b * j)) := by
          rw [Real.mul_rpow hK0.le hst0.le, Real.mul_rpow hK0.le (by positivity),
            Real.div_rpow (by positivity) hst0.le, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num) (-(j : ℝ)) b]
          have k1 : K ^ (1 - b) * K ^ b = K := by
            rw [← Real.rpow_add hK0]; simp
          have k2 : √t ^ (1 - b) / √t ^ b = t ^ (1 / 2 - b) := by
            rw [← Real.rpow_sub hst0, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
            congr 1; ring
          have k3 : -(j : ℝ) * b = -(b * j) := by ring
          rw [k3, ← k2]
          nth_rewrite 3 [← k1]
          ring
        _ ≤ K * t ^ (1 / 2 - b) * 3 ^ i * 3 ^ (-(b * j)) := by
          gcongr
          exact Real.rpow_le_self_of_one_le h3i (by linarith)
        _ = _ := by rw [hT]; ring
  refine (posNorm_le_add s _).trans ((add_le_add a' ((h Plane z l hl _).1 _ hdec)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : C₂ * √t ≤ K * T := by gcongr
  nlinarith

end NormsPf

open NormsGrid NormsPf

theorem TK.Interpolation.proof_of (hM : Bg.MultiscalePoincare.Stmt) :
    TK.Interpolation.Stmt := by
  intro s s' hs hss hs'
  set b : ℝ := (s + s') / 2 with hb
  have hsb : s < b := by rw [hb]; linarith
  have hbs : b < s' := by rw [hb]; linarith
  obtain ⟨C₁, hC₁, h1⟩ := posNorm_sub_cellMean_le hs hsb (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := posNorm_cutoff_le hM hs hsb (by linarith)
  obtain ⟨C, hC, h3⟩ := exists_params (a := s' - b) (β := 1 / 2 - b) (M := C₁ + C₂)
    (by linarith) (by linarith) (by positivity)
  refine ⟨C, hC, fun z l hl f p hf ε hε hε1 => ?_⟩
  obtain ⟨i, t, ht, ht1, h4, h5⟩ := h3 ε hε hε1
  have hpm := hf.gradMemLp
  have hlt : ENNReal.ofReal l ≠ 0 := by simpa using hl
  rw [negNorm, ENNReal.mul_iSup]
  refine iSup_le fun Ψ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hΨ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hΨ1 => ?_
  have a1 := h1 s' hbs z l hl Ψ hΨ hΨ1 i
  obtain ⟨φ₀, φ₁, t0, t1, a2, a3⟩ := h2 z l hl i t ht ht1 (cellMean z l i Ψ)
    (isStep_cellMean hl i Ψ) ((avgNorm_cellMean_le hl i hΨ).trans
      ((Norms.avgNorm_le_posNorm s' Ψ).trans hΨ1))
  have hmi : MemLp (cellMean z l i Ψ) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean _ _ _ _ _ _
  have hΦ := memLp_field t0 t1
  have m1 : MemLp (fun x => Ψ x - cellMean z l i Ψ x) 2 (volume.restrict (openSquare z l)) :=
    hΨ.sub hmi
  have m2 : MemLp (fun x => cellMean z l i Ψ x - field φ₀ φ₁ x) 2
      (volume.restrict (openSquare z l)) := hmi.sub hΦ
  have m3 : Integrable (fun x => ⟪p x, cellMean z l i Ψ x - field φ₀ φ₁ x⟫ +
      ⟪p x, field φ₀ φ₁ x⟫) (volume.restrict (openSquare z l)) :=
    (Norms.integrable_inner hpm m2).add (Norms.integrable_inner hpm hΦ)
  have e : ⨍ x in openSquare z l, ⟪p x, Ψ x⟫ =
      (⨍ x in openSquare z l, ⟪p x, Ψ x - cellMean z l i Ψ x⟫) +
        ((⨍ x in openSquare z l, ⟪p x, cellMean z l i Ψ x - field φ₀ φ₁ x⟫) +
          ⨍ x in openSquare z l, ⟪p x, field φ₀ φ₁ x⟫) := by
    rw [← Norms.average_add' (Norms.integrable_inner hpm m2) (Norms.integrable_inner hpm hΦ),
      ← Norms.average_add' (Norms.integrable_inner hpm m1) m3]
    simp only [← inner_add_right, sub_add_cancel]
  -- the test field
  have b3 : ENNReal.ofReal l * ENNReal.ofReal (⨍ x in openSquare z l, ⟪p x, field φ₀ φ₁ x⟫) ≤
      ENNReal.ofReal (C * ε ^ (-C)) * avgNorm 2 z l f := by
    have hdm := memLp_div t0 t1
    have e1 : ⨍ x in openSquare z l, ⟪p x, field φ₀ φ₁ x⟫ =
        -⨍ x in openSquare z l, ⟪f x, ∇ φ₀ x 0 + ∇ φ₁ x 1⟫ := by
      rw [setAverage_eq, setAverage_eq, integral_inner_field hf t0 t1, smul_neg]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have e2 : ENNReal.ofReal (⨍ x in openSquare z l, ⟪p x, field φ₀ φ₁ x⟫) ≤
        avgNorm 2 z l f * ENNReal.ofReal (C₂ * (3 ^ i / √t) / l) := by
      rw [e1]
      refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
      rw [Norms.setAverage_eq_integral]
      exact (abs_integral_inner_le hl hf.memLp hdm).trans
        (mul_le_mul' le_rfl ((avgNorm_div_le t0 t1).trans a3))
    refine (mul_le_mul' le_rfl e2).trans ?_
    rw [mul_left_comm, mul_comm (avgNorm 2 z l f), ← ENNReal.ofReal_mul hl.le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [mul_div_cancel₀ _ hl.ne']
    refine le_trans ?_ h5
    gcongr
    linarith
  have b1 := (Norms.pairing_le hl s (G := p) (a1.trans_lt ENNReal.ofReal_lt_top).ne).trans
    (mul_le_mul' le_rfl a1)
  have b2 := (Norms.pairing_le hl s (G := p) (a2.trans_lt ENNReal.ofReal_lt_top).ne).trans
    (mul_le_mul' le_rfl a2)
  rw [e]
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add b1
    (ENNReal.ofReal_add_le.trans (add_le_add b2 le_rfl))))).trans ?_
  rw [← add_assoc, mul_add]
  refine add_le_add ?_ b3
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
    mul_comm (ENNReal.ofReal ε)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_trans ?_ h4))
  have k1 : (0 : ℝ) ≤ 3 ^ (-((s' - b) * i)) := by positivity
  have k2 : (0 : ℝ) ≤ 3 ^ i * t ^ (1 / 2 - b) := by positivity
  nlinarith

theorem TK.Interpolation.proof : TK.Interpolation.Stmt :=
  TK.Interpolation.proof_of Bg.MultiscalePoincare.proof

end PlanarDrift
