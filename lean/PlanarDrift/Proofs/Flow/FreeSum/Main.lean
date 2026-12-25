module

public import PlanarDrift.Proofs.Flow.FreeSum.Sums

/-! Proof of `Flow.FreeSum.Stmt` (Lemma 7.5 and Lemma 7.6 (iii), (iv) for the free bond,
§7.3) from `Flow.Torus.Stmt`, `Flow.FreeBond.Stmt` (only the first bound, for the
convergence of the series), `Flow.SpaceBasic.Stmt` and `Flow.SpaceMaps.Stmt`.

(i) `∑ R x u` is a finite sum of translates of `u` plus `γ` times the periodic function of
`Flow.Torus.Stmt`. (ii) For an odd source, `∑ x_i R x u` is a sum of such functions for the
functions `x_i u` and `ω p_i`, where `p` is the gradient of the periodic function of `u` and `ω`
the window, minus `y_i` times the periodic function of `u`. (iii) The sum over the cells is an
integral over the plane. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

namespace FreeSum

open FlowBonds

theorem summable_bond (hF : Flow.FreeBond.Stmt) {σ K : ℝ} {ℓ : ℕ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K)
    (hℓ : 3 ≤ ℓ) (hR : IsFreeBond σ K ℓ R) (u : SourceSpace) :
    Summable (fun x => R x u) ∧
      ∀ i : Fin 2, Summable fun x : Fin 2 → ℤ => (x i : ℝ) • R x u := by
  obtain ⟨C, hC⟩ := hF
  have h1 := ((hC σ K ℓ hσ hK hℓ).2 R hR).1.norm_le
  set D := C * (ℓ : ℝ) ^ C * (1 + Real.log K) with hD
  have hD0 : 0 ≤ D := by have := Real.log_nonneg hK; positivity
  have hM : (1 : ℝ) ≤ K + ℓ := le_add_of_le_of_nonneg hK (Nat.cast_nonneg ℓ)
  have h2 : ∀ x, ‖R x u‖ ≤ D * Bg.weight 0 (1 / 10) (K + ℓ) x * ‖u‖ := fun x =>
    ((R x).le_opNorm u).trans (mul_le_mul_of_nonneg_right ((h1 x).trans
      (mul_le_mul_of_nonneg_left (weight_mono le_rfl (by norm_num) (by norm_num)
        (zero_lt_one.trans_le hM) le_rfl x) hD0)) (norm_nonneg u))
  have h3 := ((summable_mul_weight hM 0).mul_left D).mul_right ‖u‖
  have w0 : ∀ x, 0 ≤ D * Bg.weight 0 (1 / 10) (K + ℓ) x * ‖u‖ := fun x =>
    (norm_nonneg _).trans (h2 x)
  have e : ∀ x, D * ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K + ℓ) x) * ‖u‖ =
      D * Bg.weight 0 (1 / 10) (K + ℓ) x * ‖u‖ +
        ‖latticePoint x‖ * (D * Bg.weight 0 (1 / 10) (K + ℓ) x * ‖u‖) := fun x => by ring
  refine ⟨Summable.of_norm_bounded h3 fun x => ?_, fun i => Summable.of_norm_bounded h3 fun x => ?_⟩
  · rw [e]
    exact (h2 x).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (w0 x)))
  · rw [e, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_int_le x i) (h2 x) (norm_nonneg _) (norm_nonneg _)).trans
      (le_add_of_nonneg_left (w0 x))

/-- The norm of `γ' Y' - γ Y`. -/
theorem norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K K' a b : ℝ}
    (hK : 1 ≤ K) (h : K ≤ K') {Y Y' : E} (h1 : ‖Y‖ ≤ a) (h2 : ‖Y' - Y‖ ≤ (K ^ 2)⁻¹ * b) :
    ‖(1 - (K' ^ 2)⁻¹) • Y' - (1 - (K ^ 2)⁻¹) • Y‖ ≤ (K ^ 2)⁻¹ * (a + b) := by
  have K0 : 0 < K := zero_lt_one.trans_le hK
  have k0 : 0 < (K ^ 2)⁻¹ := inv_pos.2 (pow_pos K0 2)
  have k1 : (K' ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ := inv_anti₀ (pow_pos K0 2) (pow_le_pow_left₀ K0.le h 2)
  have k2 : 0 < (K' ^ 2)⁻¹ := inv_pos.2 (pow_pos (K0.trans_le h) 2)
  have k3 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have e : (1 - (K' ^ 2)⁻¹) • Y' - (1 - (K ^ 2)⁻¹) • Y =
      (1 - (K' ^ 2)⁻¹) • (Y' - Y) + ((K ^ 2)⁻¹ - (K' ^ 2)⁻¹) • Y := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (k1.trans k3)),
    Real.norm_of_nonneg (sub_nonneg.2 k1)]
  have n1 : (1 - (K' ^ 2)⁻¹) * ‖Y' - Y‖ ≤ 1 * ‖Y' - Y‖ :=
    mul_le_mul_of_nonneg_right (sub_le_self _ k2.le) (norm_nonneg _)
  have n2 : ((K ^ 2)⁻¹ - (K' ^ 2)⁻¹) * ‖Y‖ ≤ (K ^ 2)⁻¹ * a :=
    mul_le_mul (sub_le_self _ k2.le) h1 (norm_nonneg _) k0.le
  linarith only [n1, n2, h2]

theorem norm_gamma_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K a : ℝ}
    (hK : 1 ≤ K) {Y : E} (h1 : ‖Y‖ ≤ a) : ‖(1 - (K ^ 2)⁻¹) • Y‖ ≤ a := by
  have k0 : 0 < (K ^ 2)⁻¹ := inv_pos.2 (pow_pos (zero_lt_one.trans_le hK) 2)
  have k3 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 k3)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ k0.le)).trans h1

theorem apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : E →L[ℝ] F} {q b : ℝ} (hT : ‖T‖ ≤ q) {x : E} (hx : ‖x‖ ≤ b) :
    ‖T x‖ ≤ q * b :=
  (T.le_opNorm x).trans (mul_le_mul hT hx (norm_nonneg _) ((norm_nonneg _).trans hT))

/-- The bound of the sum `B X₁ - 2σ B X₂ - B₁ X`. -/
theorem norm_three_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B B' : E →L[ℝ] F} {q a b c σ : ℝ} (hB : ‖B‖ ≤ q)
    (hB' : ‖B'‖ ≤ q) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) {X X₁ X₂ : E} (h1 : ‖X₁‖ ≤ a) (h2 : ‖X₂‖ ≤ b)
    (h3 : ‖X‖ ≤ c) : ‖B X₁ - (2 * σ) • B X₂ - B' X‖ ≤ q * (a + 4 * b + c) := by
  have g1 := apply_le hB h1
  have g2 := apply_le hB h2
  have g3 := apply_le hB' h3
  have g4 : ‖(2 * σ) • B X₂‖ ≤ 4 * (q * b) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [hσ.1])]
    exact mul_le_mul (by linarith only [hσ.2]) g2 (norm_nonneg _) (by norm_num)
  have n1 := norm_sub_le (B X₁ - (2 * σ) • B X₂) (B' X)
  have n2 := norm_sub_le (B X₁) ((2 * σ) • B X₂)
  linarith only [g1, g3, g4, n1, n2]

/-- The two bounds of the second part, from those of the norms. -/
theorem osc_pair_le {l K K' s y c c' : ℝ} (hK : 1 ≤ K) (h : K ≤ K') {a Y Y' : LocalSpace l}
    (h0 : ‖a‖ ≤ s) (h1 : ‖Y‖ ≤ y) (h2 : ‖Y' - Y‖ ≤ (K ^ 2)⁻¹ * y) :
    (a + (1 - (K ^ 2)⁻¹) • Y + c • LocalSpace.one l).osc ≤ s + y ∧
    (a + (1 - (K' ^ 2)⁻¹) • Y' + c' • LocalSpace.one l -
      (a + (1 - (K ^ 2)⁻¹) • Y + c • LocalSpace.one l)).osc ≤ (K ^ 2)⁻¹ * (y + y) := by
  constructor
  · rw [osc_add_const]
    exact (osc_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add h0 (norm_gamma_smul_le hK h1)))
  · have e : a + (1 - (K' ^ 2)⁻¹) • Y' + c' • LocalSpace.one l -
        (a + (1 - (K ^ 2)⁻¹) • Y + c • LocalSpace.one l) =
        ((1 - (K' ^ 2)⁻¹) • Y' - (1 - (K ^ 2)⁻¹) • Y) + (c' - c) • LocalSpace.one l := by module
    rw [e, osc_add_const]
    exact (osc_le_norm _).trans (norm_smul_sub_le hK h h1 h2)

/-- The data for `ω p_i` at the two lengths: here also the function depends on the length. -/
theorem exists_second {C b : ℝ} (hC : 0 ≤ C) (hT : ∀ (σ K K' : ℝ) (u : Plane → ℝ),
      σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → IsLocalFun u →
        ∃ X X' p p', IsPot C σ K K' u X X' p p') {σ K K' m : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) (h1 : K ≤ K') (h2 : K' ≤ 2 * K) {ω : Plane → ℝ}
    (hω : IsWindow ω) (hb : ∀ x, ‖ω x‖ ≤ b) {p p' : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare 0 3)))
    (hp' : MemLp p' 2 (volume.restrict (openSquare 0 3))) (g1 : l2 3 p ≤ m)
    (g2 : l2 3 (fun x => p' x - p x) ≤ (K ^ 2)⁻¹ * m) (i : Fin 2) :
    ∃ X X' : LocalSpace 3,
      (∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = pot σ (fun x => ω x * p x i) K x) ∧
      (∀ᵐ x, x ∈ openSquare 0 3 → X'.fn x = pot σ (fun x => ω x * p' x i) K' x) ∧
      ‖X‖ ≤ C * (b * m) ∧ ‖X' - X‖ ≤ (K ^ 2)⁻¹ * (2 * (C * (b * m))) := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hK' := hK.trans h1
  have k0 : 0 < (K ^ 2)⁻¹ := inv_pos.2 (pow_pos (zero_lt_one.trans_le hK) 2)
  obtain ⟨w1, w2⟩ := window_mul hω hb hp i
  obtain ⟨d1, d2⟩ := window_mul hω hb (p := fun x => p' x - p x) (hp'.sub hp) i
  obtain ⟨X, Y, _, _, hX⟩ := hT σ K K' _ hσ hK h1 h2 w1
  obtain ⟨Z, _, _, _, hZ⟩ := hT σ K' K' _ hσ hK' le_rfl (by linarith) d1
  have n1 : nrm (fun x => ω x * p x i) ≤ b * m := w2.trans (mul_le_mul_of_nonneg_left g1 b0)
  have n2 : nrm (fun x => ω x * (p' x - p x) i) ≤ b * ((K ^ 2)⁻¹ * m) :=
    d2.trans (mul_le_mul_of_nonneg_left g2 b0)
  refine ⟨X, Y + Z, hX.fn, ?_, hX.norm_le.trans (mul_le_mul_of_nonneg_left n1 hC), ?_⟩
  · have e : (fun x => ω x * p x i + ω x * (p' x - p x) i) = fun x => ω x * p' x i := by
      funext x; simp only [PiLp.sub_apply]; ring
    have ha := pot_add_ae (σ := σ) (K := K') (by linarith [hσ.1]) (by linarith) w1.integrable
      d1.integrable
    rw [e] at ha
    filter_upwards [hX.fn', hZ.fn, ha, FlowBonds.fn_add Y Z] with x q1 q2 q3 q4 hx
    rw [q4, q3, q1 hx, q2 hx]
  · rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖Y - X‖ ≤ C * (K ^ 2)⁻¹ * (b * m) :=
      hX.norm_sub.trans (mul_le_mul_of_nonneg_left n1 (mul_nonneg hC k0.le))
    have t2 : ‖Z‖ ≤ C * (b * ((K ^ 2)⁻¹ * m)) :=
      hZ.norm_le.trans (mul_le_mul_of_nonneg_left n2 hC)
    linarith only [t1, t2]

end FreeSum

open FreeSum FlowBonds

theorem Flow.FreeSum.proof_of (hB : Flow.SpaceBasic.Stmt) (hM : Flow.SpaceMaps.Stmt)
    (hT : Flow.Torus.Stmt) (hF : Flow.FreeBond.Stmt) : Flow.FreeSum.Stmt := by
  obtain ⟨Ca, hCa⟩ := exists_box hM
  obtain ⟨Cb, hCb⟩ := exists_extension hM
  obtain ⟨L, hL, hP⟩ := exists_isPot hT
  obtain ⟨ω, hω⟩ := exists_isWindow
  obtain ⟨b, hb⟩ := hω.test.contDiff.continuous.bounded_above_of_compact_support hω.test.compact
  obtain ⟨I, hI, hI9⟩ := exists_integralCLM
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  set o := ‖LocalSpace.one 3‖ with ho
  have o0 : 0 ≤ o := norm_nonneg _
  set y₀ := 6 * L + 24 * (L * (b * L)) with hy₀
  have hLb : 0 ≤ L * (b * L) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (2 + 9 * L + 9 * o + 2 * y₀)
  have y0 : 0 ≤ y₀ := by positivity
  set C := Ca + Cb with hC
  refine ⟨N * C + C, fun σ K K' ℓ R R' hσ hK h1 h2 hℓ hR hR' u => ?_⟩
  have hK' := hK.trans h1
  have σ0 : 0 < σ := by linarith [hσ.1]
  have K0 : 0 < K := by linarith
  have K0' : 0 < K' := by linarith
  have k0 : 0 < (K ^ 2)⁻¹ := by positivity
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  set q := (C : ℝ) * (ℓ : ℝ) ^ C with hq
  have q0 : 0 ≤ q := by positivity
  have mono : ∀ c : ℕ, c ≤ C → (c : ℝ) * (ℓ : ℝ) ^ c ≤ q := fun c hc =>
    mul_le_mul (Nat.cast_le.2 hc) (pow_le_pow_right₀ l1 hc) (pow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _)
  have fin : ∀ t : ℝ, t ≤ N → t * q ≤ ((N * C + C : ℕ) : ℝ) * (ℓ : ℝ) ^ (N * C + C) := by
    intro t ht
    have hc : (N * C : ℝ) ≤ ((N * C + C : ℕ) : ℝ) := by
      push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    calc _ ≤ N * q := mul_le_mul_of_nonneg_right ht q0
      _ = (N * C : ℝ) * (ℓ : ℝ) ^ C := by rw [hq]; ring
      _ ≤ _ := mul_le_mul hc (pow_le_pow_right₀ l1 (Nat.le_add_left _ _))
        (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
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
  set n := ‖u‖ with hn
  have n0 : 0 ≤ n := norm_nonneg _
  have qn : 0 ≤ q * n := by positivity
  have kqn : 0 ≤ (K ^ 2)⁻¹ * (q * n) := by positivity
  have hu := isLocalFun_source u
  have hun := nrm_source_le u
  obtain ⟨s1, s2⟩ := summable_bond hF hσ hK hℓ hR u
  obtain ⟨s1', s2'⟩ := summable_bond hF hσ hK' hℓ hR' u
  obtain ⟨X, X', p, p', hX⟩ := hP σ K K' u.fn hσ hK h1 h2 hu
  have h3 : L * (3 * n) = 3 * L * n := by ring
  have x1 : ‖X‖ ≤ 3 * L * n := hX.norm_le.trans ((mul_le_mul_of_nonneg_left hun hL).trans_eq h3)
  have x2 : ‖X' - X‖ ≤ (K ^ 2)⁻¹ * (3 * L * n) := by
    refine hX.norm_sub.trans ?_
    calc _ ≤ L * (K ^ 2)⁻¹ * (3 * n) := mul_le_mul_of_nonneg_left hun (mul_nonneg hL k0.le)
      _ = _ := by ring
  refine ⟨⟨s1, ?_, ?_⟩, fun hodd i => ⟨s2 i, ?_⟩, mean_eq σ0 K0 hℓ hR u,
    fun i => moment_eq σ0 K0 hℓ hR u i⟩
  · rw [sum_formula hB hℓ σ0 K0 hR hAb hE u s1 hX.fn]
    have t1 : ‖A u‖ ≤ q * n := apply_le hA le_rfl
    have t2 := norm_gamma_smul_le hK (apply_le hBn x1)
    have t3 : ‖u.integral • LocalSpace.one ℓ‖ ≤ 9 * n * (q * o) := by
      rw [norm_smul, ← hI]
      refine mul_le_mul ?_ one_le (norm_nonneg _) (by positivity)
      exact apply_le hI9 le_rfl
    refine ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    calc _ ≤ (1 + 3 * L + 9 * o) * q * n := by linarith only [t1, t2, t3]
      _ ≤ _ := mul_le_mul_of_nonneg_right (fin _ (by linarith only [hN, y0, hL])) n0
  · rw [sum_formula hB hℓ σ0 K0 hR hAb hE u s1 hX.fn,
      sum_formula hB hℓ σ0 K0' hR' hAb hE u s1' hX.fn']
    have t := norm_smul_sub_le (Y := B X) (Y' := B X') (b := q * (3 * L * n)) hK h1
      (apply_le hBn x1) (by
        rw [← map_sub]
        exact (apply_le hBn x2).trans_eq (by ring))
    have e : A u + (1 - (K' ^ 2)⁻¹) • B X' - u.integral • LocalSpace.one ℓ -
        (A u + (1 - (K ^ 2)⁻¹) • B X - u.integral • LocalSpace.one ℓ) =
        (1 - (K' ^ 2)⁻¹) • B X' - (1 - (K ^ 2)⁻¹) • B X := by abel
    rw [e]
    calc _ ≤ (6 * L) * q * (K ^ 2)⁻¹ * n := t.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (fin _ (by linarith only [hN, y0, hL, o0])) k0.le) n0
  · have hu0 : u.integral = 0 := by
      have e1 : ∫ x, u.fn (-x) = -∫ x, u.fn x := by
        rw [← integral_neg]; exact integral_congr_ae hodd
      rw [integral_neg_eq_self] at e1
      rw [SourceSpace.integral]; linarith only [e1]
    have hv := isLocalFun_coord u i
    have hvn := nrm_coord_le u i
    obtain ⟨X₁, X₁', _, _, hX₁⟩ := hP σ K K' _ hσ hK h1 h2 hv
    have y1 : ‖X₁‖ ≤ 3 * L * n :=
      hX₁.norm_le.trans ((mul_le_mul_of_nonneg_left hvn hL).trans_eq h3)
    have y2 : ‖X₁' - X₁‖ ≤ (K ^ 2)⁻¹ * (3 * L * n) := by
      refine hX₁.norm_sub.trans ?_
      calc _ ≤ L * (K ^ 2)⁻¹ * (3 * n) := mul_le_mul_of_nonneg_left hvn (mul_nonneg hL k0.le)
        _ = _ := by ring
    have g1 : l2 3 p ≤ 3 * L * n :=
      hX.grad_le.trans ((mul_le_mul_of_nonneg_left hun hL).trans_eq h3)
    have g2 : l2 3 (fun x => p' x - p x) ≤ (K ^ 2)⁻¹ * (3 * L * n) := by
      refine hX.grad_sub.trans ?_
      calc _ ≤ L * (K ^ 2)⁻¹ * (3 * n) := mul_le_mul_of_nonneg_left hun (mul_nonneg hL k0.le)
        _ = _ := by ring
    obtain ⟨X₂, X₂', z1, z2, z3, z4⟩ := exists_second hL hP hσ hK h1 h2 hω hb
      hX.isH1.gradMemLp hX.isH1'.gradMemLp g1 g2 i
    obtain ⟨c, hc⟩ := first_formula hB hℓ σ0 K0 hR hAb hE u hu0 i (s2 i) hX.isH1 hω
      (window_mul hω hb hX.isH1.gradMemLp i).1.integrable hX.fn hX₁.fn z1
    obtain ⟨c', hc'⟩ := first_formula hB hℓ σ0 K0' hR' hAb hE u hu0 i (s2' i) hX.isH1' hω
      (window_mul hω hb hX.isH1'.gradMemLp i).1.integrable hX.fn' hX₁.fn' z2
    have t0 : ‖A₁ i u‖ ≤ q * n := apply_le (hA₁ i) le_rfl
    have t1 : ‖B X₁ - (2 * σ) • B X₂ - B₁ i X‖ ≤ y₀ * (q * n) := by
      refine (norm_three_le hBn (hB₁ i) hσ y1 z3 x1).trans ?_
      have := mul_nonneg hLb qn
      calc _ = y₀ * (q * n) - 12 * (L * (b * L) * (q * n)) := by rw [hy₀]; ring
        _ ≤ _ := by linarith only [this]
    have t2 : ‖(B X₁' - (2 * σ) • B X₂' - B₁ i X') - (B X₁ - (2 * σ) • B X₂ - B₁ i X)‖ ≤
        (K ^ 2)⁻¹ * (y₀ * (q * n)) := by
      have e : (B X₁' - (2 * σ) • B X₂' - B₁ i X') - (B X₁ - (2 * σ) • B X₂ - B₁ i X) =
          B (X₁' - X₁) - (2 * σ) • B (X₂' - X₂) - B₁ i (X' - X) := by
        simp only [map_sub]; module
      rw [e]
      refine (norm_three_le hBn (hB₁ i) hσ y2 z4 x2).trans_eq ?_
      rw [hy₀]; ring
    obtain ⟨r1, r2⟩ := osc_pair_le hK h1 t0 t1 t2 (c := c) (c' := c')
    rw [hc, hc']
    constructor
    · refine r1.trans ?_
      calc _ = (1 + y₀) * q * n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (fin _ (by linarith only [hN, y0, hL, o0])) n0
    · refine r2.trans ?_
      calc _ = (2 * y₀) * q * (K ^ 2)⁻¹ * n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (fin _ (by linarith only [hN, hL, o0])) k0.le) n0

end PlanarDrift
