module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Ring.Units

/-! Expansions of the first order in a parameter `θ ∈ [0,1]`, with an error of the order `θ²`: the
calculus for `Flow.FreeTaylor.Stmt` and `Flow.MeanMoment.Stmt` (§7.6). A family `F` is indexed by
an arbitrary type `κ` (lengths, or lengths with their free bonds), and `θ : κ → ℝ`. -/

public section

open Filter Topology Set

namespace PlanarDrift.FreeTaylor

variable {κ : Type*} {θ : κ → ℝ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {M M' : ℝ}

/-- `F = a + θ b` up to `M θ²`, with coefficients of size `M`. -/
@[expose] def IsTaylor (θ : κ → ℝ) (M : ℝ) (F : κ → E) : Prop :=
  ∃ a b : E, ‖a‖ ≤ M ∧ ‖b‖ ≤ M ∧ ∀ k, ‖F k - a - θ k • b‖ ≤ M * θ k ^ 2

namespace IsTaylor

variable {F G : κ → E}

theorem nonneg (h : IsTaylor θ M F) : 0 ≤ M := by
  obtain ⟨a, -, ha, -⟩ := h
  exact (norm_nonneg a).trans ha

theorem mono (h : IsTaylor θ M F) (hM : M ≤ M') : IsTaylor θ M' F := by
  obtain ⟨a, b, ha, hb, hF⟩ := h
  exact ⟨a, b, ha.trans hM, hb.trans hM, fun k => (hF k).trans (by gcongr)⟩

theorem congr (h : IsTaylor θ M F) (e : ∀ k, G k = F k) : IsTaylor θ M G := by
  rwa [funext e]

theorem reindex {ι : Type*} (h : IsTaylor θ M F) (f : ι → κ) :
    IsTaylor (fun i => θ (f i)) M fun i => F (f i) := by
  obtain ⟨a, b, ha, hb, hF⟩ := h
  exact ⟨a, b, ha, hb, fun k => hF (f k)⟩

theorem const (θ : κ → ℝ) {a : E} (ha : ‖a‖ ≤ M) : IsTaylor θ M fun _ => a := by
  have hM := (norm_nonneg a).trans ha
  exact ⟨a, 0, ha, by simpa using hM, fun k => by simpa using by positivity⟩

theorem of_error (h : 0 ≤ M) (hF : ∀ k, ‖F k‖ ≤ M * θ k ^ 2) : IsTaylor θ M F :=
  ⟨0, 0, by simpa, by simpa, fun k => by simpa using hF k⟩

theorem add (h : IsTaylor θ M F) (h' : IsTaylor θ M' G) :
    IsTaylor θ (M + M') fun k => F k + G k := by
  obtain ⟨a, b, ha, hb, hF⟩ := h
  obtain ⟨a', b', ha', hb', hF'⟩ := h'
  refine ⟨a + a', b + b', (norm_add_le _ _).trans (add_le_add ha ha'),
    (norm_add_le _ _).trans (add_le_add hb hb'), fun k => ?_⟩
  have e : F k + G k - (a + a') - θ k • (b + b') =
      (F k - a - θ k • b) + (G k - a' - θ k • b') := by module
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF k) (hF' k))

theorem map (h : IsTaylor θ M F) (T : E →L[ℝ] V) {q : ℝ} (hT : ‖T‖ ≤ q) :
    IsTaylor θ (q * M) fun k => T (F k) := by
  obtain ⟨a, b, ha, hb, hF⟩ := h
  have hq := (norm_nonneg T).trans hT
  refine ⟨T a, T b, (T.le_opNorm a).trans (by gcongr), (T.le_opNorm b).trans (by gcongr),
    fun k => ?_⟩
  rw [← map_smul, ← map_sub, ← map_sub, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul hT (hF k) (norm_nonneg _) hq)

theorem smul (h : IsTaylor θ M F) {c q : ℝ} (hc : |c| ≤ q) :
    IsTaylor θ (q * M) fun k => c • F k := by
  refine h.map (c • ContinuousLinearMap.id ℝ E) (q := q) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg c).trans hc) fun x => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs]
  gcongr

theorem sub (h : IsTaylor θ M F) (h' : IsTaylor θ M' G) :
    IsTaylor θ (M + M') fun k => F k - G k := by
  have h1 := h.add (h'.smul (c := -1) (q := 1) (by simp))
  rw [one_mul] at h1
  exact h1.congr fun k => by module

section unit

variable (hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1)
include hθ

theorem sq_le (k : κ) : θ k ^ 2 ≤ θ k := by nlinarith [(hθ k).1, (hθ k).2]

theorem norm_le (h : IsTaylor θ M F) (k : κ) : ‖F k‖ ≤ 3 * M := by
  have hM := h.nonneg
  obtain ⟨a, b, ha, hb, hF⟩ := h
  have e : F k = (F k - a - θ k • b) + a + θ k • b := by module
  have h1 : ‖θ k • b‖ ≤ M := by
    rw [norm_smul, Real.norm_of_nonneg (hθ k).1]
    nlinarith [(hθ k).2, norm_nonneg b, (hθ k).1]
  have h2 : M * θ k ^ 2 ≤ M := mul_le_of_le_one_right hM ((sq_le hθ k).trans (hθ k).2)
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith [hF k]

/-- The product with `θ`. -/
theorem theta_smul (h : IsTaylor θ M F) : IsTaylor θ (2 * M) fun k => θ k • F k := by
  have hM := h.nonneg
  obtain ⟨a, b, ha, hb, hF⟩ := h
  refine ⟨0, a, by simpa using hM, by linarith, fun k => ?_⟩
  have e : θ k • F k - 0 - θ k • a = θ k • (F k - a - θ k • b) + (θ k ^ 2) • b := by module
  have h0 := (hθ k).1
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : θ k * ‖F k - a - θ k • b‖ ≤ 1 * (M * θ k ^ 2) :=
    mul_le_mul (hθ k).2 (hF k) (norm_nonneg _) zero_le_one
  have h2 : θ k ^ 2 * ‖b‖ ≤ θ k ^ 2 * M := by gcongr
  linarith

/-- The product with `γ = 1 - θ`. -/
theorem gamma_smul (h : IsTaylor θ M F) : IsTaylor θ (3 * M) fun k => (1 - θ k) • F k := by
  have h1 := h.sub (h.theta_smul hθ)
  exact (h1.mono (by linarith)).congr fun k => by module

/-- A family of operators applied to a family of vectors. -/
theorem apply {L : κ → E →L[ℝ] V} (hL : IsTaylor θ M' L) (h : IsTaylor θ M F) :
    IsTaylor θ (6 * (M' * M)) fun k => L k (F k) := by
  have hM := h.nonneg
  have hM' := hL.nonneg
  have hFn := h.norm_le hθ
  obtain ⟨a, b, ha, hb, hF⟩ := h
  obtain ⟨A, B, hA, hB, hL⟩ := hL
  have hp : 0 ≤ M' * M := by positivity
  have ap : ∀ (T : E →L[ℝ] V) (x : E) (s t : ℝ), 0 ≤ s → ‖T‖ ≤ s → ‖x‖ ≤ t → ‖T x‖ ≤ s * t :=
    fun T x s t hs h1 h2 => (T.le_opNorm x).trans (mul_le_mul h1 h2 (norm_nonneg _) hs)
  refine ⟨A a, A b + B a, (ap A a _ _ hM' hA ha).trans (by linarith),
    ((norm_add_le _ _).trans (add_le_add (ap A b _ _ hM' hA hb) (ap B a _ _ hM' hB ha))).trans
      (by linarith), fun k => ?_⟩
  have h0 := (hθ k).1
  have hs := sq_nonneg (θ k)
  have e : L k (F k) - A a - θ k • (A b + B a) =
      (L k - A - θ k • B) (F k) + (A (F k - a - θ k • b) + θ k • B (F k - a - θ k • b)) +
        (θ k ^ 2) • B b := by
    simp only [sub_apply, smul_apply, map_sub, map_smul]
    module
  rw [e]
  have t1 := ap _ _ _ _ (by positivity) (hL k) (hFn k)
  have t2 := ap A _ _ _ hM' hA (hF k)
  have t3 : ‖θ k • B (F k - a - θ k • b)‖ ≤ 1 * (M' * (M * θ k ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul (hθ k).2 (ap B _ _ _ hM' hB (hF k)) (norm_nonneg _) zero_le_one
  have t4 : ‖(θ k ^ 2) • B b‖ ≤ θ k ^ 2 * (M' * M) := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (ap B b _ _ hM' hB hb) hs
  refine (norm_add₃_le).trans ?_
  have := norm_add_le (A (F k - a - θ k • b)) (θ k • B (F k - a - θ k • b))
  nlinarith

/-- The solution of a linear equation with a small operator. -/
theorem solve [CompleteSpace E] {L : κ → E →L[ℝ] E} {q : ℝ} (hL : IsTaylor θ q L)
    (hq : q ≤ 1 / 8) (h : IsTaylor θ M F) {v : κ → E} (hv : ∀ k, v k = F k + L k (v k)) :
    IsTaylor θ (4 * M) v := by
  have hM := h.nonneg
  have hq0 := hL.nonneg
  have hLn := hL.norm_le hθ
  obtain ⟨a, b, ha, hb, hF⟩ := h
  obtain ⟨A, B, hA, hB, hL⟩ := hL
  have ap : ∀ (T : E →L[ℝ] E) (x : E) (s t : ℝ), 0 ≤ s → ‖T‖ ≤ s → ‖x‖ ≤ t → ‖T x‖ ≤ s * t :=
    fun T x s t hs h1 h2 => (T.le_opNorm x).trans (mul_le_mul h1 h2 (norm_nonneg _) hs)
  -- solutions for the operator `A`
  have key : ∀ (p : E) (m : ℝ), ‖p‖ ≤ m → ∃ x, x = p + A x ∧ ‖x‖ ≤ 8 / 7 * m := by
    intro p m hp
    have hA1 : ‖A‖ < 1 := by linarith
    set U := Units.oneSub A hA1
    refine ⟨(↑U⁻¹ : E →L[ℝ] E) p, ?_, ?_⟩
    · have h1 : ((U : E →L[ℝ] E) * ↑U⁻¹) p = p := by rw [Units.mul_inv]; rfl
      have h2 : (↑U⁻¹ : E →L[ℝ] E) p - A ((↑U⁻¹ : E →L[ℝ] E) p) = p := h1
      exact eq_add_of_sub_eq h2
    · have h1 : ((U : E →L[ℝ] E) * ↑U⁻¹) p = p := by rw [Units.mul_inv]; rfl
      have h2 : (↑U⁻¹ : E →L[ℝ] E) p - A ((↑U⁻¹ : E →L[ℝ] E) p) = p := h1
      generalize (↑U⁻¹ : E →L[ℝ] E) p = x at *
      have h3 := ap A x _ _ hq0 hA le_rfl
      have h4 : ‖x‖ ≤ ‖p‖ + ‖A x‖ := by
        rw [← h2]; simpa using norm_add_le (x - A x) (A x)
      nlinarith [norm_nonneg x]
  obtain ⟨x, hx, hxn⟩ := key a M ha
  have hBx : ‖b + B x‖ ≤ 8 / 7 * M := by
    have := ap B x _ _ hq0 hB hxn
    refine (norm_add_le _ _).trans ?_
    nlinarith
  obtain ⟨y, hy, hyn⟩ := key _ _ hBx
  refine ⟨x, y, by linarith, by linarith, fun k => ?_⟩
  have h0 := (hθ k).1
  have hs := sq_nonneg (θ k)
  set r := v k - x - θ k • y with hr
  have e : r = (F k - a - θ k • b) + (L k r + (L k - A - θ k • B) x) +
      θ k • ((L k - A - θ k • B) y + θ k • B y) := by
    have e1 : r = F k + L k (v k) - (a + A x) - θ k • (b + B x + A y) := by
      rw [← hv k, ← hx, ← hy]
    have e2 : L k r = L k (v k) - L k x - θ k • L k y := by rw [hr, map_sub, map_sub, map_smul]
    refine e1.trans ?_
    rw [e2]
    simp only [sub_apply, smul_apply]
    module
  have t1 := ap _ r _ _ (by linarith) (hLn k) le_rfl
  have t2 := ap _ x _ _ (by positivity) (hL k) hxn
  have t3 : ‖(L k - A - θ k • B) y + θ k • B y‖ ≤ 2 * q * θ k * (8 / 7 * (8 / 7 * M)) := by
    refine (norm_add_le _ _).trans ?_
    have s1 := ap _ y _ _ (by positivity) (hL k) hyn
    have s2 : ‖θ k • B y‖ ≤ θ k * (q * (8 / 7 * (8 / 7 * M))) := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (ap B y _ _ hq0 hB hyn) h0
    have s3 : q * θ k ^ 2 * (8 / 7 * (8 / 7 * M)) ≤ q * θ k * (8 / 7 * (8 / 7 * M)) := by
      have := sq_le hθ k
      gcongr
    linarith
  have t4 : ‖θ k • ((L k - A - θ k • B) y + θ k • B y)‖ ≤
      θ k * (2 * q * θ k * (8 / 7 * (8 / 7 * M))) := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left t3 h0
  have t5 : ‖r‖ ≤ M * θ k ^ 2 + (3 * q * ‖r‖ + q * θ k ^ 2 * (8 / 7 * M)) +
      θ k * (2 * q * θ k * (8 / 7 * (8 / 7 * M))) := by
    conv_lhs => rw [e]
    refine (norm_add₃_le).trans ?_
    have := norm_add_le (L k r) ((L k - A - θ k • B) x)
    linarith [hF k]
  have hN : 0 ≤ M * θ k ^ 2 := by positivity
  have u1 : q * ‖r‖ ≤ 1 / 8 * ‖r‖ := by gcongr
  have u2 : q * (M * θ k ^ 2) ≤ 1 / 8 * (M * θ k ^ 2) := by gcongr
  nlinarith

end unit

end IsTaylor

/-! ### Families of operators -/

/-- The coefficients are determined, if `θ` takes all values in `(0,1]`. -/
theorem coeff_eq_zero (hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k, θ k = s) {a b : E}
    (h : ∀ k, ‖a + θ k • b‖ ≤ M * θ k ^ 2) : a = 0 ∧ b = 0 := by
  have hs' : ∀ s ∈ Ioc (0 : ℝ) 1, ‖a + s • b‖ ≤ M * s ^ 2 := fun s h1 => by
    obtain ⟨k, rfl⟩ := hs s h1; exact h k
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have lim : ∀ f : ℝ → E, Continuous f → ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 →
      (∀ s ∈ Ioc (0 : ℝ) 1, ‖f s‖ ≤ g s) → f 0 = 0 := fun f hf g hg hg0 hle => by
    have h1 := le_of_tendsto_of_tendsto
      ((hf.norm.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) (hm.mono fun s hs => hle s hs)
    rw [hg0] at h1
    exact norm_le_zero_iff.1 h1
  have ha : a = 0 := by
    simpa using lim (fun s => a + s • b) (by fun_prop) (fun s => M * s ^ 2) (by fun_prop)
      (by simp) hs'
  refine ⟨ha, lim (fun _ => b) continuous_const (fun s => M * s) (by fun_prop) (by simp)
    fun s h1 => ?_⟩
  have h2 := hs' s h1
  rw [ha, zero_add, norm_smul, Real.norm_of_nonneg h1.1.le] at h2
  exact le_of_mul_le_mul_left (h2.trans_eq (by ring)) h1.1

/-- If the values of a family of operators have expansions, then the family has one. -/
theorem isTaylor_operator (hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k, θ k = s) (hM : 0 ≤ M) {L : κ → E →L[ℝ] V}
    (h : ∀ u, IsTaylor θ (M * ‖u‖) fun k => L k u) : IsTaylor θ M L := by
  choose a b ha hb hL using h
  have key : ∀ {x y : V} {N : ℝ}, (∀ k, ‖x + θ k • y‖ ≤ N * θ k ^ 2) → x = 0 ∧ y = 0 :=
    fun h => coeff_eq_zero hs h
  have hadd : ∀ u v, a (u + v) = a u + a v ∧ b (u + v) = b u + b v := fun u v => by
    have h1 := key (x := a (u + v) - (a u + a v)) (y := b (u + v) - (b u + b v))
      (N := M * ‖u + v‖ + M * ‖u‖ + M * ‖v‖) fun k => by
        have e : a (u + v) - (a u + a v) + θ k • (b (u + v) - (b u + b v)) =
            (L k u - a u - θ k • b u) + (L k v - a v - θ k • b v) -
              (L k (u + v) - a (u + v) - θ k • b (u + v)) := by rw [map_add]; module
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_add_le (L k u - a u - θ k • b u) (L k v - a v - θ k • b v), hL u k, hL v k,
          hL (u + v) k]
    exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩
  have hsmul : ∀ (c : ℝ) u, a (c • u) = c • a u ∧ b (c • u) = c • b u := fun c u => by
    have h1 := key (x := a (c • u) - c • a u) (y := b (c • u) - c • b u)
      (N := M * ‖c • u‖ + |c| * (M * ‖u‖)) fun k => by
        have e : a (c • u) - c • a u + θ k • (b (c • u) - c • b u) =
            c • (L k u - a u - θ k • b u) - (L k (c • u) - a (c • u) - θ k • b (c • u)) := by
          rw [map_smul]; module
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h2 : ‖c • (L k u - a u - θ k • b u)‖ ≤ |c| * (M * ‖u‖ * θ k ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hL u k) (abs_nonneg c)
        linarith [hL (c • u) k]
    exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩
  let A : E →L[ℝ] V := LinearMap.mkContinuous
    { toFun := a, map_add' := fun u v => (hadd u v).1, map_smul' := fun c u => (hsmul c u).1 }
    M ha
  let B : E →L[ℝ] V := LinearMap.mkContinuous
    { toFun := b, map_add' := fun u v => (hadd u v).2, map_smul' := fun c u => (hsmul c u).2 }
    M hb
  refine ⟨A, B, LinearMap.mkContinuous_norm_le _ hM _, LinearMap.mkContinuous_norm_le _ hM _,
    fun k => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_⟩
  exact (hL u k).trans_eq (by ring)

/-! ### Expansions from second differences -/

omit [NormedSpace ℝ E] in
/-- The limit of a Lipschitz function of `θ` as `θ → 0`. -/
theorem exists_limit [CompleteSpace E] (hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1)
    (hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k, θ k = s) (hM : 0 ≤ M) {q : κ → E}
    (h : ∀ j k, ‖q j - q k‖ ≤ M * |θ j - θ k|) : ∃ a, ∀ k, ‖q k - a‖ ≤ M * θ k := by
  have hn : ∀ n : ℕ, (1 : ℝ) / (n + 1) ∈ Ioc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  choose k hk using fun n => hs _ (hn n)
  have h0 : Tendsto (fun n => θ (k n)) atTop (𝓝 0) := by
    simpa only [hk] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : CauchySeq fun n => q (k n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h0.cauchySeq (ε / (M + 1)) (by positivity)
    refine ⟨N, fun n hnN => ?_⟩
    have h1 := hN n hnN
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at h1
    rw [dist_eq_norm]
    nlinarith [h (k n) (k N), abs_nonneg (θ (k n) - θ (k N))]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun j => ?_⟩
  have h1 : Tendsto (fun n => M * |θ j - θ (k n)|) atTop (𝓝 (M * |θ j - 0|)) :=
    ((tendsto_const_nhds.sub h0).abs).const_mul M
  rw [sub_zero, abs_of_nonneg (hθ j).1] at h1
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ha).norm h1 fun n => h j (k n)

/-- A bounded family with bounded second divided differences has an expansion. -/
theorem isTaylor_of_second [CompleteSpace E] (hθ : ∀ k, θ k ∈ Ioc (0 : ℝ) 1)
    (hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k, θ k = s) (hM : 0 ≤ M) {F : κ → E} (h1 : ∀ k, ‖F k‖ ≤ M)
    (h2 : ∀ i j k, ‖(θ j - θ k) • F i + (θ k - θ i) • F j + (θ i - θ j) • F k‖ ≤
      M * (|θ i - θ j| * |θ j - θ k| * |θ k - θ i|)) : IsTaylor θ (16 * M) F := by
  have hθ' : ∀ k, θ k ∈ Icc (0 : ℝ) 1 := fun k => ⟨(hθ k).1.le, (hθ k).2⟩
  -- the family is Lipschitz
  have lip : ∀ i j, ‖F i - F j‖ ≤ 7 * M * |θ i - θ j| := fun i j => by
    obtain ⟨k, hk⟩ : ∃ k, 1 / 3 ≤ |θ j - θ k| := by
      rcases le_total (θ j) (1 / 2) with h | h
      · obtain ⟨k, hk⟩ := hs 1 (by norm_num)
        exact ⟨k, by rw [hk, abs_of_nonpos] <;> linarith⟩
      · obtain ⟨k, hk⟩ := hs (1 / 6) (by norm_num)
        exact ⟨k, by rw [hk, abs_of_nonneg] <;> linarith⟩
    have e : (θ j - θ k) • (F i - F j) = ((θ j - θ k) • F i + (θ k - θ i) • F j +
        (θ i - θ j) • F k) + (θ i - θ j) • (F j - F k) := by module
    have h3 : ‖(θ j - θ k) • (F i - F j)‖ ≤
        M * (|θ i - θ j| * |θ j - θ k| * |θ k - θ i|) + |θ i - θ j| * (2 * M) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (h2 i j k) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [h1 j, h1 k])
    rw [norm_smul, Real.norm_eq_abs] at h3
    have h4 : |θ k - θ i| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hθ i).1, (hθ i).2, (hθ k).1, (hθ k).2]
    set d := |θ j - θ k|
    set x := |θ i - θ j| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    have h5 : M * (x * d * |θ k - θ i|) ≤ d * (M * x) := by
      calc _ ≤ M * (x * d * 1) := by gcongr
        _ = _ := by ring
    have h6 : x * (2 * M) ≤ d * (6 * M * x) := by nlinarith [mul_nonneg hM hx0]
    exact le_of_mul_le_mul_left (h3.trans ((add_le_add h5 h6).trans_eq (by ring)))
      (by linarith)
  obtain ⟨a, ha⟩ := exists_limit hθ' hs (by positivity) lip
  -- the slopes are Lipschitz
  have slope : ∀ i j, ‖(θ i)⁻¹ • (F i - a) - (θ j)⁻¹ • (F j - a)‖ ≤ M * |θ i - θ j| := by
    intro i j
    have hi := (hθ i).1
    have hj := (hθ j).1
    have h3 : ‖θ j • (F i - a) - θ i • (F j - a)‖ ≤ M * (|θ i - θ j| * θ j * θ i) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := hs (min 1 (ε / (20 * M + 1))) ⟨by positivity, min_le_left _ _⟩
      have hk1 : θ k * (20 * M + 1) ≤ ε := by
        rw [hk]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      have hk0 := (hθ k).1
      have e : θ j • (F i - a) - θ i • (F j - a) = ((θ j - θ k) • F i + (θ k - θ i) • F j +
          (θ i - θ j) • F k) + (θ k • (F i - F j) + (θ j - θ i) • (F k - a)) := by module
      have g1 : ‖θ k • (F i - F j)‖ ≤ θ k * (2 * M) := by
        rw [norm_smul, Real.norm_of_nonneg hk0.le]
        gcongr
        exact (norm_sub_le _ _).trans (by linarith [h1 i, h1 j])
      have a1 : |θ j - θ i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hθ i).1, (hθ i).2, (hθ j).1, (hθ j).2]
      have g2 : ‖(θ j - θ i) • (F k - a)‖ ≤ 1 * (7 * M * θ k) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul a1 (ha k) (norm_nonneg _) zero_le_one
      have b1 : |θ j - θ k| ≤ θ j + θ k := by
        rw [abs_le]; constructor <;> linarith
      have b2 : |θ k - θ i| ≤ θ i + θ k := by
        rw [abs_le]; constructor <;> linarith
      have a2 : |θ i - θ j| ≤ 1 := by rwa [abs_sub_comm]
      have g3 : M * (|θ i - θ j| * |θ j - θ k| * |θ k - θ i|) ≤
          M * (|θ i - θ j| * θ j * θ i) + M * (3 * θ k) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hM
        have c1 : |θ j - θ k| * |θ k - θ i| ≤ θ j * θ i + 3 * θ k := by
          refine (mul_le_mul b1 b2 (abs_nonneg _) (by linarith)).trans ?_
          nlinarith [(hθ i).2, (hθ j).2, (hθ k).2]
        have c2 := mul_le_mul_of_nonneg_left c1 (abs_nonneg (θ i - θ j))
        have c3 : |θ i - θ j| * (3 * θ k) ≤ 1 * (3 * θ k) := by gcongr
        calc _ = |θ i - θ j| * (|θ j - θ k| * |θ k - θ i|) := by ring
          _ ≤ |θ i - θ j| * (θ j * θ i + 3 * θ k) := c2
          _ ≤ _ := by linarith
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have g4 := norm_add_le (θ k • (F i - F j)) ((θ j - θ i) • (F k - a))
      have g5 : 0 ≤ θ k * M := by positivity
      linarith [h2 i j k]
    have e : (θ i)⁻¹ • (F i - a) - (θ j)⁻¹ • (F j - a) =
        ((θ j)⁻¹ * (θ i)⁻¹) • (θ j • (F i - a) - θ i • (F j - a)) := by
      rw [smul_sub ((θ j)⁻¹ * (θ i)⁻¹), smul_smul, smul_smul]
      congr 2 <;> field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (θ j)⁻¹ * (θ i)⁻¹ * (M * (|θ i - θ j| * θ j * θ i)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨b, hb⟩ := exists_limit hθ' hs hM slope
  have hr : ∀ k, ‖F k - a - θ k • b‖ ≤ M * θ k ^ 2 := fun k => by
    have hk := (hθ k).1
    have e : F k - a - θ k • b = θ k • ((θ k)⁻¹ • (F k - a) - b) := by
      rw [smul_sub, smul_inv_smul₀ hk.ne']
    rw [e, norm_smul, Real.norm_of_nonneg hk.le]
    calc _ ≤ θ k * (M * θ k) := by gcongr; exact hb k
      _ = _ := by ring
  obtain ⟨k, hk⟩ := hs 1 (by norm_num)
  have h3 := ha k
  have h4 := hr k
  rw [hk] at h3 h4
  have h5 : ‖a‖ ≤ 8 * M := by
    have := norm_sub_le (F k) (F k - a)
    rw [sub_sub_cancel] at this
    linarith [h1 k]
  have h6 : ‖b‖ ≤ 8 * M := by
    have := norm_sub_le (F k - a) (F k - a - (1 : ℝ) • b)
    rw [sub_sub_cancel, one_smul] at this
    rw [one_smul] at h4
    linarith
  exact ⟨a, b, by linarith, by linarith, fun k => (hr k).trans (by gcongr; linarith)⟩

end PlanarDrift.FreeTaylor
