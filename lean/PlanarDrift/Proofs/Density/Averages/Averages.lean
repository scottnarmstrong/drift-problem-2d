module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Density.Averages.Cells
public import PlanarDrift.Proofs.Density.Averages.Recursion
public import PlanarDrift.Proofs.Model.SetupMaps
public import Mathlib.Probability.Independence.Integration

/-! `Density.Averages`, Lemma 10.4: Step 3 of its proof, §10.3, the recursion for the
moments of the numbers `𝖬_r(z)`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.DensAv

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η : ℝ}

lemma measurable_averageBound (hAv : Density.AverageBound.Stmt) (hη : 0 ≤ η) {r : ℝ} (hr : 0 < r)
    (z : Plane) : Measurable fun b : Drift => averageBound η b r z :=
  (hAv.2.2.1 η r z hη hr).mono (Drift.sigma_le (Norms.isOpen_openSquare _ _).measurableSet) le_rfl

lemma ofReal_averageBound_rpow {q : ℝ} (hq : 0 ≤ q) (b : Plane → Plane) (r : ℝ) (z : Plane) :
    ENNReal.ofReal (averageBound η b r z ^ q) = ENNReal.ofReal (averageBound η b r z) ^ q :=
  (ENNReal.ofReal_rpow_of_nonneg (averageBound_nonneg _ _ _ _) hq).symm

omit [IsProbabilityMeasure μ] in
/-- The independence for two distant squares, §10.3. -/
lemma lintegral_mul_averageBound {Q : ℝ} (hQ : IsDriftLaw μ Q) (hAv : Density.AverageBound.Stmt)
    (hη : 0 ≤ η) {s : ℝ} (hs : 1 ≤ s) (q : ℝ) {z z' : Plane} (hz : 10 * s ≤ dist z z') :
    ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b s z) ^ q *
        ENNReal.ofReal (averageBound η b s z') ^ q ∂μ =
      (∫⁻ b : Drift, ENNReal.ofReal (averageBound η b s z) ^ q ∂μ) *
        ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b s z') ^ q ∂μ := by
  have hs0 : 0 < s := by linarith
  have hball : ∀ (c x : Plane), x ∈ openSquare c (3 * s) → dist x c ≤ 3 * s := fun c x hx => by
    rw [dist_eq_norm]
    have h0 := hx 0
    have h1 := hx 1
    have e : x - c = EuclideanSpace.single 0 ((x - c) 0) + EuclideanSpace.single 1 ((x - c) 1) := by
      ext i; fin_cases i <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [PiLp.norm_single, PiLp.sub_apply, Real.norm_eq_abs]
    linarith
  refine lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (Drift.sigma_le (Norms.isOpen_openSquare z (3 * s)).measurableSet)
    (Drift.sigma_le (Norms.isOpen_openSquare z' (3 * s)).measurableSet)
    (hQ.independent _ _ (Norms.isOpen_openSquare _ _) (Norms.isOpen_openSquare _ _)
      fun x hx y hy => ?_)
    ((hAv.2.2.1 η s z hη hs0).ennreal_ofReal.pow_const q)
    ((hAv.2.2.1 η s z' hη hs0).ennreal_ofReal.pow_const q)
  have h1 := hball z x hx
  have h2 := hball z' y hy
  have h3 := dist_triangle4 z x y z'
  rw [dist_comm z x] at h3
  linarith

/-- One step of the recursion, §10.3. -/
lemma lintegral_averageBound_step {Q : ℝ} (hQ : IsDriftLaw μ Q) (hAv : Density.AverageBound.Stmt)
    (hη : 0 ≤ η) {N : ℕ} {Z : Finset Plane} {C : ℝ} (hC : 0 < C) (hN : 2 ≤ N)
    (hZ : ∀ (η r A M' : ℝ) (b : Plane → Plane) (z : Plane), 0 ≤ η → 0 < r → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → 0 ≤ M' → (∀ ζ ∈ Z, averageBound η b (r / N) (z + r • ζ) ≤ A) →
      (∀ ζ ∈ Z, ∀ ζ' ∈ Z, 10 / N ≤ dist ζ ζ' →
        min (averageBound η b (r / N) (z + r • ζ)) (averageBound η b (r / N) (z + r • ζ')) ≤ M') →
      averageBound η b r z ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) * A + C * N * M')
    {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr : N ≤ r) {T : ℝ} (hT0 : 0 ≤ T) {m ε : ℝ≥0∞} (z : Plane)
    (hT : μ {b : Drift | T < averageBound η b r z} ≤ ε)
    (hm : ∀ z, ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b (r / N) z) ^ q ∂μ ≤ m) :
    ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b r z) ^ q ∂μ ≤ ENNReal.ofReal T ^ q +
      2 ^ q * ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q * (Z.card * m) +
      2 ^ q * ENNReal.ofReal (C * N) ^ q * (ε ^ (1 / 2 : ℝ) * (Z.card * m)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr0 : 0 < r := hN0.trans_le hr
  have hs : 1 ≤ r / N := (one_le_div hN0).2 hr
  have hs0 : 0 < r / N := by linarith
  refine lintegral_rpow_le_of_subdivision (far := fun ζ ζ' => 10 / N ≤ dist ζ ζ') hq
    (measurable_averageBound hAv hη hr0 z).ennreal_ofReal
    (Y := fun ζ (b : Drift) => ENNReal.ofReal (averageBound η b (r / N) (z + r • ζ)))
    (fun ζ => (measurable_averageBound hAv hη hs0 _).ennreal_ofReal)
    (fun b A M' hA hM' => ?_) (le_trans (measure_mono fun b hb => ?_) hT) (fun ζ _ => hm _)
    fun ζ _ ζ' _ hd => lintegral_mul_averageBound hQ hAv hη hs q ?_
  · rcases eq_or_ne A ∞ with rfl | hAt
    · rw [ENNReal.mul_top (by simp; positivity), top_add]; exact le_top
    rcases eq_or_ne M' ∞ with rfl | hMt
    · rw [ENNReal.mul_top (by simp; positivity), add_top]; exact le_top
    have h := hZ η r A.toReal M'.toReal b z hη hr0 b.measurable_coe b.norm_value_le
      ENNReal.toReal_nonneg (fun ζ hζ => (ENNReal.ofReal_le_iff_le_toReal hAt).1 (hA ζ hζ))
      fun ζ hζ ζ' hζ' hd => (ENNReal.ofReal_le_iff_le_toReal hMt).1 (by
        rw [ENNReal.ofReal_min]; exact hM' ζ hζ ζ' hζ' hd)
    calc _ ≤ _ := ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity : 0 ≤ C * N), ENNReal.ofReal_toReal hAt,
          ENNReal.ofReal_toReal hMt]
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT0).1 hb
  · rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr0.le]
    calc 10 * (r / N) = r * (10 / N) := by ring
      _ ≤ _ := by gcongr

/-- The coefficient of the first term of the recursion is small for large `N`. -/
lemma first_coefficient {C q : ℝ} (hC : 0 < C) (hq : 6 ≤ q) {N : ℕ} (hN : 1 ≤ N)
    (hN' : 4 * (2 ^ q * C ^ q * C) ≤ N) :
    2 ^ q * (C * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q * (C * N ^ 2) ≤ 1 / 4 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : ((N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q ≤ (N : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : (N : ℝ) ^ (-3 : ℝ) * N ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_neg_one]; norm_num
  calc _ = 2 ^ q * C ^ q * C * (((N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q * N ^ 2) := by
        rw [Real.mul_rpow hC.le (by positivity)]; ring
    _ ≤ 2 ^ q * C ^ q * C * ((N : ℝ) ^ (-3 : ℝ) * N ^ 2) := by gcongr
    _ = 2 ^ q * C ^ q * C / N := by rw [h2]; rfl
    _ ≤ _ := by rw [div_le_iff₀ hN0]; linarith

end DensAv

open DensAv

/-- Lemma 10.4, §10.3. -/
theorem Density.Averages.proof_of (hS : Density.Subdivision.Stmt) (hG : Density.GoodAverage.Stmt)
    (hAv : Density.AverageBound.Stmt) : Density.Averages.Stmt := by
  intro μ _ Q hQ p hp
  obtain ⟨q, hpq, hq6⟩ : ∃ q, p ≤ q ∧ 6 ≤ q := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hS⟩ := hS
  obtain ⟨C₁, hC₁⟩ := hAv.1
  obtain ⟨B, C₂, P₀, hB, hG⟩ := hG μ Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (4 * (2 ^ q * C ^ q * C)))
  have hN2 : 2 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hc1 := first_coefficient hC hq6 (by omega : 1 ≤ N) ((le_max_right _ _).trans hN)
  obtain ⟨Z, hZcard, -, hZ⟩ := hS N hN2
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ q * (C * N) ^ q * (C * (N : ℝ) ^ 2) * (|C₂| + 1) ^ (1 / 2 : ℝ) :=
    ⟨_, rfl⟩
  refine ⟨B * q + 1, P₀, by positivity, ?_⟩
  have hsmall := UnderInduction.of_eventually (μ := μ) (P₀ := P₀) hQ.nondegenerate
    ((eventually_const_mul_rpow_le D (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4)).and
      ((eventually_absorb 4 (lt_add_one (B * q))).and (eventually_le one_pos)))
  refine ((hG.and hsmall).and (UnderInduction.of_small (μ := μ) (Q := Q) (P₀ := P₀)
    (e := ((|C₁| + 1) * N)⁻¹) (by positivity))).mono (by simp) ?_
  rintro Cst P η R - hη hR ⟨⟨k₁, k₂⟩, k₃⟩
  -- the recursion
  have claim : ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ R → r ≤ (N : ℝ) ^ (n + 1) → ∀ z : Plane,
      ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b r z) ^ q ∂μ ≤
        ENNReal.ofReal (2 * coupling η Q r ^ (-(B * q)) + 1) := by
    have small : ∀ r : ℝ, 0 < r → r ≤ N → ∀ z : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b r z) ^ q ∂μ ≤
          ENNReal.ofReal (2 * coupling η Q r ^ (-(B * q)) + 1) := fun r hr0 hr z => by
      have hg := (k₂ r).1
      calc _ ≤ ∫⁻ _ : Drift, 1 ∂μ := by
            refine lintegral_mono fun b => ENNReal.rpow_le_one ?_ hq0.le
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal
              ((hC₁ η r b z hη.le hr0 b.measurable_coe b.norm_value_le).2.trans ?_)
            calc C₁ * (η * r) ≤ (|C₁| + 1) * (((|C₁| + 1) * N)⁻¹ * N) := by
                  gcongr
                  linarith [le_abs_self C₁]
              _ = 1 := by field_simp
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have : 0 < coupling η Q r ^ (-(B * q)) := by positivity
            linarith)
    intro n
    induction n with
    | zero => intro r hr0 _ hr z; exact small r hr0 (by simpa using hr) z
    | succ n ih =>
      intro r hr0 hrR hr z
      rcases le_total r N with hrN | hrN
      · exact small r hr0 hrN z
      have hr1 : 1 ≤ r := by linarith
      obtain ⟨hg, hgD, -, hg1⟩ := k₂ r
      set g := coupling η Q r with hgdef
      have hsr : r / N ≤ r := div_le_self hr0.le (by linarith)
      have hs0 : 0 < r / N := by positivity
      have hgs : g ≤ coupling η Q (r / N) := coupling_anti hη hQ.nondegenerate hsr
      have hm : ∀ z, ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b (r / N) z) ^ q ∂μ ≤
          ENNReal.ofReal (2 * g ^ (-(B * q)) + 1) := fun z => by
        refine (ih (r / N) hs0 (hsr.trans hrR) ((div_le_iff₀ (by positivity)).2 ?_) z).trans
          (ENNReal.ofReal_le_ofReal ?_)
        · rwa [← pow_succ]
        · gcongr 2 * ?_ + 1
          exact Real.rpow_le_rpow_of_nonpos hg hgs (by
            have : 0 < B * q := by positivity
            linarith)
      have h := lintegral_averageBound_step hQ hAv hη.le hC hN2 hZ (by linarith : 1 ≤ q) hrN
        (by positivity) z (k₁ r ⟨hr1, hrR⟩ z) hm
      set m := 2 * g ^ (-(B * q)) + 1 with hmdef
      have hm0 : 0 ≤ m := by positivity
      have hcard : (Z.card : ℝ≥0∞) ≤ ENNReal.ofReal (C * N ^ 2) := by
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hZcard
      have h2q : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal (2 ^ q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq0.le]; norm_num
      have t1 : 2 ^ q * ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q *
          (Z.card * ENNReal.ofReal m) ≤ ENNReal.ofReal (1 / 4 * m) := by
        calc _ ≤ 2 ^ q * ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q *
              (ENNReal.ofReal (C * N ^ 2) * ENNReal.ofReal m) := by gcongr
          _ = ENNReal.ofReal (2 ^ q * (C * (N : ℝ) ^ (-(1 / 2) : ℝ)) ^ q * (C * N ^ 2) * m) := by
              rw [h2q, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), mul_assoc _ (C * (N : ℝ) ^ 2)]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
      have t2 : 2 ^ q * ENNReal.ofReal (C * N) ^ q * (ENNReal.ofReal (C₂ * g) ^ (1 / 2 : ℝ) *
          (Z.card * ENNReal.ofReal m)) ≤ ENNReal.ofReal (1 / 4 * m) := by
        calc _ ≤ 2 ^ q * ENNReal.ofReal (C * N) ^ q *
              (ENNReal.ofReal ((|C₂| + 1) * g) ^ (1 / 2 : ℝ) *
                (ENNReal.ofReal (C * N ^ 2) * ENNReal.ofReal m)) := by
              gcongr
              linarith [le_abs_self C₂]
          _ = ENNReal.ofReal (D * g ^ (1 / 2 : ℝ) * m) := by
              rw [h2q, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hD,
                Real.mul_rpow (by positivity) hg.le]
              congr 1; ring
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
      have t0 : ENNReal.ofReal (g ^ (-B)) ^ q = ENNReal.ofReal (g ^ (-(B * q))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← Real.rpow_mul hg.le, neg_mul]
      refine h.trans ?_
      rw [t0]
      calc _ ≤ ENNReal.ofReal (g ^ (-(B * q))) + ENNReal.ofReal (1 / 4 * m) +
            ENNReal.ofReal (1 / 4 * m) := by gcongr
        _ = ENNReal.ofReal (g ^ (-(B * q)) + 1 / 4 * m + 1 / 4 * m) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hmdef]; linarith)
  -- the order `p`
  intro r hr0 hrR z
  obtain ⟨hg, -, hgB, hg1⟩ := k₂ r
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by linarith : (1 : ℝ) < N)
  have h1 := claim n r hr0 hrR (hn.le.trans (pow_le_pow_right₀ (by linarith) (by omega))) z
  have hone : 1 ≤ coupling η Q r ^ (-(B * q)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by
      have : 0 < B * q := by positivity
      linarith)
  have hle : ∀ x : ℝ≥0∞, x ^ p ≤ 1 + x ^ q := fun x => by
    rcases le_total x 1 with h | h
    · exact (ENNReal.rpow_le_one h (by linarith)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpq).trans le_add_self
  calc _ ≤ ∫⁻ b : Drift, (1 + ENNReal.ofReal (averageBound η b r z) ^ q) ∂μ := by
        refine lintegral_mono fun b => ?_
        rw [ofReal_averageBound_rpow (by linarith)]
        exact hle _
    _ = 1 + ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b r z) ^ q ∂μ := by
        rw [lintegral_add_left measurable_const]; simp
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * coupling η Q r ^ (-(B * q)) + 1) := by
        rw [ENNReal.ofReal_one]; gcongr
    _ = ENNReal.ofReal (1 + (2 * coupling η Q r ^ (-(B * q)) + 1)) :=
        (ENNReal.ofReal_add zero_le_one (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_trans (by linarith) hgB)

end PlanarDrift
