module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Proofs.Closing.Model1

/-! The target `Density.PointUpper`, the upper bound of Lemma 10.3, §10.2: the pointwise
bound (10.7) with `3d = min(r, max(η⁻¹, g_R⁵ R))`, and the moments of its factors. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensityDisk

/-- `XYZ ≤ X³ + Y³ + Z³`; it takes the place of Hölder's inequality. -/
theorem mul_three_le {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    X * Y * Z ≤ X ^ 3 + Y ^ 3 + Z ^ 3 := by
  obtain ⟨s, hs⟩ : ∃ s, s = max X (max Y Z) := ⟨_, rfl⟩
  have h1 : X ≤ s := hs ▸ le_max_left _ _
  have h2 : Y ≤ s := hs ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h3 : Z ≤ s := hs ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hs0 : 0 ≤ s := hX.trans h1
  have hX3 : 0 ≤ X ^ 3 := by positivity
  have hY3 : 0 ≤ Y ^ 3 := by positivity
  have hZ3 : 0 ≤ Z ^ 3 := by positivity
  have h4 : X * Y * Z ≤ s ^ 3 := by
    calc X * Y * Z ≤ s * s * s := by gcongr
      _ = s ^ 3 := by ring
  refine h4.trans ?_
  rcases max_choice X (max Y Z) with h | h
  · rw [hs, h]; linarith
  · rcases max_choice Y Z with h' | h' <;> rw [hs, h, h'] <;> linarith

/-- The power of the product in (10.7) is at most a sum of powers of its factors. -/
theorem rpow_product_le {D a b M p : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hp : 1 ≤ p) : (D * a * b ^ 2 * (1 + M)) ^ p ≤
      D ^ p * (a ^ (3 * p) + (b ^ (6 * p) + (2 ^ (3 * p) + 2 ^ (3 * p) * M ^ (3 * p)))) := by
  have hp0 : 0 ≤ p := by linarith
  have cube : ∀ {t : ℝ}, 0 ≤ t → (t ^ p) ^ 3 = t ^ (3 * p) := fun {t} ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring
  have h1 : (1 + M) ^ (3 * p) ≤ 2 ^ (3 * p) + 2 ^ (3 * p) * M ^ (3 * p) := by
    have hq : 0 ≤ 3 * p := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ (3 * p) := by positivity
    have h3 : 0 ≤ M ^ (3 * p) := by positivity
    rcases le_total M 1 with h | h
    · have := Real.rpow_le_rpow (by positivity) (by linarith : 1 + M ≤ 2) hq
      linarith only [this, mul_nonneg h2 h3]
    · have := Real.rpow_le_rpow (by positivity) (by linarith : 1 + M ≤ 2 * M) hq
      rw [Real.mul_rpow (by norm_num) hM] at this
      linarith
  have h2 : (b ^ 2) ^ (3 * p) = b ^ (6 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; congr 1; push_cast; ring
  have h3 := mul_three_le (Real.rpow_nonneg ha p) (Real.rpow_nonneg (sq_nonneg b) p)
    (Real.rpow_nonneg (by positivity : 0 ≤ 1 + M) p)
  rw [cube ha, cube (sq_nonneg b), cube (by positivity), h2] at h3
  rw [show D * a * b ^ 2 * (1 + M) = D * (a * b ^ 2 * (1 + M)) by ring,
    Real.mul_rpow hD (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow ha (by positivity)]
  gcongr
  linarith

/-- The choice of the distance: `3d = min(r, m)` with `m ≥ g⁵ R`, and `r ≤ 2R`. -/
theorem ratio_le {g g' r R m : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgg : g ≤ g') (hr : 0 < r)
    (hR : 0 < R) (hrR : r ≤ 2 * R) (hm : g' ^ 5 * R ≤ m) :
    (r / (min r m / 3)) ^ 2 ≤ 36 * g ^ (-10 : ℝ) := by
  have h5 : 0 < g ^ 5 := by positivity
  have h51 : g ^ 5 ≤ 1 := pow_le_one₀ hg.le hg1
  have hm' : g ^ 5 * R ≤ m := le_trans (by gcongr) hm
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm'
  have h1 : g ^ 5 * r ≤ 2 * min r m := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    refine le_min ((mul_le_of_le_one_left hr.le h51).trans (by linarith only [hr])) ?_
    calc g ^ 5 * r ≤ g ^ 5 * (2 * R) := by gcongr
      _ ≤ 2 * m := by linarith
  have hmin : 0 < min r m := lt_min hr hm0
  have h2 : r / (min r m / 3) ≤ 6 * (g ^ 5)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ h5]
    linarith
  calc _ ≤ (6 * (g ^ 5)⁻¹) ^ 2 := by gcongr
    _ = 36 * g ^ (-10 : ℝ) := by
        rw [Real.rpow_neg hg.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          mul_pow, inv_pow, ← pow_mul]
        norm_num

end DensityDisk

open DensityDisk

theorem Density.PointUpper.proof_of (hU : Density.UpperPoint.Stmt)
    (hΘ : Density.ThetaMoments.Stmt) (hM : Density.MassBall.Stmt) (hT : Density.Theta.Stmt) :
    Density.PointUpper.Stmt := by
  intro μ _ Q hQ p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hU⟩ := hU
  obtain ⟨C, hC0, hCC⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₀ ≤ C := ⟨_, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨B₁, P₁, hB₁, h₁⟩ := hΘ μ Q hQ (3 * p) (by linarith)
  obtain ⟨B₂, P₂, hB₂, h₂⟩ := hΘ μ Q hQ (6 * p) (by linarith)
  obtain ⟨M₀, P₃, h₃⟩ := hM μ Q hQ (3 * p) (by linarith)
  obtain ⟨M, hM0, hMM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M₀ ≤ M := ⟨_, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨B', hB1, hB2⟩ : ∃ B' : ℝ, B₁ ≤ B' ∧ B₂ ≤ B' := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hB'0 : 0 < B' := hB₁.trans_le hB1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ (3 * p) + 2 ^ (3 * p) * M := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (C * 36) ^ p * (2 + A) := ⟨_, rfl⟩
  have hev := (eventually_absorb K (lt_add_one (10 * p + B'))).and (eventually_le one_pos)
  refine ⟨10 * p + B' + 1, _, by positivity, (((h₁.and h₂).and h₃).of_le.and
    (UnderInduction.of_eventually (P₀ := P₁) hQ.nondegenerate hev)).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR ⟨k, kg⟩ r hr x
  have hr0 : 0 < r := zero_lt_one.trans_le hr.1
  -- the length of the induction statement
  obtain ⟨R', hR', hR'r, hrR'⟩ : ∃ R' ∈ Icc 1 R, R' ≤ r ∧ r ≤ 2 * R' := by
    rcases le_total r R with h | h
    · exact ⟨r, ⟨hr.1, h⟩, le_rfl, by linarith⟩
    · exact ⟨R, ⟨hR, le_rfl⟩, h, hr.2⟩
  obtain ⟨⟨k₁, k₂⟩, k₃⟩ := k R' hR'
  have hR'0 : 0 < R' := zero_lt_one.trans_le hR'.1
  obtain ⟨hg, hgK, hg1⟩ := kg r
  obtain ⟨g, hgdef⟩ : ∃ g, g = coupling η Q r := ⟨_, rfl⟩
  have anti : ∀ {s : ℝ}, s ≤ r → g ≤ coupling η Q s := fun hs =>
    hgdef ▸ coupling_anti hη hQ.nondegenerate hs
  rw [← hgdef] at hg hgK hg1 ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = max η⁻¹ (coupling η Q R' ^ 5 * R') := ⟨_, rfl⟩
  rw [← hm] at k₁ k₂
  have hm0 : 0 < m := (inv_pos.2 hη).trans_le (hm ▸ le_max_left _ _)
  obtain ⟨d, hd⟩ : ∃ d, d = min r m / 3 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; have := lt_min hr0 hm0; positivity
  have h3d : 3 * d = min r m := by rw [hd]; ring
  have h3r : 3 * d ≤ r := h3d ▸ min_le_left _ _
  have h3m : 3 * d ≤ m := h3d ▸ min_le_right _ _
  have hrd : (r / d) ^ 2 ≤ 36 * g ^ (-10 : ℝ) := by
    rw [hd]
    exact ratio_le hg hg1 (anti hR'r) hr0 hR'0 hrR' (hm ▸ le_max_right _ _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C * (36 * g ^ (-10 : ℝ)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  -- the moments of the factors
  have low : ∀ {B s : ℝ}, 0 ≤ B → B ≤ B' → s ≤ r →
      ENNReal.ofReal (coupling η Q s ^ (-B)) ≤ ENNReal.ofReal (g ^ (-B')) := fun {B s} h0 hB hs =>
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hg (anti hs) (by linarith))).trans
      (ofReal_rpow_neg_mono hg hg1 hB)
  have q₁ := (k₁ d hd0 (by linarith) x).trans (low hB₁.le hB1 (by linarith))
  have q₂ := (k₂ (3 * d) (by linarith) h3m x).trans (low hB₂.le hB2 h3r)
  have q₃ := (k₃ r ⟨hr.1, hrR'⟩ x).trans (ENNReal.ofReal_le_ofReal hMM)
  obtain ⟨CC, hCC1, hG'⟩ := Gauge.Density.proof (η * r)
  have hpt : ∀ b : Drift, ENNReal.ofReal (density η b r x ^ p) ≤ ENNReal.ofReal (D ^ p) *
      (ENNReal.ofReal (theta η b d x ^ (3 * p)) + (ENNReal.ofReal (theta η b (3 * d) x ^ (6 * p)) +
        (ENNReal.ofReal (2 ^ (3 * p)) + ENNReal.ofReal (2 ^ (3 * p)) *
          ENNReal.ofReal ((⨍ y in ball x r, density η b r y) ^ (3 * p))))) := fun b => by
    have hρ0 : ∀ y, 0 ≤ density η b r y := fun y => (inv_nonneg.2 (zero_le_one.trans hCC1)).trans
      ((hG' η r b hη.le hr0 le_rfl b.measurable_coe b.norm_value_le).2.1 y).1
    have hI : 0 ≤ ⨍ y in ball x r, density η b r y := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (by positivity) (integral_nonneg fun y => hρ0 y)
    have t1 : 0 ≤ theta η b d x := zero_le_one.trans
      (hT.1 η d b x hη.le hd0 b.measurable_coe b.norm_value_le).1
    have t2 : 0 ≤ theta η b (3 * d) x := zero_le_one.trans
      (hT.1 η (3 * d) b x hη.le (by linarith) b.measurable_coe b.norm_value_le).1
    have h1 := hU η r d b x hη hd0 h3r b.measurable_coe b.norm_value_le
    have h2 : density η b r x ≤ D * theta η b d x * theta η b (3 * d) x ^ 2 *
        (1 + ⨍ y in ball x r, density η b r y) := by
      refine h1.trans ?_
      have : C₀ * (r / d) ^ 2 ≤ D := by
        rw [hD]
        exact (mul_le_mul_of_nonneg_right hCC (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hrd hC0)
      gcongr
    have h3 := (Real.rpow_le_rpow (hρ0 x) h2 hp0.le).trans (rpow_product_le hD0 t1 t2 hI hp)
    refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  have m₁ : Measurable fun b : Drift => ENNReal.ofReal (theta η b d x ^ (3 * p)) :=
    ((hT.2.2 η d x hη.le hd0).pow_const _).ennreal_ofReal
  have m₂ : Measurable fun b : Drift => ENNReal.ofReal (theta η b (3 * d) x ^ (6 * p)) :=
    ((hT.2.2 η (3 * d) x hη.le (by linarith)).pow_const _).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m₁, lintegral_add_left m₂,
    lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]
  have hgB : 1 ≤ g ^ (-B') := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  calc _ ≤ ENNReal.ofReal (D ^ p) * (ENNReal.ofReal (g ^ (-B')) + (ENNReal.ofReal (g ^ (-B')) +
        (ENNReal.ofReal (2 ^ (3 * p)) + ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal M))) := by
        gcongr
    _ = ENNReal.ofReal (D ^ p * (g ^ (-B') + (g ^ (-B') + A))) := by
        rw [hA, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
          (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hgK)
        have e1 : D ^ p = (C * 36) ^ p * g ^ (-(10 * p)) := by
          rw [hD, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hg.le]
          congr 2; ring
        have e2 : g ^ (-(10 * p + B')) = g ^ (-(10 * p)) * g ^ (-B') := by
          rw [← Real.rpow_add hg]; congr 1; ring
        have e3 : g ^ (-B') + (g ^ (-B') + A) ≤ (2 + A) * g ^ (-B') := by
          linarith only [le_mul_of_one_le_right hA0 hgB]
        rw [e1, e2, hK]
        calc _ ≤ (C * 36) ^ p * g ^ (-(10 * p)) * ((2 + A) * g ^ (-B')) := by gcongr
          _ = _ := by ring

end PlanarDrift
