module

public import PlanarDrift.Proofs.Density.LogOctave.Core
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Statements.Density.Octave
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Dirichlet2

/-! Target `Density.LogOctave.Stmt`, Lemma 9.1, §9.1, from `Density.GoodScale`
((9.1)) and `Good.Flatness` (Proposition 8.11). -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace LogOctave

/-- What the proof uses about a small `g = g_ℓ`; `C` and `D` are universal. -/
structure IsSmall (C D δ₀ g : ℝ) : Prop where
  pos : 0 < g
  le_one : g ≤ 1
  outer : g ^ (1 / 4 : ℝ) ≤ δ₀
  inner : g ^ (11 / 25 : ℝ) ≤ δ₀
  lam : g ^ (1 / 6 : ℝ) ≤ 1 / 16
  linear : 14 * C * g ^ (11 / 25 : ℝ) ≤ 1
  error : (3 * D + 4) * g ^ (1 / 10 : ℝ) ≤ 1 / 4
  total : (6 * C * (3 * D + 4) + 98 * C ^ 2) * g ^ (27 / 50 : ℝ) ≤ g ^ (13 / 25 : ℝ)
  term : C * g ^ (11 / 25 : ℝ) ≤ g ^ (2 / 5 : ℝ)

lemma eventually_isSmall (C D : ℝ) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), IsSmall C D δ₀ g := by
  have h (A : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) := eventually_const_mul_rpow_le A ha hε
  filter_upwards [eventually_pos, eventually_le one_pos,
    h 1 (by norm_num : (0 : ℝ) < 1 / 4) hδ, h 1 (by norm_num : (0 : ℝ) < 11 / 25) hδ,
    h 1 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (0 : ℝ) < 1 / 16),
    h (14 * C) (by norm_num : (0 : ℝ) < 11 / 25) one_pos,
    h (3 * D + 4) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_const_mul_rpow_le_rpow (6 * C * (3 * D + 4) + 98 * C ^ 2)
      (by norm_num : (13 / 25 : ℝ) < 27 / 50),
    eventually_const_mul_rpow_le_rpow C (by norm_num : (2 / 5 : ℝ) < 11 / 25)]
    with g h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [one_mul] at h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The integral of `w` against a weight, in terms of the quotient. -/
lemma integral_weight_eq {η ℓ σ d ε s c t : ℝ} {b : Drift} {z a : Plane} {w : Plane → ℝ}
    {p : Plane → Plane} (hc : 0 < c)
    (h : IsFlat η ℓ σ d ε s b z (fun y => w y / (c * density η b ℓ y)) p) (ha : ‖a - z‖ ≤ s)
    (ht : t ∈ Icc s (2 * s)) :
    ∫ x, ringDensity t (x - a) * w x = c *
      ((∫ x in openSquare z (16 * s), w x / (c * density η b ℓ x) * ringDensity t (x - a)) +
        ∫ x in openSquare z (16 * s), (density η b ℓ x - 1) *
          (ringDensity t (x - a) * (w x / (c * density η b ℓ x)))) := by
  have hs := h.scale_pos
  have ht0 : 0 < t := hs.trans_le ht.1
  obtain ⟨C, -, hC⟩ := DensOctave.exists_bumps Density.Ring.proof
  have hψ : IsTest (openSquare z (16 * s)) fun y => ringDensity t (y - a) :=
    isTest_shift (hC t ht0).2 (closedBall_subset_square (by linarith [ht.2]))
  have i1 : Integrable (fun x => w x / (c * density η b ℓ x) * ringDensity t (x - a))
      (volume.restrict (openSquare z (16 * s))) := h.isH1.memLp.integrable_mul (hψ.memLp 2 _)
  have i2 : Integrable (fun x => (density η b ℓ x - 1) *
      (ringDensity t (x - a) * (w x / (c * density η b ℓ x))))
      (volume.restrict (openSquare z (16 * s))) := by
    have hm := memLp_square (((continuous_density h.eta_pos h.length_pos b).sub
      continuous_const).mul hψ.continuous) z (16 * s) (f := fun x =>
        (density η b ℓ x - 1) * ringDensity t (x - a))
    refine (hm.integrable_mul h.isH1.memLp).congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  rw [← integral_add i1 i2, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare z (16 * s)) fun x hx => by
      rw [hψ.eq_zero_of_notMem hx, zero_mul]]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := density_pos h.eta_pos h.length_pos b x
  simp only
  field_simp
  ring

/-- The lemma for a drift for which the two squares are good, §9.1. -/
theorem exists_deterministic (hF : Good.Flatness.Stmt) : ∃ C D δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (μ : Measure Drift) (η Q ℓ K s : ℝ) (b : Drift) (z : Plane),
      IsSmall C D δ₀ (coupling η Q ℓ) →
      (1 / 2 * coupling η Q ℓ ^ (-(1 / 20) : ℝ)) ≤ K → 0 < s → s = K * ℓ →
      IsGoodSquare η (runningDiffusivity μ η ℓ) ℓ (coupling η Q ℓ ^ (11 / 25 : ℝ)) b z (64 * s) →
      IsGoodSquare η (runningDiffusivity μ η ℓ) ℓ (coupling η Q ℓ ^ (1 / 4 : ℝ)) b z
        (64 * coupling η Q ℓ ^ (-(1 / 6) : ℝ) * s) →
      ∀ a ∈ closedBall z s, |octaveTerm μ η ℓ s a b| ≤ coupling η Q ℓ ^ (2 / 5 : ℝ) ∧
        ∀ w ∈ posSols η b (ball z (64 * coupling η Q ℓ ^ (-(1 / 6) : ℝ) * s)),
          |Real.log ((∫ x, ringDensity s (x - a) * w x) /
              ∫ x, ringDensity (2 * s) (x - a) * w x) - octaveTerm μ η ℓ s a b| ≤
            coupling η Q ℓ ^ (13 / 25 : ℝ) := by
  obtain ⟨δ₀, D, hδ₀, hD, hF⟩ := hF
  obtain ⟨C₀, hC₀, h₀⟩ := exists_term_le
  obtain ⟨C₁, hC₁, h₁⟩ := exists_linear
  obtain ⟨C₂, hC₂, h₂⟩ := exists_average
  refine ⟨C₀ + C₁ + C₂, D, δ₀, hδ₀, ?_⟩
  intro μ η Q ℓ K s b z hg hK hs hsK hin hout a ha
  set C := C₀ + C₁ + C₂ with hC
  have hCp : 0 < C := by positivity
  set g := coupling η Q ℓ
  have hg0 := hg.pos
  have hℓ := hin.length_pos
  rw [mem_closedBall, dist_eq_norm] at ha
  set d := g ^ (11 / 25 : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have hhol : holderNorm (1 / 8) z (16 * s) (residual η b ℓ) ≤ ENNReal.ofReal (d / s) := by
    have e : ENNReal.ofReal (64 * s) * holderNorm (1 / 8) z (64 * s) (residual η b ℓ) ≤
      ENNReal.ofReal d := hin.good.residual
    refine (Norms.holderNorm_restrict (by norm_num) (by positivity) (by linarith only [hs])
      (Hoelder.openSquare_mono z (by linarith only [hs] : 16 * s ≤ 64 * s)) _).trans ?_
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (by simp [hs]) (by simp),
      mul_comm]
    refine le_trans ?_ e
    gcongr
    linarith only [hs]
  have hZ := h₀ η ℓ _ d s b z a hs hd0.le hin.sigma_mem hhol ha
  refine ⟨hZ.trans (le_trans ?_ hg.term), fun w hw => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hC, hC₁, hC₂]) hd0.le
  set S := 64 * g ^ (-(1 / 6) : ℝ) * s with hS
  have hS0 : 0 < S := by positivity
  have hw' : w ∈ posSols η b (openSquare z S) :=
    (Density.SolutionRules.proof η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _
      (square_subset_ball z hS0) (Spaces.isOpen_openSquare z S) w hw
  set lam := g ^ (1 / 6 : ℝ) / 4 with hlam
  have hlamS : lam * S = 16 * s := by
    have : g ^ (1 / 6 : ℝ) * g ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← Real.rpow_add hg0]; norm_num
    rw [hlam, hS]
    linear_combination (16 * s) * this
  have hlam4 : 4 * lam * S = 64 * s := by linear_combination 4 * hlamS
  obtain ⟨c, p, hc, hloc, heq, hcl, hgr, hdf⟩ := hF η _ ℓ (g ^ (1 / 4 : ℝ)) d lam b z S
    ⟨by positivity, by linarith only [hg.lam, hlam]⟩ hout (hlam4 ▸ hin) hg.outer hg.inner w hw'
  rw [hlamS] at hcl hgr hdf
  set ε := D * (lam + g ^ (1 / 4 : ℝ) + d) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεg : ε ≤ 3 * D * g ^ (1 / 10 : ℝ) := by
    have m {x : ℝ} (hx : 1 / 10 ≤ x) : g ^ x ≤ g ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hg0 hg.le_one hx
    have m1 : lam ≤ g ^ (1 / 10 : ℝ) :=
      (div_le_self (by positivity) (by norm_num)).trans (m (by norm_num))
    have m2 := m (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4)
    have m3 : d ≤ _ := m (by norm_num : (1 / 10 : ℝ) ≤ 11 / 25)
    calc ε ≤ D * (g ^ (1 / 10 : ℝ) + g ^ (1 / 10 : ℝ) + g ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add m1 m2) m3) hD.le
      _ = _ := by ring
  have hκg : (ℓ / s) ^ 2 ≤ 4 * g ^ (1 / 10 : ℝ) := by
    have e1 : ℓ / s ≤ 2 * g ^ (1 / 20 : ℝ) := by
      have e2 : g ^ (1 / 20 : ℝ) * g ^ (-(1 / 20) : ℝ) = 1 := by
        rw [← Real.rpow_add hg0]; norm_num
      rw [div_le_iff₀ hs, hsK]
      calc ℓ = 2 * g ^ (1 / 20 : ℝ) * (1 / 2 * g ^ (-(1 / 20) : ℝ) * ℓ) := by
            linear_combination (-ℓ) * e2
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hℓ.le)
          (mul_nonneg zero_le_two (Real.rpow_nonneg hg0.le _))
    calc _ ≤ (2 * g ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (div_nonneg hℓ.le hs.le) e1 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
        norm_num
  have hsum : ε + (ℓ / s) ^ 2 ≤ (3 * D + 4) * g ^ (1 / 10 : ℝ) := by
    linarith only [hεg, hκg]
  have hκ0 : 0 ≤ (ℓ / s) ^ 2 := sq_nonneg _
  have hsS : 16 * s < S := by
    have : lam < 1 := by linarith only [hg.lam, hlam]
    rw [← hlamS]
    exact mul_lt_of_lt_one_left hS0 this
  have hflat : IsFlat η ℓ (runningDiffusivity μ η ℓ) d ε s b z
      (fun y => w y / (c * density η b ℓ y)) p := {
    eta_pos := hin.eta_pos
    length_pos := hℓ
    scale_pos := hs
    sigma_mem := hin.sigma_mem
    d_nonneg := hd0.le
    eps_nonneg := hε0
    eps_le := by linarith only [hsum, hκ0, hg.error]
    holder_le := hhol
    isH1 := hloc z _ (Norms.closure_square_subset z hsS)
    eqn := Norms.weakSol_restrict hsS.le heq
    close := hcl
    grad := hgr
    defect := hdf.trans_eq (by rw [hε]; congr 1; ring) }
  have k1 := h₁ _ _ _ _ _ _ _ _ a _ _ hflat ha
  have h2s : s ≤ 2 * s := by linarith only [hs]
  obtain ⟨-, k2⟩ := h₂ _ _ _ _ _ _ _ _ a _ _ hflat ha s ⟨le_rfl, h2s⟩
  obtain ⟨k3, k4⟩ := h₂ _ _ _ _ _ _ _ _ a _ _ hflat ha (2 * s) ⟨h2s, le_rfl⟩
  rw [integral_weight_eq hc hflat ha ⟨le_rfl, h2s⟩,
    integral_weight_eq hc hflat ha ⟨h2s, le_rfl⟩, mul_div_mul_left _ _ hc.ne']
  have hC1 : C₁ ≤ C := by linarith only [hC, hC₀, hC₂]
  have hC2 : C₂ ≤ C := by linarith only [hC, hC₀, hC₁]
  have hC0 : C₀ ≤ C := by linarith only [hC, hC₁, hC₂]
  refine (abs_log_ratio_le (d := C * d) hε0 hκ0 (by linarith only [hg.linear, hd])
    (hsum.trans hg.error) (hZ.trans (mul_le_mul_of_nonneg_right hC0 hd0.le))
    (k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hd0.le) hε0)) k3
    (k2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hd0.le) hκ0))
    (k4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hd0.le) hκ0))).trans ?_
  refine le_trans ?_ hg.total
  have e1 : d * g ^ (1 / 10 : ℝ) = g ^ (27 / 50 : ℝ) := by
    rw [hd, ← Real.rpow_add hg0]; norm_num
  have e2 : d ^ 2 ≤ g ^ (27 / 50 : ℝ) := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg0 hg.le_one (by norm_num)
  have hCd : 0 ≤ 6 * (C * d) := mul_nonneg (by norm_num) (mul_nonneg hCp.le hd0.le)
  calc _ ≤ 6 * (C * d) * ((3 * D + 4) * g ^ (1 / 10 : ℝ)) + 98 * (C * d) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsum hCd) le_rfl
    _ = 6 * C * (3 * D + 4) * (d * g ^ (1 / 10 : ℝ)) + 98 * C ^ 2 * d ^ 2 := by ring
    _ ≤ 6 * C * (3 * D + 4) * g ^ (27 / 50 : ℝ) + 98 * C ^ 2 * g ^ (27 / 50 : ℝ) := by
        rw [e1]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left e2 (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by ring

end LogOctave

open LogOctave in
theorem Density.LogOctave.proof_of (hS : Density.GoodScale.Stmt) :
    Density.LogOctave.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨⟨B, hB⟩, -⟩ := hS
  obtain ⟨P₀, hB⟩ := hB μ Q hμ
  obtain ⟨C, D, δ₀, hδ₀, hdet⟩ := exists_deterministic Good.Flatness.proof
  have h1 := hB (1 / 20) (11 / 25) 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hB (13 / 60) (1 / 4) 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : UnderInduction μ Q P₀ fun _ _ η _ => ∀ r, 0 < coupling η Q r ∧
      (IsSmall C D δ₀ (coupling η Q r) ∧
        2 * |B| * 128 ^ 2 * coupling η Q r ^ (17 / 30 : ℝ) ≤ 1) :=
    UnderInduction.of_eventually hQ ((eventually_isSmall C D hδ₀).and
      (eventually_const_mul_rpow_le _ (by norm_num) one_pos))
  refine ⟨max (max P₀ P₀) P₀, ((h1.and h2).and h3).mono le_rfl ?_⟩
  rintro Cst P η R - hη - ⟨⟨k1, k2⟩, k3⟩ ℓ K s hO z
  obtain ⟨hg0, hg, hgB⟩ := k3 ℓ
  set g := coupling η Q ℓ with hgdef
  have hℓ1 : 1 ≤ ℓ := ((one_le_inv₀ hg0).2 hg.le_one).trans hO.coupling_inv_le
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ1
  have hge {x : ℝ} (hx : x ≤ 0) : 1 ≤ g ^ x :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg.le_one hx
  have hK2 : 1 / 2 ≤ K := by
    have := hge (by norm_num : (-(1 / 20) : ℝ) ≤ 0)
    linarith only [this, hO.factor.1]
  have hs0 : 0 < s := by rw [hO.eq]; positivity
  have hℓs : ℓ ≤ 64 * s := by
    rw [hO.eq]
    linarith only [mul_le_mul_of_nonneg_right hK2 hℓ0.le, hℓ0]
  have b1 := k1 ℓ ⟨hℓ1, hO.le⟩ (64 * s) hℓs (by
    rw [hO.eq]
    have := hO.factor.2
    calc 64 * (K * ℓ) ≤ 64 * (2 * g ^ (-(1 / 20) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hℓ0.le) (by norm_num)
      _ = _ := by ring) z
  have b2 := k2 ℓ ⟨hℓ1, hO.le⟩ (64 * g ^ (-(1 / 6) : ℝ) * s) (by
    have := hge (by norm_num : (-(1 / 6) : ℝ) ≤ 0)
    exact hℓs.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) this) hs0.le)) (by
    rw [hO.eq]
    have := hO.factor.2
    calc 64 * g ^ (-(1 / 6) : ℝ) * (K * ℓ) ≤
        64 * g ^ (-(1 / 6) : ℝ) * (2 * g ^ (-(1 / 20) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hℓ0.le)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hg0.le _))
      _ = 128 * (g ^ (-(1 / 6) : ℝ) * g ^ (-(1 / 20) : ℝ)) * ℓ := by ring
      _ = 128 * g ^ (-(13 / 60) : ℝ) * ℓ := by rw [← Real.rpow_add hg0]; norm_num) z
  refine (measure_mono (t := _ ∪ _) fun b hb => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add b1 b2).trans ?_))
  · by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    exact hb (hdet μ η Q ℓ K s b z hg hO.factor.1 hs0 hO.eq hn.1 hn.2)
  have m {x : ℝ} (hx : x ≤ 13 / 30) :
      B * 128 ^ 2 * g ^ (P - x) ≤ |B| * 128 ^ 2 * (g ^ (17 / 30 : ℝ) * g ^ (P - 1)) := by
    rw [← Real.rpow_add hg0]
    have h4 : g ^ (P - x) ≤ g ^ (17 / 30 + (P - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hg0 hg.le_one (by linarith only [hx])
    have hB' : B * 128 ^ 2 ≤ |B| * 128 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (by norm_num)
    exact mul_le_mul hB' h4 (Real.rpow_nonneg hg0.le _)
      (mul_nonneg (abs_nonneg B) (by norm_num))
  have hm1 := m (by norm_num : (2 * (1 / 20) : ℝ) ≤ 13 / 30)
  have hm2 := m (by norm_num : (2 * (13 / 60) : ℝ) ≤ 13 / 30)
  have h0 : 0 ≤ |B| * 128 ^ 2 * (g ^ (17 / 30 : ℝ) * g ^ (P - 1)) := by positivity
  refine (add_le_add (ENNReal.ofReal_le_ofReal hm1) (ENNReal.ofReal_le_ofReal hm2)).trans ?_
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 2 * |B| * 128 ^ 2 * g ^ (17 / 30 : ℝ) * g ^ (P - 1) := by ring
    _ ≤ 1 * g ^ (P - 1) := mul_le_mul_of_nonneg_right hgB (Real.rpow_nonneg hg0.le _)
    _ = _ := one_mul _

end PlanarDrift
