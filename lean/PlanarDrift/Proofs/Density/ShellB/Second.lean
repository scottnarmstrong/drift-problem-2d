module

public import PlanarDrift.Proofs.Density.ShellB.Moments
public import PlanarDrift.Proofs.Density.ShellB.Term
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Statements.Density.Octave
public import PlanarDrift.Proofs.Residual.AssemblyShift
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Model1

/-! `u.s910.second`, (9.20), Step 4 of Proposition 9.7, §9.3: the second moment
of the sum `Z̄` of the octaves. -/

public section

open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensShellB

/-! ### The means are periodic -/

lemma octaveTerm_shift (hA : Gauge.Affine.Stmt) (μ : Measure Drift) {η ℓ : ℝ} (hη : 0 ≤ η)
    (hℓ : 0 < ℓ) (s : ℝ) (a z : Plane) (b : Drift) :
    octaveTerm μ η ℓ s a (Drift.shift z b) = octaveTerm μ η ℓ s (a + z) b := by
  unfold octaveTerm
  congr 2
  simp only [residual_shift hA hη hℓ]
  rw [← integral_add_right_eq_self
    (fun x => ⟪residual η b ℓ x, ∇ (ringPotential s) (x - (a + z))⟫) z]
  congr 1; funext x
  rw [show x + z - (a + z) = x - a by abel]

variable {η Q C : ℝ} {j : ℕ} {μ : Measure Drift}

lemma mean_periodic (hA : Gauge.Affine.Stmt) (hR : Density.Ring.Stmt)
    (hM : Model.Continuous.Stmt) (hμ : IsDriftLaw μ Q) (H : Num η Q C j) (hη : 0 < η)
    (a : Plane) (z : Fin 2 → ℤ) : ∫ b, octaveSum μ η Q j (a + latticePoint z) b ∂μ =
      ∫ b, octaveSum μ η Q j a b ∂μ := by
  have hQ := hμ.nondegenerate
  have hm : Measurable (octaveSum μ η Q j a) :=
    Measurable.of_uncurry_right (f := fun b a => octaveSum μ η Q j a b) (y := a)
      (measurable_octaveSum hR hM μ H hη hQ)
  have h := integral_map (μ := μ) (Drift.continuous_shift (latticePoint z)).measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [hμ.stationary z] at h
  rw [h]
  congr 1; funext b
  exact Finset.sum_congr rfl fun i _ =>
    (octaveTerm_shift hA μ hη.le (H.gauge_pos hη hQ i) _ a _ b).symm

/-! ### The variance for one centre -/

/-- The localized octaves `i` and `k ≥ i + 4` are independent, §9.3. -/
lemma indep_octaves (hμ : IsDriftLaw μ Q) (H : Num η Q C j) (a : Plane) {i k : ℕ} (hik : i + 4 ≤ k)
    {X Y : Drift → ℝ}
    (hX : Measurable[Drift.sigma (annulus a (shellOctave η Q j i / 4) (3 * shellOctave η Q j i))] X)
    (hY : Measurable[Drift.sigma (annulus a (shellOctave η Q j k / 4) (3 * shellOctave η Q j k))]
      Y) : IndepFun X Y μ := by
  have hs := H.octave_ge i
  have hk : 16 * shellOctave η Q j i ≤ shellOctave η Q j k := by
    have h1 : (2 : ℝ) ^ (i + 4) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans H.tile_ge)
    calc _ = 2 ^ (i + 4) * shellTile η Q j := by rw [shellOctave, pow_add]; ring
      _ ≤ _ := h2
  have h := hμ.independent _ _
    (isOpen_annulus a (shellOctave η Q j i / 4) (3 * shellOctave η Q j i))
    (isOpen_annulus a (shellOctave η Q j k / 4) (3 * shellOctave η Q j k)) fun x hx y hy => by
      have h1 := dist_triangle y x a
      rw [dist_comm y x] at h1
      linarith [hx.2, hy.1]
  exact (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right h hY.comap_le) hX.comap_le)

/-- The couplings at the lengths of the gauges are at most `2g`. -/
lemma exists_gauge (hG : Density.ShellLengths.Stmt) : ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ η Q : ℝ,
    0 < η → 0 < Q → coupling η Q 1 ≤ γ → ∀ j, Num η Q C j ∧
      (∀ i, coupling η Q (shellGauge η Q j i) ≤ 2 * shellCoupling η Q j) ∧
      ∀ R : ℝ, shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R →
        ∀ i < shellOctaves η Q j, ∃ K : ℝ,
          IsOctave η Q R (shellGauge η Q j i) K (shellOctave η Q j i) := by
  obtain ⟨C, γ, hC, hγ, hN⟩ := exists_num hG
  obtain ⟨_, γ', hγ', hG⟩ := hG
  refine ⟨C, min γ γ', hC, by positivity, fun η Q hη hQ hc j => ?_⟩
  have H := hN η Q hη hQ (hc.trans (min_le_left _ _)) j
  obtain ⟨-, -, hG⟩ := hG η Q hη hQ (hc.trans (min_le_right _ _))
  obtain ⟨-, -, l1, -, -, l3, l4, l5, -, -, -, -, -, l6⟩ :=
    hG j _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  refine ⟨H, fun i => ?_, fun R hR i hi => (l6 R hR i hi).imp fun K h => h.1⟩
  have hg := H.pos
  have hg1 := H.small
  have hr := H.radius_ge
  have hr' := H.radius_le
  obtain ⟨g, hgd⟩ : ∃ g, g = shellCoupling η Q j := ⟨_, rfl⟩
  rw [← hgd] at hg hg1 l3 l4 l5 ⊢
  have hh : g ≤ coupling η Q (shellTile η Q j) := by
    rw [hgd]
    refine coupling_anti hη hQ ?_
    linarith [H.tile_le]
  have h1 : 2 * g ≤ coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) := by
    calc 2 * g ≤ g ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
      _ ≤ g ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow hg.le hh (by norm_num)
  have h2 : g ^ 5 * shellRadius η Q j ≤ shellGauge η Q j i := by
    have h3 : shellTile η Q j ≤ shellOctave η Q j i :=
      le_mul_of_one_le_left (zero_le_one.trans H.tile_ge) (one_le_pow₀ (by norm_num))
    calc g ^ 5 * shellRadius η Q j = 2 * g * (g ^ 4 * shellRadius η Q j / 2) := by ring
      _ ≤ coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) * shellOctave η Q j i :=
          mul_le_mul h1 (l3.le.trans h3) (by
            have := zero_le_one.trans hr
            positivity) (Real.rpow_nonneg (hg.le.trans hh) _)
  refine (coupling_anti hη hQ h2).trans (l5 _ ⟨le_rfl, ?_⟩).2
  have h5 : g ^ 5 ≤ 1 := pow_le_one₀ hg.le (by linarith)
  have h6 : 1 ≤ g ^ (-5 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg (by linarith) (by norm_num)
  nlinarith

lemma memLp_octaveSum {a : Plane} (hT : ∀ i < shellOctaves η Q j,
    MemLp (octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a) 2 μ) :
    MemLp (octaveSum μ η Q j a) 2 μ :=
  memLp_finsetSum _ fun i hi => hT i (Finset.mem_range.1 hi)

/-- The numbers at the end of the proof. -/
lemma second_number_le {g L C CW Cv m : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hL : 1 ≤ L)
    (hgL : g * L ≤ 1) (hC : 0 ≤ C) (hCv : 0 ≤ Cv) (hm0 : 0 ≤ m) (hm : m ≤ C * L) :
    2 * (2 * CW * g ^ 9 * m) ^ 2 +
      8 * (28 * m * (Cv * (2 * g) + (2 * g) ^ 6) + 2 * m ^ 2 * (2 * g) ^ 6) ≤
    (8 * CW ^ 2 * C ^ 2 + 448 * C * Cv + 14336 * C + 1024 * C ^ 2) * g * L := by
  have hg2 : ∀ n : ℕ, g ^ (n + 1) ≤ g := fun n => pow_le_of_le_one hg.le hg1 (by omega)
  have a1 : m ^ 2 ≤ C ^ 2 * L ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hm0 hm 2
  have a2 : ∀ n : ℕ, g ^ (n + 2) * L ^ 2 ≤ g * L := fun n => by
    calc g ^ (n + 2) * L ^ 2 = g ^ n * ((g * L) * (g * L)) := by ring
      _ ≤ 1 * ((g * L) * 1) := by
          gcongr
          exact pow_le_one₀ hg.le hg1
      _ = g * L := by ring
  have b1 : (2 * CW * g ^ 9 * m) ^ 2 ≤ 4 * CW ^ 2 * C ^ 2 * (g * L) := by
    calc (2 * CW * g ^ 9 * m) ^ 2 = 4 * CW ^ 2 * g ^ 18 * m ^ 2 := by ring
      _ ≤ 4 * CW ^ 2 * g ^ 18 * (C ^ 2 * L ^ 2) := by gcongr
      _ = 4 * CW ^ 2 * C ^ 2 * (g ^ (16 + 2) * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (a2 16) (by positivity)
  have b2 : m * (Cv * (2 * g) + (2 * g) ^ 6) ≤ C * L * (2 * Cv * g + 64 * g) := by
    refine mul_le_mul hm ?_ (by positivity) (by positivity)
    have := hg2 5
    norm_num at this
    nlinarith
  have b3 : m ^ 2 * (2 * g) ^ 6 ≤ 64 * C ^ 2 * (g * L) := by
    calc m ^ 2 * (2 * g) ^ 6 ≤ C ^ 2 * L ^ 2 * (2 * g) ^ 6 := by gcongr
      _ = 64 * C ^ 2 * (g ^ (4 + 2) * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (a2 4) (by positivity)
  nlinarith [b1, b2, b3]

end DensShellB

open DensShellB

/-- `u.s910.second`, (9.20), §9.3, §9.3. -/
theorem Density.ShellSecond.proof_of (hG : Density.ShellLengths.Stmt)
    (hW : Density.ShellWeight.Stmt) (hV : Density.OctaveVariance.Stmt)
    (hO : Density.OctaveLocal.Stmt) (hM : Model.Continuous.Stmt) : Density.ShellSecond.Stmt := by
  have hR := Density.Ring.proof
  have hA := Gauge.Affine.proof
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨Cv, Pv, hV⟩ := hV μ Q hμ
  obtain ⟨Po, hO⟩ := hO μ Q hμ
  obtain ⟨C, γ, hC, hγ, hN⟩ := exists_gauge hG
  obtain ⟨CW, hCW⟩ := id hW
  refine ⟨8 * max CW 0 ^ 2 * C ^ 2 + 448 * C * max Cv 0 + 14336 * C + 1024 * C ^ 2, _,
    ((hV.and hO).and (UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ
      (eventually_le hγ))).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR1 ⟨⟨hV, hO⟩, hg⟩ j hj
  obtain ⟨H, hc2, hoct⟩ := hN η Q hη hQ (hg 1).2 j
  replace hoct := hoct R hj
  have hmS := measurable_octaveSum hR hM μ H hη hQ
  obtain ⟨g, hgd⟩ : ∃ g, g = shellCoupling η Q j := ⟨_, rfl⟩
  have hg0 : 0 < g := hgd ▸ H.pos
  have hg1 : g ≤ 1 := hgd ▸ H.small.trans (by norm_num)
  have hν := isWeight_shell hW H
  constructor
  · have h1 : Measurable fun q : Drift × Plane =>
        shellWeight η Q j q.2 * octaveSum μ η Q j q.2 q.1 :=
      (hν.continuous.measurable.comp measurable_snd).mul hmS
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  -- one octave
  have hV' : ∀ i < shellOctaves η Q j, ∀ a,
      MemLp (octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a) 2 μ ∧
      |∫ b, octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b ∂μ| ≤ 1 ∧
      Var[octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a; μ] ≤
        max Cv 0 * (2 * g) := fun i hi a => by
    obtain ⟨K, hK⟩ := hoct i hi
    obtain ⟨h1, h2, h3⟩ := hV _ _ _ hK a
    refine ⟨h1, h2, h3.trans ?_⟩
    have h0 := coupling_pos hη hQ (shellGauge η Q j i)
    exact mul_le_mul (le_max_left _ _) (hgd ▸ hc2 i) h0.le (le_max_right _ _)
  have hO' : ∀ i < shellOctaves η Q j, ∀ a, ∃ Z' : Drift → ℝ,
      Measurable[Drift.sigma (annulus a (shellOctave η Q j i / 4) (3 * shellOctave η Q j i))] Z' ∧
        ∫⁻ b, ENNReal.ofReal ((octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b -
          Z' b) ^ 2) ∂μ ≤ ENNReal.ofReal ((2 * g) ^ 6) := fun i hi a => by
    obtain ⟨K, hK⟩ := hoct i hi
    obtain ⟨Z', h1, h2⟩ := hO _ _ _ hK a
    refine ⟨Z', h1, h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact pow_le_pow_left₀ (coupling_pos hη hQ _).le (hgd ▸ hc2 i) 6
  -- the sum of the octaves for one centre
  have hL : ∀ a, MemLp (octaveSum μ η Q j a) 2 μ := fun a =>
    memLp_octaveSum fun i hi => (hV' i hi a).1
  have hD : ∀ a, |∫ b, octaveSum μ η Q j a b ∂μ| ≤ shellOctaves η Q j := fun a => by
    unfold octaveSum
    rw [integral_finsetSum _ fun i hi =>
      ((hV' i (Finset.mem_range.1 hi) a).1.integrable (by norm_num))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1
      fun i hi => (hV' i (Finset.mem_range.1 hi) a).2.1).trans_eq (by simp))
  have hVar : ∀ a, Var[octaveSum μ η Q j a; μ] ≤ 28 * shellOctaves η Q j *
      (max Cv 0 * (2 * g) + (2 * g) ^ 6) + 2 * shellOctaves η Q j ^ 2 * (2 * g) ^ 6 := fun a => by
    have hex : ∀ i, ∃ Z' : Drift → ℝ, i < shellOctaves η Q j → Measurable[Drift.sigma (annulus a
        (shellOctave η Q j i / 4) (3 * shellOctave η Q j i))] Z' ∧
        ∫⁻ b, ENNReal.ofReal ((octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b -
          Z' b) ^ 2) ∂μ ≤ ENNReal.ofReal ((2 * g) ^ 6) := fun i => by
      by_cases hi : i < shellOctaves η Q j
      · obtain ⟨Z', h⟩ := hO' i hi a
        exact ⟨Z', fun _ => h⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose Z hZ using hex
    exact variance_sum_le (Z := Z) (mul_nonneg (le_max_right _ _) (by positivity)) (by positivity)
      (fun i hi => (hV' i hi a).1) (fun i hi => (hV' i hi a).2.2)
      (fun i hi => ((hZ i hi).1.mono (Drift.sigma_le (isOpen_annulus _ _ _).measurableSet)
        le_rfl).aestronglyMeasurable) (fun i hi => (hZ i hi).2)
      fun i k hi hk hik => indep_octaves hμ H a hik (hZ i hi).1 (hZ k hk).1
  -- the mean
  have hmean : |∫ a, shellWeight η Q j a * ∫ b, octaveSum μ η Q j a b ∂μ| ≤
      2 * max CW 0 * g ^ 9 * shellOctaves η Q j := by
    obtain ⟨e, he⟩ : ∃ e : Plane → ℝ, e = fun a => ∫ b, octaveSum μ η Q j a b ∂μ := ⟨_, rfl⟩
    have hem : Measurable e := by
      rw [he]
      exact ((hmS.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
    have heD : ∀ a, |e a| ≤ shellOctaves η Q j := by rw [he]; exact hD
    have hper : ∀ (a : Plane) (z : Fin 2 → ℤ), e (a + latticePoint z) = e a := by
      rw [he]; exact mean_periodic hA hR hM hμ H hη
    have hh := zero_lt_one.trans_le H.tile_ge
    have hr := H.radius_ge
    have hr' := H.radius_le
    obtain ⟨n, hn, e1⟩ := H.tile_dvd
    obtain ⟨n', hn', e1'⟩ := H.tile_dvd'
    obtain ⟨a1, a2, a3, -, -, -, a7⟩ := hCW _ _ n hh hn e1
    obtain ⟨b1, b2, b3, -, -, -, b7⟩ := hCW _ _ n' hh hn' e1'
    have u1 := a7 e _ hem heD hper hr
    have u2 := b7 e _ hem heD hper (hr.trans hr')
    have hbd : ∀ t : ℝ, shellRadius η Q j ≤ t →
        CW * t⁻¹ * shellOctaves η Q j ≤ max CW 0 * g ^ 9 * shellOctaves η Q j := fun t ht => by
      have h3 : t⁻¹ ≤ g ^ 9 := (inv_anti₀ (by linarith) ht).trans (hgd ▸ H.radius_inv)
      have h4 : 0 ≤ t⁻¹ := inv_nonneg.2 (by linarith)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (le_max_left _ _) h3 h4 (le_max_right _ _)
    have v1 := u1.trans (hbd _ le_rfl)
    have v2 := u2.trans (hbd _ hr')
    have i1 : ∀ N : Plane → ℝ, Continuous N → ∫ a, N a = 1 → Integrable fun a => N a * e a :=
      fun N _ h => (integrable_of_integral_eq_one h).mul_bdd (c := shellOctaves η Q j)
        hem.aestronglyMeasurable (.of_forall heD)
    have e2 : ∫ a, shellWeight η Q j a * e a =
        (∫ a, ringAverage (shellRadius η Q j) (shellTile η Q j) a * e a) -
          ∫ a, ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a * e a := by
      rw [← integral_sub (i1 _ a1 a3) (i1 _ b1 b3)]
      congr 1; funext a; rw [shellWeight]; ring
    rw [show (fun a => shellWeight η Q j a * ∫ b, octaveSum μ η Q j a b ∂μ) =
      fun a => shellWeight η Q j a * e a by rw [he], e2]
    rw [abs_le] at v1 v2 ⊢
    constructor <;> linarith [v1.1, v1.2, v2.1, v2.2]
  have hm0 : (0 : ℝ) ≤ shellOctaves η Q j := Nat.cast_nonneg _
  have fin := lintegral_sq_average_le hν hmS
    (add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (le_max_right _ _)
      (by positivity)) (by positivity))) (by positivity)) hL hVar hD hmean
  simp only [shellLinear_eq]
  refine fin.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm := H.octaves
  have hL1 := H.log_ge
  rw [← hgd] at hm hL1 ⊢
  refine second_number_le hg0 hg1 hL1 ?_ hC (le_max_right _ _) hm0 hm
  have := Real.log_le_sub_one_of_pos (inv_pos.2 hg0)
  calc g * Real.log g⁻¹ ≤ g * g⁻¹ := by gcongr; linarith
    _ = 1 := mul_inv_cancel₀ hg0.ne'

end PlanarDrift
