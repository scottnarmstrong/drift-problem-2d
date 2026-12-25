module

public import PlanarDrift.Proofs.Density.Disk.Moser
public import PlanarDrift.Proofs.Density.Suprema.Harnack
public import PlanarDrift.Proofs.Good.Exit.Comparison
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Model.KilledB.Affine

/-! The target `Density.UpperPoint`, (10.7), §10.2: in `Ω = B_{3d}(x)` the density is
compared with the solution `w = ρ - r⁻² 𝖦*(1 - ρ)` of `𝓛* w = 0`, which has the boundary values of
the density. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensityDisk

open Spaces DirichletAux HarnackProof

variable {η d : ℝ} {b : Plane → Plane} {x : Plane}

/-- The duality of `𝖦` and `𝖦*` in the form of an inequality: `∫ 𝖦*g ≤ sup 𝖦1 · ∫ g`. -/
theorem integral_killedAdjoint_le (hS : Killed.Solves.Stmt) (hK : Killed.Kernel.Stmt) (hd : 0 < d)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {g : Plane → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hgm : Measurable g) (hg : IntegrableOn g (ball x d))
    (hi : IntegrableOn (killedAdjoint (ball x d) η b 0 g) (ball x d)) {K : ℝ} (hK0 : 0 ≤ K)
    (h1 : ∀ y ∈ ball x d, (killedGreen (ball x d) η b 0 y).real univ ≤ K) :
    ∫ y in ball x d, killedAdjoint (ball x d) η b 0 g y ≤ K * ∫ y in ball x d, g y := by
  have hfin := isFiniteMeasure_disk x d
  obtain ⟨_, hKK⟩ := hK (|η| * d)
  obtain ⟨hkm, hk0, -⟩ :=
    hKK (ball x d) x d η 0 b isOpen_ball subset_rfl hd le_rfl le_rfl hb hb1
  obtain ⟨k, hk⟩ : ∃ k, k = killedDensity (ball x d) η b 0 := ⟨_, rfl⟩
  rw [← hk] at hkm hk0
  have hG0 : ∀ y, 0 ≤ killedAdjoint (ball x d) η b 0 g y := fun y =>
    integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (hg0 z)
  have hgr : ∀ y ∈ ball x d, ∫⁻ z in ball x d, k y z ≤ ENNReal.ofReal K := fun y hy => by
    have h2 := (hS (ball x d) η 0 b isOpen_ball (.inr ⟨le_rfl, isBounded_ball⟩) hb hb1
      (fun _ => 1) (memLp_const 1)).1 y
    have h3 : IsFiniteMeasure (killedGreen (ball x d) η b 0 y) :=
      (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h2
    calc ∫⁻ z in ball x d, k y z ≤ ∫⁻ z, k y z := setLIntegral_le_lintegral _ _
      _ = killedGreen (ball x d) η b 0 y univ := by
          rw [killedGreen, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hk]
      _ = ENNReal.ofReal ((killedGreen (ball x d) η b 0 y).real univ) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h1 y hy)
  have hk1 : ∀ᵐ y : Plane, ∀ᵐ z : Plane, (y, z) ∉ ball x d ×ˢ ball x d → k y z = 0 := by
    have h3 := Measure.ae_ae_of_ae_prod (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane)) hk0
    exact h3
  have hker : ∀ᵐ y : Plane, ENNReal.ofReal (g y) * ∫⁻ z in ball x d, k y z ≤
      (ball x d).indicator (fun y => ENNReal.ofReal (g y) * ENNReal.ofReal K) y := by
    filter_upwards [hk1] with y hy
    by_cases h : y ∈ ball x d
    · rw [indicator_of_mem h]
      exact mul_le_mul' le_rfl (hgr y h)
    · rw [indicator_of_notMem h, lintegral_congr_ae (g := fun _ => 0)
        ((ae_restrict_of_ae hy).mono fun z hz => hz fun h' => h h'.1)]
      simp
  have hpt : ∀ y, ENNReal.ofReal (killedAdjoint (ball x d) η b 0 g y) ≤
      ∫⁻ z, k z y * ENNReal.ofReal (g z) := fun y => by
    have h2 : ENNReal.ofReal (killedAdjoint (ball x d) η b 0 g y) ≤
        ∫⁻ z, ENNReal.ofReal ((k z y).toReal * g z) := by
      rw [killedAdjoint, ← hk]
      have h0 : ∀ z, 0 ≤ (k z y).toReal * g z := fun z =>
        mul_nonneg ENNReal.toReal_nonneg (hg0 z)
      by_cases hi : Integrable fun z => (k z y).toReal * g z
      · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)).le
      · rw [integral_undef hi, ENNReal.ofReal_zero]
        exact zero_le
    refine h2.trans (lintegral_mono fun z => ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le le_rfl
  have hfm : Measurable (Function.uncurry fun (y z : Plane) => k z y * ENNReal.ofReal (g z)) :=
    (hkm.comp measurable_swap).mul (hgm.comp measurable_snd).ennreal_ofReal
  have key : ENNReal.ofReal (∫ y in ball x d, killedAdjoint (ball x d) η b 0 g y) ≤
      ENNReal.ofReal (K * ∫ y in ball x d, g y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hG0), ENNReal.ofReal_mul hK0,
      ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg0)]
    calc _ ≤ ∫⁻ y in ball x d, (∫⁻ z, k z y * ENNReal.ofReal (g z)) :=
          lintegral_mono fun y => hpt y
      _ = ∫⁻ z, ∫⁻ y in ball x d, k z y * ENNReal.ofReal (g z) :=
          lintegral_lintegral_swap hfm.aemeasurable
      _ = ∫⁻ z, ENNReal.ofReal (g z) * ∫⁻ y in ball x d, k z y := by
          refine lintegral_congr fun z => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
      _ ≤ ∫⁻ z, (ball x d).indicator (fun y => ENNReal.ofReal (g y) * ENNReal.ofReal K) z :=
          lintegral_mono_ae hker
      _ = _ := by
          rw [lintegral_indicator measurableSet_ball,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (integral_nonneg fun y => hg0 y))).1 key

/-- The comparison function in the disk `Ω` and its properties. -/
theorem exists_comparison (hA : Killed.Adjoint.Stmt) (hC : Good.Comparison.Stmt)
    (hG : Gauge.Density.Stmt) (hH : Density.SmallHarnack.Stmt) {r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ w : Plane → ℝ, IntegrableOn w (ball x d) ∧
      IntegrableOn (killedAdjoint (ball x d) η b 0 (density η b r)) (ball x d) ∧
      (∀ y, w y = density η b r y - (r ^ 2)⁻¹ * killedAdjoint (ball x d) η b 0 (fun _ => 1) y +
        (r ^ 2)⁻¹ * killedAdjoint (ball x d) η b 0 (density η b r) y) ∧
      (∀ y ∈ ball x d, 0 ≤ w y) ∧
      ((∀ y ∈ ball x d, w y = 0) ∨ w ∈ posSols η b (ball x d)) := by
  have hfin := isFiniteMeasure_disk x d
  obtain ⟨C, hC1, hG⟩ := hG (η * r)
  obtain ⟨hρc, hρb, p, hp, hρs⟩ := hG η r b hη.le hr le_rfl hb hb1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = density η b r := ⟨_, rfl⟩
  rw [← hρ] at hρc hρb hp hρs ⊢
  have m1 : MemLp (fun _ : Plane => (1 : ℝ)) 2 (volume.restrict (ball x d)) := memLp_const 1
  have mρ : MemLp ρ 2 (volume.restrict (ball x d)) :=
    MemLp.of_bound hρc.aestronglyMeasurable C (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((inv_nonneg.2 (zero_le_one.trans hC1)).trans (hρb y).1)]
      exact (hρb y).2)
  have hU : (0 : ℝ) < 0 ∨ ((0 : ℝ) ≤ 0 ∧ Bornology.IsBounded (ball x d)) :=
    .inr ⟨le_rfl, isBounded_ball⟩
  obtain ⟨i1, -, -⟩ := hA (ball x d) η 0 b isOpen_ball hU hb hb1 _ m1
  obtain ⟨i2, -, -, pρ, hpρ, -⟩ := hA (ball x d) η 0 b isOpen_ball hU hb hb1 _ mρ
  have m2 : MemLp (fun y => 1 - ρ y) 2 (volume.restrict (ball x d)) := m1.sub mρ
  obtain ⟨-, -, hucont, q, hq, hus, -⟩ := hA (ball x d) η 0 b isOpen_ball hU hb hb1 _ m2
  have hu : ∀ y, killedAdjoint (ball x d) η b 0 (fun y => 1 - ρ y) y =
      killedAdjoint (ball x d) η b 0 (fun _ => 1) y - killedAdjoint (ball x d) η b 0 ρ y :=
    fun y => by
      simp only [killedAdjoint] at i1 i2 ⊢
      rw [← integral_sub (i1 y) (i2 y)]
      simp only [mul_sub]
  obtain ⟨u, hudef⟩ : ∃ u, u = killedAdjoint (ball x d) η b 0 (fun y => 1 - ρ y) := ⟨_, rfl⟩
  rw [← hudef] at hucont hq hus hu
  set c := (r ^ 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hρ1 : IsH1 (ball x d) ρ p :=
    isH1_of_isH1Loc isOpen_univ isOpen_ball isBounded_ball (subset_univ _) hp
  have hw1 : IsH1 (ball x d) (fun y => ρ y - c * u y) (fun y => p y - c • q y) :=
    hρ1.sub (hq.toIsH1.const_smul c)
  have hwc : ContinuousOn (fun y => ρ y - c * u y) (ball x d) :=
    hρc.continuousOn.sub (hucont.const_mul c)
  have mdr : ∀ {v : Plane → ℝ} {s : Plane → Plane}, IsH1 (ball x d) v s →
      MemLp (fun y => s y + (η * v y) • b y) 2 (volume.restrict (ball x d)) := fun {v s} hv => by
    refine hv.gradMemLp.add ((hv.memLp.const_mul η).of_le_mul (c := 1)
      ((hv.memLp.const_mul η).aestronglyMeasurable.smul hb.aestronglyMeasurable)
      (.of_forall fun y => ?_))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb1 y) (norm_nonneg _)
  have heq : ∀ φ, IsTest (ball x d) φ →
      ∫ y in ball x d, ⟪(p y - c • q y) + (η * (ρ y - c * u y)) • b y, ∇ φ y⟫ = 0 := by
    intro φ hφ
    have h1 := hρs φ (hφ.mono (subset_univ _))
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ (ball x d))
        fun y hy => by
          rw [hφ.gradient_eq_zero_of_notMem hy.2, hφ.eq_zero_of_notMem hy.2]; simp,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ (ball x d))
        fun y hy => by rw [hφ.eq_zero_of_notMem hy.2, mul_zero]] at h1
    have h2 := hus φ hφ
    simp only [zero_mul, add_zero] at h2
    have g1 := integrable_inner (mdr hρ1) (hφ.memLp_gradient 2 (volume.restrict (ball x d)))
    have g2 := integrable_inner (mdr hq.toIsH1) (hφ.memLp_gradient 2 (volume.restrict (ball x d)))
    have g3 : Integrable (fun y => c * ρ y * φ y) (volume.restrict (ball x d)) :=
      (mρ.const_mul c).integrable_mul (hφ.memLp 2 _)
    have g4 : Integrable (fun y => c * φ y) (volume.restrict (ball x d)) :=
      (hφ.memLp 2 _).integrable (by norm_num) |>.const_mul c
    rw [integral_add g1 g3] at h1
    have e1 : ∫ y in ball x d, (1 - ρ y) * φ y =
        c⁻¹ * ((∫ y in ball x d, c * φ y) - ∫ y in ball x d, c * ρ y * φ y) := by
      rw [← integral_sub g4 g3, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only
      field_simp
    have e2 : ∀ y, ⟪(p y - c • q y) + (η * (ρ y - c * u y)) • b y, ∇ φ y⟫ =
        ⟪p y + (η * ρ y) • b y, ∇ φ y⟫ - c * ⟪q y + (η * u y) • b y, ∇ φ y⟫ := fun y => by
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    simp only [e2]
    rw [integral_sub g1 (g2.const_mul c), integral_const_mul, h2, e1,
      mul_inv_cancel_left₀ hc0.ne']
    linarith
  have hneg : ∃ s, IsH10 (ball x d) (fun y => max (-(ρ y - c * u y)) 0) s := by
    have h1 := (Bg.PositivePart.proof _ isOpen_ball _ _).1 hw1.neg
    have h2 := (Bg.PositivePart.proof _ isOpen_ball _ _).2 (hq.const_smul c)
    refine ⟨_, Bg.H10Sandwich.proof _ isOpen_ball _ _ _ _ h1 h2 (.of_forall fun y =>
      ⟨le_max_right _ _, max_le_max ?_ le_rfl⟩)⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [(inv_nonneg.2 (zero_le_one.trans hC1)).trans (hρb y).1]
  have hae := hC (ball x d) η b 0 isOpen_ball isBounded_ball hη hb hb1 le_rfl _ _ hw1
    (fun φ hφ _ => by
      simp only [zero_mul, add_zero]
      exact (heq φ hφ).ge) hneg
  have hpos := forall_le_of_ae isOpen_ball continuousOn_const hwc hae
  have hsol : IsAdjointSol η b (ball x d) (fun y => ρ y - c * u y) (fun y => p y - c • q y) :=
    ⟨hwc, fun z l hz => hw1.mono (isOpen_openSquare z l) (subset_closure.trans hz), heq⟩
  refine ⟨_, hw1.memLp.integrable one_le_two, hpρ.memLp.integrable one_le_two, fun y => ?_,
    hpos, ?_⟩
  · simp only [hu]
    ring
  · exact (hH.2.2 η (ball x d) b _ _ hη.le isOpen_ball (convex_ball x d).isPreconnected hb hb1 hsol
      hpos).imp id fun h => ⟨⟨_, hsol⟩, h⟩

end DensityDisk

open DensityDisk

theorem Density.UpperPoint.proof_of (hS : Killed.Solves.Stmt) (hA : Killed.Adjoint.Stmt)
    (hK : Killed.Kernel.Stmt) (hT : Density.Theta.Stmt)
    (hL : Density.LocalTerm.Stmt) (hM : Density.Moser.Stmt) : Density.UpperPoint.Stmt := by
  obtain ⟨C₀, hM⟩ := hM
  obtain ⟨C, hC0, hCC⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₀ ≤ C := ⟨_, le_max_right _ _, le_max_left _ _⟩
  refine ⟨1 + 2 * C, fun η r d b x hη hd hdr hb hb1 => ?_⟩
  have hr : 0 < r := by linarith
  have hD : 0 < 3 * d := by positivity
  obtain ⟨w, hwi, hgi, hw, hw0, hwp⟩ :=
    exists_comparison (x := x) hA Good.Comparison.proof Gauge.Density.proof
      Density.SmallHarnack.proof hη hr hb hb1
  obtain ⟨M₁, M₂⟩ := hM η (3 * d) b x hη.le hD hb hb1
  obtain ⟨t1, t2⟩ := hT.1 η d b x hη.le hd hb hb1
  have s1 := (hT.1 η (3 * d) b x hη.le hD hb hb1).1
  set Θ := theta η b d x
  set Ξ := theta η b (3 * d) x
  obtain ⟨CC, hCC1, hG'⟩ := Gauge.Density.proof (η * r)
  obtain ⟨hρc, hρb, -⟩ := hG' η r b hη.le hr le_rfl hb hb1
  have hρ0 : ∀ y, 0 ≤ density η b r y := fun y =>
    (inv_nonneg.2 (zero_le_one.trans hCC1)).trans (hρb y).1
  have hρi : ∀ s, IntegrableOn (density η b r) (ball x s) := fun s =>
    (hρc.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
      ball_subset_closedBall
  have hx : x ∈ ball x (3 * d) := mem_ball_self hD
  set g₁ := killedAdjoint (ball x (3 * d)) η b 0 (fun _ => 1) with hg₁
  set gρ := killedAdjoint (ball x (3 * d)) η b 0 (density η b r) with hgρ
  have p1 : ∀ y, 0 ≤ g₁ y := fun y =>
    integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg zero_le_one
  have p2 : ∀ y, 0 ≤ gρ y := fun y =>
    integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (hρ0 z)
  set R := ⨍ y in ball x r, density η b r y with hR
  have hR0 : 0 ≤ R := by
    rw [hR, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => hρ0 y)
  set K := C * (3 * d) ^ 2 * Ξ ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set c := (r ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hq : c * (3 * d) ^ 2 ≤ 1 := by
    rw [hc, inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_left₀ hD.le hdr 2
  -- the mass of `w`
  have a1 : ∫ y in ball x (3 * d), density η b r y ≤ Real.pi * r ^ 2 * R := by
    rw [hR, ← integral_disk_eq x hr]
    exact setIntegral_mono_set (hρi r) (.of_forall fun y => hρ0 y)
      (ball_subset_ball hdr).eventuallyLE
  have a2 := integral_killedAdjoint_le hS hK hD hb hb1 hρ0 hρc.measurable (hρi _) hgi hK0
    (fun y hy => (M₁ y hy).trans (by rw [hKdef]; gcongr))
  have a3 : ∫ y in ball x (3 * d), w y ≤ (1 + c * K) * (Real.pi * r ^ 2 * R) := by
    have h1 : ∫ y in ball x (3 * d), w y ≤
        ∫ y in ball x (3 * d), (density η b r y + c * gρ y) :=
      integral_mono hwi ((hρi _).add (hgi.const_mul c)) fun y => by
        simp only [hw y]
        linarith [mul_nonneg hc0 (p1 y)]
    rw [integral_add (hρi _) (hgi.const_mul c), integral_const_mul] at h1
    have h2 : 0 ≤ ∫ y in ball x (3 * d), density η b r y := integral_nonneg fun y => hρ0 y
    calc _ ≤ _ := h1
      _ ≤ (1 + c * K) * ∫ y in ball x (3 * d), density η b r y := by
          have := mul_le_mul_of_nonneg_left a2 hc0
          linarith
      _ ≤ _ := by gcongr
  have a4 : c * K ≤ C * Ξ ^ 2 := by
    calc c * K = c * (3 * d) ^ 2 * (C * Ξ ^ 2) := by rw [hKdef]; ring
      _ ≤ 1 * (C * Ξ ^ 2) := by gcongr
      _ = _ := one_mul _
  have hrd : 1 ≤ (r / d) ^ 2 := one_le_pow₀ ((one_le_div hd).2 (by linarith))
  have hΞ : 1 ≤ Ξ ^ 2 := one_le_pow₀ s1
  -- the value of `w` at the centre
  have a5 : w x ≤ Θ * ((r / d) ^ 2 * ((1 + C) * Ξ ^ 2 * R)) := by
    rcases hwp with h | h
    · rw [h x hx]
      have : 0 ≤ Θ := zero_le_one.trans t1
      positivity
    · refine ((t2 w h).2.2.2).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans t1))
      have h1 : ∫ y in ball x d, w y ≤ ∫ y in ball x (3 * d), w y :=
        setIntegral_mono_set hwi ((ae_restrict_mem measurableSet_ball).mono fun y hy => hw0 y hy)
          (ball_subset_ball (by linarith)).eventuallyLE
      rw [setAverage_eq, volume_real_ball x hd.le, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ (1 + c * K) * (Real.pi * r ^ 2 * R) := h1.trans a3
        _ ≤ ((1 + C) * Ξ ^ 2) * (Real.pi * r ^ 2 * R) := by
            gcongr
            linarith
        _ = _ := by field_simp
  -- the function `𝖦*1`
  have a6 : c * g₁ x ≤ C * Ξ := by
    obtain ⟨v, hv⟩ := exists_posSol (x := x) hL hη.le (by positivity : 0 < 3 * (3 * d)) hb hb1
    have hvx : 0 < v x := hv.2 x (mem_ball_self (by positivity))
    have hfin := isFiniteMeasure_disk x (3 * d)
    have h1 := M₂ (fun _ => 1) (fun _ => zero_le_one) (memLp_const 1) v hv x hx
    have h2 : ⨍ _ in ball x (3 * d), (1 : ℝ) ^ 4 = 1 := by
      rw [setAverage_const (measure_ball_pos _ _ hD).ne' measure_ball_lt_top.ne]; norm_num
    rw [h2, Real.one_rpow, mul_one, div_self hvx.ne', mul_one] at h1
    calc c * g₁ x ≤ c * (C * (3 * d) ^ 2 * Ξ) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hc0
          have : 0 ≤ Ξ := zero_le_one.trans s1
          gcongr
      _ = c * (3 * d) ^ 2 * (C * Ξ) := by ring
      _ ≤ 1 * (C * Ξ) := by
          have : 0 ≤ Ξ := zero_le_one.trans s1
          gcongr
      _ = _ := one_mul _
  have a7 : density η b r x ≤ w x + c * g₁ x := by
    rw [hw x]
    linarith [mul_nonneg hc0 (p2 x)]
  have hΘ0 : 0 ≤ Θ := zero_le_one.trans t1
  have a8 : C * Ξ ≤ C * ((r / d) ^ 2 * Θ * Ξ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact (le_self_pow₀ s1 two_ne_zero).trans (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le hrd t1))
  have hP : 0 ≤ (r / d) ^ 2 * Θ * Ξ ^ 2 := by positivity
  calc _ ≤ Θ * ((r / d) ^ 2 * ((1 + C) * Ξ ^ 2 * R)) + C * ((r / d) ^ 2 * Θ * Ξ ^ 2) :=
        a7.trans (add_le_add a5 (a6.trans a8))
    _ = (r / d) ^ 2 * Θ * Ξ ^ 2 * ((1 + C) * R + C) := by ring
    _ ≤ (r / d) ^ 2 * Θ * Ξ ^ 2 * ((1 + 2 * C) * (1 + R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP
        linarith only [hC0, mul_nonneg hC0 hR0]
    _ = _ := by ring

end PlanarDrift
