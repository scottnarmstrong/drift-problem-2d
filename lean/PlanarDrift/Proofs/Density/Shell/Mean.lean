module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Density.Shell.Average
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Statements.Model.Continuity

/-! Target `Density.ShellMean.Stmt` (`u.s910.mean`, (9.17), §9.3): the mean and the
second moment of the variable `Y`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

/-- (P1) for the integral of a measurable function. -/
lemma integral_shift {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) (z : Fin 2 → ℤ)
    {F : Drift → ℝ} (hF : Measurable F) :
    ∫ b, F (Drift.shift (latticePoint z) b) ∂μ = ∫ b, F b ∂μ := by
  have h := integral_map (μ := μ)
    (Drift.continuous_shift (latticePoint z)).measurable.aemeasurable hF.aestronglyMeasurable
  rw [hμ.stationary z] at h
  exact h.symm

lemma density_shift (hA : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (z x : Plane) : density η (Drift.shift z b) r x = density η b r (x + z) := by
  have h := (hA η r 1 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z hη hr
    one_pos b.measurable_coe b.norm_value_le
    (by funext y; simp [LinearIsometryEquiv.eq_symm_apply]) (by simp) x).1
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at h
  have hc : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    refine (Drift.shift_ae_eq (b := b) z).trans (ae_of_all _ fun y => ?_)
    simp only [add_comm y z]
  rw [density_congr hc, h, add_comm]

/-- `f̃(a)`, the truncation of `f(a)` at `± g⁻¹`. -/
@[expose] noncomputable def cutLog (η Q : ℝ) (j : ℕ) (b : Drift) (a : Plane) : ℝ :=
  max (-(shellCoupling η Q j)⁻¹) (min (shellCoupling η Q j)⁻¹ (shellLog η b Q j a))

lemma abs_cutLog_le {η Q : ℝ} {j : ℕ} (hg : 0 < shellCoupling η Q j) (b : Drift) (a : Plane) :
    |cutLog η Q j b a| ≤ (shellCoupling η Q j)⁻¹ := by
  have h : 0 < (shellCoupling η Q j)⁻¹ := by positivity
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma shellLog_shift (hA : Gauge.Affine.Stmt) {η Q : ℝ} {j : ℕ} (hη : 0 ≤ η)
    (hS : 0 < shellLength η Q j) (b : Drift) (z a : Plane) :
    shellLog η (Drift.shift z b) Q j a = shellLog η b Q j (a + z) := by
  unfold shellLog
  congr 1
  rw [← integral_add_right_eq_self (fun x => ringDensity (shellTile η Q j) (x - (a + z)) *
    density η b (shellLength η Q j) x) z]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [density_shift hA hη hS, add_sub_add_right_eq_sub]

lemma measurable_shellLog (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt) {η Q : ℝ} {j : ℕ}
    (hη : 0 ≤ η) (hS : 0 < shellLength η Q j) (hh : 0 < shellTile η Q j) :
    Measurable fun q : Drift × Plane => shellLog η q.1 Q j q.2 := by
  have h1 := (hR.1 _ hh).1.continuous.measurable
  have h2 := (hC η _ hη hS).1.measurable
  refine Real.measurable_log.comp (StronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun (q : Drift × Plane) (x : Plane) => ringDensity (shellTile η Q j) (x - q.2) *
      density η q.1 (shellLength η Q j) x) (Measurable.stronglyMeasurable ?_)).measurable
  exact (h1.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
    (h2.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- The second moment of the difference of a bounded variable and another one. -/
lemma sq_sub_moment {μ : Measure Drift} [IsProbabilityMeasure μ] {T Y : Drift → ℝ} {t K : ℝ}
    (hT : ∀ b, |T b| ≤ t) (hK : 0 ≤ K)
    (hY : ∫⁻ b, ENNReal.ofReal (Y b ^ 2) ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ b, ENNReal.ofReal ((T b - Y b) ^ 2) ∂μ ≤ ENNReal.ofReal (2 * t ^ 2 + 2 * K) := by
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc _ ≤ ∫⁻ b, (ENNReal.ofReal (2 * t ^ 2) + 2 * ENNReal.ofReal (Y b ^ 2)) ∂μ := by
        refine lintegral_mono fun b => ?_
        rw [e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : T b ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 (hT b)).1 (abs_le.1 (hT b)).2
        nlinarith [sq_nonneg (T b + Y b)]
    _ ≤ ENNReal.ofReal (2 * t ^ 2) + 2 * ENNReal.ofReal K := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by norm_num)]
        gcongr
    _ = _ := by
        rw [e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]

/-- The integral of a bounded periodic function against `ν`, (9.16). -/
lemma exists_periodic (hW : Density.ShellWeight.Stmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η Q : ℝ,
    Comparable η Q → ∀ (j : ℕ) (φ : Plane → ℝ) (M : ℝ), Measurable φ → (∀ a, |φ a| ≤ M) →
      (∀ (a : Plane) (z : Fin 2 → ℤ), φ (a + latticePoint z) = φ a) →
      |∫ a, shellWeight η Q j a * φ a| ≤ C * shellCoupling η Q j ^ 10 * M := by
  have hW' := hW
  obtain ⟨C, hC⟩ := hW
  refine ⟨4 * max C 0, by positivity, fun η Q H j φ M hφ hM hper => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨⟨n, hn, e⟩, n', hn', e'⟩ := H.multiples j
  obtain ⟨a1, -, a3, -, -, -, a7⟩ := hC _ _ n (H.tile_pos j) hn e
  obtain ⟨b1, -, b3, -, -, -, b7⟩ := hC _ _ n' (H.tile_pos j) hn' e'
  have ia : Integrable (ringAverage (shellRadius η Q j) (shellTile η Q j)) := by
    by_contra h; rw [integral_undef h] at a3; norm_num at a3
  have ib : Integrable (ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j)) := by
    by_contra h; rw [integral_undef h] at b3; norm_num at b3
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have hm := H.radius_mono (Nat.le_succ j)
  have h1 := a7 φ M hφ hM hper hr
  have h2 := b7 φ M hφ hM hper hr'
  have hg := H.coupling_pos j
  have h3 : (shellRadius η Q j)⁻¹ ≤ 2 * shellCoupling η Q j ^ 10 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith [H.half_le j]
  have h4 : (shellRadius η Q (j + 1))⁻¹ ≤ 2 * shellCoupling η Q j ^ 10 :=
    (inv_anti₀ (by linarith) hm).trans h3
  have e1 : ∫ a, shellWeight η Q j a * φ a =
      (∫ a, ringAverage (shellRadius η Q j) (shellTile η Q j) a * φ a) -
        ∫ a, ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a * φ a := by
    rw [← integral_sub (ia.mul_bdd (c := M) hφ.aestronglyMeasurable (.of_forall hM))
      (ib.mul_bdd (c := M) hφ.aestronglyMeasurable (.of_forall hM))]
    simp only [shellWeight, sub_mul]
  have k : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * shellCoupling η Q j ^ 10 →
      C * x * M ≤ max C 0 * (2 * shellCoupling η Q j ^ 10) * M := fun x hx0 hx => by
    gcongr
    exact le_max_left _ _
  have h5 := k _ (by positivity) h3
  have h6 := k _ (by positivity) h4
  rw [e1]
  calc _ = |((∫ a, ringAverage (shellRadius η Q j) (shellTile η Q j) a * φ a) -
          ∫ a in unitCell, φ a) -
        ((∫ a, ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a * φ a) -
          ∫ a in unitCell, φ a)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

lemma Comparable.factor_large (j : ℕ) : 8 ≤ shellFactor η Q j := by
  have hg := H.coupling_pos j
  rw [shellFactor, rpow_neg_two hg, le_inv_comm₀ (by norm_num) (by positivity)]
  nlinarith [H.coupling_small j]

lemma Comparable.one_le_tile (j : ℕ) : 1 ≤ shellTile η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  refine le_trans ?_ (H.tile j).2.1.le
  have h1 := H.half_le j
  have h2 : shellCoupling η Q j ^ 6 ≤ 1 / 4 := by
    calc _ ≤ shellCoupling η Q j ^ 1 := pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have h3 : shellRadius η Q j * shellCoupling η Q j ^ 10 =
    shellCoupling η Q j ^ 4 * shellRadius η Q j * shellCoupling η Q j ^ 6 := by ring
  rw [h3] at h1
  have h4 : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by
    have := one_le_shellRadius η Q j
    positivity
  nlinarith

lemma Comparable.tile_le (j : ℕ) : shellTile η Q j ≤ shellRadius η Q j := by
  have hg := H.coupling_pos j
  have := one_le_shellRadius η Q j
  exact (H.tile j).2.2.trans (mul_le_of_le_one_left (by linarith)
    (pow_le_one₀ hg.le (by linarith [H.coupling_small j])))

lemma Comparable.radius_le_top (j : ℕ) : shellRadius η Q (j + 1) ≤
    (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have := one_le_shellRadius η Q (j + 1)
  exact le_mul_of_one_le_left (by linarith) ((one_le_inv₀ (by positivity)).2
    (pow_le_one₀ hg.le (by linarith [H.coupling_small j])))

/-- `1 + log h ≤ 2 g⁻¹`. -/
lemma Comparable.log_tile_le (hC : Density.Coupling.Stmt) (hη : 0 < η) (hQ : 0 < Q) (j : ℕ) :
    1 + Real.log (shellTile η Q j) ≤ 2 * (shellCoupling η Q j)⁻¹ := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have h1 := (hC.1 η Q hη hQ).2.2.2.2 (by linarith [H.small 1]) _ (H.one_le_tile j)
  refine h1.trans ?_
  have h2 : shellCoupling η Q j / 2 ≤ coupling η Q (shellTile η Q j) := by
    refine (H.window j (le_trans ?_ (H.tile j).2.1.le) ((H.tile_le j).trans
      ((H.radius_mono (Nat.le_succ j)).trans (H.radius_le_top j)))).1
    have : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by positivity
    rw [pow_succ']
    nlinarith
  calc _ ≤ (shellCoupling η Q j / 2)⁻¹ := inv_anti₀ (by positivity) h2
    _ = _ := by field_simp

lemma Comparable.length_pos (j : ℕ) : 0 < shellLength η Q j := by
  have hg := H.coupling_pos j
  have hr := one_le_shellRadius η Q (j + 1)
  refine lt_of_lt_of_le ?_ (H.outer j).1
  unfold shellOuter
  positivity

end

/-- The integrand of `Y`. -/
@[expose] noncomputable def modelTerm (η Q : ℝ) (j : ℕ) (b : Drift) (a : Plane) : ℝ :=
  cutLog η Q j b a - localTerm η b (shellFactor η Q j) (shellTile η Q j) a

lemma shellModel_eq (η Q : ℝ) (j : ℕ) : (fun b : Drift => shellModel η b Q j) = fun b =>
    ∫ a, shellWeight η Q j a *
      modelTerm η Q j b a := rfl

lemma measurable_localTerm (hL : Density.LocalTerm.Stmt) {η F h : ℝ} (hη : 0 < η) (hF : 8 ≤ F)
    (hh : 0 < h) : Measurable fun q : Drift × Plane => localTerm η q.1 F h q.2 := by
  obtain ⟨-, -, -, l4⟩ := hL
  have m : Measurable fun q : Drift × Plane => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  have := (l4 η F h hη hF hh).2.comp m
  simp only [Function.comp_def] at this
  exact this

lemma measurable_cutLog (hR : Density.Ring.Stmt) (hMC : Model.Continuous.Stmt) {η Q : ℝ} {j : ℕ}
    (hη : 0 < η) (hS : 0 < shellLength η Q j) (hh : 0 < shellTile η Q j) :
    Measurable fun q : Drift × Plane => cutLog η Q j q.1 q.2 := by
  have h3 := measurable_shellLog hR hMC hη.le hS hh
  unfold cutLog
  exact measurable_const.max (measurable_const.min h3)

lemma measurable_modelTerm (hR : Density.Ring.Stmt) (hL : Density.LocalTerm.Stmt)
    (hMC : Model.Continuous.Stmt) {η Q : ℝ} {j : ℕ} (hη : 0 < η) (hF : 8 ≤ shellFactor η Q j)
    (hS : 0 < shellLength η Q j) (hh : 0 < shellTile η Q j) :
    Measurable fun q : Drift × Plane => modelTerm η Q j q.1 q.2 := by
  unfold modelTerm
  exact (measurable_cutLog hR hMC hη hS hh).sub (measurable_localTerm hL hη hF hh)

lemma modelTerm_shift (hL : Density.LocalTerm.Stmt) (hA : Gauge.Affine.Stmt) {η Q : ℝ} {j : ℕ}
    (hη : 0 ≤ η) (hS : 0 < shellLength η Q j) (b : Drift) (z a : Plane) :
    modelTerm η Q j (Drift.shift z b) a = modelTerm η Q j b (a + z) := by
  simp only [modelTerm, cutLog, shellLog_shift hA hη hS, hL.2.2.1]

/-- The proof for one shell, from a bound of the second moments. -/
lemma mean_core {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {η : ℝ} (H : Comparable η Q) (hη : 0 < η) (j : ℕ) {B Cp : ℝ} (hB : 0 ≤ B) (hCp : 0 ≤ Cp)
    (hR : Density.Ring.Stmt) (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt)
    (hMC : Model.Continuous.Stmt) (hA : Gauge.Affine.Stmt)
    (hper : ∀ (φ : Plane → ℝ) (M : ℝ), Measurable φ → (∀ a, |φ a| ≤ M) →
      (∀ (a : Plane) (z : Fin 2 → ℤ), φ (a + latticePoint z) = φ a) →
      |∫ a, shellWeight η Q j a * φ a| ≤ Cp * shellCoupling η Q j ^ 10 * M)
    (hK : ∀ a, ∫⁻ b : Drift, ENNReal.ofReal (modelTerm η Q j b a ^ 2) ∂μ ≤
        ENNReal.ofReal (B * (shellCoupling η Q j ^ 2)⁻¹)) :
    Measurable (fun b : Drift => shellModel η b Q j) ∧
      |∫ b : Drift, shellModel η b Q j ∂μ| ≤ Cp * √B * shellCoupling η Q j ^ 8 ∧
      ∫⁻ b : Drift, ENNReal.ofReal (shellModel η b Q j ^ 2) ∂μ ≤
        ENNReal.ofReal (4 * B * (shellCoupling η Q j ^ 2)⁻¹) := by
  have hg := H.coupling_pos j
  have hh := H.tile_pos j
  have hS := H.length_pos j
  have hGm := measurable_modelTerm hR hL hMC hη (H.factor_large j) hS hh
  obtain ⟨w1, w2, w3, -⟩ := H.weight hW j
  obtain ⟨m1, m2, m3, m4, m5⟩ := average_moments (G := modelTerm η Q j) w2 w1.measurable w3
    hGm (by positivity) hK
  have e : ∀ b : Drift, shellModel η b Q j = _ := congrFun (shellModel_eq η Q j)
  simp only [e]
  refine ⟨m1, ?_, m2.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩
  rw [m5]
  refine (hper _ _ m3 m4 fun a z => ?_).trans ?_
  · have h1 := integral_shift hμ z (F := fun b => modelTerm η Q j b a)
      (measurable_slice (G := modelTerm η Q j) hGm a)
    rw [← h1]
    simp only [modelTerm_shift hL hA hη.le hS]
  · rw [Real.sqrt_mul hB, Real.sqrt_inv, Real.sqrt_sq hg.le]
    calc _ = Cp * √B * shellCoupling η Q j ^ 9 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le
          (by linarith [H.coupling_small j]) (by norm_num)) (by positivity)

end DensShell

open DensShell in
/-- `u.s910.mean`, (9.17), §9.3. -/
theorem Density.ShellMean.proof_of (hC : Density.Coupling.Stmt) (hM : Density.CouplingLength.Stmt)
    (hR : Density.Ring.Stmt) (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt)
    (hT : Density.TileMoment.Stmt) (hN : Density.Neighbors.Stmt) (hMC : Model.Continuous.Stmt)
    (hA : Gauge.Affine.Stmt) : Density.ShellMean.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨γ, hγ, H⟩ := exists_comparable hC hM
  obtain ⟨C₀, P₀, -, hN⟩ := hN μ Q hμ
  obtain ⟨α₀, hα₀, hT⟩ := hT C₀
  obtain ⟨C₁, hT⟩ := hT 1
  obtain ⟨Cp, hCp, hper⟩ := exists_periodic hW
  obtain ⟨A, hA0, hA1⟩ : ∃ A : ℝ, 0 ≤ A ∧ C₁ ≤ A := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨max (4 * (2 + 8 * A)) (Cp * √(2 + 8 * A)), _, (((hN α₀ hα₀).and
    (UnderInduction.of_eventually (P₀ := 0) hQ (eventually_le hγ))).and
      (UnderInduction.of_small (P₀ := 0) one_pos)).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR1 ⟨⟨hN, hsm⟩, hη1⟩ j hj
  have H := H η Q hη hQ (hsm 1).2
  have hg := H.coupling_pos j
  rw [rpow_neg_five hg] at hj
  have hF := H.factor_large j
  have hNh : NeighborBound μ η C₀ α₀ (shellTile η Q j) := fun r h0 h1 => hN r h0
    (h1.trans ((H.tile_le j).trans ((H.radius_mono (Nat.le_succ j)).trans
      ((H.radius_le_top j).trans hj))))
  have hK : ∀ a, ∫⁻ b : Drift, ENNReal.ofReal (modelTerm η Q j b a ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * (shellCoupling η Q j)⁻¹ ^ 2 +
          2 * (4 * A * (shellCoupling η Q j ^ 2)⁻¹)) := fun a => by
    have h1 := hT μ Q hμ η _ _ a hη hη1 hF (H.one_le_tile j) hNh
    rw [mul_one] at h1
    refine sq_sub_moment (fun b => abs_cutLog_le hg b a) (by positivity)
      (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    have h3 := H.log_tile_le hC hη hQ j
    have h4 := Real.log_nonneg (H.one_le_tile j)
    calc _ ≤ A * (2 * (shellCoupling η Q j)⁻¹) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, inv_pow]; ring
  have e0 : 2 * (shellCoupling η Q j)⁻¹ ^ 2 + 2 * (4 * A * (shellCoupling η Q j ^ 2)⁻¹) =
      (2 + 8 * A) * (shellCoupling η Q j ^ 2)⁻¹ := by rw [inv_pow]; ring
  rw [e0] at hK
  obtain ⟨m1, m2, m3⟩ := mean_core hμ H hη j (by positivity) hCp hR hW hL hMC hA (hper η Q H j) hK
  refine ⟨m1, m2.trans ?_, m3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
    exact le_max_right _ _
  · rw [rpow_neg_two hg]
    gcongr
    exact le_max_left _ _

end PlanarDrift
