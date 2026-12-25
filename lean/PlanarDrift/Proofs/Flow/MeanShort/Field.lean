module

public import PlanarDrift.Proofs.Flow.MeanShort.Moment

/-! The bounds of the second and third derivatives of the kernel of the free bond, at one length and
for the difference between `K` and `K'` (`docs/mean-resolvent.md`, second part, "Kernel"). -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient

namespace PlanarDrift.FlowMeanShort

open FlowBonds

/-- The potential of the field `(c+d) ∇Y_θ - d ∇Y_θ'`. -/
private noncomputable def pot (c d θ θ' : ℝ) (z : Plane) : ℝ :=
  c • yukawa θ z + d • (yukawa θ z - yukawa θ' z)

section pot

variable {c d θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') {z : Plane} (hz : z ≠ 0)
include hθ hθ' hz

private theorem contDiffAt_yuk : ContDiffAt ℝ 3 (yukawa θ) z ∧
    ContDiffAt ℝ 3 (fun z => yukawa θ z - yukawa θ' z) z ∧ ContDiffAt ℝ 3 (pot c d θ θ') z := by
  have h1 : ContDiffAt ℝ 3 (yukawa θ) z := ((Kernels.contDiffOn_yukawa hθ).contDiffAt
    (Kernels.isOpen_compl_zero.mem_nhds hz)).of_le (by norm_cast)
  have h2 : ContDiffAt ℝ 3 (yukawa θ') z := ((Kernels.contDiffOn_yukawa hθ').contDiffAt
    (Kernels.isOpen_compl_zero.mem_nhds hz)).of_le (by norm_cast)
  exact ⟨h1, h1.sub h2, (h1.const_smul c).add ((h1.sub h2).const_smul d)⟩

private theorem pot_le {n : ℕ} (hn : n ≤ 3) : ‖iteratedFDeriv ℝ n (pot c d θ θ') z‖ ≤
    |c| * ‖iteratedFDeriv ℝ n (yukawa θ) z‖ +
      |d| * ‖iteratedFDeriv ℝ n (fun z => yukawa θ z - yukawa θ' z) z‖ := by
  obtain ⟨h1, h2, -⟩ := contDiffAt_yuk (c := c) (d := d) hθ hθ' hz
  have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
  have h1 := h1.of_le hn'
  have h2 := h2.of_le hn'
  have e : pot c d θ θ' = (c • yukawa θ) + d • (fun z => yukawa θ z - yukawa θ' z) := rfl
  have h1' : ContDiffAt ℝ n (c • yukawa θ) z := h1.const_smul c
  have h2' : ContDiffAt ℝ n (d • fun z => yukawa θ z - yukawa θ' z) z := h2.const_smul d
  rw [e, iteratedFDeriv_add_apply h1' h2',
    iteratedFDeriv_const_smul_apply h1, iteratedFDeriv_const_smul_apply h2]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem grad_pot :
    (fun z => (c + d) • ∇ (yukawa θ) z + (-d) • ∇ (yukawa θ') z) =ᶠ[𝓝 z] ∇ (pot c d θ θ') := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have h1 := (Kernels.differentiableAt_yukawa hθ hw).hasFDerivAt
  have h2 := (Kernels.differentiableAt_yukawa hθ' hw).hasFDerivAt
  have h3 : fderiv ℝ (pot c d θ θ') w = _ := ((h1.const_smul c).add
    ((h1.sub h2).const_smul d)).fderiv
  rw [gradient, gradient, gradient, h3, map_add, map_smul, map_smul, map_sub]
  module

private theorem field_deriv :
    DifferentiableAt ℝ (fun z => (c + d) • ∇ (yukawa θ) z + (-d) • ∇ (yukawa θ') z) z ∧
    DifferentiableAt ℝ
      (fderiv ℝ fun z => (c + d) • ∇ (yukawa θ) z + (-d) • ∇ (yukawa θ') z) z ∧
    ‖fderiv ℝ (fun z => (c + d) • ∇ (yukawa θ) z + (-d) • ∇ (yukawa θ') z) z‖ =
      ‖iteratedFDeriv ℝ 2 (pot c d θ θ') z‖ ∧
    ‖fderiv ℝ (fderiv ℝ fun z => (c + d) • ∇ (yukawa θ) z + (-d) • ∇ (yukawa θ') z) z‖ =
      ‖iteratedFDeriv ℝ 3 (pot c d θ θ') z‖ := by
  have e := grad_pot (c := c) (d := d) hθ hθ' hz
  have h := (contDiffAt_yuk (c := c) (d := d) hθ hθ' hz).2.2
  have hg : ContDiffAt ℝ 2 (∇ (pot c d θ θ')) z :=
    (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (h.fderiv_right (by norm_num))
  have hg' := hg.congr_of_eventuallyEq e
  have e' : ‖iteratedFDeriv ℝ 2 (∇ (pot c d θ θ')) z‖ = ‖iteratedFDeriv ℝ 3 (pot c d θ θ') z‖ := by
    have h1 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ (pot c d θ θ')) z‖ =
      ‖iteratedFDeriv ℝ 3 (pot c d θ θ') z‖ := norm_iteratedFDeriv_fderiv
    rw [← h1]
    exact (InnerProductSpace.toDual ℝ Plane).symm.norm_iteratedFDeriv_comp_left
      (fderiv ℝ (pot c d θ θ')) z 2
  refine ⟨hg'.differentiableAt (by norm_num),
    (hg'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num), ?_, ?_⟩
  · rw [e.fderiv_eq, Kernels.norm_fderiv_gradient]
  · rw [e.fderiv.fderiv_eq, ← e', ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

end pot

private theorem far_point {ℓ : ℕ} {a : Plane} (hℓ : 3 ≤ ℓ) (ha : 4 * (ℓ : ℝ) < ‖a‖) {w : Plane}
    (hw : w ∈ Metric.closedBall a (3 * ℓ)) :
    w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ ‖w‖⁻¹ ≤ 8 * (1 + ‖a‖)⁻¹ := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h1 := norm_sub_norm_le a w
  rw [norm_sub_rev] at h1
  have h2 : 1 ≤ ‖w‖ := by linarith
  refine ⟨norm_pos_iff.1 (by linarith), h2, ?_⟩
  rw [inv_le_comm₀ (by linarith) (by positivity), mul_inv, inv_inv]
  linarith

/-- The two instances of the bounds of the field. -/
theorem exists_fieldBound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' e e' : ℝ) (ℓ : ℕ) (a : Plane),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ → 4 * (ℓ : ℝ) < ‖a‖ → 0 ≤ e → e ≤ 2 →
    |e' - e| ≤ 2 * (K ^ 2)⁻¹ →
    FieldBound (mass σ K) (mass σ K) e 0 (C * ((1 + ‖a‖)⁻¹) ^ 2) (C * ((1 + ‖a‖)⁻¹) ^ 3) ℓ a ∧
    FieldBound (mass σ K') (mass σ K) e' (-e) (C * (1 + Real.log K') * (K ^ 2)⁻¹)
      (C * (1 + Real.log K') * (K ^ 2)⁻¹ * (1 + ‖a‖)⁻¹) ℓ a := by
  obtain ⟨-, -, h3⟩ := Bg.YukawaDeriv.proof
  obtain ⟨C₂, h2⟩ := h3 2 (by norm_num)
  obtain ⟨C₃, h3⟩ := h3 3 (by norm_num)
  obtain ⟨-, -, -, D, hD⟩ := Bg.YukawaMass.proof
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg C₃
  have aD := abs_nonneg D
  have hp : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t / 2)) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (by linarith)
  -- the derivatives of the kernel far from zero
  have single : ∀ (σ K : ℝ) (w : Plane), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → w ≠ 0 →
      ‖iteratedFDeriv ℝ 2 (yukawa (mass σ K)) w‖ ≤ |C₂| * (‖w‖⁻¹) ^ 2 ∧
      ‖iteratedFDeriv ℝ 3 (yukawa (mass σ K)) w‖ ≤ |C₃| * (‖w‖⁻¹) ^ 3 := fun σ K w hσ hK hw => by
    have key : ∀ (n : ℕ) (C : ℝ), C / ‖w‖ ^ n * Real.exp (-(√(mass σ K) * ‖w‖ / 2)) ≤
        |C| * (‖w‖⁻¹) ^ n := fun n C => by
      rw [inv_pow, ← div_eq_mul_inv]
      calc _ ≤ |C| / ‖w‖ ^ n * 1 := by
            gcongr
            · exact le_abs_self C
            · exact hp _ (by positivity)
        _ = _ := mul_one _
    exact ⟨(h2 _ w (mass_pos hσ hK) hw).trans (key 2 C₂),
      (h3 _ w (mass_pos hσ hK) hw).trans (key 3 C₃)⟩
  have diff : ∀ (σ K K' : ℝ) (w : Plane), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 1 ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ 2 (fun z => yukawa (mass σ K') z - yukawa (mass σ K) z) w‖ ≤
        6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (fun z => yukawa (mass σ K') z - yukawa (mass σ K) z) w‖ ≤
        6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹ * ‖w‖⁻¹ := fun σ K K' w hσ hK hKK hw => by
    have hK' := hK.trans hKK
    have hw0 : 0 < ‖w‖ := by linarith
    have hl := Real.log_nonneg hK'
    obtain ⟨m1, m2⟩ := mass_le hσ hK hKK
    have m3 : 0 ≤ mass σ K - mass σ K' := by linarith
    have h5 := posLog_le hσ hK' hw0
    have h6 : 0 ≤ Real.posLog (√(mass σ K') * ‖w‖)⁻¹ := Real.posLog_nonneg
    have h7 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
    have key : ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
        ‖iteratedFDeriv ℝ n (fun z => yukawa (mass σ K') z - yukawa (mass σ K) z) w‖ ≤
          6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹ * (‖w‖ ^ 2 / ‖w‖ ^ n) := fun n n1 n3 => by
      refine (hD _ _ w n (mass_pos hσ hK') m1 (norm_pos_iff.1 hw0) n1 n3).trans ?_
      calc _ ≤ |D| * (2 * (K ^ 2)⁻¹) * ‖w‖ ^ 2 / ‖w‖ ^ n * (3 * (1 + Real.log K')) * 1 := by
            gcongr
            · exact le_abs_self D
            · linarith
            · exact hp _ (by positivity)
        _ = _ := by ring
    refine ⟨(key 2 (by norm_num) (by norm_num)).trans_eq ?_,
      (key 3 (by norm_num) (by norm_num)).trans_eq ?_⟩
    · field_simp
    · field_simp
  refine ⟨1 + 1024 * (|C₂| + |C₃|) + 1024 * |D| + 1024 * (|C₂| + |C₃|), by linarith,
    fun σ K K' e e' ℓ a hσ hK hKK hℓ ha he he2 hee => ?_⟩
  have hK' := hK.trans hKK
  have hl := Real.log_nonneg hK'
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hm := mass_pos hσ hK
  have hm' := mass_pos hσ hK'
  set s := (1 + ‖a‖)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have ae : |e| ≤ 2 := by rwa [abs_of_nonneg he]
  have q1 : ∀ w ∈ Metric.closedBall a (3 * (ℓ : ℝ)), _ := fun w hw =>
    field_deriv (c := e) (d := 0) hm hm (far_point hℓ ha hw).1
  have q2 : ∀ w ∈ Metric.closedBall a (3 * (ℓ : ℝ)), _ := fun w hw =>
    field_deriv (c := e' - e) (d := e) hm' hm (far_point hℓ ha hw).1
  simp only [add_zero, neg_zero] at q1
  simp only [sub_add_cancel] at q2
  constructor
  · refine ⟨hm, hm, hℓ, ha, fun w hw => (q1 w hw).1, fun w hw => (q1 w hw).2.1, fun w hw => ?_,
      fun w hw => ?_⟩
    · obtain ⟨w0, w1, w2⟩ := far_point hℓ ha hw
      rw [(q1 w hw).2.2.1]
      refine (pot_le hm hm w0 (by norm_num)).trans ?_
      rw [abs_zero, zero_mul, add_zero]
      calc _ ≤ 2 * (|C₂| * (8 * s) ^ 2) :=
            mul_le_mul ae ((single σ K w hσ hK w0).1.trans (by gcongr)) (norm_nonneg _) two_pos.le
        _ = 128 * |C₂| * s ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · obtain ⟨w0, w1, w2⟩ := far_point hℓ ha hw
      rw [(q1 w hw).2.2.2]
      refine (pot_le hm hm w0 (by norm_num)).trans ?_
      rw [abs_zero, zero_mul, add_zero]
      calc _ ≤ 2 * (|C₃| * (8 * s) ^ 3) :=
            mul_le_mul ae ((single σ K w hσ hK w0).2.trans (by gcongr)) (norm_nonneg _) two_pos.le
        _ = 1024 * |C₃| * s ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · set P := (1 + Real.log K') * (K ^ 2)⁻¹ with hP
    have hP0 : 0 ≤ P := by positivity
    have hP1 : (K ^ 2)⁻¹ ≤ P := le_mul_of_one_le_left hk (by linarith)
    refine ⟨hm', hm, hℓ, ha, fun w hw => (q2 w hw).1, fun w hw => (q2 w hw).2.1, fun w hw => ?_,
      fun w hw => ?_⟩
    · obtain ⟨w0, w1, w2⟩ := far_point hℓ ha hw
      have w3 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w1
      rw [(q2 w hw).2.2.1]
      refine (pot_le hm' hm w0 (by norm_num)).trans ?_
      calc _ ≤ 2 * (K ^ 2)⁻¹ * (|C₂| * 1 ^ 2) + 2 * (6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹) :=
            add_le_add (mul_le_mul hee ((single σ K' w hσ hK' w0).1.trans (by gcongr))
              (norm_nonneg _) (by positivity))
              (mul_le_mul ae (diff σ K K' w hσ hK hKK w1).1 (norm_nonneg _) two_pos.le)
        _ ≤ 2 * P * (|C₂| * 1 ^ 2) + 2 * (6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹) := by gcongr
        _ = (2 * |C₂| + 12 * |D|) * P := by rw [hP]; ring
        _ ≤ (1 + 1024 * (|C₂| + |C₃|) + 1024 * |D| + 1024 * (|C₂| + |C₃|)) * P :=
          mul_le_mul_of_nonneg_right (by linarith) hP0
        _ = _ := by rw [hP]; ring
    · obtain ⟨w0, w1, w2⟩ := far_point hℓ ha hw
      have w3 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w1
      have wi : 0 ≤ ‖w‖⁻¹ := by positivity
      rw [(q2 w hw).2.2.2]
      refine (pot_le hm' hm w0 (by norm_num)).trans ?_
      have w4 : (‖w‖⁻¹) ^ 3 ≤ 8 * s := by
        calc _ = ‖w‖⁻¹ * (‖w‖⁻¹ * ‖w‖⁻¹) := by ring
          _ ≤ ‖w‖⁻¹ * (1 * 1) := by gcongr
          _ ≤ _ := by linarith
      calc _ ≤ 2 * (K ^ 2)⁻¹ * (|C₃| * (8 * s)) +
            2 * (6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹ * (8 * s)) :=
            add_le_add (mul_le_mul hee ((single σ K' w hσ hK' w0).2.trans (by gcongr))
              (norm_nonneg _) (by positivity))
              (mul_le_mul ae ((diff σ K K' w hσ hK hKK w1).2.trans (by gcongr))
                (norm_nonneg _) two_pos.le)
        _ ≤ 2 * P * (|C₃| * (8 * s)) +
            2 * (6 * |D| * (1 + Real.log K') * (K ^ 2)⁻¹ * (8 * s)) := by gcongr
        _ = (16 * |C₃| + 96 * |D|) * P * s := by rw [hP]; ring
        _ ≤ (1 + 1024 * (|C₂| + |C₃|) + 1024 * |D| + 1024 * (|C₂| + |C₃|)) * P * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0) hs0
        _ = _ := by rw [hP]; ring

end PlanarDrift.FlowMeanShort
