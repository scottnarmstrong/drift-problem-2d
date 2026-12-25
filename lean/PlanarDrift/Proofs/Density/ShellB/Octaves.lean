module

public import PlanarDrift.Proofs.Density.ShellB.Term
public import PlanarDrift.Proofs.Density.ShellB.Top
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Density2
public import PlanarDrift.Proofs.Closing.Model1

/-! `u.s910.octaves`, (9.21), Step 4 of Proposition 9.7, §9.3: on the event `𝒢`
the variable `Y` is the sum `Z̄` of the octaves up to `C g^{1/2}`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift

namespace DensShellB

variable {η Q C CE K δ₀ : ℝ} {j : ℕ} {μ : Measure Drift} {b : Drift} {w : Plane → ℝ}

/-- `f_i(a) = log ∫ ŵ ψ_{s_i}(· - a)`, §9.3. -/
@[expose] noncomputable def avgLog (η Q : ℝ) (j : ℕ) (w : Plane → ℝ) (i : ℕ) (a : Plane) : ℝ :=
  Real.log (∫ x, ringDensity (shellOctave η Q j i) (x - a) * w x)

/-- The sum of the differences `f_i - f_{i+1}` is the sum of the octaves, §9.3. -/
lemma abs_telescope_le (hR : Density.Ring.Stmt) (H : Num η Q C j) (h : IsClose μ η Q K j b w)
    (hT : IsTypicalShell μ η Q CE δ₀ j b) {a : Plane} (ha : a ∈ zone η Q j) :
    |avgLog η Q j w 0 a - avgLog η Q j w (shellOctaves η Q j) a - octaveSum μ η Q j a b| ≤
      shellOctaves η Q j * (CE * shellCoupling η Q j ^ (13 / 25 : ℝ)) := by
  have hpos : ∀ i ≤ shellOctaves η Q j,
      0 < ∫ x, ringDensity (shellOctave η Q j i) (x - a) * w x := fun i hi => by
    have hs := zero_lt_one.trans_le (H.octave_ge i)
    have hsub := H.closedBall_subset (H.zone_le ha) hi
    exact (isAvg_ring hR hs a).pos hs.le (h.continuousOn.mono hsub) fun x hx =>
      h.mem.2 x (hsub hx)
  rw [← Finset.sum_range_sub' (fun i => avgLog η Q j w i a), octaveSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (CE * shellCoupling η Q j ^ (13 / 25 : ℝ)) fun i hi => ?_).trans_eq (by simp))
  have hi := Finset.mem_range.1 hi
  have h1 := (hT.octaves i hi a (H.zone_le ha)).2 w h.mem
  rwa [Real.log_div (hpos i hi.le).ne' (hpos (i + 1) hi).ne'] at h1

/-- `|Z̄| ≤ 2 m C g^{2/5}`, §9.3. -/
lemma abs_shellLinear_le (hW : Density.ShellWeight.Stmt) (H : Num η Q C j)
    (hT : IsTypicalShell μ η Q CE δ₀ j b) : |shellLinear μ η Q j b| ≤
      2 * (shellOctaves η Q j * (CE * shellCoupling η Q j ^ (2 / 5 : ℝ))) := by
  rw [shellLinear_eq]
  refine (isWeight_shell hW H).abs_integral_le fun a ha => ?_
  rw [octaveSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (CE * shellCoupling η Q j ^ (2 / 5 : ℝ)) fun i hi => ?_).trans_eq (by simp))
  exact (hT.octaves i (Finset.mem_range.1 hi) a (H.zone_le ha)).1

/-- The difference `Y - Z̄` for one realization, with `f_m` constant up to `E`. -/
lemma abs_model_sub_linear_le (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt)
    (hL : Density.LocalTerm.Stmt) (hW : Density.ShellWeight.Stmt) (hM : Model.Continuous.Stmt)
    (H : Num η Q C j) (hη : 0 < η) (hQ : 0 < Q) (h : IsClose μ η Q K j b w)
    (hT : IsTypicalShell μ η Q CE δ₀ j b) {E c : ℝ}
    (hE : ∀ a ∈ zone η Q j, |avgLog η Q j w (shellOctaves η Q j) a - c| ≤ E) :
    |shellModel η b Q j - shellLinear μ η Q j b| ≤
      2 * (K + shellOctaves η Q j * (CE * shellCoupling η Q j ^ (13 / 25 : ℝ)) + E) +
        shellCoupling η Q j ^ (1 / 2 : ℝ) := by
  have hν := isWeight_shell hW H
  have i1 := integrable_trunc hR hD hW H hη hQ b
  have i2 := h.integrable_local hL hW H hη
  have i3 : Integrable fun a => shellWeight η Q j a * octaveSum μ η Q j a b := by
    refine hν.integrable (F := fun a => octaveSum μ η Q j a b)
      (M := shellOctaves η Q j * (CE * shellCoupling η Q j ^ (2 / 5 : ℝ)))
      (Measurable.of_uncurry_left (f := fun (b : Drift) a => octaveSum μ η Q j a b) (x := b)
        (measurable_octaveSum hR hM μ H hη hQ))
      (fun _ _ => rfl) fun a ha => ?_
    rw [octaveSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (CE * shellCoupling η Q j ^ (2 / 5 : ℝ)) fun i hi => ?_).trans_eq (by simp))
    exact (hT.octaves i (Finset.mem_range.1 hi) a (H.zone_le ha)).1
  have h1 := hν.abs_integral_sub_le (c := c) (K := K + (shellOctaves η Q j : ℝ) *
      (CE * shellCoupling η Q j ^ (13 / 25 : ℝ)) + E) i1 i3 fun a ha => by
    have e1 := h.log_close a ha
    have e2 := abs_telescope_le hR H h hT ha
    have e3 := hE a ha
    rw [avgLog, shellOctave_zero] at e2
    rw [h.trunc_eq a ha]
    rw [abs_le] at e1 e2 e3
    exact abs_le.2 ⟨by linarith [e1.1, e2.1, e3.1], by linarith [e1.2, e2.2, e3.2]⟩
  have h2 := hT.mean
  have e : shellModel η b Q j = (∫ a, shellWeight η Q j a * trunc η b Q j a) -
      ∫ a, shellWeight η Q j a * localTerm η b (shellFactor η Q j) (shellTile η Q j) a := by
    rw [shellModel_eq, ← integral_sub i1 i2]; simp only [mul_sub]
  rw [e, shellLinear_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DensShellB

open DensShellB

/-- `u.s910.octaves`, (9.21), §9.3, §9.3. -/
theorem Density.ShellOctaves.proof_of (hG : Density.ShellLengths.Stmt)
    (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt)
    (hM : Model.Continuous.Stmt) (hP : Density.GoodScale.Stmt) (hH : Good.Harnack.Stmt) :
    Density.ShellOctaves.Stmt := by
  have hV := Density.SolutionRules.proof
  have hR := Density.Ring.proof
  have hD := Gauge.Density.proof
  have hS := Density.SmallAverage.proof
  obtain ⟨δ₀, hδ₀, A, hA, htop⟩ := exists_top hR hD hP hS hH
  obtain ⟨C, γ, hC, hγ, hN⟩ := exists_num hG
  refine ⟨δ₀, hδ₀, fun CE => ?_⟩
  obtain ⟨γ', hγ', hsm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((eventually_log_pow_mul_rpow_le CE 1 (a := 0) (b := -1) (by norm_num)).and
      (eventually_log_pow_mul_rpow_le (C * |CE|) 1 (a := 13 / 25) (b := 1 / 2) (by norm_num))).and
      (eventually_const_mul_rpow_le (2 * A) (a := 1) (ε := 1 / 2) one_pos (by norm_num)))
  have hγ' : 0 < γ' := hγ'
  refine ⟨2 * (|CE| + 1 + 4 * A) + 1 + 2 * C * |CE|, min γ (γ' / 2), by positivity, ?_⟩
  intro μ η Q j b hη hQ hγ1 hT
  have H := hN η Q hη hQ (hγ1.trans (min_le_left _ _)) j
  have h1 : shellCoupling η Q j < γ' := by
    have := (coupling_le_one' hη hQ (shellRadius η Q j)).trans (hγ1.trans (min_le_right _ _))
    exact lt_of_le_of_lt this (by linarith)
  obtain ⟨⟨s1, s2⟩, s3⟩ := hsm ⟨H.pos, h1⟩
  obtain ⟨u, hu⟩ := exists_isClose hR hD hV hL H hη hQ (by simpa [Real.rpow_neg_one] using s1) hT
  rw [Real.rpow_one] at s3
  rw [pow_one] at s2
  obtain ⟨g, hg⟩ : ∃ g, g = shellCoupling η Q j := ⟨_, rfl⟩
  have hgp : 0 < g := hg ▸ H.pos
  have hg1 : g ≤ 1 := hg ▸ H.small.trans (by norm_num)
  have hL0 : 0 ≤ Real.log g⁻¹ := hg ▸ zero_le_one.trans H.log_ge
  have hm := H.octaves
  -- the last octave
  have hr' := H.radius_ge.trans H.radius_le
  have hs := H.octave_ge (shellOctaves η Q j)
  have hfour : 4 * shellOctave η Q j (shellOctaves η Q j) ≤ shellOuter η Q j := by
    linarith [H.top_le]
  have hu4 : u ∈ posSols η b (ball 0 (4 * shellOctave η Q j (shellOctaves η Q j))) :=
    (hV η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _
      (ball_subset_ball hfour) isOpen_ball u hu.mem
  have h0 : 0 < ∫ x, ringDensity (shellOctave η Q j (shellOctaves η Q j)) (x - 0) * u x := by
    have hsub := H.closedBall_subset (a := 0) (by rw [norm_zero]; linarith) le_rfl
    exact (isAvg_ring hR (by linarith) 0).pos (by linarith) (hu.continuousOn.mono hsub)
      fun x hx => hu.mem.2 x (hsub hx)
  have hE : ∀ a ∈ zone η Q j, |avgLog η Q j u (shellOctaves η Q j) a -
      avgLog η Q j u (shellOctaves η Q j) 0| ≤ 4 * A * g := fun a ha => by
    have e1 : ‖a‖ / shellOctave η Q j (shellOctaves η Q j) ≤ 2 * g := by
      rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_left H.top_ge hgp.le
      rw [← hg, ← mul_assoc, mul_inv_cancel₀ hgp.ne', one_mul] at h3
      linarith [ha.2]
    have e2 : ‖a‖ ≤ shellOctave η Q j (shellOctaves η Q j) := by
      have h4 : g ≤ 1 / 2 := hg ▸ H.small.trans (by norm_num)
      have := e1.trans (by linarith : 2 * g ≤ 1)
      rwa [div_le_one (by linarith)] at this
    have h5 := htop η _ _ b u hT.good hu4 a e2
    have h6 := abs_log_sub_log_le (ε := A * (2 * g)) h0
      (h5.trans (by gcongr)) (by rw [hg]; linarith)
    exact h6.trans_eq (by ring)
  have key := abs_model_sub_linear_le hR hD hL hW hM H hη hQ hu hT hE
  have key2 := abs_shellLinear_le hW H hT
  rw [← hg] at key key2 hm s2 ⊢
  have b1 : shellOctaves η Q j * (CE * g ^ (13 / 25 : ℝ)) ≤ g ^ (1 / 2 : ℝ) := by
    calc _ ≤ C * Real.log g⁻¹ * (|CE| * g ^ (13 / 25 : ℝ)) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
            (by positivity)).trans (by gcongr)
      _ = C * |CE| * Real.log g⁻¹ * g ^ (13 / 25 : ℝ) := by ring
      _ ≤ _ := s2
  have b2 : g ≤ g ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one g]
    exact Real.rpow_le_rpow_of_exponent_ge hgp hg1 (by norm_num)
  have hsq : 0 < g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hgp _
  constructor
  · refine key.trans ?_
    have b3 : CE * g ≤ |CE| * g ^ (1 / 2 : ℝ) :=
      mul_le_mul (le_abs_self _) b2 hgp.le (abs_nonneg _)
    have b4 : 4 * A * g ≤ 4 * A * g ^ (1 / 2 : ℝ) := by gcongr
    have b5 : 0 ≤ 2 * C * |CE| * g ^ (1 / 2 : ℝ) := by positivity
    linarith
  · refine key2.trans ?_
    have b6 : 0 < g ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hgp _
    calc _ ≤ 2 * (C * Real.log g⁻¹ * (|CE| * g ^ (2 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_abs_self _) b6.le) (by positivity)).trans (by gcongr)) two_pos.le
      _ = 2 * C * |CE| * g ^ (2 / 5 : ℝ) * Real.log g⁻¹ := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ |CE| := abs_nonneg _
          linarith

end PlanarDrift
