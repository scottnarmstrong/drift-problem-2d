module

public import PlanarDrift.Proofs.Model.KilledA.Kernel
public import PlanarDrift.Proofs.Model.KilledData.Bound

/-! Target `Killed.Data` (§1.2, §4.6, §8.3, §10.3): the Dirichlet problem in a bounded open
set with boundary values in `H¹(U)` and the right side `f + ∇·g`: existence, uniqueness, a bound
which is uniform in the drift, and continuity in the drift. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledData

open KilledAux DirichletAux Spaces

variable {U : Set Plane} {α β θ : ℝ} {b g p Dh : Plane → Plane} {f u h : Plane → ℝ}

theorem eLpNorm_drift_smul_le (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (α : ℝ)
    {κ : Measure Plane} (hu : MemLp u 2 κ) :
    eLpNorm (fun x => (α * u x) • b x) 2 κ ≤ ENNReal.ofReal |α| * eLpNorm u 2 κ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (memLp_smul_drift hb hb1 α hu).aestronglyMeasurable (.of_forall fun x => ?_) 2
  rw [norm_smul, norm_mul, Real.norm_eq_abs α]
  exact mul_le_of_le_one_right (by positivity) (hb1 x)

theorem eLpNorm_drift_inner_le (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (β : ℝ)
    {κ : Measure Plane} (hp : MemLp p 2 κ) :
    eLpNorm (fun x => β * ⟪b x, p x⟫) 2 κ ≤ ENNReal.ofReal |β| * eLpNorm p 2 κ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (memLp_inner_drift hb hb1 β hp).aestronglyMeasurable (.of_forall fun x => ?_) 2
  rw [norm_mul, Real.norm_eq_abs β]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))) (abs_nonneg _)

/-- The two parts of the right side of the equation of `u - h`. -/
@[expose] noncomputable def dataF (β θ : ℝ) (b : Plane → Plane) (f h : Plane → ℝ)
    (Dh : Plane → Plane) : Plane → ℝ := f - sourceR β θ b 0 h Dh

theorem memLp_dataF (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hh : IsH1 U h Dh) :
    MemLp (dataF β θ b f h Dh) 2 (volume.restrict U) :=
  hf.sub (memLp_sourceR hb hb1 MemLp.zero hh.memLp hh.gradMemLp)

theorem eLpNorm_dataF_le (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hθ : 0 ≤ θ)
    (hh : IsH1 U h Dh) {c : ℝ} (hβ : |β| ≤ c) (hc : θ ≤ c) :
    eLpNorm (dataF β θ b f h Dh) 2 (volume.restrict U) ≤
      eLpNorm f 2 (volume.restrict U) + ENNReal.ofReal c * h1Norm U h Dh := by
  have m1 := memLp_inner_drift hb hb1 β hh.gradMemLp
  have m2 := hh.memLp.const_mul θ
  have e : dataF β θ b f h Dh = f - ((fun x => β * ⟪b x, Dh x⟫) + fun x => θ * h x) := by
    funext x
    simp [dataF, sourceR]
  have n : eLpNorm (fun x => θ * h x) 2 (volume.restrict U) =
      ENNReal.ofReal θ * eLpNorm h 2 (volume.restrict U) := by
    have := eLpNorm_const_smul θ h 2 (volume.restrict U)
    rwa [Real.enorm_of_nonneg hθ] at this
  rw [e]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl
    ((eLpNorm_add_le one_le_two).trans ?_))
  rw [n, h1Norm, mul_add, add_comm]
  exact add_le_add (by gcongr) ((eLpNorm_drift_inner_le hb hb1 β hh.gradMemLp).trans (by gcongr))

theorem eLpNorm_fluxR_le (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hh : IsH1 U h Dh) {c : ℝ} (hα : |α| ≤ c) (hc : 1 ≤ c) :
    eLpNorm (fluxR α b g h Dh) 2 (volume.restrict U) ≤
      eLpNorm g 2 (volume.restrict U) + ENNReal.ofReal c * h1Norm U h Dh := by
  have m1 := memLp_smul_drift hb hb1 α hh.memLp
  have e : fluxR α b g h Dh = (Dh + fun x => (α * h x) • b x) + g := rfl
  rw [e, add_comm (eLpNorm g 2 _)]
  refine (eLpNorm_add_le one_le_two).trans
    (add_le_add ((eLpNorm_add_le one_le_two).trans ?_) le_rfl)
  rw [h1Norm, mul_add, add_comm]
  exact add_le_add ((eLpNorm_drift_smul_le hb hb1 α hh.memLp).trans (by gcongr))
    (le_mul_of_one_le_left zero_le (by simpa using hc))

/-- The problem for `u` is the problem for `u - h` in `H¹₀(U)`. -/
theorem isDataSol_iff (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) (hh : IsH1 U h Dh) :
    IsDataSol U α β θ b f g h Dh u p ↔ IsH10 U (u - h) (p - Dh) ∧
      Eqn U α β b (fun _ => θ) (dataF β θ b f h Dh) (fluxR α b g h Dh) (u - h) (p - Dh) := by
  have key : IsH10 U (u - h) (p - Dh) → IsH1 U u p → (Eqn U α β b (fun _ => θ) f g u p ↔
      Eqn U α β b (fun _ => θ) (dataF β θ b f h Dh) (fluxR α b g h Dh) (u - h) (p - Dh)) := by
    intro h0 h1
    rw [eqn_iff_res hb hb1 hf hg h1.memLp h1.gradMemLp,
      eqn_iff_res hb hb1 (memLp_dataF hb hb1 hf hh) (memLp_fluxR hb hb1 hg hh.memLp hh.gradMemLp)
        h0.memLp h0.gradMemLp]
    have e1 : fluxR α b g u p = fluxR α b (fluxR α b g h Dh) (u - h) (p - Dh) := by
      funext x
      simp only [fluxR, Pi.sub_apply, mul_sub, sub_smul]
      abel
    have e2 : sourceR β θ b f u p = sourceR β θ b (dataF β θ b f h Dh) (u - h) (p - Dh) := by
      funext x
      simp only [sourceR, dataF, Pi.sub_apply, Pi.zero_apply, inner_sub_right]
      ring
    rw [e1, e2]
  constructor
  · intro H
    exact ⟨H.boundary, (key H.boundary H.isH1).1 H.eqn⟩
  · rintro ⟨h0, h1⟩
    have h2 : IsH1 U u p := by simpa using h0.toIsH1.add hh
    exact ⟨h2, h0, (key h0 h2).2 h1⟩

/-- The equation of the difference of the solutions for two drifts. -/
theorem eqn_sub {b' p' : Plane → Plane} {u' : Plane → ℝ} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hb' : Measurable b') (hb1' : ∀ x, ‖b' x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h' : IsDataSol U α β θ b' f g h Dh u' p') (h0 : IsDataSol U α β θ b f g h Dh u p) :
    Eqn U α β b' (fun _ => θ) (fun x => β * ⟪b x - b' x, p x⟫)
      (fun x => (α * u x) • (b' x - b x)) (u' - u) (p' - p) := by
  have hu := h0.isH1
  have hu' := h'.isH1
  have mF : MemLp (fun x => β * ⟪b x - b' x, p x⟫) 2 (volume.restrict U) :=
    ((memLp_inner_drift hb hb1 β hu.gradMemLp).sub
      (memLp_inner_drift hb' hb1' β hu.gradMemLp)).ae_eq (.of_forall fun x => by
        simp only [Pi.sub_apply, inner_sub_left, mul_sub])
  have mG : MemLp (fun x => (α * u x) • (b' x - b x)) 2 (volume.restrict U) :=
    ((memLp_smul_drift hb' hb1' α hu.memLp).sub
      (memLp_smul_drift hb hb1 α hu.memLp)).ae_eq (.of_forall fun x => by
        simp only [Pi.sub_apply, smul_sub])
  rw [eqn_iff_res hb' hb1' mF mG (hu'.sub hu).memLp (hu'.sub hu).gradMemLp]
  have a := ((eqn_iff_res hb' hb1' hf hg hu'.memLp hu'.gradMemLp).1 h'.eqn).add
    ((eqn_iff_res hb hb1 hf hg hu.memLp hu.gradMemLp).1 h0.eqn).neg
    (memLp_fluxR hb' hb1' hg hu'.memLp hu'.gradMemLp)
    (memLp_sourceR hb' hb1' hf hu'.memLp hu'.gradMemLp)
    (memLp_fluxR hb hb1 hg hu.memLp hu.gradMemLp).neg
    (memLp_sourceR hb hb1 hf hu.memLp hu.gradMemLp).neg
  convert a using 1
  · funext x
    simp only [fluxR, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, mul_sub, sub_smul, smul_sub]
    abel
  · funext x
    simp only [sourceR, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, inner_sub_right, inner_sub_left]
    ring

/-- The right side of the equation of the difference tends to zero. -/
theorem tendsto_right {bs : ℕ → Plane → Plane} (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => bs n x) atTop (𝓝 (b x)))
    (hu : MemLp u 2 (volume.restrict U)) (hp : MemLp p 2 (volume.restrict U)) :
    Tendsto (fun n => eLpNorm (fun x => β * ⟪b x - bs n x, p x⟫) 2 (volume.restrict U) +
      eLpNorm (fun x => (α * u x) • (bs n x - b x)) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have h2 : ∀ n x, ‖bs n x - b x‖ ≤ 2 := fun n x =>
    (norm_sub_le _ _).trans (by linarith [(hbs n).2 x, hb1 x])
  rw [← add_zero (0 : ℝ≥0∞)]
  refine Tendsto.add ?_ ?_
  · refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun x => (2 * β) • p x) (fun n => ?_)
      (hp.const_smul (2 * β)) (fun n x => ?_) ?_
    · exact ((hb.sub (hbs n).1).aestronglyMeasurable.inner hp.aestronglyMeasurable).const_mul β
    · rw [norm_mul, norm_smul, norm_mul, Real.norm_ofNat, mul_comm 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (norm_nonneg _)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (h2 n x) (norm_nonneg _)
    · filter_upwards [hlim] with x hx
      have := (((tendsto_const_nhds (x := b x)).sub hx).inner
        (tendsto_const_nhds (x := p x))).const_mul β
      simpa using this
  · refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun x => (2 * α) * u x) (fun n => ?_)
      (hu.const_mul (2 * α)) (fun n x => ?_) ?_
    · exact (hu.aestronglyMeasurable.const_mul α).smul ((hbs n).1.sub hb).aestronglyMeasurable
    · rw [norm_smul, mul_assoc, norm_mul 2, Real.norm_ofNat, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (h2 n x) (norm_nonneg _)
    · filter_upwards [hlim] with x hx
      have := (hx.sub (tendsto_const_nhds (x := b x))).const_smul (α * u x)
      simpa using this

end KilledData

open KilledAux KilledData

theorem Killed.Data.proof_of (hK : Killed.Kernel.Stmt) : Killed.Data.Stmt := by
  intro U α β θ hU hUb hθ hαβ
  obtain ⟨C, hC, hex⟩ := exists_uniform hK hU hUb hθ hαβ
  refine ⟨?_, ?_⟩
  · set c : ℝ := 1 + |α| + |β| + θ with hc
    have c1 : 1 ≤ c := by linarith [abs_nonneg α, abs_nonneg β]
    have cα : |α| ≤ c := by linarith [abs_nonneg β]
    have cβ : |β| ≤ c := by linarith [abs_nonneg α]
    have cθ : θ ≤ c := by linarith [abs_nonneg α, abs_nonneg β]
    refine ⟨C * (2 * c) + 1, fun b hb hb1 f g h Dh hf hg hh => ?_⟩
    have mF := memLp_dataF (β := β) (θ := θ) hb hb1 hf hh
    have mG := memLp_fluxR (α := α) hb hb1 hg hh.memLp hh.gradMemLp
    obtain ⟨w, q, hw, hwe, hwb⟩ := hex b hb hb1 _ _ mF mG
    refine ⟨w + h, q + Dh, ?_, ?_, fun u' p' h' => ?_⟩
    · rw [isDataSol_iff hb hb1 hf hg hh, add_sub_cancel_right, add_sub_cancel_right]
      exact ⟨hw, hwe⟩
    · have n1 := eLpNorm_dataF_le (f := f) hb hb1 hθ hh cβ cθ
      have n2 := eLpNorm_fluxR_le (g := g) hb hb1 hh cα c1
      set F := eLpNorm f 2 (volume.restrict U)
      set G := eLpNorm g 2 (volume.restrict U)
      set N := h1Norm U h Dh with hN
      have k1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by simpa using c1
      have k2 : F + ENNReal.ofReal c * N ≤ ENNReal.ofReal c * (F + G + N) := by
        rw [mul_add]
        exact add_le_add (le_self_add.trans (le_mul_of_one_le_left zero_le k1)) le_rfl
      have k3 : G + ENNReal.ofReal c * N ≤ ENNReal.ofReal c * (F + G + N) := by
        rw [mul_add]
        exact add_le_add (le_add_self.trans (le_mul_of_one_le_left zero_le k1)) le_rfl
      calc _ ≤ (eLpNorm w 2 (volume.restrict U) + eLpNorm h 2 (volume.restrict U)) +
            (eLpNorm q 2 (volume.restrict U) + eLpNorm Dh 2 (volume.restrict U)) :=
          add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le one_le_two)
        _ = (eLpNorm w 2 (volume.restrict U) + eLpNorm q 2 (volume.restrict U)) + N := by
          rw [hN, h1Norm]
          abel
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal c * (F + G + N) +
            ENNReal.ofReal c * (F + G + N)) + (F + G + N) :=
          add_le_add (hwb.trans (mul_le_mul_right
            (add_le_add (n1.trans k2) (n2.trans k3)) _)) le_add_self
        _ = ENNReal.ofReal (C * (2 * c) + 1) * (F + G + N) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul hC,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          ring
    · obtain ⟨h1, h2⟩ := (isDataSol_iff hb hb1 hf hg hh).1 h'
      obtain ⟨h3, h4⟩ := unique hU hUb hθ hαβ hb hb1 mF mG h1 hw h2 hwe
      exact ⟨h3.mono fun x hx => sub_eq_iff_eq_add.1 hx,
        h4.mono fun x hx => sub_eq_iff_eq_add.1 hx⟩
  · intro bs b hbs hb hb1 hlim f g h Dh hf hg hh us ps u p hus hu
    have t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      (tendsto_right (α := α) (β := β) hbs hb hb1 hlim hu.isH1.memLp hu.isH1.gradMemLp)
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
      fun n => ?_
    have e := eqn_sub hb hb1 (hbs n).1 (hbs n).2 hf hg (hus n) hu
    have hu0 : IsH10 U (us n - u) (ps n - p) := by
      have := IsH10.sub (hus n).boundary hu.boundary
      refine this.congr_ae (.of_forall fun x => ?_) (.of_forall fun x => ?_) <;> simp
    have m := (hbs n).1.sub hb
    have mF : MemLp (fun x => β * ⟪b x - bs n x, p x⟫) 2 (volume.restrict U) :=
      ((memLp_inner_drift hb hb1 β hu.isH1.gradMemLp).sub
        (memLp_inner_drift (hbs n).1 (hbs n).2 β hu.isH1.gradMemLp)).ae_eq
          (.of_forall fun x => by simp only [Pi.sub_apply, inner_sub_left, mul_sub])
    have mG : MemLp (fun x => (α * u x) • (bs n x - b x)) 2 (volume.restrict U) :=
      ((memLp_smul_drift (hbs n).1 (hbs n).2 α hu.isH1.memLp).sub
        (memLp_smul_drift hb hb1 α hu.isH1.memLp)).ae_eq
          (.of_forall fun x => by simp only [Pi.sub_apply, smul_sub])
    obtain ⟨w, q, hw, hwe, hwb⟩ := hex (bs n) (hbs n).1 (hbs n).2 _ _ mF mG
    obtain ⟨e1, e2⟩ := unique hU hUb hθ hαβ (hbs n).1 (hbs n).2 mF mG hu0 hw e hwe
    refine le_trans (le_of_eq ?_) hwb
    exact congrArg₂ (· + ·) (eLpNorm_congr_ae e1) (eLpNorm_congr_ae e2)

theorem Killed.Data.proof : Killed.Data.Stmt := Killed.Data.proof_of Killed.Kernel.proof

end PlanarDrift
