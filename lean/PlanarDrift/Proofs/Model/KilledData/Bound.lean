module

public import PlanarDrift.Proofs.Model.KilledA.Solves

/-! Tools for the target `Killed.Data` (§1.2, §4.6, §8.3, §10.3): the problem in `H¹₀(U)`
with the right side `f + ∇·g`, with a bound which is uniform in the drift. One solves with a large
mass and corrects by `Killed.Solves` or `Killed.Adjoint`; the bound is that of `Killed.Kernel`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledData

open KilledAux DirichletAux Spaces

variable {U : Set Plane} {α β θ : ℝ} {b g p : Plane → Plane} {f u : Plane → ℝ}

/-- `∇·R = S` in `U`, in the weak sense. -/
@[expose] def Res (U : Set Plane) (R : Plane → Plane) (S : Plane → ℝ) : Prop :=
  ∀ φ, IsTest U φ → ∫ x in U, (⟪R x, ∇ φ x⟫ + S x * φ x) = 0

theorem Res.integrable {R : Plane → Plane} {S : Plane → ℝ} (hR : MemLp R 2 (volume.restrict U))
    (hS : MemLp S 2 (volume.restrict U)) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    Integrable (fun x => ⟪R x, ∇ φ x⟫ + S x * φ x) (volume.restrict U) :=
  (integrable_inner hR (hφ.memLp_gradient 2 _)).add (hS.integrable_mul (hφ.memLp 2 _))

theorem Res.add {R R' : Plane → Plane} {S S' : Plane → ℝ} (h : Res U R S) (h' : Res U R' S')
    (hR : MemLp R 2 (volume.restrict U)) (hS : MemLp S 2 (volume.restrict U))
    (hR' : MemLp R' 2 (volume.restrict U)) (hS' : MemLp S' 2 (volume.restrict U)) :
    Res U (R + R') (S + S') := by
  intro φ hφ
  have e := integral_add (Res.integrable hR hS hφ) (Res.integrable hR' hS' hφ)
  rw [h φ hφ, h' φ hφ, add_zero] at e
  rw [← e]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, inner_add_left]
  ring

theorem Res.neg {R : Plane → Plane} {S : Plane → ℝ} (h : Res U R S) : Res U (-R) (-S) := by
  intro φ hφ
  rw [← neg_eq_zero, ← integral_neg, ← h φ hφ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.neg_apply, inner_neg_left]
  ring

/-- The flux of the equation, with the right side. -/
@[expose] noncomputable def fluxR (α : ℝ) (b g : Plane → Plane) (u : Plane → ℝ)
    (p : Plane → Plane) (x : Plane) : Plane := p x + (α * u x) • b x + g x

/-- The terms of order zero of the equation, with the right side. -/
@[expose] noncomputable def sourceR (β θ : ℝ) (b : Plane → Plane) (f u : Plane → ℝ)
    (p : Plane → Plane) (x : Plane) : ℝ := β * ⟪b x, p x⟫ + θ * u x - f x

theorem memLp_fluxR (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hg : MemLp g 2 (volume.restrict U)) (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U)) : MemLp (fluxR α b g u p) 2 (volume.restrict U) :=
  (hp.add (memLp_smul_drift hb hb1 α hu)).add hg

theorem memLp_sourceR (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U)) : MemLp (sourceR β θ b f u p) 2 (volume.restrict U) :=
  ((memLp_inner_drift hb hb1 β hp).add (hu.const_mul θ)).sub hf

theorem eqn_iff_res (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hu : MemLp u 2 (volume.restrict U)) (hp : MemLp p 2 (volume.restrict U)) :
    Eqn U α β b (fun _ => θ) f g u p ↔ Res U (fluxR α b g u p) (sourceR β θ b f u p) := by
  refine forall₂_congr fun φ hφ => ?_
  have i1 := integrable_eqn (α := α) (β := β) (μ := fun _ => θ) hu hp hb hb1 measurable_const
    (M := |θ|) (fun _ => le_rfl) hφ
  have i2 : Integrable (fun x => f x * φ x - ⟪g x, ∇ φ x⟫) (volume.restrict U) :=
    (hf.integrable_mul (hφ.memLp 2 _)).sub (integrable_inner hg (hφ.memLp_gradient 2 _))
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.congr (integral_congr_ae (.of_forall fun x => ?_)) rfl
  simp only [fluxR, sourceR, inner_add_left]
  ring

theorem toReal_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : Plane → E}
    {κ : Measure Plane} (hv : MemLp v 2 κ) : (eLpNorm v 2 κ).toReal ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂κ := by
  rw [← norm_toLp_sq hv, Lp.norm_toLp]

/-- The bound for a large mass. -/
theorem bound_large {H Λ : ℝ} (h : Eqn U α β b (fun _ => Λ) f g u p) (hu : IsH10 U u p)
    (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hΛ : 1 ≤ Λ) (hH : 16 * H ^ 2 ≤ Λ)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    eLpNorm u 2 (volume.restrict U) ≤
      2 * (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U)) ∧
    eLpNorm p 2 (volume.restrict U) ≤
      2 * (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U)) := by
  have e := h.bound hu hαβ hα hβ hb hb1 (by linarith) hH hf hg
  have a1 := toReal_sq hu.memLp
  have a2 := toReal_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at a1 a2
  rw [← toReal_sq hu.gradMemLp, ← toReal_sq hg, ← a1, ← a2] at e
  have hfin : 2 * (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U)) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
  have hR : (2 * (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U))).toReal =
      2 * ((eLpNorm f 2 (volume.restrict U)).toReal +
        (eLpNorm g 2 (volume.restrict U)).toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
    simp
  rw [← ENNReal.toReal_le_toReal hu.memLp.eLpNorm_ne_top hfin,
    ← ENNReal.toReal_le_toReal hu.gradMemLp.eLpNorm_ne_top hfin, hR]
  set F := (eLpNorm f 2 (volume.restrict U)).toReal
  set G := (eLpNorm g 2 (volume.restrict U)).toReal
  set X := (eLpNorm u 2 (volume.restrict U)).toReal
  set Y := (eLpNorm p 2 (volume.restrict U)).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have h1 : Λ⁻¹ * F ^ 2 ≤ F ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hΛ)
  have h2 : X ^ 2 ≤ Λ * X ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hΛ
  have h3 := mul_nonneg hF hG
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 <;>
    nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg F]

/-- The correction: right sides in `L²(U)`. -/
theorem exists_l2 (hK : Killed.Kernel.Stmt) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hθ : 0 ≤ θ) (hαβ : α = 0 ∨ β = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Plane → Plane, Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
      ∃ w q, IsH10 U w q ∧ Eqn U α β b (fun _ => θ) f 0 w q ∧
        eLpNorm w 2 (volume.restrict U) + eLpNorm q 2 (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U) := by
  obtain ⟨D, hD, hUD⟩ := hUb.subset_ball_lt 0 0
  obtain ⟨C, hC⟩ := hK ((|α| + |β|) * D)
  set m : ℝ≥0∞ := (volume.restrict U) univ ^ (2 : ℝ≥0∞).toReal⁻¹ with hm
  have hmt : m ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by simp) ?_
    rw [Measure.restrict_apply_univ]
    exact hUb.measure_lt_top.ne
  refine ⟨((m + 1) * ENNReal.ofReal (C * D)).toReal, ENNReal.toReal_nonneg,
    fun b hb hb1 f hf => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp [hmt]) ENNReal.ofReal_ne_top)]
  have fin : ∀ {w : Plane → ℝ} {q : Plane → Plane}, IsH10 U w q →
      (∀ x, ENNReal.ofReal |w x| ≤ ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U)) →
      eLpNorm q 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U) →
      eLpNorm w 2 (volume.restrict U) + eLpNorm q 2 (volume.restrict U) ≤
        (m + 1) * ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U) := by
    intro w q h0 h1 h2
    have h3 : eLpNorm w 2 (volume.restrict U) ≤
        m * (ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U)) := by
      refine (eLpNorm_le_of_ae_enorm_bound h0.memLp.aestronglyMeasurable
        (.of_forall fun x => ?_)).trans_eq (by rw [smul_eq_mul, mul_comm])
      rw [Real.enorm_eq_ofReal_abs]
      exact h1 x
    rw [mul_assoc, add_mul, one_mul]
    exact add_le_add h3 h2
  rcases hαβ with rfl | rfl
  · obtain ⟨-, -, -, h⟩ := hC U 0 D β θ b hU hUD hD (by simp) hθ hb hb1
    obtain ⟨-, -, -, q, hq, he, -⟩ :=
      Killed.Solves.proof U β θ b hU (.inr ⟨hθ, hUb⟩) hb hb1 f hf
    obtain ⟨h1, h2⟩ := h f hf _ (.inl rfl)
    exact ⟨_, q, hq, weakDriftSol_iff.1 he, fin hq h1 (h2 q hq)⟩
  · obtain ⟨-, -, -, h⟩ := hC U 0 D α θ b hU hUD hD (by simp) hθ hb hb1
    obtain ⟨-, -, -, q, hq, he, -⟩ :=
      Killed.Adjoint.proof U α θ b hU (.inr ⟨hθ, hUb⟩) hb hb1 f hf
    obtain ⟨h1, h2⟩ := h f hf _ (.inr rfl)
    exact ⟨_, q, hq, weakAdjointSol_iff.1 he, fin hq h1 (h2 q hq)⟩

/-- Uniqueness in `H¹₀(U)`. -/
theorem ae_eq_zero (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hθ : 0 ≤ θ)
    (hαβ : α = 0 ∨ β = 0) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hu : IsH10 U u p)
    (h : Eqn U α β b (fun _ => θ) 0 0 u p) :
    u =ᵐ[volume.restrict U] 0 ∧ p =ᵐ[volume.restrict U] 0 := by
  have h0 : u =ᵐ[volume.restrict U] 0 := by
    have hz : Eqn U α β b (fun _ => θ) 0 0 0 0 := fun φ _ => by simp
    rcases hαβ with rfl | rfl
    · obtain ⟨-, -, -, q, -, -, hun⟩ :=
        Killed.Solves.proof U β θ b hU (.inr ⟨hθ, hUb⟩) hb hb1 0 MemLp.zero
      exact (hun _ _ hu (weakDriftSol_iff.2 h)).trans
        (hun _ _ IsH10.zero (weakDriftSol_iff.2 hz)).symm
    · obtain ⟨-, -, -, q, -, -, hun⟩ :=
        Killed.Adjoint.proof U α θ b hU (.inr ⟨hθ, hUb⟩) hb hb1 0 MemLp.zero
      exact (hun _ _ hu (weakAdjointSol_iff.2 h)).trans
        (hun _ _ IsH10.zero (weakAdjointSol_iff.2 hz)).symm
  exact ⟨h0, (hu.toIsH1.congr_ae h0 .rfl).grad_unique hU IsH1.zero⟩

/-- Two solutions in `H¹₀(U)` agree. -/
theorem unique {u' : Plane → ℝ} {p' : Plane → Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hθ : 0 ≤ θ)
    (hαβ : α = 0 ∨ β = 0) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hu : IsH10 U u p) (hu' : IsH10 U u' p') (h : Eqn U α β b (fun _ => θ) f g u p)
    (h' : Eqn U α β b (fun _ => θ) f g u' p') :
    u =ᵐ[volume.restrict U] u' ∧ p =ᵐ[volume.restrict U] p' := by
  have e := h.sub h' hu.toIsH1 hu'.toIsH1 hb hb1 measurable_const (M := |θ|) (fun _ => le_rfl)
    hf hf hg hg
  rw [sub_self, sub_self] at e
  obtain ⟨h1, h2⟩ := ae_eq_zero hU hUb hθ hαβ hb hb1 (hu.sub hu') e
  exact ⟨h1.mono fun x hx => sub_eq_zero.1 hx, h2.mono fun x hx => sub_eq_zero.1 hx⟩

/-- Existence in `H¹₀(U)`, with a bound which is uniform in the drift. -/
theorem exists_uniform (hK : Killed.Kernel.Stmt) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hθ : 0 ≤ θ) (hαβ : α = 0 ∨ β = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Plane → Plane, Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → ∀ (f : Plane → ℝ) (g : Plane → Plane), MemLp f 2 (volume.restrict U) →
      MemLp g 2 (volume.restrict U) →
      ∃ u p, IsH10 U u p ∧ Eqn U α β b (fun _ => θ) f g u p ∧
        eLpNorm u 2 (volume.restrict U) + eLpNorm p 2 (volume.restrict U) ≤ ENNReal.ofReal C *
          (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U)) := by
  obtain ⟨C, hC, hw⟩ := exists_l2 hK hU hUb hθ hαβ
  set H := |α| + |β| with hH
  have hα : |α| ≤ H := le_add_of_nonneg_right (abs_nonneg _)
  have hβ : |β| ≤ H := le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 16 * H ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨4 + C * (M * 2), by positivity, fun b hb hb1 f g hf hg => ?_⟩
  obtain ⟨v, q, hv, hve⟩ := exists_eqn (Λ := θ + M) (V := U) hαβ hα hβ hb hb1
    (by linarith [sq_nonneg H]) (by linarith) hf hg
  obtain ⟨n1, n2⟩ := bound_large hve hv hαβ hα hβ hb hb1
    (by linarith [sq_nonneg H]) (by linarith) hf hg
  have hMv : MemLp (fun x => M * v x) 2 (volume.restrict U) := hv.memLp.const_mul M
  obtain ⟨w, r, hwH, hwe, hwb⟩ := hw b hb hb1 _ hMv
  refine ⟨v + w, q + r, hv.add hwH, ?_, ?_⟩
  · rw [eqn_iff_res hb hb1 hf hg (hv.add hwH).memLp (hv.add hwH).gradMemLp]
    have a := ((eqn_iff_res hb hb1 hf hg hv.memLp hv.gradMemLp).1 hve).add
      ((eqn_iff_res hb hb1 hMv MemLp.zero hwH.memLp hwH.gradMemLp).1 hwe)
      (memLp_fluxR hb hb1 hg hv.memLp hv.gradMemLp) (memLp_sourceR hb hb1 hf hv.memLp hv.gradMemLp)
      (memLp_fluxR hb hb1 MemLp.zero hwH.memLp hwH.gradMemLp)
      (memLp_sourceR hb hb1 hMv hwH.memLp hwH.gradMemLp)
    convert a using 1
    · funext x
      simp only [fluxR, Pi.add_apply, Pi.zero_apply, mul_add, add_smul]
      abel
    · funext x
      simp only [sourceR, Pi.add_apply, inner_add_right]
      ring
  · have n3 : eLpNorm (fun x => M * v x) 2 (volume.restrict U) =
        ENNReal.ofReal M * eLpNorm v 2 (volume.restrict U) := by
      have := eLpNorm_const_smul M v 2 (volume.restrict U)
      rwa [Real.enorm_of_nonneg hM0] at this
    rw [n3] at hwb
    set N := eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U)
    calc _ ≤ (eLpNorm v 2 (volume.restrict U) + eLpNorm w 2 (volume.restrict U)) +
          (eLpNorm q 2 (volume.restrict U) + eLpNorm r 2 (volume.restrict U)) :=
        add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le one_le_two)
      _ = (eLpNorm v 2 (volume.restrict U) + eLpNorm q 2 (volume.restrict U)) +
          (eLpNorm w 2 (volume.restrict U) + eLpNorm r 2 (volume.restrict U)) := by abel
      _ ≤ (2 * N + 2 * N) + ENNReal.ofReal C * (ENNReal.ofReal M * (2 * N)) := by
        refine add_le_add (add_le_add n1 n2) (hwb.trans ?_)
        gcongr
      _ = ENNReal.ofReal (4 + C * (M * 2)) * N := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul hC,
          ENNReal.ofReal_mul hM0]
        simp only [ENNReal.ofReal_ofNat]
        ring

end PlanarDrift.KilledData
