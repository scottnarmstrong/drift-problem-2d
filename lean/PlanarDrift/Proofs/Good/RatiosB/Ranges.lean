module

public import PlanarDrift.Proofs.Good.RatiosB.Truncation
public import Mathlib.Analysis.Normed.Module.Connected
public import PlanarDrift.Proofs.Closing.Background
public import PlanarDrift.Statements.Bg.Products

/-! Section 8, `Good.Ranges`: Step 2 of the proof of Proposition 8.13, §8.5. The quotient `f` of
two positive solutions with zero flux takes a common value on any two circles. The truncation of the
paper is replaced by a smoother one, `φ = K(f)` with `K' = θ`, `θ(u) = ((u-α')(α-u))₊`; the second
test function is `K₁(f)` with `K₁'(u) = u θ(u)`. The difference of the two fluxes is
`∫ w θ(f) |∇f|²`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace RatiosB

/-- The derivative of the truncation. -/
@[expose] noncomputable def bump (α' α u : ℝ) : ℝ := max 0 ((u - α') * (α - u))

theorem continuous_bump (α' α : ℝ) : Continuous (bump α' α) := by
  unfold bump; fun_prop

theorem bump_nonneg (α' α u : ℝ) : 0 ≤ bump α' α u := le_max_left _ _

theorem bump_eq_zero {α' α u : ℝ} (h : α' < α) (hu : u ≤ α' ∨ α ≤ u) : bump α' α u = 0 := by
  refine max_eq_left ?_
  rcases hu with hu | hu <;> nlinarith

theorem trunc_bump_pos {α' α : ℝ} (h : α' < α) : 0 < trunc (bump α' α) α' α := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_bump α' α).intervalIntegrable _ _) (fun u hu => ?_) h
  exact lt_max_of_lt_right (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))

variable {η : ℝ} {b : Plane → Plane} {a : Plane} {dm dp s s' : ℝ} {v w : Plane → ℝ}

/-- The quotient cannot be larger on the inner circle than on the outer one. -/
theorem no_drop (hF : Good.FluxH1.Stmt) (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (hdm : 0 ≤ dm)
    (hs : dm < s) (hss : s < s') (hs' : s' < dp) (hv : v ∈ fluxSols η b (annulus a dm dp))
    (hw : w ∈ fluxSols η b (annulus a dm dp)) {α α' : ℝ} (hα : α' < α)
    (h1 : ∀ x, dist x a = s → α < v x / w x) (h2 : ∀ x, dist x a = s' → v x / w x < α') :
    False := by
  obtain ⟨⟨P, hP, hPf⟩, hv0⟩ := hv
  obtain ⟨⟨Q, hQ, hQf⟩, hw0⟩ := hw
  set A := annulus a dm dp with hA
  have hAo : IsOpen A := isOpen_annulus _ _ _
  set t := (dm + s) / 2 with ht
  set t' := (s' + dp) / 2 with ht'
  set W := annulus a t t' with hW
  have hWo : IsOpen W := isOpen_annulus _ _ _
  have hWb : Bornology.IsBounded W := isBounded_ball.subset (annulus_subset_ball a t t')
  have hcl : closure W ⊆ A := by
    have hc : IsClosed {x : Plane | t ≤ dist x a ∧ dist x a ≤ t'} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    have h3 : W ⊆ {x : Plane | t ≤ dist x a ∧ dist x a ≤ t'} := fun x hx => ⟨hx.1.le, hx.2.le⟩
    refine (closure_minimal h3 hc).trans fun x hx => ⟨?_, ?_⟩
    · linarith [hx.1]
    · linarith [hx.2]
  have hWA : W ⊆ A := subset_closure.trans hcl
  have hPW := HarnackProof.isH1_of_isH1Loc hAo hWo hWb hcl hP.h1Loc
  have hQW := HarnackProof.isH1_of_isH1Loc hAo hWo hWb hcl hQ.h1Loc
  have := isFiniteMeasure_of_subset_ball (annulus_subset_ball a t t')
  -- bounds
  obtain ⟨m, hm, hmw⟩ : ∃ m, 0 < m ∧ ∀ x ∈ closure W, m ≤ w x := by
    rcases (closure W).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hWb.isCompact_closure.exists_isMinOn hne (hQ.continuousOn.mono hcl)
      exact ⟨w x, hw0 x (hcl hx), fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := hWb.isCompact_closure.exists_bound_of_continuousOn (hP.continuousOn.mono hcl)
  set f : Plane → ℝ := fun x => v x / w x with hf
  set Df : Plane → Plane := fun x => (w x)⁻¹ • P x - (v x / w x ^ 2) • Q x with hDf
  have hfc : ContinuousOn f A := hP.continuousOn.div hQ.continuousOn fun x hx => (hw0 x hx).ne'
  have hfH : IsH1 W f Df := by
    refine (Bg.H1Div.proof W hWo v w P Q m hm hQW
      (ae_restrict_of_forall_mem hWo.measurableSet fun x hx => hmw x (subset_closure hx)) ?_).1 hPW
    refine hQW.gradMemLp.of_le_mul (c := M)
      (hPW.memLp.aestronglyMeasurable.smul hQW.gradMemLp.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hWo.measurableSet fun x hx => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _)
  -- the sets near the circles
  have mem1 : ∀ x, dist x a = s → x ∈ A := fun x hx => ⟨hx ▸ hs, by linarith⟩
  have mem2 : ∀ x, dist x a = s' → x ∈ A := fun x hx => ⟨by linarith, hx ▸ hs'⟩
  set U₁ := A ∩ f ⁻¹' Ioi α with hU₁
  set U₂ := A ∩ f ⁻¹' Iio α' with hU₂
  have hU₁o : IsOpen U₁ := hfc.isOpen_inter_preimage hAo isOpen_Ioi
  have hU₂o : IsOpen U₂ := hfc.isOpen_inter_preimage hAo isOpen_Iio
  -- the test functions
  set S := annulus a s s' with hS
  have hSo : IsOpen S := isOpen_annulus _ _ _
  have hSW : S ⊆ W := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key : ∀ κ : ℝ → ℝ, Continuous κ → (∀ u, u ≤ α' ∨ α ≤ u → κ u = 0) →
      ∃ φ : Plane → ℝ, IsH1 (ball a dp) φ (S.indicator fun x => κ (f x) • Df x) ∧
        (∀ x ∈ ball a s, φ x = trunc κ α' α) ∧ (∀ x, s' ≤ dist x a → φ x = 0) ∧
        ∀ (u : Plane → ℝ) (R : Plane → Plane), IsAdjointSol η b A u R →
          (∀ ψ, IsFluxTest A ψ → ∫ x in A, ⟪R x + (η * u x) • b x, ∇ ψ x⟫ = 0) →
          ∫ x in S, ⟪R x + (η * u x) • b x, κ (f x) • Df x⟫ = 0 := by
    intro κ hκ hκ0
    have h0 : ∀ u, u ≤ α' → κ u = 0 := fun u hu => hκ0 u (.inl hu)
    have h1' : ∀ u, α ≤ u → κ u = 0 := fun u hu => hκ0 u (.inr hu)
    have hG := isH1_trunc (α := α) (α' := α') hWo hfH hκ h0 h1'
    have hφ := isH1_glue (c := trunc κ α' α) (dp := dp) (by linarith : t < s)
      (by linarith : s' < t') hs' hss hG hU₁o hU₂o (fun x hx => ⟨mem1 x hx, h1 x hx⟩)
      (fun x hx => ⟨mem2 x hx, h2 x hx⟩)
      (fun x hx => ⟨trunc_eq_const hκ h1' hx.2.le, by rw [h1' _ hx.2.le, zero_smul]⟩)
      (fun x hx => ⟨trunc_eq_zero h0 hx.2.le, by rw [h0 _ hx.2.le, zero_smul]⟩)
    have e1 : ∀ x ∈ ball a s, (closedBall a s).indicator (fun _ => trunc κ α' α) x +
        S.indicator (fun x => trunc κ α' (f x)) x = trunc κ α' α := fun x hx => by
      have h3 : x ∉ S := fun h => absurd h.1 (not_lt.2 (mem_ball.1 hx).le)
      have h4 : dist x a ≤ s := (mem_ball.1 hx).le
      simp [h3, h4]
    have e2 : ∀ x, s' ≤ dist x a → (closedBall a s).indicator (fun _ => trunc κ α' α) x +
        S.indicator (fun x => trunc κ α' (f x)) x = 0 := fun x hx => by
      have h3 : x ∉ S := fun h => absurd h.2 (not_lt.2 hx)
      have h4 : ¬ dist x a ≤ s := not_le.2 (hss.trans_le hx)
      simp [h3, h4]
    refine ⟨_, hφ, e1, e2, fun u R hR hRf => ?_⟩
    have h5 := hF η b a dm dp s s' _ u _ R _ hdm hs hss hs' hbm hb hR hRf hφ e1 e2
    have e3 : (fun x => ⟪R x + (η * u x) • b x, S.indicator (fun x => κ (f x) • Df x) x⟫) =
        S.indicator fun x => ⟪R x + (η * u x) • b x, κ (f x) • Df x⟫ := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rwa [e3, setIntegral_indicator hSo.measurableSet,
      inter_eq_self_of_subset_right (hSW.trans hWA)] at h5
  have hθ := continuous_bump α' α
  obtain ⟨φ, hφ, hφ1, hφ0, k1⟩ := key (bump α' α) hθ fun u hu => bump_eq_zero hα hu
  obtain ⟨-, -, -, -, k2⟩ := key (fun u => u * bump α' α u) (by fun_prop)
    fun u hu => by rw [bump_eq_zero hα hu, mul_zero]
  have i1 := k1 v P hP hPf
  have i2 := k2 w Q hQ hQf
  -- integrability
  have hSle := Measure.restrict_mono (μ := (volume : Measure Plane)) hSW le_rfl
  have hint : ∀ (u : Plane → ℝ) (R : Plane → Plane), IsH1 W u R → ∀ κ : ℝ → ℝ, Continuous κ →
      (∀ u, u ≤ α' ∨ α ≤ u → κ u = 0) →
      IntegrableOn (fun x => ⟪R x + (η * u x) • b x, κ (f x) • Df x⟫) S := by
    intro u R hu κ hκ hκ0
    obtain ⟨B, -, hB⟩ := exists_bound hκ (fun u hu => hκ0 u (.inl hu)) fun u hu => hκ0 u (.inr hu)
    have m1 : MemLp (fun x => R x + (η * u x) • b x) 2 (volume.restrict W) := by
      refine hu.gradMemLp.add ((hu.memLp.const_mul η).of_le_mul (c := 1)
        ((hu.memLp.const_mul η).aestronglyMeasurable.smul hbm.aestronglyMeasurable)
        (.of_forall fun x => ?_))
      rw [norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
    have m2 : MemLp (fun x => κ (f x) • Df x) 2 (volume.restrict W) := by
      refine hfH.gradMemLp.of_le_mul (c := B)
        ((hκ.comp_aestronglyMeasurable hfH.memLp.aestronglyMeasurable).smul
          hfH.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    refine IntegrableOn.mono_measure (μ := volume) ?_ le_rfl |>.mono_set hSW
    exact (m1.norm.integrable_mul m2.norm).mono'
      (m1.aestronglyMeasurable.inner m2.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _)
  have j1 := hint v P hPW _ hθ fun u hu => bump_eq_zero hα hu
  have j2 := hint w Q hQW (fun u => u * bump α' α u) (by fun_prop)
    fun u hu => by rw [bump_eq_zero hα hu, mul_zero]
  have epoint : ∀ x ∈ S, ⟪P x + (η * v x) • b x, bump α' α (f x) • Df x⟫ -
      ⟪Q x + (η * w x) • b x, (f x * bump α' α (f x)) • Df x⟫ =
      w x * bump α' α (f x) * ‖Df x‖ ^ 2 := by
    intro x hx
    have hwx : w x ≠ 0 := (hw0 x (hWA (hSW hx))).ne'
    have hvx : v x = f x * w x := by rw [hf]; field_simp
    have e : w x • Df x = P x - f x • Q x := by
      rw [hDf]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hwx, one_smul]
      congr 2
      rw [hf]; field_simp
    have e' : P x + (η * v x) • b x = w x • Df x + f x • (Q x + (η * w x) • b x) := by
      rw [e, hvx]; module
    rw [e', inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have i3 : ∫ x in S, w x * bump α' α (f x) * ‖Df x‖ ^ 2 = 0 := by
    rw [← setIntegral_congr_fun hSo.measurableSet epoint, integral_sub j1 j2, i1, i2, sub_zero]
  have j3 : IntegrableOn (fun x => w x * bump α' α (f x) * ‖Df x‖ ^ 2) S :=
    (j1.sub j2).congr (ae_restrict_of_forall_mem hSo.measurableSet epoint)
  have hzero : ∀ᵐ x ∂volume.restrict S, bump α' α (f x) • Df x = 0 := by
    have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hSo.measurableSet fun x hx => mul_nonneg (mul_nonneg
        (hw0 x (hWA (hSW hx))).le (bump_nonneg _ _ _)) (sq_nonneg _)) j3).1 i3
    filter_upwards [h3, ae_restrict_mem hSo.measurableSet] with x hx hxS
    have hwx : w x ≠ 0 := (hw0 x (hWA (hSW hxS))).ne'
    simpa [hwx] using hx
  -- the truncation is constant
  have hq0 : S.indicator (fun x => bump α' α (f x) • Df x) =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' hSo.measurableSet] at hzero
    filter_upwards [hzero] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, hx hxS, Pi.zero_apply]
    · rw [indicator_of_notMem hxS, Pi.zero_apply]
  have hφ' : IsH10 (ball a dp) φ (S.indicator fun x => bump α' α (f x) • Df x) :=
    hφ.isH10_of_compact_support isOpen_ball (isCompact_closedBall a s')
      (closedBall_subset_ball hs') fun x hx => hφ0 x (not_le.1 hx).le
  obtain ⟨C, -, hC⟩ := Bg.Poincare.proof
  have hs0 : 0 < s := hdm.trans_lt hs
  have hsq : ball a dp ⊆ openSquare a (2 * dp) := fun x hx i => by
    have h3 : |x i - a i| ≤ dist x a := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (x - a) i
    linarith [mem_ball.1 hx]
  have h4 := (hC a (2 * dp) (by linarith) φ _).1 _ isOpen_ball hsq hφ'
  have h5 : ∫ x in ball a dp, ‖S.indicator (fun x => bump α' α (f x) • Df x) x‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ((ae_restrict_of_ae hq0).mono fun x hx => ?_)
    simp only [hx, Pi.zero_apply, norm_zero]
    norm_num
  rw [h5, mul_zero] at h4
  have h6 : ∫ x in ball a s, φ x ^ 2 ≤ ∫ x in ball a dp, φ x ^ 2 :=
    setIntegral_mono_set hφ.memLp.integrable_sq (.of_forall fun x => sq_nonneg _)
      (ball_subset_ball (by linarith)).eventuallyLE
  rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => trunc (bump α' α) α' α ^ 2)
    fun x hx => by simp only [hφ1 x hx], setIntegral_const, smul_eq_mul] at h6
  have h7 : 0 < volume.real (ball a s) := ENNReal.toReal_pos (measure_ball_pos _ _ hs0).ne'
    measure_ball_lt_top.ne
  have := mul_pos h7 (pow_pos (trunc_bump_pos hα) 2)
  linarith

/-- The values on a circle form a compact interval. -/
theorem image_circle {f : Plane → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (sphere a t)) :
    ∃ m M, m ≤ M ∧ f '' sphere a t = Icc m M := by
  have hc : IsConnected (sphere a t) :=
    isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]; simp) a ht
  have h := eq_Icc_of_connected_compact (hc.image f hf)
    ((isCompact_sphere a t).image_of_continuousOn hf)
  exact ⟨_, _, nonempty_Icc.1 (h ▸ hc.nonempty.image f), h⟩

end RatiosB

open RatiosB

/-- `u.s8.ranges`, Step 2, §8.5. -/
theorem Good.Ranges.proof_of (hF : Good.FluxH1.Stmt) : Good.Ranges.Stmt := by
  intro η b a dm dp s s' hbm hb hdm hs hss hs' v hv w hw
  have hvc : ContinuousOn v (annulus a dm dp) := hv.1.choose_spec.1.continuousOn
  have hwc : ContinuousOn w (annulus a dm dp) := hw.1.choose_spec.1.continuousOn
  have hfc := hvc.div hwc fun x hx => (hw.2 x hx).ne'
  have c1 : sphere a s ⊆ annulus a dm dp := fun x (hx : dist x a = s) => ⟨hx ▸ hs, by linarith⟩
  have c2 : sphere a s' ⊆ annulus a dm dp := fun x (hx : dist x a = s') => ⟨by linarith, hx ▸ hs'⟩
  obtain ⟨m, M, hmM, h1⟩ := image_circle (by linarith) (hfc.mono c1)
  obtain ⟨m', M', hmM', h2⟩ := image_circle (by linarith) (hfc.mono c2)
  have v1 : ∀ x, dist x a = s → v x / w x ∈ Icc m M := fun x hx => h1 ▸ mem_image_of_mem _ hx
  have v2 : ∀ x, dist x a = s' → v x / w x ∈ Icc m' M' := fun x hx => h2 ▸ mem_image_of_mem _ hx
  by_contra! hne
  have hdisj : ∀ t, t ∈ Icc m M → t ∈ Icc m' M' → False := by
    intro t ht ht'
    rw [← h1] at ht
    rw [← h2] at ht'
    obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨x', hx', he⟩ := ht'
    exact hne x x' hx hx' he.symm
  rcases lt_or_ge M' m with h | h
  · refine no_drop hF hbm hb hdm hs hss hs' hv hw
      (α := (2 * m + M') / 3) (α' := (m + 2 * M') / 3) (by linarith)
      (fun x hx => ?_) fun x hx => ?_
    · linarith [(v1 x hx).1]
    · linarith [(v2 x hx).2]
  · have h3 : M < m' := by
      by_contra! h4
      rcases le_total m m' with h5 | h5
      · exact hdisj m' ⟨h5, h4⟩ ⟨le_rfl, hmM'⟩
      · exact hdisj m ⟨le_rfl, hmM⟩ ⟨h5, h⟩
    have hM0 : 0 < M := by
      have : M ∈ (fun x => v x / w x) '' sphere a s := h1 ▸ ⟨hmM, le_rfl⟩
      obtain ⟨x, hx, hxM⟩ := this
      exact hxM ▸ div_pos (hv.2 x (c1 hx)) (hw.2 x (c1 hx))
    have hm0 : 0 < m' := hM0.trans h3
    have hinv : m'⁻¹ < M⁻¹ := inv_strictAnti₀ hM0 h3
    refine no_drop hF hbm hb hdm hs hss hs' hw hv
      (α := (2 * M⁻¹ + m'⁻¹) / 3) (α' := (M⁻¹ + 2 * m'⁻¹) / 3) (by linarith)
      (fun x hx => ?_) fun x hx => ?_
    · have h6 : M⁻¹ ≤ (v x / w x)⁻¹ := inv_anti₀ (div_pos (hv.2 x (c1 hx)) (hw.2 x (c1 hx)))
        (v1 x hx).2
      rw [inv_div] at h6
      linarith
    · have h6 : (v x / w x)⁻¹ ≤ m'⁻¹ := inv_anti₀ hm0 (v2 x hx).1
      rw [inv_div] at h6
      linarith

end PlanarDrift
