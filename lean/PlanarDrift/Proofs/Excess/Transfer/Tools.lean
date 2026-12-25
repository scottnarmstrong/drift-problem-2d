module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Excess.Transfer

/-! Tools for Lemma 12.3 (§12.3): Hölder norms with a smaller exponent, restriction of weak
solutions, and what `IsLocalGauge` and `IsGaugePair` say at each point of the open square. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.TransferPf

open Norms

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ} {U V : Set Plane}

/-! ### Hölder norms -/

lemma norm_sub_div_le {x y : Plane} (hl : 0 < l) (hx : x ∈ openSquare z l)
    (hy : y ∈ openSquare z l) : ‖x - y‖ / l ≤ 2 := by
  rw [div_le_iff₀ hl]
  have h (i : Fin 2) : ‖(x - y) i‖ ^ 2 ≤ l ^ 2 := by
    have h1 := abs_sub_le (x i) (z i) (y i)
    have h2 := hx i
    have h3 := hy i
    rw [abs_sub_comm] at h3
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by change |x i - y i| ≤ l; linarith) 2
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [h 0, h 1, sq_nonneg l]

/-- A bound of the Hölder norm from its two parts, the converse of `Norms.holderNorm_bounds`. -/
lemma holder_of_bounds {α K : ℝ} (hα : 0 < α) (hl : 0 < l) (hK : 0 ≤ K) {f : Plane → E}
    (h1 : ∀ x ∈ openSquare z l, ‖f x‖ ≤ K)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖f x - f y‖ ≤ K * (‖x - y‖ / l) ^ α) :
    holderNorm α z l f ≤ ENNReal.ofReal (2 * K) := by
  have e : (2 : ℝ) * K = K + l ^ α * (K / l ^ α) := by
    have : l ^ α ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    field_simp; ring
  have hla := Real.rpow_pos_of_pos hl α
  rw [e, ENNReal.ofReal_add hK (by positivity), ENNReal.ofReal_mul hla.le, holderNorm]
  refine add_le_add (iSup₂_le fun x hx => ?_) ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · refine mul_le_mul_right (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) _
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((h2 x hx y hy).trans (le_of_eq ?_))
    rw [Real.div_rpow (norm_nonneg _) hl.le]
    ring

/-- The Hölder norm with a smaller exponent. -/
lemma holder_lower {α α' K : ℝ} (hα : 0 < α') (h : α' ≤ α) (hα1 : α ≤ 1) (hl : 0 < l)
    (hK : 0 ≤ K) {f : Plane → E} (hf : holderNorm α z l f ≤ ENNReal.ofReal K) :
    holderNorm α' z l f ≤ ENNReal.ofReal (4 * K) := by
  obtain ⟨h1, h2⟩ := holderNorm_bounds hl hK hf
  rw [show 4 * K = 2 * (2 * K) by ring]
  refine holder_of_bounds hα hl (by positivity) (fun x hx => (h1 x hx).trans (by linarith))
    fun x hx y hy => (h2 x hx y hy).trans ?_
  have ht : 0 ≤ ‖x - y‖ / l := by positivity
  have h3 : (‖x - y‖ / l) ^ α ≤ 2 * (‖x - y‖ / l) ^ α' := by
    have e : α = (α - α') + α' := by ring
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hα.ne']; simp
    · nth_rewrite 1 [e]
      rw [Real.rpow_add h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (‖x - y‖ / l) ^ (α - α') ≤ 2 ^ (α - α') :=
            Real.rpow_le_rpow ht (norm_sub_div_le hl hx hy) (by linarith)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
  calc K * (‖x - y‖ / l) ^ α ≤ K * (2 * (‖x - y‖ / l) ^ α') := by gcongr
    _ = _ := by ring

/-! ### Weak solutions -/

lemma weakSol_mono {ρ k q : Plane → ℝ} {g p : Plane → Plane} (hU : IsOpen U) (hVU : V ⊆ U)
    (h : IsWeakSol U ρ k g q p) : IsWeakSol V ρ k g q p := fun φ hφ => by
  have hm := hU.measurableSet
  have h0 : ∀ x ∈ U \ V, φ x = 0 ∧ ∇ φ x = 0 := fun x hx =>
    ⟨hφ.eq_zero_of_notMem hx.2, hφ.gradient_eq_zero_of_notMem hx.2⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hVU fun x hx => by simp [(h0 x hx).2],
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hVU fun x hx => by simp [h0 x hx]]
  exact h φ (hφ.mono hVU)

/-! ### Local gauges at each point -/

lemma continuousOn_apply_fderiv {e : Plane → Plane} (hU : IsOpen U) (he : ContDiffOn ℝ 1 e U)
    (v : Plane) (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ e x v i) U := by
  have h := he.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
    (h.clm_apply continuousOn_const)

lemma continuousOn_divergence {e : Plane → Plane} (hU : IsOpen U) (he : ContDiffOn ℝ 1 e U) :
    ContinuousOn (divergence e) U :=
  (continuousOn_apply_fderiv hU he _ 0).add (continuousOn_apply_fderiv hU he _ 1)

lemma continuousOn_curl {e : Plane → Plane} (hU : IsOpen U) (he : ContDiffOn ℝ 1 e U) :
    ContinuousOn (curl e) U :=
  (continuousOn_apply_fderiv hU he _ 1).sub (continuousOn_apply_fderiv hU he _ 0)

variable {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}

lemma continuousOn_rho (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) : ContinuousOn ρ U :=
  ((continuousOn_const.mul (continuousOn_divergence hU h.contDiffOn)).add
    (continuousOn_const (c := (1 : ℝ)))).congr fun x hx => by
      change ρ x = r ^ 2 * divergence e x + 1
      rw [h.divergence_eq x hx]; ring

lemma continuousOn_k (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) : ContinuousOn k U :=
  (continuousOn_const.mul (continuousOn_curl hU h.contDiffOn)).congr fun x hx =>
    (h.curl_eq x hx).symm

/-- An inequality which holds almost everywhere holds everywhere, for a continuous function. -/
lemma le_of_ae_le {f : Plane → ℝ} {c : ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ᵐ x ∂volume.restrict U, c ≤ f x) : ∀ x ∈ U, c ≤ f x := by
  by_contra! hc
  obtain ⟨x, hx, hxc⟩ := hc
  have hopen : IsOpen (U ∩ f ⁻¹' Iio c) := hf.isOpen_inter_preimage hU isOpen_Iio
  have hpos := hopen.measure_pos volume ⟨x, hx, hxc⟩
  rw [ae_restrict_iff' hU.measurableSet, ae_iff] at h
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) h)
  simp only [mem_ofPred_eq, Classical.not_imp, not_le]
  exact ⟨hy.1, hy.2⟩

lemma exists_rho_ge (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, c ≤ ρ x := by
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  exact ⟨M⁻¹, inv_pos.2 hM, le_of_ae_le hU (continuousOn_rho hU h) (hb.mono fun x hx => hx.1)⟩

lemma rho_pos (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) {x : Plane} (hx : x ∈ U) :
    0 < ρ x := by
  obtain ⟨c, hc, hb⟩ := exists_rho_ge hU h
  exact hc.trans_le (hb x hx)

/-! ### Two gauges -/

variable {ε σ s : ℝ} {x : Plane} {e' : Plane → Plane} {ρ' k' : Plane → ℝ}

lemma continuousOn_quot (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') :
    ContinuousOn (fun y => ρ y / ρ' y) (openSquare x (3 * s)) :=
  (continuousOn_rho (isOpen_openSquare _ _) h.long).div
    (continuousOn_rho (isOpen_openSquare _ _) h.short)
    fun _ hy => (rho_pos (isOpen_openSquare _ _) h.short hy).ne'

/-- `s 𝐞'` in `C^{9/10}(3I)`, as real bounds. -/
lemma short_bounds (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : 0 ≤ ε) (hs : 0 < s) :
    (∀ y ∈ openSquare x (3 * s), ‖s • e' y‖ ≤ ε) ∧
      ∀ y ∈ openSquare x (3 * s), ∀ y' ∈ openSquare x (3 * s),
        ‖s • e' y - s • e' y'‖ ≤ ε * (‖y - y'‖ / (3 * s)) ^ (9 / 10 : ℝ) :=
  holderNorm_bounds (by positivity) hε h.residual_short

lemma long_bounds (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : 0 ≤ ε) (hs : 0 < s) :
    (∀ y ∈ openSquare x (3 * s), ‖(r ^ 2 / s) • (e y - e x)‖ ≤ ε) ∧
      ∀ y ∈ openSquare x (3 * s), ∀ y' ∈ openSquare x (3 * s),
        ‖(r ^ 2 / s) • (e y - e x) - (r ^ 2 / s) • (e y' - e x)‖ ≤
          ε * (‖y - y'‖ / (3 * s)) ^ (9 / 10 : ℝ) :=
  holderNorm_bounds (by positivity) hε h.residual_long

lemma norm_smul_le_ratio (hs : 0 < s) (hsr : s ≤ r) {v : Plane} {a : ℝ}
    (h : ‖(r ^ 2 / s) • v‖ ≤ a) : ‖s • v‖ ≤ a := by
  refine le_trans ?_ h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  rw [le_div_iff₀ hs]
  nlinarith

/-- `s 𝐞` in `C^{9/10}(3I)`. -/
lemma long_unit_bounds (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : 0 ≤ ε) (hs : 0 < s)
    (hsr : s ≤ r) :
    (∀ y ∈ openSquare x (3 * s), ‖s • e y‖ ≤ 2 * ε) ∧
      ∀ y ∈ openSquare x (3 * s), ∀ y' ∈ openSquare x (3 * s),
        ‖s • e y - s • e y'‖ ≤ ε * (‖y - y'‖ / (3 * s)) ^ (9 / 10 : ℝ) := by
  obtain ⟨h1, h2⟩ := long_bounds h hε hs
  constructor
  · intro y hy
    have h3 := norm_smul_le_ratio hs hsr (h1 y hy)
    have h4 : ‖s • e x‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]; exact h.residual_centre
    have h5 : s • e y = s • (e y - e x) + s • e x := by rw [smul_sub]; abel
    rw [h5]
    exact (norm_add_le _ _).trans (by linarith)
  · intro y hy y' hy'
    have h3 := h2 y hy y' hy'
    rw [← smul_sub, sub_sub_sub_cancel_right] at h3
    rw [← smul_sub]
    exact norm_smul_le_ratio hs hsr h3

/-- The source `s (𝐞' - 𝐞)` of (12.13) in `C^{9/10}(3I)`. -/
lemma source_holder (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : 0 ≤ ε) (hs : 0 < s)
    (hsr : s ≤ r) :
    holderNorm (9 / 10) x (3 * s) (fun y => s • (e' y - e y)) ≤ ENNReal.ofReal (6 * ε) := by
  obtain ⟨h1, h2⟩ := short_bounds h hε hs
  obtain ⟨h3, h4⟩ := long_unit_bounds h hε hs hsr
  rw [show 6 * ε = 2 * (3 * ε) by ring]
  refine holder_of_bounds (by norm_num) (by positivity) (by positivity) (fun y hy => ?_)
    fun y hy y' hy' => ?_
  · rw [smul_sub]
    exact (norm_sub_le _ _).trans (by linarith [h1 y hy, h3 y hy])
  · have e1 : s • (e' y - e y) - s • (e' y' - e y') =
        (s • e' y - s • e' y') - (s • e y - s • e y') := by simp only [smul_sub]; abel
    rw [e1]
    have hp : 0 ≤ (‖y - y'‖ / (3 * s)) ^ (9 / 10 : ℝ) := by positivity
    refine (norm_sub_le _ _).trans ?_
    nlinarith [h2 y hy y' hy', h4 y hy y' hy', mul_nonneg hε hp]

/-- The field `𝐝 = r²(𝐞 - 𝐞(x)) - s²𝐞'` of §12.3. -/
noncomputable def diffField (r s : ℝ) (x : Plane) (e e' : Plane → Plane) (y : Plane) : Plane :=
  r ^ 2 • (e y - e x) - s ^ 2 • e' y

lemma diffField_le (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : 0 ≤ ε) (hs : 0 < s)
    {y : Plane} (hy : y ∈ openSquare x (3 * s)) : ‖diffField r s x e e' y‖ ≤ 2 * ε * s := by
  have h1 := (short_bounds h hε hs).1 y hy
  have h2 := (long_bounds h hε hs).1 y hy
  have e1 : diffField r s x e e' y = s • ((r ^ 2 / s) • (e y - e x) - s • e' y) := by
    rw [diffField, smul_sub s, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', sq s]
  rw [e1, norm_smul, Real.norm_of_nonneg hs.le]
  have := norm_sub_le ((r ^ 2 / s) • (e y - e x)) (s • e' y)
  nlinarith

lemma contDiffOn_diffField (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') :
    ContDiffOn ℝ 1 (diffField r s x e e') (openSquare x (3 * s)) :=
  ((h.long.contDiffOn.sub contDiffOn_const).const_smul (r ^ 2)).sub
    (h.short.contDiffOn.const_smul (s ^ 2))

lemma fderiv_diffField (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') {y : Plane}
    (hy : y ∈ openSquare x (3 * s)) :
    fderiv ℝ (diffField r s x e e') y = r ^ 2 • fderiv ℝ e y - s ^ 2 • fderiv ℝ e' y := by
  have hn := (isOpen_openSquare x (3 * s)).mem_nhds hy
  have d1 : DifferentiableAt ℝ e y := (h.long.contDiffOn.contDiffAt hn).differentiableAt one_ne_zero
  have d2 : DifferentiableAt ℝ e' y :=
    (h.short.contDiffOn.contDiffAt hn).differentiableAt one_ne_zero
  exact (((d1.hasFDerivAt.sub_const (e x)).const_smul (r ^ 2)).sub
    (d2.hasFDerivAt.const_smul (s ^ 2))).fderiv

/-- (12.14), §12.3, for the density. -/
lemma ratio_sub_one (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') {y : Plane}
    (hy : y ∈ openSquare x (3 * s)) : ρ y / ρ' y - 1 =
      divergence (diffField r s x e e') y - (ρ y / ρ' y - 1) * (s ^ 2 * divergence e' y) := by
  have hpos := rho_pos (isOpen_openSquare _ _) h.short hy
  have h1 := h.long.divergence_eq y hy
  have h2 := h.short.divergence_eq y hy
  have h3 : divergence (diffField r s x e e') y =
      r ^ 2 * divergence e y - s ^ 2 * divergence e' y := by
    simp only [divergence, fderiv_diffField h hy, sub_apply,
      smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h3, h1, h2]
  field_simp
  ring

/-- (12.14), §12.3, for the stream function. -/
lemma stream_quot (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') {y : Plane}
    (hy : y ∈ openSquare x (3 * s)) : k y - ρ y / ρ' y * k' y =
      curl (diffField r s x e e') y - (ρ y / ρ' y - 1) * (s ^ 2 * curl e' y) := by
  have h1 := h.long.curl_eq y hy
  have h2 := h.short.curl_eq y hy
  have h3 : curl (diffField r s x e e') y = r ^ 2 * curl e y - s ^ 2 * curl e' y := by
    simp only [curl, fderiv_diffField h hy, sub_apply,
      smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h3, h1, h2]
  ring

end PlanarDrift.TransferPf
