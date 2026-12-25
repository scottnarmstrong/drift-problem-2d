module

public import PlanarDrift.Proofs.Bg.Prob.ColoredExp
public import PlanarDrift.Proofs.Bg.Prob.ExpHolder
public import PlanarDrift.Proofs.Density.AssemblyDensity
public import PlanarDrift.Proofs.Density.ShellB.ShellSum
public import PlanarDrift.Proofs.Density.ShellB.Shift
public import PlanarDrift.Proofs.Density.Suprema.Affine

/-! `u.s910.center`, (9.22), §9.3: the exponential moments of `log w(0) - M̄_s(w)` from
those of the increments over the shells, by Hölder's inequality with four factors: two for the ends,
and one for the shells of each parity. -/

public section

open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

namespace DensShellB

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η Q C r s σ p : ℝ}

/-! ### Hölder's inequality -/

/-- The integral of the exponential of a real variable. -/
@[expose] noncomputable def eMom (μ : Measure Drift) (X : Drift → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (Real.exp (X b)) ∂μ

lemma eMom_mono {μ : Measure Drift} {X Y : Drift → ℝ} (h : ∀ b, X b ≤ Y b) :
    eMom μ X ≤ eMom μ Y :=
  lintegral_mono fun b => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h b))

/-- Hölder's inequality with the exponents `4, 2, 4`. -/
lemma eMom_ends_le {X Y Z : Drift → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) {a b c : ℝ} (h₁ : eMom μ (fun d => 4 * X d) ≤ ENNReal.ofReal (Real.exp a))
    (h₂ : eMom μ (fun d => 2 * Y d) ≤ ENNReal.ofReal (Real.exp b))
    (h₃ : eMom μ (fun d => 4 * Z d) ≤ ENNReal.ofReal (Real.exp c)) :
    eMom μ (fun d => X d + Y d + Z d) ≤ ENNReal.ofReal (Real.exp (a / 4 + b / 2 + c / 4)) := by
  have h := Bg.ExpHolder.proof Drift (Fin 3) μ Finset.univ ![X, Y, Z] ![1 / 4, 1 / 2, 1 / 4]
    (fun i _ => by fin_cases i <;> [exact hX.aemeasurable; exact hY.aemeasurable;
      exact hZ.aemeasurable]) (fun i _ => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have e4 : ∀ t : ℝ, t / (1 / 4) = 4 * t := fun t => by ring
  have e2 : ∀ t : ℝ, t / (1 / 2) = 2 * t := fun t => by ring
  simp only [e4, e2] at h
  have e : ∀ t u : ℝ, ENNReal.ofReal (Real.exp t) ^ u = ENNReal.ofReal (Real.exp (t * u)) :=
    fun t u => by rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos t), ← Real.exp_mul]
  refine h.trans ?_
  calc _ ≤ ENNReal.ofReal (Real.exp a) ^ (1 / 4 : ℝ) * ENNReal.ofReal (Real.exp b) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp c) ^ (1 / 4 : ℝ) := by
        gcongr <;> assumption
    _ = _ := by
        rw [e, e, e, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

/-- The shells of one parity are independent, so the moment of the sum of all is at most the product
of the moments of twice the order, to the power `1/2`, §9.3. -/
lemma eMom_shells_le {Ξ : ℕ → Drift → ℝ} (hm : ∀ j, Measurable (Ξ j))
    (hi : ∀ e : ℕ, iIndepFun (fun i => Ξ (2 * i + e)) μ) (n : ℕ) (q : ℝ) {c : ℕ → ℝ}
    (h : ∀ j < n, eMom μ (fun b => 2 * (q * Ξ j b)) ≤ ENNReal.ofReal (Real.exp (c j))) :
    eMom μ (fun b => ∑ j ∈ Finset.range n, q * Ξ j b) ≤
      ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range n, c j / 2)) := by
  have h1 := Bg.ColoredExp.proof Drift ℕ (Fin 2) μ (Finset.range n)
    (fun i => ⟨i % 2, Nat.mod_lt _ two_pos⟩) (fun j b => q * Ξ j b)
    (fun j => ((hm j).const_mul q).aemeasurable) (fun e => by
      have h2 := (hi e).comp (fun _ x => q * x) fun _ => measurable_const_mul q
      have h3 := h2.precomp (g := fun i : {i : ℕ // (⟨i % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = e} =>
        i.1 / 2) fun i i' hii => by
          have a1 := congrArg Fin.val i.2
          have a2 := congrArg Fin.val i'.2
          simp only at a1 a2 hii
          exact Subtype.ext (by omega)
      refine h3.congr fun i => .of_forall fun b => ?_
      have a1 := congrArg Fin.val i.2
      simp only at a1
      have a3 : 2 * (i.1 / 2) + e.1 = i.1 := by omega
      simp only [Function.comp_apply, a3])
  refine h1.trans ?_
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun j hj => ?_
  have h4 := h j (Finset.mem_range.1 hj)
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

/-! ### The pointwise bound -/

/-- The supremum of `|log w(0) - M̄_t(w)|` over the positive solutions in `B_r`. -/
@[expose] noncomputable def innerSup (η r t : ℝ) (b : Plane → Plane) : ℝ :=
  sSup ((fun w => |Real.log (w 0) - ringLogMean t 0 w|) '' posSols η b (ball 0 r))

/-- The supremum of `|M̄_t(w) - M̄_s(w)|` over the positive solutions in `V`. -/
@[expose] noncomputable def ringSup (η : ℝ) (V : Set Plane) (t s : ℝ) (b : Plane → Plane) : ℝ :=
  sSup ((fun w => |ringLogMean t 0 w - ringLogMean s 0 w|) '' posSols η b V)

lemma nonempty_posSols (hE : Density.SupMeasurable.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    (posSols η b (ball 0 r)).Nonempty :=
  ((hE Unit η (ball 0 r) (fun _ _ => 0) hη isOpen_ball
    ((convex_ball _ r).isConnected ⟨0, mem_ball_self hr⟩) isBounded_ball (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => tendsto_const_nhds) (posSols η) (Or.inl rfl)).1 b).1

lemma ring_ball_facts (hS : Density.RingSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r) {f : ℝ → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) (htr : t ≤ r / 2) :
    (∀ s : ℝ, 0 < s → s ≤ r / 2 → (∀ b : Drift, BddAbove ((fun w =>
      f (ringLogMean s 0 w - ringLogMean t 0 w)) '' posSols η b (ball 0 r))) ∧
      Measurable fun b : Drift => sSup ((fun w => f (ringLogMean s 0 w - ringLogMean t 0 w)) ''
        posSols η b (ball 0 r))) ∧
    (∀ b : Drift, BddAbove ((fun w => f (Real.log (w 0) - ringLogMean t 0 w)) ''
      posSols η b (ball 0 r))) ∧
    Measurable fun b : Drift => sSup ((fun w => f (Real.log (w 0) - ringLogMean t 0 w)) ''
      posSols η b (ball 0 r)) := by
  obtain ⟨h1, h2⟩ := hS η 0 (ball 0 r) f hη isOpen_ball
    ((convex_ball _ r).isConnected ⟨0, mem_ball_self hr⟩) isBounded_ball hf (posSols η)
    (Or.inl rfl) t ht (ring_subset hr htr 0)
  have hle := Drift.sigma_le (isOpen_ball (x := (0 : Plane)) (ε := r)).measurableSet
  refine ⟨fun s hs hsr => ?_, (h2 (mem_ball_self hr)).1, (h2 (mem_ball_self hr)).2.mono hle le_rfl⟩
  obtain ⟨h3, h4⟩ := h1 s hs (ring_subset hr hsr 0)
  exact ⟨h3, h4.mono hle le_rfl⟩

lemma abs_sigma (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : σ * x ≤ |x| := by
  rcases hσ with rfl | rfl
  · rw [one_mul]; exact le_abs_self x
  · rw [neg_one_mul]; exact neg_le_abs x

/-- The case `n = 0`: the supremum with a sign is at most the one of the absolute value. -/
lemma centreSup'_le_innerSup (hE : Density.SupMeasurable.Stmt) (hS : Density.RingSup.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r / 2) (hσ : σ = 1 ∨ σ = -1) (b : Drift) :
    centreSup' η r s σ 0 b ≤ innerSup η r s b := by
  refine csSup_le ((nonempty_posSols hE hη hr b).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (abs_sigma hσ _).trans
    (le_csSup ((ring_ball_facts hS hη hr continuous_abs hs hsr).2.1 b) ⟨w, hw, rfl⟩)

/-- The decomposition into shells, §9.3. -/
lemma centreSup'_le (hE : Density.SupMeasurable.Stmt) (hS : Density.RingSup.Stmt)
    (hV : Density.SolutionRules.Stmt) (H : Shells η Q C) (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ r / 2) (hσ : σ = 1 ∨ σ = -1) {n : ℕ} (b : Drift)
    (hn : ∀ j < n, (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) ≤ r)
    (hns : shellRadius η Q n ≤ r / 2)
    (hsup : ∀ j, ∀ w ∈ fluxSols η b (shell η Q j), σ * (ringLogMean (shellRadius η Q j) 0 w -
      ringLogMean (shellRadius η Q (j + 1)) 0 w) ≤ shellSup η b Q j σ) :
    centreSup' η r s σ 0 b ≤ innerSup η r (shellRadius η Q 0) b +
      ∑ j ∈ Finset.range n, shellSup η b Q j σ +
        ringSup η (ball 0 r) (shellRadius η Q n) s b := by
  have h0 : ∀ j, 0 < shellRadius η Q j := fun j => zero_lt_one.trans_le (H.num j).radius_ge
  refine csSup_le ((nonempty_posSols hE hη hr b).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  have t1 := (abs_sigma hσ (Real.log (w 0) - ringLogMean (shellRadius η Q 0) 0 w)).trans
    (le_csSup ((ring_ball_facts hS hη hr continuous_abs (h0 0)
      ((H.mono (Nat.zero_le n)).trans hns)).2.1 b) ⟨w, hw, rfl⟩)
  have t3 := (abs_sigma hσ (ringLogMean (shellRadius η Q n) 0 w - ringLogMean s 0 w)).trans
    (le_csSup (((ring_ball_facts hS hη hr continuous_abs hs hsr).1 _ (h0 n) hns).1 b) ⟨w, hw, rfl⟩)
  have t2 : ∑ j ∈ Finset.range n, σ * (ringLogMean (shellRadius η Q j) 0 w -
      ringLogMean (shellRadius η Q (j + 1)) 0 w) ≤ ∑ j ∈ Finset.range n, shellSup η b Q j σ := by
    refine Finset.sum_le_sum fun j hj => hsup j w ?_
    have hsh := isOpen_shell η Q j
    refine (hV η b b.measurable_coe b.norm_value_le _ hsh).2.2.2.2.2.2 0 r (fun x hx => ?_) w hw
    have h1 := hx.2
    rw [rpow_neg_two (H.num j).pos] at h1
    exact h1.trans_le (hn j (Finset.mem_range.1 hj))
  rw [← Finset.mul_sum, Finset.sum_range_sub'] at t2
  unfold innerSup ringSup
  linarith only [t1, t2, t3]

/-! ### The moments of the two ends -/

omit [IsProbabilityMeasure μ] in
/-- `innerSup` at the length `2^m`, from `Density.RadialCenter.Stmt`. -/
lemma eMom_innerSup_le {C₀ α A c : ℝ} {m : ℕ}
    (h : ∀ β : ℝ, 1 ≤ β → β ≤ c * α → ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β *
      sSup ((fun w => |Real.log (w 0) - ringLogMean (2 ^ m * 1) 0 w|) ''
        posSols η b (ball 0 r)))) ∂μ ≤ ENNReal.ofReal (Real.exp (C₀ * β * (m + 1))))
    {β : ℝ} (hβ : 1 ≤ β) (hβc : β ≤ c * α) (hC : C₀ ≤ A) :
    eMom μ (fun b => β * innerSup η r (2 ^ m) b) ≤
      ENNReal.ofReal (Real.exp (A * β * (m + 1))) := by
  have h1 := h β hβ hβc
  rw [mul_one] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr)))

omit [IsProbabilityMeasure μ] in
/-- `ringSup` in the disk, from `Density.RadialAnnulus.Stmt` in the annulus. -/
lemma eMom_ringSup_le (hS : Density.RingSup.Stmt) (hV : Density.SolutionRules.Stmt)
    {C₀ α A c t : ℝ} {m : ℕ} (hη : 0 ≤ η) (ht : 0 < t) (hm : 5 / 4 * (2 ^ m * t) ≤ r)
    (h : ∀ β : ℝ, 1 ≤ β → β ≤ c * α → ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β *
      sSup ((fun w => |ringLogMean t 0 w - ringLogMean (2 ^ m * t) 0 w|) ''
        posSols η b (annulus 0 (t / 6) (5 / 4 * (2 ^ m * t)))))) ∂μ ≤
          ENNReal.ofReal (Real.exp (C₀ * β * m)))
    {β : ℝ} (hβ : 1 ≤ β) (hβc : β ≤ c * α) (hC : C₀ ≤ A) :
    eMom μ (fun b => β * ringSup η (ball 0 r) t (2 ^ m * t) b) ≤
      ENNReal.ofReal (Real.exp (A * β * m)) := by
  have hmt : t ≤ 2 ^ m * t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  have hopen : IsOpen (annulus (0 : Plane) (t / 6) (5 / 4 * (2 ^ m * t))) :=
    isOpen_annulus _ _ _
  have hsub : annulus (0 : Plane) (t / 6) (5 / 4 * (2 ^ m * t)) ⊆ ball 0 r := fun x hx =>
    hx.2.trans_le hm
  have hbd : ∀ b : Drift, BddAbove ((fun w => |ringLogMean t 0 w - ringLogMean (2 ^ m * t) 0 w|) ''
      posSols η b (annulus 0 (t / 6) (5 / 4 * (2 ^ m * t)))) :=
    ((hS η 0 _ (fun x => |x|) hη hopen
      (isConnected_ring (by linarith only [ht]) (by linarith only [ht, hmt]))
      (isBounded_ball.subset hsub) continuous_abs (posSols η) (Or.inl rfl) (2 ^ m * t)
      (by linarith only [ht, hmt])
      fun x hx => ⟨by linarith only [hx.1, ht, hmt], by linarith only [hx.2, ht, hmt]⟩).1 t ht
        fun x hx => ⟨by linarith only [hx.1, ht, hmt], by linarith only [hx.2, ht, hmt]⟩).1
  refine le_trans (eMom_mono fun b => ?_) ((h β hβ hβc).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr))))
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hβ)
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact le_csSup (hbd b) ⟨w, (hV η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _ hsub
      hopen w hw, rfl⟩
  · rintro _ ⟨w, -, rfl⟩
    exact abs_nonneg _

/-- The constants at the end, §9.3. -/
lemma centre_number_le {g p x K : ℝ} (hg : 0 < g) (hK : 1 ≤ K)
    (hx : x ≤ K * p ^ 2 * Real.log g⁻¹) :
    ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (K * g ^ (-(K * p ^ 2))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.log_inv] at hx
  have h1 : Real.exp x ≤ g ^ (-(K * p ^ 2)) := by
    rw [Real.rpow_def_of_pos hg, Real.exp_le_exp]
    linarith only [hx]
  exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hg.le _) hK)

lemma centre_sum_le {A B p L S i m : ℝ} (h1 : A * p * (i + 1) ≤ 41 * A * (p ^ 2 * L))
    (h2 : S ≤ 8 * (B * (p ^ 2 * L))) (h3 : A * p * (m + 1) ≤ 41 * A * (p ^ 2 * L))
    (h4 : 0 ≤ A * p) (h5 : 0 ≤ p ^ 2 * L) :
    A * (4 * p) * (i + 1) / 4 + S / 2 + A * (4 * p) * m / 4 ≤ (82 * A + 4 * B + 1) * p ^ 2 * L := by
  calc _ = A * p * (i + 1) + S / 2 + (A * p * (m + 1) - A * p) := by ring
    _ ≤ 82 * A * (p ^ 2 * L) + 4 * (B * (p ^ 2 * L)) + p ^ 2 * L := by
      linarith only [h1, h2, h3, h4, h5]
    _ = _ := by ring

end DensShellB

open DensShellB

/-- `u.s910.center`, (9.22), §9.3. -/
theorem Density.Center.proof_of (hP : Density.Shell.Stmt) (hU : Density.ShellSup.Stmt)
    (hG : Density.ShellLengths.Stmt) (hA : Density.RadialAnnulus.Stmt)
    (hC : Density.RadialCenter.Stmt) (hN : Density.Neighbors.Stmt) (hE : Density.SupMeasurable.Stmt)
    (hS : Density.RingSup.Stmt) : Density.Center.Stmt := by
  have hV := Density.SolutionRules.proof
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨CP, hP⟩ := hP μ Q hμ
  obtain ⟨γU, hγU, hU⟩ := hU
  obtain ⟨CG, γG, hγG, hG⟩ := exists_shells hG
  obtain ⟨C₀, PN, -, hN⟩ := hN μ Q hμ
  obtain ⟨CA, cA, hcA, hA⟩ := hA C₀
  obtain ⟨CC, cC, hcC, hC⟩ := hC C₀
  -- nonnegative constants
  obtain ⟨A, hA0, hCA, hCC⟩ : ∃ A : ℝ, 0 ≤ A ∧ CA ≤ A ∧ CC ≤ A :=
    ⟨max 0 (max CA CC), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨B, hB0, hCP⟩ : ∃ B : ℝ, 0 ≤ B ∧ CP ≤ B := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨82 * A + 4 * B + 1, fun p₀ hp₀ => ?_⟩
  obtain ⟨PP, hP⟩ := hP (4 * p₀) (by linarith only [hp₀])
  obtain ⟨α, hα1, hαA, hαC⟩ : ∃ α : ℝ, 1 ≤ α ∧ 4 * p₀ ≤ cA * α ∧ 4 * p₀ ≤ cC * α := by
    refine ⟨max 1 (max (4 * p₀ / cA) (4 * p₀ / cC)), le_max_left _ _, ?_, ?_⟩
    · rw [← div_le_iff₀' hcA]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [← div_le_iff₀' hcC]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsm := (UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ
    (((eventually_le hγU).and (eventually_le hγG)).and ((eventually_le one_pos).and
      (eventually_le_log_inv 1)))).and
    (UnderInduction.of_small (μ := μ) (Q := Q) (P₀ := 0) (e := 1 / 5) (by norm_num))
  refine ⟨_, ((hP.and (hN α hα1)).and hsm).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR ⟨⟨kP, kN⟩, kg, kη⟩ p hp r s k z σ hηr hrR hs hs1 hs2 hσ
  obtain ⟨-, ⟨e1, e2⟩, e3, -⟩ := kg 1
  obtain ⟨hg0, -, hg1, hL⟩ := kg r
  obtain ⟨hR0, -, hR1, -⟩ := kg R
  have H := hG η Q hη hQ e2
  obtain ⟨u1, u2, u3⟩ := hU η Q hη hQ e1 σ hσ
  have hr5 : 5 < r := by
    refine lt_of_le_of_lt ?_ hηr
    rw [le_inv_comm₀ (by norm_num) hη]; linarith only [kη]
  have hr0 : 0 < r := by linarith only [hr5]
  have hs0 : 0 < s := by linarith only [hs1, hr0]
  have hR' : 0 ≤ R := (pos_of_mul_pos_right (hr0.trans_le hrR) (pow_nonneg hR0.le 5)).le
  have hrR' : r ≤ R := hrR.trans (mul_le_of_le_one_left hR' (pow_le_one₀ hR0.le hR1))
  have hp1 : 1 ≤ p := hp.1
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hpp : p ≤ p ^ 2 := le_self_pow₀ hp1 two_ne_zero
  -- the centre zero
  have hF := (ring_ball_facts hS hη.le hr0 (f := fun x => σ * x) (by fun_prop) hs0 hs2).2.2
  have hF' : Measurable fun b : Drift => ENNReal.ofReal (Real.exp (p * centreSup' η r s σ 0 b)) :=
    (hF.const_mul p).exp.ennreal_ofReal
  have hshift : ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (p * sSup ((fun w =>
      σ * (Real.log (w (latticePoint z)) - ringLogMean s (latticePoint z) w)) ''
        posSols η b (ball (latticePoint z) r)))) ∂μ =
      eMom μ (fun b => p * centreSup' η r s σ 0 b) := by
    unfold eMom
    conv_rhs => rw [← hμ.stationary z]
    rw [lintegral_map hF' (Drift.continuous_shift _).measurable]
    refine lintegral_congr fun b => ?_
    rw [centreSup'_shift hV hs0.le]
    rfl
  rw [hshift]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log (coupling η Q r)⁻¹ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact zero_le_one.trans hL
  have hp2 : 0 ≤ p ^ 2 * Λ := mul_nonneg (sq_nonneg p) hΛ0
  have hpΛ : p * Λ ≤ p ^ 2 * Λ := mul_le_mul_of_nonneg_right hpp hΛ0
  have hAp : 0 ≤ A * p := mul_nonneg hA0 hp0
  have hK : 1 ≤ 82 * A + 4 * B + 1 := by linarith only [hA0, hB0]
  have hBp : 0 ≤ B * (p ^ 2 * Λ) := mul_nonneg hB0 hp2
  -- the number of octaves
  have hoct : ∀ m : ℕ, (2 : ℝ) ^ m ≤ 4 * (coupling η Q r ^ 22)⁻¹ → A * p * (m + 1) ≤
      41 * A * (p ^ 2 * Λ) := fun m hm => by
    have h1 := pow_two_le hg0 hL hm
    rw [← hΛ] at h1 hL
    calc A * p * (m + 1) ≤ A * p * (41 * Λ) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, hL]) hAp
      _ = 41 * A * (p * Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpΛ (mul_nonneg (Nat.ofNat_nonneg 41) hA0)
  have hinner : ∀ m : ℕ, 5 / 4 * (2 : ℝ) ^ m ≤ r → ∀ β : ℝ, 1 ≤ β → β ≤ 4 * p₀ →
      eMom μ (fun b => β * innerSup η r (2 ^ m) b) ≤
        ENNReal.ofReal (Real.exp (A * β * (m + 1))) := fun m hm β hβ hβ' => by
    refine eMom_innerSup_le (hC μ Q hμ η α 1 r m 0 hη.le (by linarith only [kη]) hα1 le_rfl
      one_le_two hr5.le (by rwa [mul_one]) fun t h0 h1 => kN t h0 (h1.trans ?_)) hβ
      (hβ'.trans hαC) hCC
    rw [mul_one]
    linarith only [hm, hrR', pow_pos (two_pos (α := ℝ)) m]
  have h12 : (coupling η Q r ^ 12)⁻¹ ≤ (coupling η Q r ^ 22)⁻¹ :=
    inv_anti₀ (pow_pos hg0 22) (pow_le_pow_of_le_one hg0.le hg1 (by norm_num))
  have hi0 : 0 < (coupling η Q r ^ 22)⁻¹ := inv_pos.2 (pow_pos hg0 22)
  obtain ⟨n, hn, hn'⟩ := H.exists_last r
  have hr0' := Shells.zero_le hη hQ e3 r
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- all lengths are at most a power of `g_r⁻¹`
    have h1 : s ≤ 4 * (coupling η Q r ^ 22)⁻¹ := by
      rcases le_or_gt (shellRadius η Q 0) r with h | h
      · have h2 := H.le_last hη hQ hn h
        have h3 : r ≤ 8 * ((coupling η Q r ^ 12)⁻¹ * (coupling η Q 1 ^ 10)⁻¹) := by
          have h4 : shellRadius η Q 0 ≤ 4 * (coupling η Q 1 ^ 10)⁻¹ := by
            have h5 := nextPowerTwo_lt (t := coupling η Q 1 ^ (-10 : ℝ))
              (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (kg 1).1 e3 (by norm_num))
            rw [rpow_neg_ten (kg 1).1] at h5
            have h6 : 0 < (coupling η Q 1 ^ 10)⁻¹ := inv_pos.2 (pow_pos (kg 1).1 10)
            simp only [shellRadius, rpow_neg_ten (kg 1).1]
            linarith only [h5, h6]
          calc r ≤ 2 * (coupling η Q r ^ 12)⁻¹ * shellRadius η Q 0 := h2
            _ ≤ 2 * (coupling η Q r ^ 12)⁻¹ * (4 * (coupling η Q 1 ^ 10)⁻¹) :=
              mul_le_mul_of_nonneg_left h4
                (mul_nonneg zero_le_two (inv_nonneg.2 (pow_nonneg hg0.le 12)))
            _ = _ := by ring
        have h7 : (coupling η Q 1 ^ 10)⁻¹ ≤ (coupling η Q r ^ 10)⁻¹ :=
          inv_anti₀ (pow_pos hg0 10) (pow_le_pow_left₀ hg0.le (coupling_le_one' hη hQ r) 10)
        have h8 : (coupling η Q r ^ 12)⁻¹ * (coupling η Q r ^ 10)⁻¹ =
            (coupling η Q r ^ 22)⁻¹ := by rw [← mul_inv, ← pow_add]
        have h9 : (coupling η Q r ^ 12)⁻¹ * (coupling η Q 1 ^ 10)⁻¹ ≤
            (coupling η Q r ^ 22)⁻¹ := by
          rw [← h8]
          exact mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (pow_nonneg hg0.le 12))
        linarith only [h3, h9, hs2]
      · linarith only [h, hr0', hs2, hr0]
    refine (eMom_mono fun b => mul_le_mul_of_nonneg_left
      (centreSup'_le_innerSup hE hS hη.le hr0 hs0 hs2 hσ b) hp0).trans ?_
    rw [hs] at h1 hs2 ⊢
    refine (hinner k (by linarith only [hs2, hr0]) p hp1 (by linarith only [hp.2, hp1])).trans
      (centre_number_le hg0 hK ?_)
    rw [← hΛ]
    have h2 := hoct k h1
    have h3 : 0 ≤ A * (p ^ 2 * Λ) := mul_nonneg hA0 hp2
    linarith only [h2, h3, hBp, hp2]
  · -- the shells in `B_r`
    have hns : shellRadius η Q n ≤ r / 4 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      have h1 := hn' i (Nat.lt_succ_self i)
      have h2 : (4 : ℝ) ≤ (shellCoupling η Q i ^ 2)⁻¹ := by
        have h3 := (H.num i).pos
        rw [le_inv_comm₀ (by norm_num) (pow_pos h3 2)]
        exact (pow_le_pow_left₀ h3.le (H.num i).small 2).trans (by norm_num)
      have h4 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans (H.num (i + 1)).radius_ge)
      change shellRadius η Q (i + 1) ≤ r / 4
      linarith only [h1, h4]
    have hrn := (H.num n).radius_ge
    obtain ⟨i₀, hi₀⟩ := H.pow 0
    obtain ⟨i, hi⟩ := H.pow n
    have hik : i ≤ k := by
      have : (2 : ℝ) ^ i ≤ 2 ^ k := by rw [← hi, ← hs]; linarith only [hns, hs1]
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    obtain ⟨m, hm⟩ : ∃ m : ℕ, s = 2 ^ m * shellRadius η Q n :=
      ⟨k - i, by rw [hs, hi, ← pow_add, Nat.sub_add_cancel hik]⟩
    have h00 : shellRadius η Q 0 ≤ r / 4 := (H.mono (Nat.zero_le n)).trans hns
    have hm2 : (2 : ℝ) ^ m ≤ 4 * (coupling η Q r ^ 22)⁻¹ := by
      have h1 := H.le_last hη hQ hn (by linarith only [hns, hr0])
      have h2 : 2 ^ m * shellRadius η Q n ≤
          2 * (coupling η Q r ^ 12)⁻¹ * shellRadius η Q n := by
        rw [← hm]; linarith only [h1, hs2, hr0]
      have h3 := le_of_mul_le_mul_right h2 (zero_lt_one.trans_le hrn)
      linarith only [h3, h12, hi0]
    -- the moments
    have h4p : 1 ≤ 4 * p := by linarith only [hp1]
    have h4p' : 4 * p ≤ 4 * p₀ := by linarith only [hp.2]
    have m1 := hinner i₀ (by rw [← hi₀]; linarith only [h00, hr0]) (4 * p) h4p h4p'
    rw [← hi₀] at m1
    have m3 := eMom_ringSup_le hS hV (r := r) hη.le (zero_lt_one.trans_le hrn)
      (by rw [← hm]; linarith only [hs2, hr0])
      (hA μ Q hμ η α _ m 0 hη.le hα1 hrn fun t h0 h1 =>
        kN t h0 (h1.trans (by rw [← hm]; linarith only [hs2, hr0, hrR'])))
      (β := 4 * p) h4p (h4p'.trans hαA) hCA
    rw [← hm] at m3
    have hΞ : ∀ j, Measurable fun b : Drift => shellSup η b Q j σ := fun j =>
      (u2 j).mono (Drift.sigma_le (measurableSet_shell η Q j)) le_rfl
    have m2 := eMom_shells_le (μ := μ) hΞ (fun e => u3 μ hμ e) n (2 * p)
      (c := fun j => B * (4 * p) ^ 2 * (shellCoupling η Q j *
        Real.log (shellCoupling η Q j)⁻¹)) fun j hj => by
        have h1 := kP j (H.shell_condition hη hQ (hn' j hj) hrR' hR1 hrR hR') (4 * p)
          ⟨h4p, h4p'⟩ σ hσ
        have e : (fun b : Drift => 2 * (2 * p * shellSup η b Q j σ)) =
            fun b : Drift => 4 * p * shellSup η b Q j σ := by funext b; ring
        rw [e]
        refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        have h2 := (H.num j).pos
        have h3 := (H.num j).log_ge
        rw [mul_assoc]
        gcongr
    have hsum := H.sum_le n
    have hlast : Real.log (shellCoupling η Q n)⁻¹ ≤ Λ := by
      rw [hΛ]
      exact Real.log_le_log (inv_pos.2 (H.num n).pos)
        (inv_anti₀ hg0 (coupling_anti hη hQ (by linarith only [hns, hr0])))
    have M1 : Measurable fun b : Drift => innerSup η r (shellRadius η Q 0) b :=
      (ring_ball_facts hS hη.le hr0 continuous_abs
        (zero_lt_one.trans_le (H.num 0).radius_ge) (by linarith only [h00, hr0])).2.2
    have M3 : Measurable fun b : Drift => ringSup η (ball 0 r) (shellRadius η Q n) s b :=
      ((ring_ball_facts hS hη.le hr0 continuous_abs hs0 hs2).1 _ (zero_lt_one.trans_le hrn)
        (by linarith only [hns, hr0])).2
    have hol := eMom_ends_le (μ := μ) (M1.const_mul p)
      (Finset.measurable_fun_sum (Finset.range n) fun j _ => (hΞ j).const_mul p)
      (M3.const_mul p) (by simpa only [mul_assoc] using m1)
      (by simpa only [Finset.mul_sum, mul_assoc] using m2) (by simpa only [mul_assoc] using m3)
    refine (eMom_mono fun b => ?_).trans (hol.trans (centre_number_le hg0 hK ?_))
    · have h1 := mul_le_mul_of_nonneg_left (centreSup'_le hE hS hV H hη.le hr0 hs0 hs2 hσ b hn'
        (by linarith only [hns, hr0]) fun j => (u1 b j).1) hp0
      refine h1.trans_eq ?_
      rw [mul_add, mul_add, Finset.mul_sum]
    · rw [← hΛ]
      have o1 := hoct i₀ (by rw [← hi₀]; exact hr0')
      have o3 := hoct m hm2
      have o2 : ∑ j ∈ Finset.range n, B * (4 * p) ^ 2 * (shellCoupling η Q j *
          Real.log (shellCoupling η Q j)⁻¹) / 2 ≤ 8 * (B * (p ^ 2 * Λ)) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (hsum.trans hlast)
          (mul_nonneg hB0 (sq_nonneg (4 * p)))
        linarith only [this]
      simpa only [mul_assoc] using centre_sum_le o1 o2 o3 hAp hp2

end PlanarDrift
