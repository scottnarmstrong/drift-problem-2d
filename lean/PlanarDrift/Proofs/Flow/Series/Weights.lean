module

public import PlanarDrift.Proofs.Bg.Lattice.Conv

/-! Weighted sums over `ℤ²` for the proof of `Flow.Series.Stmt` (§7.4): the sum `wsum a M Q`
of a positive function `Q` with the weight of exponent `a` and rate `1/20`, and its convolution with
the weight of a bond, which has the rate `1/10`. -/

public section

namespace PlanarDrift.FlowSeries

theorem weight_nonneg (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ M x := by
  unfold Bg.weight; positivity

theorem weight_mono {a a' : ℕ} {κ κ' M : ℝ} (ha : a' ≤ a) (hκ : κ' ≤ κ) (hM : 0 < M)
    (x : Fin 2 → ℤ) : Bg.weight a κ M x ≤ Bg.weight a' κ' M x := by
  have hn := norm_nonneg (latticePoint x)
  unfold Bg.weight
  gcongr
  linarith

theorem latticePoint_sub (x y : Fin 2 → ℤ) :
    latticePoint (x - y) = latticePoint x - latticePoint y := by
  ext i; simp [latticePoint]

theorem latticePoint_add (x y : Fin 2 → ℤ) :
    latticePoint (x + y) = latticePoint x + latticePoint y := by
  ext i; simp [latticePoint]

theorem weight_neg (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) :
    Bg.weight a κ M (-x) = Bg.weight a κ M x := by
  have : latticePoint (-x) = -latticePoint x := by ext i; simp [latticePoint]
  simp [Bg.weight, this]

theorem weight_sub_comm (a : ℕ) (κ M : ℝ) (x y : Fin 2 → ℤ) :
    Bg.weight a κ M (x - y) = Bg.weight a κ M (y - x) := by
  rw [← weight_neg, neg_sub]

/-- The constant of `Bg.LatticeSum.Stmt` and `Bg.LatticeConv.Stmt` for the rates in use. -/
structure ConvConst (C₀ : ℝ) : Prop where
  one_le : 1 ≤ C₀
  conv : ∀ (M : ℝ) (x : Fin 2 → ℤ) (a : ℕ), 1 ≤ M → a ≤ 1 →
    Summable (fun y => Bg.weight a (1 / 10) M (x - y) * Bg.weight 1 (1 / 20) M y) ∧
    ∑' y, Bg.weight a (1 / 10) M (x - y) * Bg.weight 1 (1 / 20) M y ≤
      C₀ * M * Bg.weight a (1 / 20) M x
  free : ∀ (M : ℝ) (x : Fin 2 → ℤ), 1 ≤ M →
    Summable (fun y => Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y) ∧
    ∑' y, Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y ≤
      C₀ * M * Bg.weight 0 (1 / 10) M x
  sum_zero : ∀ M : ℝ, 1 ≤ M → Summable (Bg.weight 0 (1 / 20) M) ∧
    ∑' y, Bg.weight 0 (1 / 20) M y ≤ C₀ * M ^ 2
  sum_one : ∀ M : ℝ, 1 ≤ M → Summable (Bg.weight 1 (1 / 20) M) ∧
    ∑' y, Bg.weight 1 (1 / 20) M y ≤ C₀ * M
  sum_slow : ∀ M : ℝ, 1 ≤ M → Summable (Bg.weight 0 (1 / 40) M) ∧
    ∑' y, Bg.weight 0 (1 / 40) M y ≤ C₀ * M ^ 2

theorem exists_convConst : ∃ C₀, ConvConst C₀ := by
  obtain ⟨C₁, h1⟩ := Bg.LatticeConv.proof (1 / 10) (by norm_num)
  obtain ⟨C₂, h2⟩ := Bg.LatticeConv.proof (1 / 4) (by norm_num)
  obtain ⟨C₃, h3⟩ := Bg.LatticeSum.proof (1 / 20) (by norm_num)
  obtain ⟨C₄, h4⟩ := Bg.LatticeSum.proof (1 / 40) (by norm_num)
  set C := max 1 (max (max C₁ C₂) (max C₃ C₄))
  have e1 : C₁ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have e2 : C₂ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have e3 : C₃ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have e4 : C₄ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, fun M x a hM ha => ?_, fun M x hM => ?_, fun M hM => ?_,
    fun M hM => ?_, fun M hM => ?_⟩
  · have h := (h1 M (1 / 20) x hM (by norm_num) (by norm_num)).1 a 1 (by omega) (by norm_num)
    rw [max_eq_right ha, min_eq_left ha] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have := weight_nonneg a (1 / 20) M x
    simp only [Bg.weightSum]
    gcongr
  · have h := (h2 M (1 / 10) x hM (by norm_num) (by norm_num)).1 1 0 (by norm_num) (by norm_num)
    refine ⟨h.1, h.2.trans ?_⟩
    have := weight_nonneg 0 (1 / 10) M x
    simp only [Bg.weightSum, max_eq_left zero_le_one, min_eq_right zero_le_one]
    gcongr
  · refine ⟨(h3 M 0 hM).1, (h3 M 0 hM).2.trans ?_⟩
    simp only [Bg.weightSum]
    gcongr
  · refine ⟨(h3 M 1 hM).1, (h3 M 1 hM).2.trans ?_⟩
    simp only [Bg.weightSum]
    gcongr
  · refine ⟨(h4 M 0 hM).1, (h4 M 0 hM).2.trans ?_⟩
    simp only [Bg.weightSum]
    gcongr

/-- The positive functions on `ℤ²` with a finite weighted sum. -/
structure Admissible (M : ℝ) (Q : (Fin 2 → ℤ) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ Q z
  summable : Summable fun z => Bg.weight 0 (1 / 20) M z * Q z

/-- The weighted sum of `Q` seen from `z`. -/
noncomputable def wsum (a : ℕ) (M : ℝ) (Q : (Fin 2 → ℤ) → ℝ) (z : Fin 2 → ℤ) : ℝ :=
  ∑' z', Bg.weight a (1 / 20) M (z - z') * Q z'

theorem wsum_def (a : ℕ) (M : ℝ) (Q : (Fin 2 → ℤ) → ℝ) (z : Fin 2 → ℤ) :
    wsum a M Q z = ∑' z', Bg.weight a (1 / 20) M (z - z') * Q z' := by rw [wsum]

variable {M C₀ : ℝ} {Q Q' : (Fin 2 → ℤ) → ℝ}

theorem Admissible.of_le (h : Admissible M Q) (h0 : ∀ z, 0 ≤ Q' z) {c : ℝ}
    (hle : ∀ z, Q' z ≤ c * Q z) : Admissible M Q' := by
  refine ⟨h0, Summable.of_nonneg_of_le (fun z => mul_nonneg (weight_nonneg _ _ _ _) (h0 z))
    (fun z => ?_) (h.summable.mul_left c)⟩
  calc _ ≤ Bg.weight 0 (1 / 20) M z * (c * Q z) :=
        mul_le_mul_of_nonneg_left (hle z) (weight_nonneg _ _ _ _)
    _ = _ := by ring

theorem Admissible.add (h : Admissible M Q) (h' : Admissible M Q') :
    Admissible M fun z => Q z + Q' z :=
  ⟨fun z => add_nonneg (h.nonneg z) (h'.nonneg z), by
    simpa only [mul_add] using h.summable.add h'.summable⟩

theorem Admissible.const_mul (h : Admissible M Q) {c : ℝ} (hc : 0 ≤ c) :
    Admissible M fun z => c * Q z :=
  h.of_le (fun z => mul_nonneg hc (h.nonneg z)) fun _ => le_rfl

theorem Admissible.summable_sub (h : Admissible M Q) (hM : 0 < M) (a : ℕ) (z : Fin 2 → ℤ) :
    Summable fun z' => Bg.weight a (1 / 20) M (z - z') * Q z' := by
  refine Summable.of_nonneg_of_le
    (fun z' => mul_nonneg (weight_nonneg _ _ _ _) (h.nonneg z')) (fun z' => ?_)
    (h.summable.mul_left (Real.exp (1 / 20 * ‖latticePoint z‖ / M)))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((weight_mono (Nat.zero_le a) le_rfl hM _).trans ?_)
    (h.nonneg z')
  simp only [Bg.weight, pow_zero, div_one]
  rw [← Real.exp_add, Real.exp_le_exp, latticePoint_sub]
  have h1 := norm_sub_norm_le (latticePoint z') (latticePoint z)
  rw [norm_sub_rev] at h1
  have h2 : (1 / 20 * ‖latticePoint z'‖) / M ≤
      (1 / 20 * ‖latticePoint z‖ + 1 / 20 * ‖latticePoint z - latticePoint z'‖) / M := by
    gcongr
    linarith
  rw [add_div] at h2
  linarith

theorem Admissible.wsum_nonneg (h : Admissible M Q) (a : ℕ) (z : Fin 2 → ℤ) :
    0 ≤ wsum a M Q z :=
  tsum_nonneg fun z' => mul_nonneg (weight_nonneg _ _ _ _) (h.nonneg z')

theorem wsum_mono (h : Admissible M Q) (h' : Admissible M Q') (hM : 0 < M)
    (hle : ∀ z, Q z ≤ Q' z) (a : ℕ) (z : Fin 2 → ℤ) : wsum a M Q z ≤ wsum a M Q' z :=
  (h.summable_sub hM a z).tsum_le_tsum
    (fun z' => mul_le_mul_of_nonneg_left (hle z') (weight_nonneg _ _ _ _)) (h'.summable_sub hM a z)

/-- The convolution of the weight of a bond with a weighted sum. -/
theorem conv_wsum (hC : ConvConst C₀) (h : Admissible M Q) (hM : 1 ≤ M) {a : ℕ} (ha : a ≤ 1)
    (z : Fin 2 → ℤ) :
    Summable (fun y => Bg.weight a (1 / 10) M (z - y) * wsum 1 M Q y) ∧
    ∑' y, Bg.weight a (1 / 10) M (z - y) * wsum 1 M Q y ≤ C₀ * M * wsum a M Q z := by
  have hM0 : 0 < M := by linarith
  set F : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p =>
    Bg.weight a (1 / 10) M (z - p.2) * (Bg.weight 1 (1 / 20) M (p.2 - p.1) * Q p.1) with hF
  have hF0 : 0 ≤ F := fun p => mul_nonneg (weight_nonneg _ _ _ _)
    (mul_nonneg (weight_nonneg _ _ _ _) (h.nonneg _))
  have key : ∀ x, Summable (fun y => F (x, y)) ∧
      ∑' y, F (x, y) ≤ C₀ * M * (Bg.weight a (1 / 20) M (z - x) * Q x) := by
    intro x
    obtain ⟨h1, h2⟩ := hC.conv M (z - x) a hM ha
    have e : (fun y => F (x, y)) = fun y => (Bg.weight a (1 / 10) M (z - x - (y - x)) *
        Bg.weight 1 (1 / 20) M (y - x)) * Q x := by
      funext y
      simp only [hF, sub_sub_sub_cancel_right, mul_assoc]
    have h3 := ((Equiv.subRight x).hasSum_iff.2 h1.hasSum).mul_right (Q x)
    simp only [Function.comp_def, Equiv.subRight_apply] at h3
    rw [e]
    refine ⟨h3.summable, h3.tsum_eq.trans_le ?_⟩
    calc _ ≤ C₀ * M * Bg.weight a (1 / 20) M (z - x) * Q x :=
          mul_le_mul_of_nonneg_right h2 (h.nonneg x)
      _ = _ := by ring
  have hs := h.summable_sub hM0 a z
  have hSF : Summable F := (summable_prod_of_nonneg hF0).2 ⟨fun x => (key x).1,
    Summable.of_nonneg_of_le (fun x => tsum_nonneg fun y => hF0 _) (fun x => (key x).2)
      (hs.mul_left (C₀ * M))⟩
  have e2 : ∀ y, ∑' x, F (x, y) = Bg.weight a (1 / 10) M (z - y) * wsum 1 M Q y := fun y => by
    simp only [hF, wsum]
    rw [tsum_mul_left]
  constructor
  · exact hSF.prod_symm.prod.congr fun y => e2 y
  · simp only [← e2]
    rw [hSF.tsum_comm (f := fun x y => F (x, y)), wsum, ← tsum_mul_left]
    exact hSF.prod.tsum_le_tsum (fun x => (key x).2) (hs.mul_left _)

end PlanarDrift.FlowSeries
