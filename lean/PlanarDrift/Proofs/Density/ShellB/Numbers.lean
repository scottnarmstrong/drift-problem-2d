module

public import PlanarDrift.Proofs.Bg.Basic.Disk
public import PlanarDrift.Proofs.Density.AssemblyShell
public import PlanarDrift.Proofs.Density.ShellB.Weights

/-! The lengths of one shell in the form in which the proofs of Steps 3 and 4 of Proposition 9.7 use
them
(§9.3), and the weight `ν = ν_r - ν_{r'}` with its representation of the averages
`M̄_r` and `M̄_{r'}` (§9.3). From `Density.ShellLengths.Stmt`, `Density.ShellWeight.Stmt`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift.DensShellB

/-- The numbers of the shell `j`, with `g = g_{r_j}`, `r = r_j`, `r' = r_{j+1}`. -/
structure Num (η Q C : ℝ) (j : ℕ) : Prop where
  pos : 0 < shellCoupling η Q j
  small : shellCoupling η Q j ≤ 1 / 100
  log_ge : 1 ≤ Real.log (shellCoupling η Q j)⁻¹
  radius_ge : 1 ≤ shellRadius η Q j
  radius_le : shellRadius η Q j ≤ shellRadius η Q (j + 1)
  radius_inv : (shellRadius η Q j)⁻¹ ≤ shellCoupling η Q j ^ 9
  tile_ge : 1 ≤ shellTile η Q j
  tile_dvd : ∃ n : ℕ, 1 ≤ n ∧ shellRadius η Q j = 16 * n * shellTile η Q j
  tile_dvd' : ∃ n : ℕ, 1 ≤ n ∧ shellRadius η Q (j + 1) = 16 * n * shellTile η Q j
  factor_ge : 8 ≤ shellFactor η Q j
  factor_le : shellFactor η Q j * shellTile η Q j ≤ shellCoupling η Q j ^ 2 * shellRadius η Q j
  outer : shellOuter η Q j = (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1)
  octaves : (shellOctaves η Q j : ℝ) ≤ C * Real.log (shellCoupling η Q j)⁻¹
  top_ge : (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) ≤
    shellOctave η Q j (shellOctaves η Q j)
  top_lt : shellOctave η Q j (shellOctaves η Q j) <
    2 * (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1)

lemma rpow_neg_two {g : ℝ} (hg : 0 < g) : g ^ (-2 : ℝ) = (g ^ 2)⁻¹ := by
  rw [Real.rpow_neg hg.le]; norm_cast

lemma rpow_neg_ten {g : ℝ} (hg : 0 < g) : g ^ (-10 : ℝ) = (g ^ 10)⁻¹ := by
  rw [Real.rpow_neg hg.le]; norm_cast

lemma rpow_neg_five {g : ℝ} (hg : 0 < g) : g ^ (-5 : ℝ) = (g ^ 5)⁻¹ := by
  rw [Real.rpow_neg hg.le]; norm_cast

lemma coupling_le_one' {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) (r : ℝ) :
    coupling η Q r ≤ coupling η Q 1 := by
  rcases le_total r 1 with h | h
  · simp only [coupling, max_eq_left h, max_self, le_refl]
  · exact coupling_anti hη hQ h

lemma exists_num (hG : Density.ShellLengths.Stmt) : ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ η Q : ℝ,
    0 < η → 0 < Q → coupling η Q 1 ≤ γ → ∀ j, Num η Q C j := by
  obtain ⟨C, γ, hγ, hG⟩ := hG
  refine ⟨max C 0, min γ (1 / 100), le_max_right _ _, by positivity, fun η Q hη hQ hc j => ?_⟩
  obtain ⟨-, -, hG⟩ := hG η Q hη hQ (hc.trans (min_le_left _ _))
  obtain ⟨⟨i, hi⟩, l0, l1, l2, ⟨k, hk, hk'⟩, l3, l4, -, l5, l6, l7, -⟩ :=
    hG j _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨⟨i', hi'⟩, -⟩ := hG (j + 1) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  have hg : 0 < shellCoupling η Q j := coupling_pos hη hQ _
  have hg1 : shellCoupling η Q j ≤ 1 / 100 :=
    (coupling_le_one' hη hQ _).trans (hc.trans (min_le_right _ _))
  obtain ⟨m, hm, -⟩ := exists_ratio hg (by linarith) ⟨i, hi⟩ ⟨i', hi'⟩ l1 l2
  rw [rpow_neg_ten hg] at l0
  obtain ⟨g, hgdef⟩ : ∃ g, g = shellCoupling η Q j := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = shellRadius η Q j := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = shellTile η Q j := ⟨_, rfl⟩
  have hFdef : shellFactor η Q j = (g ^ 2)⁻¹ := by
    rw [shellFactor, ← hgdef, rpow_neg_two (hgdef ▸ hg)]
  have hr1 : 1 ≤ r := by rw [hr, hi]; exact one_le_pow₀ (by norm_num)
  have hL : 1 ≤ Real.log g⁻¹ := by
    rw [Real.le_log_iff_exp_le (by rw [hgdef]; positivity)]
    have : (100 : ℝ) ≤ g⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by rw [hgdef]; exact hg), hgdef]; linarith
    linarith [Real.exp_one_lt_d9]
  rw [← hgdef, ← hr] at l0
  rw [← hgdef, ← hr, ← hh] at l3 l4
  rw [← hr, ← hh] at hk'
  rw [← hgdef] at hg hg1
  have hrg : 1 / 2 ≤ g ^ 10 * r := by
    rw [div_le_iff₀ two_pos, inv_le_iff_one_le_mul₀ (by positivity)] at l0
    linarith
  have hh1 : 1 ≤ h := by
    have h1 : 1 / 2 ≤ g ^ 6 * (g ^ 4 * r) := by
      linarith [show g ^ 6 * (g ^ 4 * r) = g ^ 10 * r by ring]
    have h2 : g ^ 6 ≤ 1 / 4 := (pow_le_pow_left₀ hg.le hg1 6).trans (by norm_num)
    have h3 : 0 < g ^ 4 * r := by positivity
    nlinarith
  have hn : r = 16 * (2 ^ (k - 4) : ℕ) * h := by
    rw [hk', show (16 : ℝ) = 2 ^ 4 by norm_num]
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hk]
  refine ⟨hgdef ▸ hg, hgdef ▸ hg1, hgdef ▸ hL, hr ▸ hr1, ?_, ?_, hh ▸ hh1,
    ⟨2 ^ (k - 4), Nat.one_le_two_pow, hr ▸ hh ▸ hn⟩,
    ⟨2 ^ m * 2 ^ (k - 4), Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩, ?_, ?_, ?_, ?_, l6, l7⟩
  · rw [hm]
    exact le_mul_of_one_le_left (by rw [← hr]; linarith) (one_le_pow₀ (by norm_num))
  · rw [← hr, ← hgdef, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [show g ^ 10 * r = g * (g ^ 9 * r) by ring, show 0 < g ^ 9 * r by positivity]
  · rw [hm, ← hr, ← hh, hn]; push_cast; ring
  · rw [hFdef, le_inv_comm₀ (by norm_num) (by positivity)]
    exact (pow_le_pow_left₀ hg.le hg1 2).trans (by norm_num)
  · rw [hFdef, ← hgdef, ← hr, ← hh, inv_mul_le_iff₀ (by positivity)]
    linarith [show g ^ 2 * (g ^ 2 * r) = g ^ 4 * r by ring]
  · rw [shellOuter, ← hgdef, rpow_neg_two hg]
  · rw [← hgdef] at l5 ⊢
    exact l5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-! ### The support of the weight -/

/-- The points `a` with `9 r_j/20 < |a| < 21 r_{j+1}/20`, which contain the support of `ν`. -/
@[expose] def zone (η Q : ℝ) (j : ℕ) : Set Plane :=
  {a | 9 / 20 * shellRadius η Q j < ‖a‖ ∧ ‖a‖ < 21 / 20 * shellRadius η Q (j + 1)}

/-- The closed annulus `{2 r_j/5 ≤ |x| ≤ 11 r_{j+1}/10}`. -/
@[expose] def ring (η Q : ℝ) (j : ℕ) : Set Plane :=
  {x | ‖x‖ ∈ Icc (2 / 5 * shellRadius η Q j) (11 / 10 * shellRadius η Q (j + 1))}

lemma isOpen_shell (η Q : ℝ) (j : ℕ) : IsOpen (shell η Q j) := isOpen_annulus _ _ _

variable {η Q C : ℝ} {j : ℕ}

lemma isCompact_ring (η Q : ℝ) (j : ℕ) : IsCompact (ring η Q j) :=
  (isCompact_closedBall (0 : Plane) (11 / 10 * shellRadius η Q (j + 1))).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun x hx => by
      rw [mem_closedBall, dist_zero_right]; exact hx.2

/-- The tile is small, since `8 h ≤ F h ≤ g² r_j`. -/
lemma Num.tile_le (H : Num η Q C j) : shellTile η Q j ≤ 1 / 20 * shellRadius η Q j := by
  have h1 := mul_le_mul_of_nonneg_right H.factor_ge (zero_le_one.trans H.tile_ge)
  have h2 : shellCoupling η Q j ^ 2 ≤ 1 / 10 :=
    (pow_le_pow_left₀ H.pos.le H.small 2).trans (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans H.radius_ge)
  linarith [H.factor_le, H.radius_ge]

lemma Num.closedBall_subset_ring (H : Num η Q C j) {a : Plane} (ha : a ∈ zone η Q j) :
    closedBall a (shellTile η Q j) ⊆ ring η Q j := fun x hx => by
  have h1 := H.tile_le
  have h2 := H.radius_le
  rw [mem_closedBall, dist_eq_norm] at hx
  have h3 := norm_sub_norm_le a x
  have h4 := norm_sub_norm_le x a
  rw [norm_sub_rev] at h3
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma Num.ring_subset_shell (H : Num η Q C j) : ring η Q j ⊆ shell η Q j := fun x hx => by
  have h2 : shellCoupling η Q j ^ 2 ≤ 1 / 10 :=
    (pow_le_pow_left₀ H.pos.le H.small 2).trans (by norm_num)
  have hr := H.radius_ge
  have hr' := H.radius_le
  have h3 : 2 ≤ (shellCoupling η Q j ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos H.pos 2)]; linarith
  constructor
  · rw [dist_zero_right]
    nlinarith [hx.1]
  · rw [dist_zero_right, rpow_neg_two H.pos]
    nlinarith [hx.2]

lemma Num.le_outer (H : Num η Q C j) : 10000 * shellRadius η Q (j + 1) ≤ shellOuter η Q j := by
  have hr' := H.radius_ge.trans H.radius_le
  rw [H.outer]
  gcongr
  rw [le_inv_comm₀ (by norm_num) (pow_pos H.pos 2)]
  exact (pow_le_pow_left₀ H.pos.le H.small 2).trans (by norm_num)

lemma Num.shell_subset (H : Num η Q C j) : shell η Q j ⊆ ball 0 (shellOuter η Q j) := fun x hx => by
  rw [mem_ball, H.outer, ← rpow_neg_two H.pos]
  exact hx.2

/-- The disks `B_{Fh}(a)` lie in `B_d`. -/
lemma Num.ball_subset (H : Num η Q C j) {a : Plane}
    (ha : ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1)) :
    ball a (shellFactor η Q j * shellTile η Q j) ⊆ ball 0 (shellOuter η Q j) := by
  refine ball_subset_ball' ?_
  have h2 : shellCoupling η Q j ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ H.pos.le H.small 2).trans (by norm_num)
  have hr := H.radius_ge
  rw [dist_zero_right]
  nlinarith [H.factor_le, H.le_outer, H.radius_le]

lemma isWeight_shell (hW : Density.ShellWeight.Stmt) (H : Num η Q C j) :
    IsWeight (shellWeight η Q j) (zone η Q j) := by
  obtain ⟨_, hW⟩ := hW
  have hh := zero_lt_one.trans_le H.tile_ge
  have hr := H.radius_ge
  have hr' := H.radius_le
  obtain ⟨n, hn, e⟩ := H.tile_dvd
  obtain ⟨n', hn', e'⟩ := H.tile_dvd'
  obtain ⟨a1, a2, a3, -, a5, -⟩ := hW _ _ n hh hn e
  obtain ⟨b1, b2, b3, -, b5, -⟩ := hW _ _ n' hh hn' e'
  refine ⟨⟨_, _, fun a => rfl, ⟨a1, b1⟩, fun a => ⟨a2 a, b2 a⟩, ⟨a3, b3⟩, fun a ha => ?_⟩⟩
  constructor
  · by_contra h
    exact ha ⟨(a5 a h).1, (a5 a h).2.trans_le (by linarith)⟩
  · by_contra h
    exact ha ⟨lt_of_le_of_lt (by linarith) (b5 a h).1, (b5 a h).2⟩

/-- `M̄_r(w) - M̄_{r'}(w)` is the integral of `ν(a) M_h(a; w)`, §9.3. -/
lemma ringLogMean_sub_eq (hW : Density.ShellWeight.Stmt) (H : Num η Q C j) {w : Plane → ℝ}
    (hw : ContinuousOn w (ring η Q j)) (hpos : ∀ x ∈ ring η Q j, 0 < w x) :
    ringLogMean (shellRadius η Q j) 0 w - ringLogMean (shellRadius η Q (j + 1)) 0 w =
      ∫ a, shellWeight η Q j a * logMean (shellTile η Q j) a w := by
  have hν := isWeight_shell hW H
  obtain ⟨_, hW⟩ := hW
  have hh := zero_lt_one.trans_le H.tile_ge
  have hr := H.radius_ge
  have hr' := H.radius_le
  obtain ⟨n, hn, e⟩ := H.tile_dvd
  obtain ⟨n', hn', e'⟩ := H.tile_dvd'
  obtain ⟨a1, a2, a3, -, a5, a6, -⟩ := hW _ _ n hh hn e
  obtain ⟨b1, b2, b3, -, b5, b6, -⟩ := hW _ _ n' hh hn' e'
  rw [a6 w (hw.mono fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩)
      fun x h1 h2 => hpos x ⟨h1, h2.trans (by linarith)⟩,
    b6 w (hw.mono fun x hx => ⟨le_trans (by linarith) hx.1, hx.2⟩)
      fun x h1 h2 => hpos x ⟨le_trans (by linarith) h1, h2⟩]
  obtain ⟨F, M, hF, hFM⟩ := logMean_facts (isCompact_ring η Q j) hh
    (fun a ha => H.closedBall_subset_ring ha) hw hpos
  have key : ∀ N : Plane → ℝ, Continuous N → (∀ a, 0 ≤ N a) → ∫ a, N a = 1 →
      (∀ a, a ∉ zone η Q j → N a = 0) →
      Integrable fun a => N a * logMean (shellTile η Q j) a w := by
    intro N h1 h2 h3 h4
    have e : (fun a => N a * logMean (shellTile η Q j) a w) = fun a => N a * F a := by
      funext a
      by_cases ha : a ∈ zone η Q j
      · rw [(hFM a ha).1]
      · rw [h4 a ha, zero_mul, zero_mul]
    refine ((integrable_of_integral_eq_one h3).mul_const M).mono' ?_ (.of_forall fun a => ?_)
    · rw [e]; exact (h1.measurable.mul hF).aestronglyMeasurable
    · by_cases ha : a ∈ zone η Q j
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h2 a)]
        exact mul_le_mul_of_nonneg_left (hFM a ha).2 (h2 a)
      · rw [h4 a ha]; simp
  rw [← integral_sub]
  · congr 1; funext a; rw [shellWeight]; ring
  · refine key _ a1 a2 a3 fun a ha => ?_
    by_contra h
    exact ha ⟨(a5 a h).1, (a5 a h).2.trans_le (by linarith)⟩
  · refine key _ b1 b2 b3 fun a ha => ?_
    by_contra h
    exact ha ⟨lt_of_le_of_lt (by linarith) (b5 a h).1, (b5 a h).2⟩

end PlanarDrift.DensShellB
