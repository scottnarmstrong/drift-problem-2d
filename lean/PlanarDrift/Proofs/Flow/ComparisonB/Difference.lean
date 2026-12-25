module

public import PlanarDrift.Proofs.Flow.ComparisonB.Tools
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Model1

/-! Target `Flow.Difference.Stmt` (7.30), §7.7. With `U` the square of side `ℓ`,
`m = ⨍_U h` and `h̃ = h - m` the source is `ω (w - w̄)`, `w = u - m - 𝖯^U h̃`,
`w̄ = 𝖧h - m - 𝖧^U h̃`, and both functions are exponentially small near `0`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open FlowClose KilledB

/-- The bounds in `L²(U)` of `w` and `w̄`, §7.7, as an inequality between numbers. -/
private theorem size_bound {C CR E S ℓ Fh : ℝ} {n : ℕ} (hC : 1 ≤ C) (hCR : 0 ≤ CR) (hE : 1 ≤ E)
    (hS : 0 ≤ S) (hℓ : 1 ≤ ℓ) (hF : Fh = CR * ℓ ^ n * (E * S + S) + 2 * ℓ * S) :
    (E * S + ℓ * Fh + ℓ * (2 * Fh) + C * E * (ℓ * (2 * Fh))) +
      (C * E * S + ℓ * Fh + C * E * (ℓ * (2 * Fh))) ≤
      (2 * C + 16 * C * (CR + 1)) * ℓ ^ (n + 2) * E ^ 2 * S := by
  have hp : 1 ≤ ℓ ^ n := one_le_pow₀ hℓ
  have h1 : Fh ≤ 2 * (CR + 1) * ℓ ^ (n + 1) * E * S := by
    have a1 : CR * ℓ ^ n * (E * S + S) ≤ CR * ℓ ^ (n + 1) * (2 * (E * S)) := by
      have : S ≤ E * S := le_mul_of_one_le_left hS hE
      gcongr
      · omega
      · linarith
    have a2 : 2 * ℓ * S ≤ 2 * ℓ ^ (n + 1) * (E * S) := by
      have b1 : ℓ ≤ ℓ ^ (n + 1) := le_self_pow₀ hℓ n.succ_ne_zero
      have b2 : S ≤ E * S := le_mul_of_one_le_left hS hE
      gcongr
    rw [hF]
    calc _ ≤ _ := add_le_add a1 a2
      _ = _ := by ring
  have hF0 : 0 ≤ Fh := by rw [hF]; positivity
  have hCE : 1 ≤ C * E := one_le_mul_of_one_le_of_one_le hC hE
  have h2 : ℓ * Fh ≤ C * E * (ℓ * Fh) := le_mul_of_one_le_left (by positivity) hCE
  have h3 : ℓ * Fh ≤ 2 * (CR + 1) * ℓ ^ (n + 2) * E * S := by
    calc ℓ * Fh ≤ ℓ * (2 * (CR + 1) * ℓ ^ (n + 1) * E * S) := by gcongr
      _ = _ := by ring
  have h4 : C * E * (ℓ * Fh) ≤ 2 * C * (CR + 1) * ℓ ^ (n + 2) * E ^ 2 * S := by
    calc C * E * (ℓ * Fh) ≤ C * E * (2 * (CR + 1) * ℓ ^ (n + 2) * E * S) := by gcongr
      _ = _ := by ring
  have h5 : E * S ≤ C * (ℓ ^ (n + 2) * E ^ 2 * S) := by
    have b1 : 1 ≤ ℓ ^ (n + 2) := one_le_pow₀ hℓ
    have b2 : E ≤ E ^ 2 := le_self_pow₀ hE two_ne_zero
    calc E * S ≤ E ^ 2 * S := by gcongr
      _ ≤ ℓ ^ (n + 2) * (E ^ 2 * S) := le_mul_of_one_le_left (by positivity) b1
      _ ≤ C * (ℓ ^ (n + 2) * (E ^ 2 * S)) := le_mul_of_one_le_left (by positivity) hC
      _ = _ := by ring
  have h6 : C * E * S ≤ C * (ℓ ^ (n + 2) * E ^ 2 * S) := by
    have b1 : 1 ≤ ℓ ^ (n + 2) := one_le_pow₀ hℓ
    have b2 : E ≤ E ^ 2 := le_self_pow₀ hE two_ne_zero
    calc C * E * S ≤ C * (E ^ 2 * S) := by rw [mul_assoc]; gcongr
      _ ≤ C * (ℓ ^ (n + 2) * (E ^ 2 * S)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) b1) (by positivity)
      _ = _ := by ring
  calc _ = E * S + C * E * S + 4 * (ℓ * Fh) + 4 * (C * E * (ℓ * Fh)) := by ring
    _ ≤ C * (ℓ ^ (n + 2) * E ^ 2 * S) + C * (ℓ ^ (n + 2) * E ^ 2 * S) +
        8 * (2 * C * (CR + 1) * ℓ ^ (n + 2) * E ^ 2 * S) := by linarith
    _ = _ := by ring

/-- Subtracting a constant `m` and the solution with zero boundary values and the source `h - m`
leaves a solution of the homogeneous equation. -/
private theorem homogeneous {U : Set Plane} {η θ m : ℝ} {b : Plane → Plane} {u h K : Plane → ℝ}
    {p q : Plane → Plane} (hUo : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hcst : IsH1 U (fun _ => m) 0) (hu : IsH1 U u p) (hh : MemLp h 2 (volume.restrict U))
    (h1 : IsWeakDriftSol U η b θ (fun x => θ * h x) u p) (hK : IsH1 U K q)
    (h2 : IsWeakDriftSol U η b θ (fun x => θ * (h x - m)) K q) :
    ∃ q', IsH1 U (fun x => u x - m - K x) q' ∧
      IsWeakDriftSol U η b θ 0 (fun x => u x - m - K x) q' := by
  have k2 := weakSol_add hUo hb hb1 hu (hcst.const_smul (-1)) (hh.const_mul θ)
    ((hcst.memLp.const_mul θ).const_mul (-1)) h1 (weakSol_const_mul (-1)
      (weakSol_const (U := U) (η := η) (b := b) (θ := θ) m))
  have e1 : (fun x => u x + ((-1 : ℝ) • fun _ : Plane => m) x) = fun x => u x - m := by
    funext x; simp [sub_eq_add_neg]
  have e2 : (fun x => p x + ((-1 : ℝ) • (0 : Plane → Plane)) x) =
    fun x => p x - (0 : Plane → Plane) x := by funext x; simp
  rw [e1, e2] at k2
  have k3 := weakSol_congr_rhs (g := fun x => θ * (h x - m)) k2 fun x => by ring
  exact ⟨_, (hu.sub hcst).sub hK, weakSol_sub hUo hb hb1 (isH1Loc_of_isH1 (hu.sub hcst))
    (isH1Loc_of_isH1 hK) k3 h2⟩

/-- The end of the estimate. -/
private theorem final_bound {F CM Bω CD cD c C S ℓ : ℝ} {CR nC : ℕ} (hCM : 0 < CM) (hB : 0 ≤ Bω)
    (hC : 1 ≤ C) (hS : 0 ≤ S) (hℓ : 1 ≤ ℓ) (hc : 3 * c ≤ cD) (hn : CR + 2 ≤ nC)
    (h : F ≤ CM * Bω * (max CD 0 * Real.exp (-(cD * ℓ)) *
      ((2 * C + 16 * C * (CR + 1)) * ℓ ^ (CR + 2) * Real.exp (c * (ℓ + 2)) ^ 2 * S))) :
    F ≤ CM * Bω * (max CD 0 * ((2 * C + 16 * C * (CR + 1)) * Real.exp (4 * c))) * ℓ ^ nC *
      Real.exp (-(c * ℓ)) * S := by
  refine h.trans ?_
  have hC0 : 0 < C := by linarith
  have hQE : Real.exp (-(cD * ℓ)) * Real.exp (c * (ℓ + 2)) ^ 2 ≤
      Real.exp (4 * c) * Real.exp (-(c * ℓ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hℓ)
    push_cast
    linarith only [this]
  calc _ = CM * Bω * (max CD 0 * (2 * C + 16 * C * (CR + 1))) * ℓ ^ (CR + 2) *
        (Real.exp (-(cD * ℓ)) * Real.exp (c * (ℓ + 2)) ^ 2) * S := by ring
    _ ≤ CM * Bω * (max CD 0 * (2 * C + 16 * C * (CR + 1))) * ℓ ^ nC *
        (Real.exp (4 * c) * Real.exp (-(c * ℓ))) * S := by
      have hA : 0 ≤ CM * Bω * (max CD 0 * (2 * C + 16 * C * (CR + 1))) :=
        mul_nonneg (mul_nonneg hCM.le hB) (mul_nonneg (le_max_right _ _)
          (add_nonneg (mul_nonneg zero_le_two hC0.le) (mul_nonneg (mul_nonneg
            (Nat.ofNat_nonneg 16) hC0.le) (add_nonneg (Nat.cast_nonneg CR) zero_le_one))))
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ hn) hA) hQE
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (mul_nonneg hA (pow_nonneg (zero_le_one.trans hℓ) _))) hS
    _ = _ := by ring

/-- (7.30), §7.7. -/
theorem Flow.Difference.proof_of (hD : Killed.Data.Stmt) : Flow.Difference.Stmt := by
  obtain ⟨δD, CD, cD, hδD, hcD, hDec⟩ := Flow.Decay.proof
  obtain ⟨δR, CR, hδR, hReg⟩ := Flow.Regular.proof_of TK.Primal.proof Excess.LocalGauge.proof
    Gauge.Density.proof Gauge.Residual.proof Flow.CellSquare.proof
  obtain ⟨CP, hPat⟩ := Flow.Patch.proof
  obtain ⟨C, c₁, hC, hc₁, hFree⟩ := exists_free_bounds
  obtain ⟨c₂, hc₂, hSol⟩ := exists_free_sol hD
  obtain ⟨CM, hCM, hMul⟩ := exists_mulSource
  set c := min (cD / 3) (min c₁ c₂) with hcdef
  have hc : 0 < c := by positivity
  have hcD3 : 3 * c ≤ cD := by have := min_le_left (cD / 3) (min c₁ c₂); linarith
  have hcc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (lt_min hδD hδR) (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨c, max n₀ (max CP (CR + 2)), hc, fun ω hω => ?_⟩
  obtain ⟨Bω, hBω0, hBω⟩ := exists_test_bound hω.test
  refine ⟨CM * Bω * (max CD 0 * ((2 * C + 16 * C * (CR + 1)) * Real.exp (4 * c))),
    fun a σ δ θ b ℓ ha hb hb1 hσ hθ hodd hℓ hδ hδℓ hg N u p S hS hN hum hNS hI hu hsol => ?_⟩
  set nC := max n₀ (max CP (CR + 2)) with hnC
  -- numbers
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ3]
  have hℓ0 : (0 : ℝ) < ℓ := by linarith only [hℓ3]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hpow : ∀ k ≤ nC, (ℓ : ℝ) ^ k * δ ≤ 1 := fun k hk =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ1 hk) hδ).trans hδℓ
  have hδsmall : δ ≤ min δD δR := by
    have h1 := hpow n₀ (le_max_left _ _)
    have h2 : (3 : ℝ) ^ n₀ * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hℓ3 n₀) hδ).trans h1
    refine le_trans ?_ hn₀.le
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have hσ0 : 0 < σ := by linarith only [hσ.1]
  have hr : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hr2 : (√σ ^ 2)⁻¹ = σ⁻¹ := by rw [Real.sq_sqrt hσ0.le]
  -- squares
  set U := openSquare (0 : Plane) ℓ with hU
  have hUo : IsOpen U := LocalSpace.isOpen_square 0 _
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUV : U ⊆ openSquare 0 (ℓ + 2) := fun x hx i => (hx i).trans (by linarith only)
  have hgU : IsGoodCells a b σ δ 0 ℓ := hg.sub (fun _ => 1) (fun _ => by omega) fun i => by
    push_cast; simp; ring
  have huU := hu.mono hUo hUV
  -- the function `h`
  set h : Plane → ℝ := fun x => θ * N x + (1 - θ) * u x with hh
  have hhm : Measurable h := (hN.continuous.measurable.const_mul _).add (hum.const_mul _)
  obtain ⟨hIh, hIu⟩ := lintegral_mix_le hθ (h := h) (fun _ => rfl) hI
  have hNH := LocalSpace.isH1_of_contDiff hN 0 ℓ
  have hhH : IsH1 U h (fun x => θ • ∇ N x + (1 - θ) • p x) :=
    LocalSpace.isH1_add (LocalSpace.isH1_smul θ hNH) (LocalSpace.isH1_smul (1 - θ) huU)
  set E := Real.exp (c * (ℓ + 2)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEU : Real.exp (c * ℓ) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only) hc.le)
  set Fh := (CR : ℝ) * (ℓ : ℝ) ^ CR * (E * S + S) + 2 * ℓ * S with hFh
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hCR : 0 ≤ (CR : ℝ) * (ℓ : ℝ) ^ CR :=
    mul_nonneg (Nat.cast_nonneg CR) (pow_nonneg hℓ0.le CR)
  have hES : 0 ≤ E * S := mul_nonneg hE0 hS
  have hCRS : 0 ≤ (CR : ℝ) * (ℓ : ℝ) ^ CR * (E * S + S) := mul_nonneg hCR (add_nonneg hES hS)
  have h2ℓS : 0 ≤ 2 * (ℓ : ℝ) * S := mul_nonneg (mul_nonneg zero_le_two hℓ0.le) hS
  have hF0 : 0 ≤ Fh := add_nonneg hCRS h2ℓS
  have b1 : eLpNorm u 2 (volume.restrict (openSquare 0 (ℓ + 2))) ≤ ENNReal.ofReal (E * S) := by
    refine eLpNorm_le_of_lintegral hES hum.aestronglyMeasurable
      ((lintegral_square_le hc.le u).trans ((mul_le_mul_right hIu _).trans ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hE1 two_ne_zero) (sq_nonneg S)
  clear_value E
  have b1U : eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal (E * S) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)).trans b1
  have b2 : funNorm (1 / 10) 0 ℓ u p ≤ ENNReal.ofReal (CR * (ℓ : ℝ) ^ CR * (E * S + S)) := by
    refine (hReg a σ θ S b 0 ℓ ha hb hb1 hσ hθ hodd hℓ
      (hg.mono (hδsmall.trans (min_le_right _ _))) N u p hN hNS hu hsol).trans ?_
    rw [ENNReal.ofReal_mul (p := CR * (ℓ : ℝ) ^ CR) hCR, ENNReal.ofReal_add hES hS]
    exact mul_le_mul_right (add_le_add b1 le_rfl) _
  have b3 : funNorm (1 / 10) 0 ℓ h (fun x => θ • ∇ N x + (1 - θ) • p x) ≤ ENNReal.ofReal Fh := by
    refine (LocalSpace.funNorm_add_le (s := 1 / 10) (LocalSpace.isH1_smul θ hNH)
      (LocalSpace.isH1_smul (1 - θ) huU)).trans ?_
    have h1 := funNorm_contDiff hℓ1 hN fun x hx => hNS x (hUV hx)
    have hle : ∀ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |t| ≤ 1 := fun t ht => by
      rw [abs_of_nonneg ht.1, ENNReal.ofReal_le_one]; exact ht.2
    rw [hFh, add_comm, ENNReal.ofReal_add hCRS h2ℓS]
    refine add_le_add ?_ ?_
    · have hθ' : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hθ.2, sub_le_self 1 hθ.1⟩
      exact (LocalSpace.funNorm_smul_le _ _ _ _ _ _).trans
        ((mul_le_of_le_one_left' (hle _ hθ')).trans b2)
    · exact (LocalSpace.funNorm_smul_le _ _ _ _ _ _).trans
        ((mul_le_of_le_one_left' (hle _ hθ)).trans h1)
  -- the mean
  set m := ⨍ y in U, h y with hm
  have b4 : |m| ≤ Fh := abs_average_le hℓ0 hhH.memLp hF0 (le_self_add.trans b3)
  clear_value Fh
  set ht : Plane → ℝ := fun x => h x - m with hht
  have hcst : IsH1 U (fun _ => m) 0 := by
    have := LocalSpace.isFiniteMeasure_restrict (0 : Plane) (ℓ : ℝ)
    exact IsH1.const m
  have htH : IsH1 U ht (fun x => (θ • ∇ N x + (1 - θ) • p x) - (0 : Plane → Plane) x) :=
    hhH.sub hcst
  have htm : Measurable ht := hhm.sub_const m
  have c1 : funNorm (1 / 10) 0 ℓ (fun _ => m) 0 ≤ ENNReal.ofReal Fh :=
    (funNorm_const hℓ0 m).trans (ENNReal.ofReal_le_ofReal b4)
  have b5 : funNorm (1 / 10) 0 ℓ ht (fun x => (θ • ∇ N x + (1 - θ) • p x) -
      (0 : Plane → Plane) x) ≤ ENNReal.ofReal (2 * Fh) := by
    refine (funNorm_sub_le hhH hcst).trans ((add_le_add b3 c1).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hF0 hF0]; ring_nf
  have b6 := eLpNorm_le_funNorm hℓ0 b5
  have c2 := eLpNorm_le_funNorm hℓ0 c1
  -- the two resolvents in `U`
  obtain ⟨-, pP, hP1, hP2⟩ := exists_killed_sol hUo hb hb1 a one_pos htH.memLp
  obtain ⟨-, pH, hH1, hH2⟩ := exists_killed_sol hUo hb hb1 0 hr htH.memLp
  obtain ⟨pF, hF1, hF2⟩ := hSol σ c ℓ b h hσ hc.le hcc2 hb hb1 hhm
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIh)
  have d1 : eLpNorm (fun x => killedMean U a b 1 ht x - killedMean U 0 b (√σ) ht x) 2
      (volume.restrict U) ≤ ENNReal.ofReal (ℓ * (2 * Fh)) := by
    obtain ⟨q, -, hq⟩ := hPat a σ δ b 0 ℓ ha hb hb1 hσ hδ hodd hℓ
      (hpow CP ((le_max_left _ _).trans (le_max_right _ _))) hgU ht _ htH
    refine eLpNorm_le_funNorm hℓ0 (hq.trans ((mul_le_of_le_one_left' ?_).trans b5))
    rw [ENNReal.ofReal_le_one]
    exact hpow CP ((le_max_left _ _).trans (le_max_right _ _))
  have hstep : ∀ X : ℝ, 0 ≤ X → C * Real.exp (c * ℓ) * X ≤ C * E * X := fun X hX =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEU hC0) hX
  have h2F : 0 ≤ 2 * Fh := mul_nonneg zero_le_two hF0
  have hℓF : 0 ≤ (ℓ : ℝ) * Fh := mul_nonneg hℓ0.le hF0
  have hℓ2F : 0 ≤ (ℓ : ℝ) * (2 * Fh) := mul_nonneg hℓ0.le h2F
  have hCE : 0 ≤ C * E := mul_nonneg hC0 hE0
  have hCES : 0 ≤ C * E * S := mul_nonneg hCE hS
  have hCEF : 0 ≤ C * E * (ℓ * (2 * Fh)) := mul_nonneg hCE hℓ2F
  have hS1 : 0 ≤ E * S + ℓ * Fh := add_nonneg hES hℓF
  have hS2 : 0 ≤ E * S + ℓ * Fh + ℓ * (2 * Fh) := add_nonneg hS1 hℓ2F
  have hT1 : 0 ≤ C * E * S + ℓ * Fh := add_nonneg hCES hℓF
  have hn1 : 0 ≤ E * S + ℓ * Fh + ℓ * (2 * Fh) + C * E * (ℓ * (2 * Fh)) := add_nonneg hS2 hCEF
  have hn2 : 0 ≤ C * E * S + ℓ * Fh + C * E * (ℓ * (2 * Fh)) := add_nonneg hT1 hCEF
  have d2 : eLpNorm (killedMean U 0 b (√σ) ht) 2 (volume.restrict U) ≤
      ENNReal.ofReal (C * E * (ℓ * (2 * Fh))) :=
    ((hFree σ c ℓ _ b ht hσ hc.le hcc1 hℓ0 hℓ2F hb hb1 htm).2 htH.memLp b6).trans
      (ENNReal.ofReal_le_ofReal (hstep _ hℓ2F))
  have d3 : eLpNorm (resolventMean 0 b (√σ) h) 2 (volume.restrict U) ≤
      ENNReal.ofReal (C * E * S) :=
    ((hFree σ c ℓ S b h hσ hc.le hcc1 hℓ0 hS hb hb1 hhm).1 hIh).trans
      (ENNReal.ofReal_le_ofReal (hstep _ hS))
  -- `w` and `w̄`
  obtain ⟨q1, w1, z1⟩ := homogeneous hUo hb hb1 hcst huU hhH.memLp (weakSol_congr_rhs
    (weakSol_mass (θ := θ) hUo hb hb1 huU (hNH.memLp.const_mul θ) (weakSol_mono hUV hsol) 1)
    fun x => by simp only [hh]; ring) hP1 (weakSol_congr_rhs (by simpa using hP2) fun _ =>
      (one_mul _).symm)
  obtain ⟨q2, w2, z2⟩ := homogeneous hUo hb hb1 hcst hF1 hhH.memLp hF2 hH1
    (by rw [hr2] at hH2; exact hH2)
  have n1 : eLpNorm (fun x => u x - m - killedMean U a b 1 ht x) 2 (volume.restrict U) ≤
      ENNReal.ofReal (E * S + ℓ * Fh + ℓ * (2 * Fh) + C * E * (ℓ * (2 * Fh))) := by
    have e : (fun x => u x - m - killedMean U a b 1 ht x) =
        (((u - fun _ => m) - fun x => killedMean U a b 1 ht x - killedMean U 0 b (√σ) ht x) -
          killedMean U 0 b (√σ) ht) := by funext x; simp only [Pi.sub_apply]; ring
    rw [e, ENNReal.ofReal_add hS2 hCEF, ENNReal.ofReal_add hS1 hℓ2F,
      ENNReal.ofReal_add hES hℓF]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ d2)
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ d1)
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add b1U c2)
  have n2 : eLpNorm (fun x => resolventMean 0 b (√σ) h x - m - killedMean U 0 b (√σ) ht x) 2
      (volume.restrict U) ≤ ENNReal.ofReal (C * E * S + ℓ * Fh + C * E * (ℓ * (2 * Fh))) := by
    rw [ENNReal.ofReal_add hT1 hCEF, ENNReal.ofReal_add hCES hℓF]
    refine (eLpNorm_sub_le (f := fun x => resolventMean 0 b (√σ) h x - m) (by norm_num)).trans
      (add_le_add ?_ d2)
    exact (eLpNorm_sub_le (f := resolventMean 0 b (√σ) h) (g := fun _ => m) (by norm_num)).trans
      (add_le_add d3 c2)
  have y1 := hDec a σ b 0 ℓ ha hb hb1 hσ hodd hℓ _ _ w1
    (.inl ⟨hgU.mono (hδsmall.trans (min_le_left _ _)), z1⟩)
  have y2 := hDec a σ b 0 ℓ ha hb hb1 hσ hodd hℓ _ _ w2 (.inr z2)
  -- the source
  have h2o := LocalSpace.isOpen_square 0 2
  have h2U : openSquare (0 : Plane) 2 ⊆ U := fun x hx i => (hx i).trans (by linarith only [hℓ3])
  obtain ⟨f, hf1, hf2⟩ := hMul ω Bω hω.test hBω _ _ ((w1.mono h2o h2U).sub (w2.mono h2o h2U))
  refine ⟨f, ?_, fun h' hh' => hf1.trans (.of_forall fun x => ?_)⟩
  · have s1 := size_bound hC (Nat.cast_nonneg CR) hE1 hS hℓ1 hFh
    have hmax : ENNReal.ofReal (CD * Real.exp (-(cD * ℓ))) ≤
        ENNReal.ofReal (max CD 0 * Real.exp (-(cD * ℓ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have s2' := add_le_add (le_add_self.trans y1) (le_add_self.trans y2)
    rw [← mul_add] at s2'
    have hQ0 : 0 ≤ max CD 0 * Real.exp (-(cD * ℓ)) :=
      mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    have s4 := (mul_le_mul' hmax (add_le_add n1 n2))
    rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_mul hQ0] at s4
    have s2 := ((funNorm_sub_le (w1.mono h2o h2U) (w2.mono h2o h2U)).trans s2').trans
      (s4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left s1 hQ0)))
    have s3 := hf2.trans (mul_le_mul_right s2 _)
    have hK : 0 ≤ (2 * C + 16 * C * (CR + 1)) * (ℓ : ℝ) ^ (CR + 2) * E ^ 2 * S :=
      mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hC0)
        (mul_nonneg (mul_nonneg (Nat.ofNat_nonneg 16) hC0) (add_nonneg (Nat.cast_nonneg CR)
          zero_le_one))) (pow_nonneg hℓ0.le _)) (sq_nonneg E)) hS
    have hQK := mul_nonneg hQ0 hK
    have hCB := mul_nonneg hCM.le hBω0
    rw [← ENNReal.ofReal_mul hCB, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCB hQK)] at s3
    rw [hE] at s3
    exact final_bound hCM hBω0 hC hS hℓ1 hcD3 ((le_max_right _ _).trans (le_max_right _ _)) s3
  · rw [show h' = h from funext hh']
    have e := freeMean_eq b (√σ) h x
    rw [hr2] at e
    change ω x * ((u x - m - killedMean U a b 1 ht x) -
        (resolventMean 0 b (√σ) h x - m - killedMean U 0 b (√σ) ht x)) =
      ω x * (u x - ∫ y, σ⁻¹ * yukawa σ⁻¹ (x - y) * h y) -
        ω x * (killedMean U a b 1 ht x - killedMean U 0 b (√σ) ht x)
    rw [← e]
    ring

theorem Flow.Difference.proof : Flow.Difference.Stmt :=
  Flow.Difference.proof_of Killed.Data.proof

end PlanarDrift
