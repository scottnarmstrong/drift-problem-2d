module

public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.Harmonic.SupCore
public import PlanarDrift.Statements.Elliptic.Harmonic
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `TK.HarmonicSup`, Step 2 of Proposition 6.9, §6.5, from `TK.Telescope` and
`TK.Dual`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace HarmonicSq

open Norms

/-- The equation of `v_V` in a small square `V`, §6.5, with `𝐆` minus its average. -/
theorem weakSol_small {z x : Plane} {l l' c₃ : ℝ} {ρ k h : Plane → ℝ} {p q G : Plane → Plane}
    (hsub : openSquare x l' ⊆ openSquare z l)
    (hh : MemLp h 2 (volume.restrict (openSquare z l)))
    (hF : MemLp (flux ρ k p) 2 (volume.restrict (openSquare z l)))
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hGeq : ∀ φ r, IsH10 (openSquare z l) φ r → ∫ y in openSquare z l,
      (⟪flux ρ k p y, r y⟫ + -(c₃ * h y) * φ y) = ∫ y in openSquare z l, ⟪G y, r y⟫)
    (hq : ∀ φ, IsTest (openSquare x l') φ → ∫ y in openSquare x l', ⟪flux ρ k q y, ∇ φ y⟫ =
      ∫ y in openSquare x l', ⟪flux ρ k p y, ∇ φ y⟫) (a : Plane) :
    IsWeakSol (openSquare x l') ρ k (fun y => (-1 : ℝ) • (G y - a)) (fun y => c₃ * h y) q := by
  intro φ hφ
  have hmono : volume.restrict (openSquare x l') ≤ volume.restrict (openSquare z l) :=
    Measure.restrict_mono hsub le_rfl
  have m1 := hφ.memLp_gradient 2 (volume.restrict (openSquare x l'))
  have m2 := hφ.memLp 2 (volume.restrict (openSquare x l'))
  have i1 := integrable_inner (hF.mono_measure hmono) m1
  have i2 := integrable_inner (hG.mono_measure hmono) m1
  have i3 : Integrable (fun y => c₃ * h y * φ y) (volume.restrict (openSquare x l')) :=
    ((hh.mono_measure hmono).const_mul c₃).integrable_mul m2
  have i4 := integrable_inner (memLp_const a) m1
  have h1 := hGeq φ (∇ φ) (hφ.mono hsub).isH10
  have res : ∀ F : Plane → ℝ, (∀ y ∉ openSquare x l', F y = 0) →
      ∫ y in openSquare z l, F y = ∫ y in openSquare x l', F y := fun F hF0 => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hF0 y fun hy' => hy (hsub hy'),
      setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
  rw [res _ fun y hy => by
      rw [hφ.gradient_eq_zero_of_notMem hy, hφ.eq_zero_of_notMem hy, inner_zero_right, mul_zero,
        add_zero],
    res _ fun y hy => by rw [hφ.gradient_eq_zero_of_notMem hy, inner_zero_right]] at h1
  simp only [neg_mul, ← sub_eq_add_neg] at h1
  rw [integral_sub i1 i3] at h1
  have h2 : ∫ y in openSquare x l', ⟪a, ∇ φ y⟫ = 0 := by
    rw [integral_inner (m1.integrable one_le_two),
      hφ.isH10.integral_grad (Spaces.isBounded_openSquare x l'), inner_zero_right]
  have h3 : ∫ y in openSquare x l', (c₃ * h y * φ y - ⟪(-1 : ℝ) • (G y - a), ∇ φ y⟫) =
      (∫ y in openSquare x l', c₃ * h y * φ y) +
        ((∫ y in openSquare x l', ⟪G y, ∇ φ y⟫) - ∫ y in openSquare x l', ⟪a, ∇ φ y⟫) := by
    rw [← integral_sub i2 i4, ← integral_add i3 (by exact i2.sub i4)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [real_inner_smul_left, inner_sub_left]; ring
  rw [hq φ hφ, h3, h2]
  linarith

/-- The right side of the equation of `v_V`, §6.5. -/
theorem exists_divNorm_small : ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (l c₃ S b : ℝ) (ρ k h : Plane → ℝ)
    (q G : Plane → Plane), 0 < l → 0 ≤ S → 0 ≤ b → IsCoeff (openSquare x l) ρ k →
    MemLp h 2 (volume.restrict (openSquare x l)) →
    (∀ y ∈ openSquare x l, |h y| ≤ S) → MemLp q 2 (volume.restrict (openSquare x l)) →
    MemLp G 2 (volume.restrict (openSquare x l)) →
    ENNReal.ofReal l * posNorm (1 / 10) x l G ≤ ENNReal.ofReal b →
    IsWeakSol (openSquare x l) ρ k (fun y => (-1 : ℝ) • G y) (fun y => c₃ * h y) q →
    divNorm (1 / 10) x l (flux ρ k q) ≤ ENNReal.ofReal (C * (|c₃| * l ^ 2 * S) + b) := by
  obtain ⟨C, hC, hS⟩ := TK.SourceBounds.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro x l c₃ S b ρ k h q G hl hS0 hb hc hh hhS hq hG hGb hsol
  have hO := isOpen_openSquare x l
  have hc3h : MemLp (fun y => c₃ * h y) 2 (volume.restrict (openSquare x l)) := hh.const_mul c₃
  have s1 : sourceNorm (1 / 10) x l (fun φ _ => ∫ y in openSquare x l, (c₃ * h y) * φ y) ≤
      ENNReal.ofReal (C * (|c₃| * l ^ 2 * S)) := by
    refine ((hS x l hl).2 _ hc3h).trans ?_
    have n1 := (negNorm_const_smul_le (z := x) hl (1 / 10) c₃ h).trans
      (mul_le_mul_right (negNorm_le_avgNorm hl (1 / 10) hh) _)
    have n2 : avgNorm 2 x l h ≤ ENNReal.ofReal S := by
      have := isProbabilityMeasure_squareMeasure (z := x) hl
      refine (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
        (avgNorm_top_le hh.aestronglyMeasurable hhS)
    calc _ ≤ ENNReal.ofReal (C * l ^ 2) * (ENNReal.ofReal |c₃| * ENNReal.ofReal S) := by
          rw [Real.enorm_eq_ofReal_abs] at n1
          exact mul_le_mul_right (n1.trans (mul_le_mul_right n2 _)) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have s2 := ((hS x l hl).1 _ hG).trans hGb
  refine iSup₂_le fun φ r => iSup₂_le fun hφ hn => ENNReal.ofReal_le_ofReal ?_
  have t1 := abs_le_of_sourceNorm hl (by positivity)
    (L := fun φ _ => ∫ y in openSquare x l, (c₃ * h y) * φ y) (fun c φ r => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]) s1 hφ hn
  have t2 := abs_le_of_sourceNorm hl hb
    (L := fun _ r => ∫ y in openSquare x l, ⟪G y, r y⟫) (fun c φ r => by
      simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]) s2 hφ hn
  have e := Bg.WeakSolH10.proof _ ρ k _ q _ hO hc (hG.const_smul (-1 : ℝ)) hc3h hq hsol φ r hφ
  have i1 : Integrable (fun y => (c₃ * h y) * φ y) (volume.restrict (openSquare x l)) :=
    hc3h.integrable_mul hφ.memLp
  have e2 : ∫ y in openSquare x l, ((c₃ * h y) * φ y - ⟪(-1 : ℝ) • G y, r y⟫) =
      (∫ y in openSquare x l, (c₃ * h y) * φ y) + ∫ y in openSquare x l, ⟪G y, r y⟫ := by
    rw [← integral_add i1 (integrable_inner hG hφ.gradMemLp)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [real_inner_smul_left]; ring
  refine (e.trans e2).trans_le (add_le_add (abs_le.1 t1).2 (abs_le.1 t2).2)

/-- The powers of `θ = ℓ / l` in §6.5: `1/10 - 2/96` is what remains. -/
lemma final_numeric {D X y₀ m θ δ M ν : ℝ} (hD : 0 < D) (hX : 0 ≤ X) (hy : 0 < y₀) (hm : 0 ≤ m)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδM : δ * M ≤ ν) (hν : 0 ≤ ν) :
    D * (X * δ * θ ^ (-(1 / 96) : ℝ) * ((1 + X) * θ ^ (-(1 / 96) : ℝ)) *
        (y₀ * θ ^ (1 / 10 : ℝ) * M) + m * (θ ^ (1 / 10 : ℝ) * ν)) ≤
      D * (X * (1 + X) * y₀ + m) * ν * θ ^ (1 / 10 - 2 / 96 : ℝ) := by
  set w := θ ^ (-(1 / 96) : ℝ) with hw
  set τ := θ ^ (1 / 10 : ℝ) with hτ
  set t := θ ^ (1 / 10 - 2 / 96 : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have e2 : w ^ 2 * τ = t := by
    rw [hw, hτ, ht, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, ← Real.rpow_add hθ0]
    congr 1; norm_num
  have e4 : τ ≤ t := Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by norm_num)
  have a1 : X * (1 + X) * y₀ * t * (δ * M) ≤ X * (1 + X) * y₀ * t * ν :=
    mul_le_mul_of_nonneg_left hδM (by positivity)
  have a2 : m * (τ * ν) ≤ m * (t * ν) := by gcongr
  calc _ = D * (X * (1 + X) * y₀ * (w ^ 2 * τ) * (δ * M) + m * (τ * ν)) := by ring
    _ ≤ D * (X * (1 + X) * y₀ * t * ν + m * (t * ν)) := by
        rw [e2]; exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) hD.le
    _ = _ := by ring

/-- (6.22) in one square `V`, §6.5. The numbers `B M`, `B M / l`,
`B M / l²` bound `f̄` and its derivatives in `V`. -/
theorem exists_small_bound (hDu : TK.Dual.Stmt) (K B Cg : ℝ) (hK : 0 ≤ K) (hB : 0 < B)
    (hCg : 0 < Cg) : ∃ A : ℝ, 0 < A ∧ ∀ (z x : Plane) (l l' σ δ c₃ M ν : ℝ) (ρ k h v : Plane → ℝ)
    (p q G : Plane → Plane), 0 < l → 0 < l' → l' ≤ l → openSquare x l' ⊆ openSquare z l →
    0 ≤ δ → δ ≤ 1 → IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z l ρ k σ ≤ ENNReal.ofReal (K * δ) → |c₃| * l ^ 2 ≤ 90 → 0 ≤ M → δ * M ≤ ν → ν ≤ M →
    MemLp (flux ρ k p) 2 (volume.restrict (openSquare z l)) →
    ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z l) → IsH1 (openSquare z l) h (∇ h) →
    (∀ φ, IsTest (openSquare x l') φ → σ * ∫ y in openSquare x l', ⟪∇ h y, ∇ φ y⟫ =
      c₃ * ∫ y in openSquare x l', h y * φ y) →
    (∀ y ∈ openSquare x l',
      |h y| ≤ B * M ∧ ‖∇ h y‖ ≤ B * M / l ∧ ‖iteratedFDeriv ℝ 2 h y‖ ≤ B * M / l ^ 2) →
    MemLp G 2 (volume.restrict (openSquare z l)) →
    ENNReal.ofReal l * posNorm (1 / 10) z l G ≤ ENNReal.ofReal (Cg * ν) →
    (∀ φ r, IsH10 (openSquare z l) φ r → ∫ y in openSquare z l,
      (⟪flux ρ k p y, r y⟫ + -(c₃ * h y) * φ y) = ∫ y in openSquare z l, ⟪G y, r y⟫) →
    IsH1 (openSquare x l') v q →
    IsH10 (openSquare x l') (fun y => v y - h y) (fun y => q y - ∇ h y) →
    (∀ φ, IsTest (openSquare x l') φ → ∫ y in openSquare x l', ⟪flux ρ k q y, ∇ φ y⟫ =
      ∫ y in openSquare x l', ⟪flux ρ k p y, ∇ φ y⟫) →
    funNorm (1 / 10) x l' (fun y => v y - h y) (fun y => q y - ∇ h y) ≤
      ENNReal.ofReal (A * ν * (l' / l) ^ (1 / 10 - 2 / 96 : ℝ)) := by
  obtain ⟨Cl, hCl, hLip⟩ := exists_posNorm_lipschitz
  obtain ⟨Cm, hCm, hSm⟩ := exists_posNorm_small
  obtain ⟨Cv, hCv, hDiv⟩ := exists_divNorm_small
  obtain ⟨Cx, hCx, hCov⟩ := TK.SquaresCover.proof
  obtain ⟨D, hD, hCore⟩ := exists_small_core hDu
  set y₀ := 90 * Cv * B + Cm * Cg + 2 * Cl * B with hy₀
  have hy0 : 0 < y₀ := by positivity
  have hCK : 0 ≤ Cx * K := by positivity
  refine ⟨D * (Cx * K * (1 + Cx * K) * y₀ + Cm * Cg), by positivity, ?_⟩
  intro z x l l' σ δ c₃ M ν ρ k h v p q G hl hl' hl'l hsub hδ hδ1 hc hσ hex h3 hM hδM hνM hF hh hH
    hs hb hG hGn hGeq hv hv0 hveq
  have hν : 0 ≤ ν := (mul_nonneg hδ hM).trans hδM
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hVo := isOpen_openSquare x l'
  have hcV := hc.mono hsub
  have hHV := hH.mono hVo hsub
  set θ := l' / l with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hl).2 hl'l
  set τ := θ ^ (1 / 10 : ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hθτ : θ ≤ τ := by
    calc θ = θ ^ (1 : ℝ) := (Real.rpow_one θ).symm
      _ ≤ τ := Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by norm_num)
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  set w := θ ^ (-(1 / 96) : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1 (by norm_num)
  have hexV : excess x l' ρ k σ ≤ ENNReal.ofReal (Cx * (K * δ) * w) := by
    have h1 := hCov x l' l σ (K * δ) ρ k {z} hl' hl hσ0 hcV (by simp)
      (by simp [sdiff_eq_empty.2 hsub]) (fun y hy => by rwa [Finset.mem_singleton.1 hy])
    have e : max 1 (l / l') ^ (1 / 96 : ℝ) = w := by
      have e1 : l / l' = θ⁻¹ := by rw [hθ, inv_div]
      rw [e1, max_eq_right (one_le_inv₀ hθ0 |>.2 hθ1), hw, Real.inv_rpow hθ0.le,
        ← Real.rpow_neg hθ0.le]
    rwa [e] at h1
  -- the field `𝐆_ℓ`
  set a := ⨍ y in openSquare x l', G y with ha
  set b := Cm * τ * (Cg * ν) with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hGV : MemLp (fun y => G y - a) 2 (volume.restrict (openSquare x l')) :=
    (hG.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const a)
  have hGb : ENNReal.ofReal l' * posNorm (1 / 10) x l' (fun y => G y - a) ≤ ENNReal.ofReal b :=
    hSm z x l l' (Cg * ν) G hl hl' hsub hG hGn
  have hsol := weakSol_small (c₃ := c₃) hsub hH.memLp hF hG hGeq hveq a
  -- the bounds by `Y`
  set Y := y₀ * τ * M with hY
  have hY0 : 0 ≤ Y := by positivity
  have hτM : 0 ≤ τ * M := by positivity
  have hbY' : b ≤ Cm * Cg * (τ * M) := by
    calc b = Cm * Cg * τ * ν := by rw [hbdef]; ring
      _ ≤ Cm * Cg * τ * M := by gcongr
      _ = _ := by ring
  have hbY : b ≤ Y := by
    refine hbY'.trans ?_
    rw [hY, mul_assoc y₀]
    refine mul_le_mul_of_nonneg_right ?_ hτM
    have : 0 ≤ 90 * Cv * B + 2 * Cl * B := by positivity
    linarith
  have hdiv : divNorm (1 / 10) x l' (flux ρ k q) ≤ ENNReal.ofReal Y := by
    refine (hDiv x l' c₃ (B * M) b ρ k h q _ hl' (by positivity) hb0 hcV hHV.memLp
      (fun y hy => (hb y hy).1) hv.gradMemLp hGV hGb hsol).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e1 : |c₃| * l' ^ 2 ≤ 90 * τ := by
      have : |c₃| * l' ^ 2 = |c₃| * l ^ 2 * θ ^ 2 := by rw [hθ]; field_simp
      rw [this]
      exact mul_le_mul h3 (hθ2.trans hθτ) (by positivity) (by norm_num)
    calc Cv * (|c₃| * l' ^ 2 * (B * M)) + b
        ≤ Cv * (90 * τ * (B * M)) + Cm * Cg * (τ * M) := by gcongr
      _ = (90 * Cv * B + Cm * Cg) * (τ * M) := by ring
      _ ≤ y₀ * (τ * M) := by
          refine mul_le_mul_of_nonneg_right ?_ hτM
          have : 0 ≤ 2 * Cl * B := by positivity
          linarith
      _ = Y := by rw [hY]; ring
  have hhY : ENNReal.ofReal l' * posNorm (1 / 10) x l' (∇ h) ≤ ENNReal.ofReal Y := by
    have h1 := hLip x l' (B * M / l) (B * M / l ^ 2) (∇ h) hl' (by positivity) (by positivity)
      (fun y hy => (hb y hy).2.1) (fun y hy y' hy' =>
        Contraction.norm_gradient_sub_le hVo (Basic.convex_openSquare x l') (hh.mono hsub)
          (fun w hw => (hb w hw).2.2) hy hy')
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul hl'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc l' * (Cl * (B * M / l + l' * (B * M / l ^ 2))) = Cl * B * M * (θ + θ ^ 2) := by
          rw [hθ]; field_simp
      _ ≤ Cl * B * M * (τ + τ) := by gcongr; exact hθ2.trans hθτ
      _ = 2 * Cl * B * (τ * M) := by ring
      _ ≤ y₀ * (τ * M) := by
          refine mul_le_mul_of_nonneg_right ?_ hτM
          have : 0 ≤ 90 * Cv * B + Cm * Cg := by positivity
          linarith
      _ = Y := by rw [hY]; ring
  have hEw : 1 + Cx * (K * δ) * w ≤ (1 + Cx * K) * w := by
    have : Cx * (K * δ) * w ≤ Cx * K * w := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← mul_assoc]; exact mul_le_of_le_one_right hCK hδ1
    linarith
  refine (hCore x l' σ c₃ (Cx * (K * δ) * w) Y b ((1 + Cx * K) * w) ρ k h v q _ hl' hcV hσ
    (by positivity) hY0 hb0 hbY hEw hexV hHV hs hv hv0 hGV hsol hGb hhY hdiv).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (le_of_eq ?_) (final_numeric (m := Cm * Cg) hD hCK hy0 (by positivity) hθ0 hθ1
    hδM hν)
  rw [hY, hbdef]; ring

end HarmonicSq

open Norms HarmonicSq

/-- Step 2 of Proposition 6.9, §6.5. -/
theorem TK.HarmonicSup.proof_of (hT : TK.Telescope.Stmt) (hDu : TK.Dual.Stmt) :
    TK.HarmonicSup.Stmt := by
  intro K₀ κ hκ
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  set γ : ℝ := 1 / 10 - 2 / 96 with hγ
  have hγ0 : 0 < γ := by norm_num [hγ]
  obtain ⟨Ct, hCt, hT⟩ := hT γ hγ0
  obtain ⟨B, hB, hInt⟩ := exists_interior_bounds hκ
  obtain ⟨Cg, hCg, hN⟩ := TK.NormsSource.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨A, hA0, hSmall⟩ := exists_small_bound hDu K B Cg hK hB hCg
  obtain ⟨Cf, hCf, hR⟩ := restrict_funNorm TK.GridChange.proof (s := 1 / 10)
    (m := max 1 (κ / 2)⁻¹) (by norm_num) (by norm_num) (le_max_left _ _)
  have hCf0 : 0 < Cf := by linarith [le_max_left 1 (κ / 2)⁻¹]
  refine ⟨Ct * (Cf + A), by positivity, ?_⟩
  intro z l σ δ c₃ M ν ρ k hl hδ hδ1 hc hσ hex h3 hM hδM hνM f h p hf hfc hh heq hH hhM hfn hsrc
    x hx
  have hν : 0 ≤ ν := (mul_nonneg hδ hM).trans hδM
  have hO := isOpen_openSquare z l
  have hκl : 0 < κ * l := by positivity
  have hκ1 : κ * l ≤ l := by
    have h1 := measure_mono (μ := volume) hx
    rw [volume_openSquare x hκl.le, volume_openSquare z hl.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact le_of_sq_le_sq h1 hl.le
  set l₀ := κ * l / 2 with hl₀
  have hl00 : 0 < l₀ := by positivity
  have hl0l : l₀ ≤ l := by linarith
  have hx0 : openSquare x l₀ ⊆ openSquare z l := (Hoelder.openSquare_mono x (by linarith)).trans hx
  have hb := hInt z x l σ c₃ M h hl hσ h3 hM hx hh heq hH hhM
  have hF := hc.memLp_flux hf.gradMemLp
  obtain ⟨G, hG, hGn, hGeq⟩ := hN z l ν hl hν (flux ρ k p) (fun y => -(c₃ * h y)) hF
    (hH.memLp.const_mul c₃).neg (le_trans (le_of_eq (by
      simp only [neg_mul, ← sub_eq_add_neg])) hsrc)
  have := hT x l₀ ((Cf + A) * ν) ρ k hl00 (by positivity) (hc.mono hx0) f h p (∇ h)
    (hf.mono (isOpen_openSquare x _) hx0) (hH.mono (isOpen_openSquare x _) hx0) (hfc.mono hx0)
    (hh.continuousOn.mono hx0) ?_ ?_
  · simpa [mul_assoc] using this
  · refine (hR z x l l₀ hl00 hl0l ?_ hx0 _ _).trans ((mul_le_mul_right hfn _).trans ?_)
    · calc l = (κ / 2)⁻¹ * l₀ := by rw [hl₀]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hl00.le
    · rw [← ENNReal.ofReal_mul hCf0.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA0.le hν])
  intro l' hl' hle v q hv hv0 hveq
  have hV0 : openSquare x l' ⊆ openSquare x l₀ := Hoelder.openSquare_mono x hle
  have hsub : openSquare x l' ⊆ openSquare z l := hV0.trans hx0
  have hVo := isOpen_openSquare x l'
  refine (hSmall z x l l' σ δ c₃ M ν ρ k h v p q G hl hl' (hle.trans hl0l) hsub hδ hδ1 hc hσ
    (hex.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) hδ))) h3 hM
    hδM hνM hF hh hH (fun φ hφ => weak_of_classical hVo (hh.mono hsub)
      (fun y hy => heq y (hsub hy)) (hH.mono hVo hsub).gradMemLp hφ) (fun y hy => hb y (hV0 hy))
    hG hGn hGeq hv hv0 hveq).trans (ENNReal.ofReal_le_ofReal ?_)
  have e3 : (l' / l) ^ γ ≤ (l' / l₀) ^ γ := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hl'.le hl00 hl0l) hγ0.le
  refine mul_le_mul ?_ e3 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hν

end PlanarDrift
