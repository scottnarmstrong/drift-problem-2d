module

public import PlanarDrift.Proofs.Flow.Comparison.Gauge
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Proofs.Closing.Elliptic1
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Flow.Regular.Stmt` (7.29), §7.7: the interior estimate in the squares of side
three around the cells, and the sum over the cells. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowComparison

open Norms InteriorAux

variable {a : ℝ} {b : Plane → Plane} {z y : Plane} {l : ℝ}

/-- A bound at the points of the square bounds the normalized norms. -/
theorem avgNorm_le_of_forall {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {M : ℝ}
    (hl : 0 < l) (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : ∀ x ∈ openSquare z l, ‖f x‖ ≤ M) (q : ℝ≥0∞) : avgNorm q z l f ≤ ENNReal.ofReal M := by
  have := isProbabilityMeasure_squareMeasure (z := z) hl
  have h1 := eLpNorm_le_of_ae_bound (p := q) (μ := squareMeasure z l) (C := M)
    (hf.smul_measure _) ?_
  · rwa [measure_univ, ENNReal.one_rpow, one_mul] at h1
  exact ae_squareMeasure (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet h)

/-- The normalized norm is at most the norm of `L²`, if the side is at least one. -/
theorem avgNorm_le_eLpNorm {E : Type*} [NormedAddCommGroup E] (f : Plane → E) (hl : 1 ≤ l)
    (z : Plane) : avgNorm 2 z l f ≤ eLpNorm f 2 (volume.restrict (openSquare z l)) := by
  refine eLpNorm_mono_measure _ (Measure.le_iff'.2 fun s => ?_)
  rw [squareMeasure, Measure.smul_apply, smul_eq_mul, volume_openSquare z (by linarith)]
  refine mul_le_of_le_one_left' (ENNReal.inv_le_one.2 ?_)
  rw [ENNReal.one_le_ofReal]
  nlinarith

/-- The norm of the additional sources in (6.3). -/
theorem exists_sources : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (e : Plane → Plane) (N : Plane → ℝ)
    (θ B : ℝ), holderNorm (1 / 8) y 3 e ≤ 1 → ContDiff ℝ 1 N → θ ∈ Icc (0 : ℝ) 1 →
    (∀ x ∈ openSquare y 3, |N x| + ‖fderiv ℝ N x‖ ≤ B) →
    MemLp (fun x => (θ * N x) • e x) 2 (volume.restrict (openSquare y 3)) ∧
    MemLp (fun x => θ * N x - ⟪e x, θ • ∇ N x⟫) 2 (volume.restrict (openSquare y 3)) ∧
    sourceNorm (1 / 10) y 3 (source y 3 (fun x => (θ * N x) • e x)
      fun x => θ * N x - ⟪e x, θ • ∇ N x⟫) ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_products TK.Product.proof (s := 1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := TK.SourceBounds.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, h3⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨3 * (C₁ * (C₃ * 4)) + C₂ * 3 ^ 2 * 2, by positivity, fun y e N θ B he hN hθ hB => ?_⟩
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hy : y ∈ openSquare y 3 := fun i => by norm_num
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB y hy)
  have he' : holderNorm (1 / 8) y 3 e ≤ ENNReal.ofReal 1 := by simpa using he
  have hq : IsH1 (openSquare y 3) (fun x => θ * N x) (θ • ∇ N) :=
    (LocalSpace.isH1_of_contDiff hN y 3).const_smul θ
  have hg := Basic.continuous_gradient hN
  have hm : ∀ x ∈ openSquare y 3, |θ * N x| ≤ B ∧ ‖θ • ∇ N x‖ ≤ B := fun x hx => by
    have := hB x hx
    rw [abs_mul, abs_of_nonneg hθ.1, norm_smul, Basic.norm_gradient_eq, Real.norm_eq_abs,
      abs_of_nonneg hθ.1]
    constructor <;> nlinarith [hθ.1, hθ.2, abs_nonneg (N x), norm_nonneg (fderiv ℝ N x)]
  have hne : holderNorm (1 / 8) y 3 e ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top he
  have m1 : MemLp (fun x => (θ * N x) • e x) 2 (volume.restrict (openSquare y 3)) :=
    memLp_smulField h30 hne hq.memLp
  have m2 : MemLp (fun x => θ * N x - ⟪e x, θ • ∇ N x⟫) 2 (volume.restrict (openSquare y 3)) :=
    hq.memLp.sub (memLp_innerField h30 hne hq.gradMemLp)
  refine ⟨m1, m2, ?_⟩
  have b1 : divNorm (1 / 10) y 3 (fun x => (θ * N x) • e x) ≤
      ENNReal.ofReal (3 * (C₁ * (C₃ * 4)) * B) := by
    refine ((h2 y 3 h30).1 _ m1).trans ?_
    have s1 := (h1 y 3 1 h30).1 e (fun x => θ * N x) he'
    have s2 := (h3 y 3 h30 _ _ hq).2.2
    have s3 := avgNorm_le_of_forall h30 hq.memLp.aestronglyMeasurable
      (fun x hx => (hm x hx).1) 2
    have s4 := avgNorm_le_of_forall h30 hq.gradMemLp.aestronglyMeasurable
      (fun x hx => (hm x hx).2) 2
    calc _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (C₁ * 1) * (ENNReal.ofReal C₃ *
          (ENNReal.ofReal B + ENNReal.ofReal 3 * ENNReal.ofReal B))) := by
          gcongr
          exact s1.trans (by gcongr; exact s2.trans (by gcongr))
      _ = _ := by
          rw [← ENNReal.ofReal_mul h30.le, ← ENNReal.ofReal_add hB0 (by positivity),
            ← ENNReal.ofReal_mul hC₃.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul h30.le]
          congr 1; ring
  have b2 : sourceNorm (1 / 10) y 3 (fun φ _ => ∫ x in openSquare y 3,
      (θ * N x - ⟪e x, θ • ∇ N x⟫) * φ x) ≤ ENNReal.ofReal (C₂ * 3 ^ 2 * 2 * B) := by
    refine ((h2 y 3 h30).2 _ m2).trans ?_
    have s1 := (negNorm_le_avgNorm h30 (1 / 10) m2).trans (avgNorm_le_of_forall (M := 2 * B) h30
      m2.aestronglyMeasurable (fun x hx => ?_) 2)
    · calc _ ≤ ENNReal.ofReal (C₂ * 3 ^ 2) * ENNReal.ofReal (2 * B) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    · have s2 := (holderNorm_bounds h30 zero_le_one he').1 x hx
      have s3 := norm_inner_le_norm (𝕜 := ℝ) (e x) (θ • ∇ N x)
      have s4 := hm x hx
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      nlinarith [norm_nonneg (e x), norm_nonneg (θ • ∇ N x)]
  refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun h1 => ?_
  have t1 := (abs_le_divNorm (F := fun x => (θ * N x) • e x) h30 hφ h1).trans b1
  have t2 := (abs_le_sourceNorm (L := fun φ _ => ∫ x in openSquare y 3,
    (θ * N x - ⟪e x, θ • ∇ N x⟫) * φ x) h30 (fun φ r => by simp [integral_neg]) hφ h1).trans b2
  have hBr : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * B := fun c hc => mul_nonneg hc hB0
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at t1 t2
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : source y 3 (fun x => (θ * N x) • e x) (fun x => θ * N x - ⟪e x, θ • ∇ N x⟫) φ r =
      (∫ x in openSquare y 3, (θ * N x - ⟪e x, θ • ∇ N x⟫) * φ x) -
        ∫ x in openSquare y 3, ⟪(θ * N x) • e x, r x⟫ :=
    integral_sub (m2.integrable_mul hφ.memLp) (integrable_inner m1 hφ.gradMemLp)
  rw [e1]
  linarith [le_abs_self (∫ x in openSquare y 3, (θ * N x - ⟪e x, θ • ∇ N x⟫) * φ x),
    neg_abs_le (∫ x in openSquare y 3, ⟪(θ * N x) • e x, r x⟫)]

/-- The interior estimate in a square of nine good cells. -/
theorem exists_regular_cell (hP : TK.Primal.Stmt) (hL : Excess.LocalGauge.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hC : Flow.CellSquare.Stmt) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (a σ θ B : ℝ) (b : Plane → Plane) (y : Plane), 0 ≤ a →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → θ ∈ Icc (0 : ℝ) 1 →
    IsGoodCells a b σ δ₀ y 3 → ∀ (N u : Plane → ℝ) (p : Plane → Plane), ContDiff ℝ 1 N →
    (∀ x ∈ openSquare y 3, |N x| + ‖fderiv ℝ N x‖ ≤ B) → IsH1 (openSquare y 3) u p →
    IsWeakDriftSol (openSquare y 3) a b θ (fun x => θ * N x) u p →
      funNorm (1 / 10) y 2 u p ≤ ENNReal.ofReal C *
        (eLpNorm u 2 (volume.restrict (openSquare y 3)) + ENNReal.ofReal B) := by
  obtain ⟨Cs, hCs, hcell⟩ := hC
  obtain ⟨C₁, hC₁, h1⟩ := exists_sources
  obtain ⟨C₂, hC₂, h2⟩ := TK.SourceField.proof
  obtain ⟨C₃, hC₃, h3⟩ := TK.Interior.proof 1
  refine ⟨1 / (3 * Cs), C₃ * (1 + C₂ * C₁), by positivity, by positivity,
    fun a σ θ B b y ha hb hb1 hσ hθ hg N u p hN hB hu hs => ?_⟩
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hy : y ∈ openSquare y 3 := fun i => by norm_num
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB y hy)
  have hg' := hcell a σ _ b y 3 ha hb hb1 hσ (by positivity) (by norm_num) hg
  push_cast at hg'
  have hex : excess y 3 (density a b 1) (stream a b 1) σ ≤ ENNReal.ofReal 1 := by
    refine (hg'.1 y 3 (by norm_num) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hho : holderNorm (1 / 8) y 3 (residual a b 1) ≤ 1 := by
    refine hg'.2.trans (le_of_eq ?_)
    rw [show Cs * 3 * (1 / (3 * Cs)) = 1 by field_simp]; simp
  have hne : holderNorm (1 / 8) y 3 (residual a b 1) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hho
  obtain ⟨m1, m2, m3⟩ := h1 y _ N θ B hho hN hθ hB
  have loc : ∀ {v : Plane → ℝ} {q : Plane → Plane}, IsH1 (openSquare y 3) v q →
      IsH1Loc (openSquare y 3) v q := fun h _ _ hs =>
    h.mono (isOpen_openSquare _ _) (subset_closure.trans hs)
  have hq : IsH1 (openSquare y 3) (fun x => θ * N x) (θ • ∇ N) :=
    (LocalSpace.isH1_of_contDiff hN y 3).const_smul θ
  have hE := hP (openSquare y 3) a 1 θ b _ _ _ (isOpen_openSquare y 3) one_pos hb hb1
    (isLocalGauge_one hL ha hb hb1 y h30) u _ p _ (loc hu) (loc hq) hs
  simp only [one_pow, one_mul, Pi.smul_apply] at hE
  obtain ⟨g, hg1, hg2⟩ := h2 y 3 (C₁ * B) _ _ _ (-θ) (θ - 1) (-θ) _ p _ u h30 (by positivity) m1 m2
    hne (loc hu) hE m3
  by_cases htop : eLpNorm u 2 (volume.restrict (openSquare y 3)) = ∞
  · exact absurd htop hu.memLp.ne
  set U := (eLpNorm u 2 (volume.restrict (openSquare y 3))).toReal with hU
  have hUe : eLpNorm u 2 (volume.restrict (openSquare y 3)) = ENNReal.ofReal U :=
    (ENNReal.ofReal_toReal htop).symm
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have key := (h3 y 1 σ 1 _ _ _ one_pos (by rw [mul_one]; exact isCoeff_one hD hR ha hb hb1 _) hσ
    zero_le_one le_rfl (by rw [mul_one]; exact hex) (by simpa using hho) (-θ) (θ - 1) (-θ)
    (by rw [abs_neg, abs_of_nonneg hθ.1]; linarith [hθ.2])
    (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
    (by rw [abs_neg, abs_of_nonneg hθ.1]; linarith [hθ.2]) g u p (U + C₂ * (C₁ * B)) (by positivity)
    (by rw [mul_one]; exact loc hu) (by rw [mul_one]; exact hg2) (by
      rw [ENNReal.ofReal_add hU0 (by positivity), mul_one, ENNReal.ofReal_one, one_mul, ← hUe]
      refine add_le_add (avgNorm_le_eLpNorm u (by norm_num) y) (le_trans ?_ hg1)
      exact le_mul_of_one_le_left' (by rw [ENNReal.one_le_ofReal]; norm_num))).1
  rw [mul_one] at key
  refine (le_add_self.trans le_self_add).trans (key.trans ?_)
  rw [hUe, ← ENNReal.ofReal_add hU0 hB0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ C₃ * (C₂ * C₁ * U + B) := by positivity
  nlinarith

end PlanarDrift.FlowComparison

end
