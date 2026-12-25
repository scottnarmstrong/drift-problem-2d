module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Good.Exit
public import PlanarDrift.Statements.Good.Harnack
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Proofs.Bg.Basic.Disk
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! A solution close to the density, §9.3, for one drift: if `B_s(y)` lies in good squares,
there is a positive solution `ŵ` in `B_s(y)` with `|log(ρ_S/ŵ)| ≤ C (s/S)²`. Instead of the solution
with the boundary values `ρ_S` we take the same function as `ŵ = ρ_S - z`, where `z` is the
potential of `S⁻²(1-ρ_S)` in `B_s(y)`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensShell

lemma ball_subset_square {y : Plane} {s l : ℝ} (h : 2 * s ≤ l) : ball y s ⊆ openSquare y l :=
  fun x hx i => by
    have h1 : |(x - y) i| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    rw [mem_ball, dist_eq_norm] at hx
    rw [← PiLp.sub_apply]
    linarith

lemma abs_log_ratio_le {ρ z u : ℝ} (hρ : 0 < ρ) (hz : |z| ≤ u * ρ) (hu : u ≤ 1 / 2) :
    0 < ρ - z ∧ |Real.log (ρ / (ρ - z))| ≤ 2 * u := by
  have h1 := abs_le.1 hz
  have hu0 : 0 ≤ u := by
    by_contra! h
    nlinarith [abs_nonneg z]
  have h2 : ρ / 2 ≤ ρ - z := by nlinarith
  have h3 : 0 < ρ - z := by linarith
  refine ⟨h3, abs_le.2 ⟨?_, ?_⟩⟩
  · have h4 := Real.log_le_sub_one_of_pos (div_pos h3 hρ)
    rw [← inv_div, Real.log_inv]
    have h5 : (ρ - z) / ρ ≤ 1 + u := by rw [div_le_iff₀ hρ]; nlinarith
    linarith
  · refine (Real.log_le_sub_one_of_pos (div_pos hρ h3)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h3]
    nlinarith

section

variable {U : Set Plane} {η : ℝ} {b : Plane → Plane}

/-- The potentials in `U` are monotone in the right side. -/
lemma killedAdjoint_le {f g : Plane → ℝ} {y : Plane}
    (hf : Integrable fun x => (killedDensity U η b 0 x y).toReal * f x)
    (hg : Integrable fun x => (killedDensity U η b 0 x y).toReal * g x) (h : ∀ x, f x ≤ g x) :
    killedAdjoint U η b 0 f y ≤ killedAdjoint U η b 0 g y :=
  integral_mono hf hg fun x => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

lemma killedAdjoint_const_mul (c : ℝ) (f : Plane → ℝ) (y : Plane) :
    killedAdjoint U η b 0 (fun x => c * f x) y = c * killedAdjoint U η b 0 f y := by
  unfold killedAdjoint
  rw [← integral_const_mul]
  congr 1
  ext x
  ring

/-- Subtracting from a solution of `(θ+𝓛*)ρ = θ` the potential of `θ(1-ρ)` gives a solution. -/
lemma isAdjointSol_sub (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {θ : ℝ}
    {ρ z f : Plane → ℝ} {p q : Plane → Plane} (hρc : Continuous ρ) (hρ : IsH1Loc univ ρ p)
    (hρe : IsWeakAdjointSol univ η b θ (fun _ => θ) ρ p) (hzc : ContinuousOn z U)
    (hz : IsH1 U z q) (hze : IsWeakAdjointSol U η b 0 f z q)
    (hf : ∀ x ∈ U, f x = θ * (1 - ρ x)) :
    IsAdjointSol η b U (fun x => ρ x - z x) fun x => p x - q x := by
  have hρU : IsH1Loc U ρ p := fun w l _ => hρ w l (subset_univ _)
  have hzl := KilledB.isH1Loc_of_isH1 hz
  refine ⟨hρc.continuousOn.sub hzc, KilledB.isH1Loc_sub hρU hzl, fun φ hφ => ?_⟩
  have key : ∀ {u : Plane → ℝ} {r : Plane → Plane}, IsH1Loc U u r →
      IntegrableOn (fun x => ⟪r x + (η * u x) • b x, ∇ φ x⟫) U ∧
        IntegrableOn (fun x => u x * φ x) U := fun {u r} hu => by
    obtain ⟨h1, h2⟩ := KilledB.memLp_of_isH1Loc hU hu hφ.compact hφ.support
    constructor
    · refine KilledB.integrableOn_of_tsupport (φ := φ) (fun x hx => ?_) ?_
      · rw [KilledB.gradient_eq_zero_off hx, inner_zero_right]
      · refine DirichletAux.integrable_inner (h2.add ?_) (hφ.memLp_gradient 2 _)
        refine ((h1.const_mul η).norm).mono ((h1.const_mul η).aestronglyMeasurable.smul
          hb.aestronglyMeasurable) (.of_forall fun x => ?_)
        rw [norm_norm, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)
    · refine KilledB.integrableOn_of_tsupport (φ := φ) (fun x hx => ?_) ?_
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      · exact h1.integrable_mul (hφ.memLp 2 _)
  obtain ⟨i1, i2⟩ := key hρU
  obtain ⟨i3, -⟩ := key hzl
  have i4 : IntegrableOn φ U := (hφ.contDiff.continuous.integrable_of_hasCompactSupport
    hφ.compact).integrableOn
  have e1 : ∫ x in U, (⟪p x + (η * ρ x) • b x, ∇ φ x⟫ + θ * ρ x * φ x) = ∫ x in U, θ * φ x := by
    have h := hρe φ (hφ.mono (subset_univ _))
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.gradient_eq_zero_of_notMem hx, hφ.eq_zero_of_notMem hx]; simp,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, mul_zero], h]
  have e2 := hze φ hφ
  have e3 : ∫ x in U, f x * φ x = ∫ x in U, (θ * φ x - θ * (ρ x * φ x)) :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hf x hx]; ring
  have e4 : ∫ x in U, (⟪p x + (η * ρ x) • b x, ∇ φ x⟫ + θ * ρ x * φ x) =
      (∫ x in U, ⟪p x + (η * ρ x) • b x, ∇ φ x⟫) + ∫ x in U, θ * (ρ x * φ x) := by
    rw [← integral_add i1 (i2.const_mul θ)]
    simp only [mul_assoc]
  rw [integral_sub (i4.const_mul θ) (i2.const_mul θ)] at e3
  simp only [zero_mul, add_zero] at e2
  have e5 : ∫ x in U, ⟪p x - q x + (η * (ρ x - z x)) • b x, ∇ φ x⟫ =
      (∫ x in U, ⟪p x + (η * ρ x) • b x, ∇ φ x⟫) -
        ∫ x in U, ⟪q x + (η * z x) • b x, ∇ φ x⟫ := by
    rw [← integral_sub i1 i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← inner_sub_left]
    congr 1
    rw [mul_sub, sub_smul]
    abel
  rw [e5, e2, e3]
  linarith

end

/-- §9.3 for one drift, with the numbers `t = (s/S)²`. -/
theorem exists_close (hE : Good.ExitDensity.Stmt) (hD : Good.Densities.Stmt)
    (hK : Killed.Adjoint.Stmt) (hG : Gauge.Density.Stmt) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η σ₁ σ₂ σ₃ s s' S δ : ℝ) (b : Drift) (y : Plane), 0 < s →
      8 * s ≤ s' → s' ≤ S → δ ≤ δ₀ → IsGoodSquare η σ₁ s δ b y (8 * s) →
      IsGoodSquare η σ₂ s δ b y s' → IsGoodSquare η σ₃ s' δ b y S →
      C * (s / S) ^ 2 ≤ 1 / 2 → ∃ w ∈ posSols η b (ball y s), ∀ x ∈ ball y s,
        |Real.log (density η b S x / w x)| ≤ 2 * (C * (s / S) ^ 2) := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hE⟩ := hE
  obtain ⟨δ₂, c, C₂, hδ₂, hc, hC₂, hD⟩ := hD
  refine ⟨min δ₁ δ₂, 64 * C₁ * ((c ^ 2)⁻¹ + C₂), lt_min hδ₁ hδ₂, by positivity, ?_⟩
  intro η σ₁ σ₂ σ₃ s s' S δ b y hs hs' hS hδ g₁ g₂ g₃ ht
  have hη := g₁.eta_pos
  have hs'0 : 0 < s' := by linarith
  have hS0 : 0 < S := by linarith
  have hd₁ := hδ.trans (min_le_left _ _)
  have hd₂ := hδ.trans (min_le_right _ _)
  have dens : ∀ r, 0 < r → Continuous (density η b r) ∧ ∀ x, 0 < density η b r x := fun r hr => by
    obtain ⟨C, hC, h⟩ := hG (η * r)
    obtain ⟨h1, h2, -⟩ := h η r b hη.le hr le_rfl b.measurable_coe b.norm_value_le
    exact ⟨h1, fun x => (by positivity : (0 : ℝ) < C⁻¹).trans_le (h2 x).1⟩
  obtain ⟨cs, ps⟩ := dens s hs
  obtain ⟨cs', ps'⟩ := dens s' hs'0
  obtain ⟨cS, pS⟩ := dens S hS0
  set U := ball y s with hUdef
  have hU : IsOpen U := isOpen_ball
  have hUb : Bornology.IsBounded U := isBounded_ball
  -- comparison of the densities
  have hlow : ∀ x ∈ U, density η b s x ≤ (c ^ 2)⁻¹ * density η b S x := fun x hx => by
    have h1 := (hD η σ₂ s δ b y s' s' g₂ hd₂ le_rfl x (ball_subset_square (by linarith) hx)).1
    have h2 := (hD η σ₃ s' δ b y S S g₃ hd₂ le_rfl x (ball_subset_square (by linarith) hx)).1
    rw [div_self hs'0.ne', one_pow, mul_one, le_div_iff₀ (ps x)] at h1
    rw [div_self hS0.ne', one_pow, mul_one, le_div_iff₀ (ps' x)] at h2
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hharn : ∀ x ∈ U, ∀ x' ∈ U, density η b S x' ≤
      C₂ * (density η b S x / density η b s x) * density η b s x' := fun x hx x' hx' => by
    have h1 := (hD η σ₁ s δ b y (8 * s) S g₁ hd₂ (hs'.trans hS) x'
      (ball_subset_square (by linarith) hx')).2 x (ball_subset_square (by linarith) hx)
    rwa [div_le_iff₀ (ps x')] at h1
  -- the potentials
  have hmem : ∀ f : Plane → ℝ, Continuous f → MemLp (U.indicator f) 2 (volume.restrict U) :=
    fun f hf => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall y s).exists_bound_of_continuousOn hf.continuousOn
      have : IsFiniteMeasure (volume.restrict U) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine MemLp.of_bound (hf.aestronglyMeasurable.indicator hU.measurableSet) (max M 0)
        (.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx]; simp
  have pot := fun f (hf : Continuous f) => hK U η 0 b hU (Or.inr ⟨le_rfl, hUb⟩) b.measurable_coe
    b.norm_value_le (U.indicator f) (hmem f hf)
  have hUsq : U ⊆ openSquare y (1 / 2 * (8 * s)) := ball_subset_square (by linarith)
  have hrhs : ∀ (f : Plane → ℝ) {w : Plane → ℝ} {q : Plane → Plane},
      IsWeakAdjointSol U η b 0 (U.indicator f) w q → IsWeakAdjointSol U η b 0 f w q :=
    fun f w q h φ hφ => by
      rw [h φ hφ]
      exact setIntegral_congr_fun hU.measurableSet fun x hx => by
        simp only [indicator_of_mem hx]
  obtain ⟨-, -, -, q₁, a₁, a₂, -⟩ := pot (fun _ => ((8 * s) ^ 2)⁻¹) continuous_const
  have b₁ := hE η σ₁ s δ b y (8 * s) g₁ hd₁ U hU hUsq _ _ a₁ (Or.inl (hrhs _ a₂))
  obtain ⟨i₂, -, -, q₂, a₃, a₄, -⟩ := pot (fun x => ((8 * s) ^ 2)⁻¹ * density η b s x)
    (continuous_const.mul cs)
  have b₂ := hE η σ₁ s δ b y (8 * s) g₁ hd₁ U hU hUsq _ _ a₃ (Or.inr (hrhs _ a₄))
  obtain ⟨i₃, -⟩ := pot (fun _ => (S ^ 2)⁻¹) continuous_const
  obtain ⟨i₄, -⟩ := pot (fun x => (S ^ 2)⁻¹ * density η b S x) (continuous_const.mul cS)
  obtain ⟨-, -, cz, q, z₁, z₂, -⟩ := pot (fun x => (S ^ 2)⁻¹ * (1 - density η b S x))
    (continuous_const.mul (continuous_const.sub cS))
  set z := killedAdjoint U η b 0 (U.indicator fun x => (S ^ 2)⁻¹ * (1 - density η b S x)) with hz
  have hzsub : ∀ x, z x = killedAdjoint U η b 0 (U.indicator fun _ => (S ^ 2)⁻¹) x -
      killedAdjoint U η b 0 (U.indicator fun x => (S ^ 2)⁻¹ * density η b S x) x := fun x => by
    rw [hz]
    unfold killedAdjoint
    rw [← integral_sub (i₃ x) (i₄ x)]
    refine integral_congr_ae (.of_forall fun x' => ?_)
    by_cases hx' : x' ∈ U
    · simp only [indicator_of_mem hx']; ring
    · simp only [indicator_of_notMem hx']; ring
  have hpos : ∀ (f : Plane → ℝ) (x : Plane), (∀ x, 0 ≤ f x) →
      0 ≤ killedAdjoint U η b 0 (U.indicator f) x := fun f x hf =>
    integral_nonneg fun x' => mul_nonneg ENNReal.toReal_nonneg
      (indicator_nonneg (fun _ _ => hf _) _)
  have hSs : (S ^ 2)⁻¹ = 64 * (s / S) ^ 2 * ((8 * s) ^ 2)⁻¹ := by field_simp; norm_num
  set t := (s / S) ^ 2 with htdef
  have ht0 : 0 < t := by positivity
  have hae : ∀ᵐ x ∂volume.restrict U, |z x| ≤
      64 * C₁ * ((c ^ 2)⁻¹ + C₂) * t * density η b S x := by
    filter_upwards [b₁, b₂, ae_restrict_mem hU.measurableSet] with x h1 h2 hx
    have e1 : killedAdjoint U η b 0 (U.indicator fun _ => (S ^ 2)⁻¹) x =
        64 * t * killedAdjoint U η b 0 (U.indicator fun _ => ((8 * s) ^ 2)⁻¹) x := by
      rw [← killedAdjoint_const_mul]
      congr 1
      ext x'
      by_cases hx' : x' ∈ U
      · simp only [indicator_of_mem hx', hSs]
      · simp only [indicator_of_notMem hx', mul_zero]
    have e2 : killedAdjoint U η b 0 (U.indicator fun x => (S ^ 2)⁻¹ * density η b S x) x ≤
        64 * t * (C₂ * (density η b S x / density η b s x)) *
          killedAdjoint U η b 0 (U.indicator fun x => ((8 * s) ^ 2)⁻¹ * density η b s x) x := by
      rw [← killedAdjoint_const_mul]
      refine killedAdjoint_le (i₄ x) ?_ fun x' => ?_
      · have := (i₂ x).const_mul (64 * t * (C₂ * (density η b S x / density η b s x)))
        refine this.congr (.of_forall fun x' => ?_)
        simp only
        ring
      · by_cases hx' : x' ∈ U
        · simp only [indicator_of_mem hx']
          rw [hSs]
          calc _ ≤ 64 * t * ((8 * s) ^ 2)⁻¹ *
                (C₂ * (density η b S x / density η b s x) * density η b s x') :=
                mul_le_mul_of_nonneg_left (hharn x hx x' hx') (by positivity)
            _ = _ := by ring
        · simp only [indicator_of_notMem hx', mul_zero, le_refl]
    have p1 := ps x
    have p2 := pS x
    have e3 : 64 * t * (C₂ * (density η b S x / density η b s x)) *
        (C₁ * density η b s x) = 64 * C₁ * C₂ * t * density η b S x := by field_simp
    have h3 : killedAdjoint U η b 0 (U.indicator fun _ => (S ^ 2)⁻¹) x ≤
        64 * C₁ * (c ^ 2)⁻¹ * t * density η b S x := by
      rw [e1]
      calc _ ≤ 64 * t * (C₁ * ((c ^ 2)⁻¹ * density η b S x)) := by
            gcongr
            exact h1.2.trans (by gcongr; exact hlow x hx)
        _ = _ := by ring
    have h4 : killedAdjoint U η b 0 (U.indicator fun x => (S ^ 2)⁻¹ * density η b S x) x ≤
        64 * C₁ * C₂ * t * density η b S x := by
      rw [← e3]
      refine e2.trans ?_
      gcongr
      exact h2.2
    have h5 := hpos (fun _ => (S ^ 2)⁻¹) x fun _ => by positivity
    have h6 := hpos (fun x => (S ^ 2)⁻¹ * density η b S x) x fun x => by
      have := pS x; positivity
    have h7 : 0 ≤ 64 * C₁ * C₂ * t * density η b S x := by positivity
    have h8 : 0 ≤ 64 * C₁ * (c ^ 2)⁻¹ * t * density η b S x := by positivity
    have e4 : 64 * C₁ * ((c ^ 2)⁻¹ + C₂) * t * density η b S x =
        64 * C₁ * (c ^ 2)⁻¹ * t * density η b S x + 64 * C₁ * C₂ * t * density η b S x := by ring
    rw [hzsub, e4, abs_le]
    constructor <;> linarith
  have hall := forall_le_of_ae hU cz.abs (continuousOn_const.mul cS.continuousOn) hae
  obtain ⟨C', -, hG⟩ := hG (η * S)
  obtain ⟨-, -, p, hp1, hp2⟩ := hG η S b hη.le hS0 le_rfl b.measurable_coe b.norm_value_le
  have hsol := isAdjointSol_sub hU b.measurable_coe b.norm_value_le cS hp1 hp2 cz z₁.toIsH1 z₂
    fun x hx => by simp only [indicator_of_mem hx]
  exact ⟨_, ⟨⟨_, hsol⟩, fun x hx => (abs_log_ratio_le (pS x) (hall x hx) ht).1⟩, fun x hx =>
    (abs_log_ratio_le (pS x) (hall x hx) ht).2⟩

end DensShell

end PlanarDrift
