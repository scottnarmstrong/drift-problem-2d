module

public import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
public import PlanarDrift.Proofs.Bg.SpacesNew.Continuous
public import PlanarDrift.Proofs.Bg.SquareH2.Green
public import PlanarDrift.Proofs.Good.Potentials.Order
public import PlanarDrift.Proofs.Good.Potentials.Source
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! The lower bound of (8.5) for the mass zero, §8.4: the potential in `½□` of a
function with a part of its mass in `⅜□` is bounded from below in `¼□`. A part of the target
`Good.PotentialMass`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

theorem isCoeff_const {U : Set Plane} {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) :
    IsCoeff U (fun _ => σ) 0 where
  aestronglyMeasurable_rho := aestronglyMeasurable_const
  aestronglyMeasurable_k := aestronglyMeasurable_const
  bounds := ⟨2, two_pos, ae_of_all _ fun _ => ⟨by norm_num at hσ ⊢; exact hσ.1, hσ.2, by simp⟩⟩

/-- The solution of `-σΔy = f` in a square with zero boundary values, for `f ≥ 0`, is at least the
mass of `f` in the square of three quarters of the side, up to a factor, §8.4. -/
theorem exists_green_lower : ∃ c : ℝ, 0 < c ∧ ∀ (z : Plane) (l σ : ℝ) (f y : Plane → ℝ)
    (p : Plane → Plane), 0 < l → σ ∈ Icc (1 / 2 : ℝ) 2 →
    MemLp f 2 (volume.restrict (openSquare z l)) → (∀ x, 0 ≤ f x) → IsH10 (openSquare z l) y p →
    IsWeakSol (openSquare z l) (fun _ => σ) 0 0 f p →
    ∀ᵐ x ∂volume.restrict (openSquare z (3 / 4 * l)),
      c * ∫ x' in openSquare z (3 / 4 * l), f x' ≤ y x := by
  obtain ⟨c, hc, H⟩ := Bg.GreenSquare.proof
  obtain ⟨_, hcut⟩ := Bg.Cutoff.proof
  refine ⟨c / 2, by positivity, fun z l σ f y p hl hσ hf hf0 hy hsol => ?_⟩
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ.1
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  have hsub : openSquare z (3 / 4 * l) ⊆ openSquare z l := openSquare_mono z (by linarith)
  -- the equation of the gradient
  have heq : ∀ φ, IsTest (openSquare z l) φ →
      ∫ x in openSquare z l, ⟪p x, ∇ φ x⟫ = σ⁻¹ * ∫ x in openSquare z l, f x * φ x := by
    intro φ hφ
    have h1 := hsol φ hφ
    simp only [flux, Pi.zero_apply, zero_smul, sub_zero, real_inner_smul_left,
      inner_zero_left] at h1
    rw [integral_const_mul] at h1
    rw [← h1, inv_mul_cancel_left₀ hσ0.ne']
  have hnn : ∀ φ, IsTest (openSquare z l) φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in openSquare z l, ⟪p x, ∇ φ x⟫ := fun φ hφ h0 => by
    rw [heq φ hφ]
    exact mul_nonneg (inv_pos.2 hσ0).le
      (integral_nonneg fun x => mul_nonneg (hf0 x) (h0 x))
  have hG := H z l hl p p y hy.gradMemLp hy hnn fun φ _ => rfl
  -- an exhaustion by concentric squares
  set a : ℕ → ℝ := fun n => 3 / 4 * l * (1 - 1 / ((n : ℝ) + 1)) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact mul_nonneg (by positivity) (by linarith)
  have ha1 : ∀ n, a n < 3 / 4 * l := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h34 : 0 < 3 / 4 * l := by positivity
    simp only [ha]
    nlinarith
  have hmono : Monotone fun n => openSquare z (a n) := fun m n hmn => by
    refine openSquare_mono z ?_
    simp only [ha]
    gcongr
  have hunion : ⋃ n, openSquare z (a n) = openSquare z (3 / 4 * l) := by
    refine subset_antisymm (iUnion_subset fun n => openSquare_mono z (ha1 n).le) fun x hx => ?_
    have hlim : Tendsto a atTop (𝓝 (3 / 4 * l)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      simpa [ha] using this.const_mul (3 / 4 * l)
    have : ∀ᶠ n in atTop, ∀ i, |x i - z i| < a n / 2 :=
      eventually_all.2 fun i => (hlim.div_const 2).eventually_const_lt (hx i)
    obtain ⟨n, hn⟩ := this.exists
    exact mem_iUnion.2 ⟨n, hn⟩
  have hfi : IntegrableOn f (⋃ n, openSquare z (a n)) := by
    rw [hunion]
    exact (hf.integrable (by norm_num)).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hlim := tendsto_setIntegral_of_monotone
    (fun n => (isOpen_openSquare z (a n)).measurableSet) hmono hfi
  rw [hunion] at hlim
  have key : ∀ n, ∀ᵐ x ∂volume.restrict (openSquare z (3 / 4 * l)),
      c / 2 * ∫ x' in openSquare z (a n), f x' ≤ y x := by
    intro n
    obtain ⟨χ, hχ, hχ01, hχ1, -⟩ := hcut z (a n) (3 / 4 * l) (ha0 n) (ha1 n)
    filter_upwards [hG χ hχ hχ01] with x hx
    refine le_trans ?_ hx
    have hχ' := IsTest.mono hχ hsub
    have i1 := integrable_mul_test hf hχ'
    have h1 : ∫ x' in openSquare z (a n), f x' ≤ ∫ x' in openSquare z l, f x' * χ x' := by
      have hs : openSquare z (a n) ⊆ openSquare z l :=
        (openSquare_mono z (ha1 n).le).trans hsub
      calc _ = ∫ x' in openSquare z (a n), f x' * χ x' :=
            setIntegral_congr_fun (isOpen_openSquare z _).measurableSet fun x' hx' => by
              simp [hχ1 x' fun i => (hx' i).le]
        _ ≤ _ := setIntegral_mono_set i1
            (ae_of_all _ fun x' => mul_nonneg (hf0 x') (hχ01 x').1) hs.eventuallyLE
    have h0 : 0 ≤ ∫ x' in openSquare z (a n), f x' := integral_nonneg fun x' => hf0 x'
    have h2 : (1 / 2 : ℝ) ≤ σ⁻¹ := by
      rw [one_div]; exact inv_anti₀ hσ0 hσ.2
    rw [heq χ hχ']
    calc c / 2 * ∫ x' in openSquare z (a n), f x' =
          c * (1 / 2 * ∫ x' in openSquare z (a n), f x') := by ring
      _ ≤ _ := by gcongr
  filter_upwards [ae_all_iff.2 key] with x hx
  exact le_of_tendsto' (hlim.const_mul (c / 2)) hx

/-- (8.5), the lower bound for the mass zero, §8.4. -/
theorem exists_lower_zero (hE : Good.PotentialExists.Stmt) (hD : Good.DirichletSquare.Stmt)
    (hU : Good.UnitSolution.Stmt) (hC : Good.QuotientComparison.Stmt)
    {A : ℝ} (hA : 1 ≤ A) : ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane)
      (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
    ∀ f : Plane → ℝ, MemLp f ∞ (volume.restrict (openSquare z l)) → (∀ x, 0 ≤ f x) →
      sourceNorm (1 / 10) z l (source z l 0 f) ≤ ENNReal.ofReal A →
      A⁻¹ ≤ ∫ x in openSquare z (3 / 8 * l), f x →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH10 (openSquare z (1 / 2 * l)) ζ p →
      IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e 0 0 f ζ p →
      ∀ᵐ x ∂volume.restrict (openSquare z (1 / 4 * l)), c ≤ ζ x := by
  obtain ⟨cg, hcg, hG⟩ := exists_green_lower
  obtain ⟨CR, hCR, hR⟩ := exists_source_restrict (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨δD, CD, hδD, hCD, hD⟩ := hD
  obtain ⟨δU, CU, hδU, hCU, hU⟩ := hU
  obtain ⟨CL, hCL, hL⟩ := TK.LineSquare.proof (1 / 10) (1 / 2) (3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨α, CH, hα, hα1, hH⟩ := Bg.InteriorHolder.proof (1 / 2) 4 (by norm_num) (by norm_num)
    (by norm_num)
  have hA0 : 0 < A := by linarith
  set c₁ := cg * A⁻¹ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set B := CL * (CD * 2 * (CR * A)) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min (δD / 2) (min δU (min (1 / (2 * CU)) (c₁ / (2 * B)))), c₁ / 8, by positivity,
    by positivity, ?_⟩
  intro η b ρ k e σ r δ z l h hδ f hf hf0 hfA hfm ζ p hζ heq
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  simp only [le_min_iff] at hδ
  obtain ⟨d1, d2, d3, d4⟩ := hδ
  have d3' : CU * δ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at d3; linarith
  have d4' : B * δ ≤ c₁ / 2 := by
    rw [le_div_iff₀ (by positivity)] at d4; linarith
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  set l' := 1 / 2 * l with hl'
  have hl'0 : 0 < l' := by positivity
  have hsub : openSquare z l' ⊆ openSquare z l := openSquare_mono z (by rw [hl']; linarith)
  have hUo := isOpen_openSquare z l'
  have h' : IsGaugedSquare η b ρ k e σ r (δ / (1 / 2)) z l' :=
    Good.Smaller.proof η b ρ k e σ r δ z z l (1 / 2) h ⟨by norm_num, by norm_num⟩ hsub
  have hS := Setting.of_square h'
  have hf' : MemLp f ∞ (volume.restrict (openSquare z l')) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hfin' := Spaces.isFiniteMeasure_openSquare z l'
  have hf2 : MemLp f 2 (volume.restrict (openSquare z l')) := hf'.mono_exponent le_top
  -- the continuous version of the potential
  obtain ⟨ζc, pc, hζcc, hζc, hζceq, huniq⟩ := hE (openSquare z l') η b ρ k e r 0 hUo hS.bounded
    hS.eta_pos hS.measurable hS.norm_le hS.length_pos hS.gauge hS.residual le_rfl f hf'
  have hζζ := huniq ζ p hζ heq
  -- the solution with constant coefficients, and its continuous version
  obtain ⟨y, py, -, hy, hysol, -⟩ := Bg.Dirichlet.proof (openSquare z l') (fun _ => σ) 0 0 hUo
    hS.bounded (isCoeff_const h.sigma_mem) le_rfl 0 0 IsH1.zero 0 f MemLp.zero hf2
  simp only [Pi.zero_apply, sub_zero, zero_mul] at hy hysol
  obtain ⟨yc, hycc, hycy, -⟩ := hH (openSquare z l') (fun _ => σ) 0 y f py 0 hUo
    (isCoeff_const h.sigma_mem) (ae_of_all _ fun _ => ⟨h.sigma_mem.1, by
      norm_num; exact h.sigma_mem.2, by simp⟩)
    (fun z' s hz => IsH1.mono (isOpen_openSquare z' s) (subset_closure.trans hz) hy.toIsH1)
    (fun z' s hz => ⟨MemLp.zero, hf2.mono_measure
      (Measure.restrict_mono (subset_closure.trans hz) le_rfl)⟩) hysol
  have hyc : IsH10 (openSquare z l') yc py := hy.congr_ae hycy.symm .rfl
  have h38 : 3 / 4 * l' = 3 / 8 * l := by rw [hl']; ring
  have hs34 : openSquare z (3 / 4 * l') ⊆ openSquare z l' := openSquare_mono z (by linarith)
  have hylow : ∀ x ∈ openSquare z (3 / 4 * l'), c₁ ≤ yc x := by
    have h1 := hG z l' σ f yc py hl'0 h.sigma_mem hf2 hf0 hyc hysol
    have h2 : c₁ ≤ cg * ∫ x' in openSquare z (3 / 4 * l'), f x' := by
      rw [h38]; exact mul_le_mul_of_nonneg_left hfm hcg.le
    intro x hx
    have := nonneg_of_ae_nonneg (g := fun x => yc x - c₁) (isOpen_openSquare z _)
      ((hycc.mono hs34).sub continuousOn_const)
      (h1.mono fun x hx => sub_nonneg.2 (h2.trans hx)) x hx
    linarith
  -- a concentric square on whose boundary the two functions are close
  have hd := hD η b ρ k e σ r (δ / (1 / 2)) z l' h' (by linarith) 0 f (CR * A) MemLp.zero hf2
    (by positivity) (hR z l l' A hl'0 (by rw [hl']; linarith) (by rw [hl']; linarith) hA0.le f hfA)
    ζc yc pc py hζc (.inr hζceq) hyc hysol
  obtain ⟨m, hm1, hm2, hm⟩ := hL z l' hl'0 (fun x => ζc x - yc x) (fun x => pc x - py x)
    (IsH10.sub hζc hyc).toIsH1 (hζcc.sub hycc)
  have hclV : closure (openSquare z m) ⊆ openSquare z (3 / 4 * l') :=
    closure_openSquare_subset z hm2
  have hbd : ∀ x ∈ frontier (openSquare z m), c₁ / 2 ≤ ζc x := by
    intro x hx
    have h1 := (hm x hx).trans (mul_le_mul_right hd _)
    rw [← ENNReal.ofReal_mul hCL.le, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
      Real.norm_eq_abs] at h1
    have h2 : CL * (CD * (δ / (1 / 2)) * (CR * A)) = B * δ := by rw [hB]; ring
    have h3 := hylow x (hclV (frontier_subset_closure hx))
    have h4 := (abs_le.1 h1).1
    linarith
  -- comparison with the solution which is close to one
  obtain ⟨ζ₀, p₀, hζ₀c, hζ₀, -, hζ₀eq, hζ₀1⟩ := hU η b ρ k e σ r δ z l h d2
  have hVU : openSquare z m ⊆ openSquare z l' := (subset_closure.trans hclV).trans hs34
  have hVo := isOpen_openSquare z m
  have hSV := hS.mono hVo hVU
  have hcl' : closure (openSquare z m) ⊆ openSquare z l' := hclV.trans hs34
  have hζV := hζc.toIsH1.mono hVo hVU
  have hζ₀V := hζ₀.mono hVo (hVU.trans hsub)
  have hfV := hf2.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hW : IsH1 (openSquare z m) (fun x => ζc x - c₁ / 4 * ζ₀ x) (pc - (c₁ / 4) • p₀) := by
    simpa [Pi.sub_def] using IsH1.sub hζV (IsH1.const_smul hζ₀V (c₁ / 4))
  have hWc : ContinuousOn (fun x => ζc x - c₁ / 4 * ζ₀ x) (closure (openSquare z m)) :=
    (hζcc.mono hcl').sub (continuousOn_const.mul (hζ₀c.mono (hcl'.trans hsub)))
  have key := hSV.comparison hC le_rfl hW (fun φ hφ hφ0 => ?_)
    ⟨_, Bg.H10OfContinuous.proof _ hVo hSV.bounded _ _ (IsH1.posPart hVo (IsH1.neg hW))
      (hWc.neg.sup continuousOn_const) fun x hx => ?_⟩
  · have h4 : openSquare z (1 / 4 * l) ⊆ openSquare z m :=
      openSquare_mono z (by rw [hl'] at hm1; linarith)
    have h5 : openSquare z (1 / 4 * l) ⊆ openSquare z l' := h4.trans hVU
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h4 key,
      ae_restrict_of_ae_restrict_of_subset h5 hζζ,
      ae_restrict_mem (isOpen_openSquare z (1 / 4 * l)).measurableSet] with x h6 h7 h8
    have h9 := (abs_le.1 (hζ₀1 x (h5 h8))).1
    have h10 : 1 / 2 ≤ ζ₀ x := by linarith
    have h11 : c₁ / 4 * (1 / 2) ≤ c₁ / 4 * ζ₀ x := by gcongr
    rw [h7]
    linarith
  · have e1 := (hζceq.mono hUo.measurableSet hVU).integral_eq hSV.gauge.isCoeff hSV.residual hζV
      hfV hφ
    have e2 := (hζ₀eq.mono (isOpen_openSquare z l).measurableSet (hVU.trans hsub)).integral_eq
      hSV.gauge.isCoeff hSV.residual hζ₀V MemLp.zero hφ
    rw [integral_quotient_sub hSV.gauge.isCoeff hSV.residual hζV hζ₀V _ hφ, e1, e2]
    simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, sub_zero]
    exact integral_nonneg fun x => mul_nonneg (hf0 x) (hφ0 x)
  · have h1 := hbd x hx
    have h2 := (abs_le.1 (hζ₀1 x (hcl' (frontier_subset_closure hx)))).2
    have h3 : c₁ / 4 * ζ₀ x ≤ c₁ / 4 * (3 / 2) := by gcongr; linarith
    exact max_eq_right (by linarith)

end GoodPot

end PlanarDrift
