module

public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Sharp.Rate.Bounds

/-! Assembly of `Sharp.RateUnit`, Steps 2 and 3 of the proof of Theorem C, §13.3, for a domain
in the unit square. The upper limit of the norm is bounded from below by one test function near the
first eigenfunction, and from above by finitely many test functions for finitely many averages. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

open SharpBasic (tendsto_two_pow)

/-! ### Norms of multiples -/

theorem layerNorm_const_mul (U : Set Plane) (c : ℝ) (w : Plane → ℝ) :
    layerNorm U (fun x => c * w x) = ENNReal.ofReal |c| * layerNorm U w := by
  have h : ENNReal.ofReal |c| = (‖c‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.enorm_eq_ofReal_abs, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [layerNorm, layerNorm, h, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← lintegral_const_mul' _ _ (by simp)]
  simp only [enorm_mul, mul_pow, mul_assoc]

theorem eLpNorm_const_mul_two (U : Set Plane) (c : ℝ) (w : Plane → ℝ) :
    eLpNorm (fun x => c * w x) 2 (volume.restrict U) =
      ENNReal.ofReal |c| * eLpNorm w 2 (volume.restrict U) := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact eLpNorm_const_smul c w 2 _

theorem ofReal_inv_mul_le {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} {e : ℝ≥0∞} (h : e ≤ ENNReal.ofReal (a * ρ)) :
    ENNReal.ofReal |ρ⁻¹| * e ≤ ENNReal.ofReal a := by
  rw [abs_of_pos (inv_pos.2 hρ)]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem le_ofReal_of_inv_mul_le {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} {e : ℝ≥0∞}
    (h : ENNReal.ofReal |ρ⁻¹| * e ≤ ENNReal.ofReal a) : e ≤ ENNReal.ofReal (a * ρ) := by
  rw [abs_of_pos (inv_pos.2 hρ)] at h
  have := mul_le_mul_right h (ENNReal.ofReal ρ)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul hρ.le, mul_comm] at this

/-! ### The upper bound -/

/-- For one function `d = u - x₁` and the rate `ρ`: from the bounds of finitely many integrals to
the bound of the norm. -/
theorem norm_le_of_tests {U : Set Plane} {M ε a ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (ha : 0 ≤ a)
    {m : ℕ} {E : Fin m → Set Plane} {N : ℕ} {φ : Fin N → Plane → ℝ}
    (hE : ∀ j, MeasurableSet (E j))
    (hφ : ∀ w : Plane → ℝ, MemLp w 2 (volume.restrict U) → layerNorm U w ≤ ENNReal.ofReal M →
      ∃ i, eLpNorm (fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, w y) x) 2
        (volume.restrict U) ≤ ENNReal.ofReal (|∫ x in U, w x * Δ (φ i) x| + ε))
    {d : Plane → ℝ} (hd : MemLp d 2 (volume.restrict U))
    (hdM : layerNorm U d ≤ ENNReal.ofReal (M * ρ))
    (hdE : eLpNorm (fun x => d x - ∑ j, (E j).indicator (fun _ => ⨍ y in E j, d y) x) 2
      (volume.restrict U) ≤ ENNReal.ofReal (ε * ρ))
    (hdφ : ∀ i, |∫ x in U, d x * Δ (φ i) x| ≤ a * ρ) :
    eLpNorm d 2 (volume.restrict U) ≤ ENNReal.ofReal ((a + 2 * ε) * ρ) := by
  obtain ⟨i, hi⟩ := hφ (fun x => ρ⁻¹ * d x) (hd.const_mul _) (by
    rw [layerNorm_const_mul]; exact ofReal_inv_mul_le hρ hdM)
  have e1 : (fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, ρ⁻¹ * d y) x) =
      fun x => ρ⁻¹ * ∑ j, (E j).indicator (fun _ => ⨍ y in E j, d y) x := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ E j
    · simp only [indicator_of_mem hx, setAverage_eq, integral_const_mul, smul_eq_mul]; ring
    · simp [hx]
  have e2 : ∫ x in U, ρ⁻¹ * d x * Δ (φ i) x = ρ⁻¹ * ∫ x in U, d x * Δ (φ i) x := by
    rw [← integral_const_mul]; simp only [mul_assoc]
  rw [e1, eLpNorm_const_mul_two, e2, abs_mul, abs_of_pos (inv_pos.2 hρ)] at hi
  have h1 : ρ⁻¹ * |∫ x in U, d x * Δ (φ i) x| ≤ a := by
    rw [inv_mul_le_iff₀ hρ, mul_comm]; exact hdφ i
  have h2 := le_ofReal_of_inv_mul_le hρ (by
    rw [abs_of_pos (inv_pos.2 hρ)]
    exact hi.trans (ENNReal.ofReal_le_ofReal (add_le_add_left h1 ε)))
  have hm : AEStronglyMeasurable (fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, d y) x)
      (volume.restrict U) :=
    (Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.indicator (hE j)).aestronglyMeasurable
  have h3 := eLpNorm_add_le (μ := volume.restrict U) (p := 2)
    (f := d - fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, d y) x)
    (g := fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, d y) x) (by norm_num)
  rw [sub_add_cancel] at h3
  refine (h3.trans (add_le_add hdE h2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### The lower bound -/

theorem integral_sq_test {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x, φ x ^ 2 = ∫ x in U, φ x ^ 2 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)]
  simp

theorem norm_ge_of_test {U : Set Plane} {l κ c ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hc : 0 ≤ c) {F φ d : Plane → ℝ} (hF : MemLp F 2 (volume.restrict U)) (hφ : IsTest U φ)
    (hd : MemLp d 2 (volume.restrict U)) (hF0 : 0 < √(∫ x in U, F x ^ 2))
    (h1 : eLpNorm (fun x => φ x - F x) 2 (volume.restrict U) ≤ ENNReal.ofReal κ)
    (h2 : |∫ x in U, ρ⁻¹ * d x * (l * F x + Δ φ x)| ≤ κ)
    (h3 : (c * √(∫ x, φ x ^ 2) - κ) * ρ ≤ |∫ x in U, d x * Δ φ x|) :
    ENNReal.ofReal ((c / l - (c + 2) * κ / (l * √(∫ x in U, F x ^ 2))) * ρ) ≤
      eLpNorm d 2 (volume.restrict U) := by
  set a := √(∫ x in U, F x ^ 2) with ha
  have hφm : MemLp φ 2 (volume.restrict U) := (hφ.memLp 2 volume).restrict U
  have hΔm : MemLp (Δ φ) 2 (volume.restrict U) :=
    (KilledB.memLp_laplacian_test hφ 2 volume).restrict U
  -- `a ≤ κ + ‖φ‖`
  have b1 : a ≤ κ + √(∫ x, φ x ^ 2) := by
    have h4 := eLpNorm_add_le (μ := volume.restrict U) (p := 2) (f := F - φ) (g := φ)
      (by norm_num)
    rw [sub_add_cancel, eLpNorm_sub_comm] at h4
    have h5 := h4.trans (add_le_add h1 le_rfl)
    rw [eLpNorm_two_eq_ofReal_sqrt hF, eLpNorm_two_eq_ofReal_sqrt hφm,
      ← ENNReal.ofReal_add hκ.le (Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    rw [integral_sq_test hφ]
    simpa using h5
  -- the pairing with `F`
  have b2 := Lip.abs_integral_inner_le hF hd
  have b3 : |∫ x in U, F x * d x| ≤ a * √(∫ x in U, ‖d x‖ ^ 2) := by
    simpa [ha, mul_comm] using b2
  have i1 : Integrable (fun x => F x * d x) (volume.restrict U) := hF.integrable_mul hd
  have i2 : Integrable (fun x => d x * Δ φ x) (volume.restrict U) := hd.integrable_mul hΔm
  have e : ∫ x in U, ρ⁻¹ * d x * (l * F x + Δ φ x) =
      ρ⁻¹ * (l * (∫ x in U, F x * d x) + ∫ x in U, d x * Δ φ x) := by
    rw [← integral_const_mul, ← integral_add (i1.const_mul l) i2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ] at h2
  rw [eLpNorm_two_eq_ofReal_sqrt hd]
  refine ENNReal.ofReal_le_ofReal ?_
  set n := √(∫ x in U, ‖d x‖ ^ 2)
  set I := ∫ x in U, F x * d x
  set J := ∫ x in U, d x * Δ φ x
  have b4 : |J| ≤ l * (a * n) + ρ * κ := by
    have h5 := abs_sub_abs_le_abs_sub J (-(l * I))
    rw [sub_neg_eq_add, add_comm J, abs_neg, abs_mul, abs_of_pos hl] at h5
    have := mul_le_mul_of_nonneg_left b3 hl.le
    linarith
  have b5 := h3.trans b4
  have b6 : (c * a - (c + 2) * κ) * ρ ≤ l * a * n := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 hc) hρ.le
    linarith only [this, b5]
  have hla : 0 < l * a := mul_pos hl hF0
  refine le_of_mul_le_mul_left ?_ hla
  refine le_trans (le_of_eq ?_) b6
  field_simp

/-! ### The limit superior -/

theorem limsup_eq_of_bounds {e : ℝ → ℝ≥0∞} {a : ℝ}
    (h1 : ∀ k : ℕ, ∀ᶠ R in atTop, e R ≤ ENNReal.ofReal ((a + 1 / ((k : ℝ) + 1)) * rateSize R))
    (h2 : ∀ k : ℕ, ∃ᶠ R in atTop, ENNReal.ofReal ((a - 1 / ((k : ℝ) + 1)) * rateSize R) ≤ e R) :
    limsup (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) * e R) atTop =
      ENNReal.ofReal a := by
  have hρ : ∀ᶠ R : ℝ in atTop, 0 < rateSize R ∧
      ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) = ENNReal.ofReal (rateSize R)⁻¹ := by
    filter_upwards [eventually_rateSize_pos] with R hR
    refine ⟨hR, ?_⟩
    rw [rateSize, ← Real.sqrt_inv, inv_div]
  have key : ∀ c r : ℝ, 0 < r → ENNReal.ofReal r⁻¹ * ENNReal.ofReal (c * r) = ENNReal.ofReal c := by
    intro c r hr
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hk : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_antisymm ?_ ?_
  · have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (a + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal a)) := by
      simpa using ENNReal.tendsto_ofReal (hk.const_add a)
    refine ge_of_tendsto' h3 fun k => limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hρ, h1 k] with R a1 a2
    rw [a1.2, ← key (a + 1 / ((k : ℝ) + 1)) _ a1.1]
    exact mul_le_mul_right a2 _
  · have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (a - 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal a)) := by
      simpa using ENNReal.tendsto_ofReal (hk.const_sub a)
    refine le_of_tendsto' h3 fun k => le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine ((h2 k).and_eventually hρ).mono ?_
    rintro R ⟨a2, a1⟩
    rw [a1.2, ← key (a - 1 / ((k : ℝ) + 1)) _ a1.1]
    exact mul_le_mul_right a2 _

/-! ### The assembly -/

theorem Sharp.RateUnit.proof_of (hDy : Sharp.Dyadic.Stmt) (hB : Sharp.Bounds.Stmt)
    (hN : Sharp.DilateNet.Stmt) (hT : Bg.TestLaplacian.Stmt) (hS : Bg.SupTest.Stmt)
    (hE : Bg.FirstEigenvalue.Stmt) : Sharp.RateUnit.Stmt := by
  intro μ hμ Q hQ
  obtain ⟨P₁, hDy⟩ := hDy μ Q hQ
  obtain ⟨P₂, hB⟩ := hB μ Q hQ
  refine ⟨max P₁ P₂, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hDy⟩ := hDy Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hB⟩ := hB Cst P hCst ((le_max_right _ _).trans hP)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hind ahom hh hlim U hU hU1 l hl => ?_⟩
  replace hDy := hDy η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hind ahom hh hlim
  obtain ⟨M, hM, hB1, hB2⟩ := hB η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ hind U hU hU1
  have hUo := hU.isOpen
  have hUb := hU.isBounded
  -- the eigenvalue and the eigenfunction
  obtain ⟨F, q, hF, hF0, hFe⟩ := hl.1
  have hne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hF0 (by simp [h, Filter.EventuallyEq])
  obtain ⟨l', hl'0, hl', hres⟩ := hE U hU hne
  obtain rfl : l' = l := le_antisymm (hl'.2 l hl.1) (hl.2 l' hl'.1)
  have ha : 0 < √(∫ x in U, F x ^ 2) := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h => hF0 ?_)
    have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (F x)) hF.memLp.integrable_sq).1
      h.symm
    filter_upwards [this] with x hx
    simpa using hx
  set c := √(8 * Real.pi) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcoord := isH1_coord_zero hUo hUb
  have hmem : ∀ {β : Plane → Plane} {u : Plane → ℝ}, SolvesDirichlet U 1 β 0 (fun x => x 0) u →
      MemLp (fun x => u x - x 0) 2 (volume.restrict U) := fun ⟨_, _, h, _⟩ =>
    h.memLp.sub hcoord.memLp
  -- the upper bound
  have upper : ∀ k : ℕ, ∀ᵐ b : Drift ∂μ, ∀ᶠ R : ℝ in atTop, ∀ u : Plane → ℝ,
      SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) u →
      eLpNorm (fun x => u x - x 0) 2 (volume.restrict U) ≤
        ENNReal.ofReal ((c / l' + 1 / ((k : ℝ) + 1)) * rateSize R) := by
    intro k
    set ε := 1 / ((k : ℝ) + 1) / (c + 3) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨m, E, hE1, hE2, hB2⟩ := hB2 ε hε0
    obtain ⟨N, φ, hφ1, hφ2⟩ := hS U hU l' hl'0 hres M ε m E hε0 hE1 hE2
    choose n θ W M' hW hnet using fun i => hN U (φ i) M ε hUo hUb (hφ1 i).1 hε0
    have h1 : ∀ᵐ b : Drift ∂μ, ∀ i, ∀ j, Sharp.IsUpper η b (W i j)
        (fun x => φ i ((θ i j)⁻¹ • x)) (M' i) (c * √(∫ x, φ i ((θ i j)⁻¹ • x) ^ 2)) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hDy (W i j) _ (M' i) (hW i j).2.1
        (hW i j).2.2.1 (hW i j).2.2.2).mono fun b hb => hb.1
    filter_upwards [h1, hB1, hB2] with b b1 b2 b3
    have b4 := eventually_all.2 fun i => hnet i η b (b1 i)
    filter_upwards [b2, b3, b4, eventually_rateSize_pos] with R r1 r2 r3 r4 u hu
    obtain ⟨p, hp⟩ := isHomogeneousSol_of_solves hu
    refine (norm_le_of_tests (a := c * (l'⁻¹ + ε) + ε) r4 hε0 (by positivity)
      (fun j => (hE1 j).1) hφ2 (hmem hu) (r1 u hu).2 (r2 u hu) fun i => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    · refine (r3 i u p hp (r1 u hu).1).trans (mul_le_mul_of_nonneg_right ?_ r4.le)
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hφ1 i).2 hc0) _
    · have h2 : 1 / ((k : ℝ) + 1) = (c + 3) * ε := by rw [hε]; field_simp
      rw [h2, div_eq_mul_inv]
      ring
  -- the lower bound
  have lower : ∀ k : ℕ, ∀ᵐ b : Drift ∂μ, ∃ᶠ R : ℝ in atTop, ∀ u : Plane → ℝ,
      SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) u →
      ENNReal.ofReal ((c / l' - 1 / ((k : ℝ) + 1)) * rateSize R) ≤
        eLpNorm (fun x => u x - x 0) 2 (volume.restrict U) := by
    intro k
    set a := √(∫ x in U, F x ^ 2)
    set κ := 1 / ((k : ℝ) + 1) * (l' * a) / (c + 2) with hκ
    have hκ0 : 0 < κ := by positivity
    obtain ⟨φ, hφ, hφ1, hφ2⟩ := hT U hU (fun x => l' * F x) F q (hF.memLp.const_mul _) hF
      (fun ψ hψ => by rw [hFe ψ hψ, ← integral_const_mul]; simp only [mul_assoc]) M κ hκ0
    filter_upwards [hDy U φ M hUo hUb hφ, hB1] with b b1 b2
    refine tendsto_two_pow.frequently (((b1.2 κ hκ0).and_eventually
      (tendsto_two_pow.eventually (b2.and eventually_rateSize_pos))).mono ?_)
    rintro n ⟨r1, r2, r3⟩ u hu
    obtain ⟨p, hp⟩ := isHomogeneousSol_of_solves hu
    have h1 := norm_ge_of_test hl'0 r3 hκ0 hc0 hF.memLp hφ (hmem hu) ha hφ1
      (hφ2 _ ((hmem hu).const_mul _) (by
        rw [layerNorm_const_mul]; exact ofReal_inv_mul_le r3 (r2 u hu).2)) (r1 u p hp (r2 u hu).1)
    have h2 : (c + 2) * κ / (l' * a) = 1 / ((k : ℝ) + 1) := by rw [hκ]; field_simp
    rwa [h2] at h1
  filter_upwards [ae_all_iff.2 upper, ae_all_iff.2 lower] with b h1 h2 u hu
  refine limsup_eq_of_bounds (fun k => ?_) fun k => ?_
  · filter_upwards [h1 k, eventually_gt_atTop 0] with R r1 r2
    exact r1 _ (hu R r2)
  · refine ((h2 k).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro R ⟨r1, r2⟩
    exact r1 _ (hu R r2)

end PlanarDrift
