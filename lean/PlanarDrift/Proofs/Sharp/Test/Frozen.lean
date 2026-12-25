module

public import PlanarDrift.Statements.Sharp.TestLeading
public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import PlanarDrift.Proofs.Model.SetupMaps

/-! Proof of `Sharp.Test.Frozen`, Section 13, Lemma 13.1, Step 3, §13.1: in the centered sum
`φ(h·)` may be replaced by `φ(hz)` on the support of `ω_z`. Each term `X_z` is at most `C h² δ`,
there are at most `C h⁻²` of them, and `Sharp.LocalSums` applies. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace Frozen

open LeadingB

variable {S : Scales} {C K Kω M : ℝ} {ω φ : Plane → ℝ}

/-- The test field `ω_z (φ(h·) - φ(hz)) p`. -/
private noncomputable def diffFun (S : Scales) (ω φ : Plane → ℝ) (z : Fin 2 → ℤ) :
    Plane → Plane :=
  fun y => ω (y - latticePoint z) • ((φ (S.h • y) - φ (S.h • latticePoint z)) • unitX)

/-- `X_z = h ∫ ê_z·𝓑(ω_z (φ(h·) - φ(hz)) p)`. -/
private noncomputable def term (S : Scales) (ω φ : Plane → ℝ) (z : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.h * S.localInt z (diffFun S ω φ z) b

private lemma exists_deriv_bound (hφ : IsTest univ φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M := by
  have h1 (i : ℕ) : ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ K :=
    (hφ.contDiff.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (hφ.compact.iteratedFDeriv i)
  choose K hK using h1
  refine ⟨max 0 (max (K 0) (max (K 1) (K 2))), le_max_left _ _, fun i hi x => (hK i x).trans ?_⟩
  interval_cases i <;> simp

private lemma norm_sub_lattice_le {z : Fin 2 → ℤ} {y : Plane}
    (hy : y ∈ openSquare (latticePoint z) 2) : ‖y - latticePoint z‖ ≤ 2 := by
  have h (i : Fin 2) : (y i - latticePoint z i) ^ 2 ≤ 1 := by
    have : |y i - latticePoint z i| < 1 := by simpa using hy i
    exact (sq_le_one_iff_abs_le_one _).2 this.le
  have h2 : ‖y - latticePoint z‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1]
  exact le_of_sq_le_sq h2 (by norm_num)

/-- The `C²` norm of `(φ(h·) - φ(hz)) p` on the support of `ω_z` is at most `2 M h`. -/
private lemma diff_bound (hφ : IsTest univ φ)
    (hM : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) (hM0 : 0 ≤ M) {h : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1) (z : Fin 2 → ℤ) :
    ContDiff ℝ 2 (fun y => (φ (h • y) - φ (h • latticePoint z)) • unitX) ∧
      ∀ y ∈ openSquare (latticePoint z) 2, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun y => (φ (h • y) - φ (h • latticePoint z)) • unitX) y‖ ≤
          2 * M * h := by
  have h2 : ContDiff ℝ 2 φ := hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ContDiff ℝ 2 fun y => φ (h • y) := h2.comp (contDiff_const_smul _)
  have hf : ContDiff ℝ 2 fun y => φ (h • y) - φ (h • latticePoint z) := hd.sub contDiff_const
  refine ⟨hf.smul contDiff_const, fun y hy i hi => ?_⟩
  have hu : ‖unitX‖ = 1 := by simp [unitX]
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight unitX
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun t => ?_
    simp [L, norm_smul, hu]
  have e : (fun y => (φ (h • y) - φ (h • latticePoint z)) • unitX) =
      L ∘ fun y => φ (h • y) - φ (h • latticePoint z) := by
    funext w
    simp [L]
  have h3 : ‖iteratedFDeriv ℝ i (fun y => (φ (h • y) - φ (h • latticePoint z)) • unitX) y‖ ≤
      ‖iteratedFDeriv ℝ i (fun y => φ (h • y) - φ (h • latticePoint z)) y‖ := by
    rw [e]
    refine (L.norm_iteratedFDeriv_comp_left (n := i) hf.contDiffAt (by exact_mod_cast hi)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hL
  refine h3.trans ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero]
    have hdiff : Differentiable ℝ φ := h2.differentiable (by norm_num)
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := M)
      (s := univ) (x := h • latticePoint z) (y := h • y) (fun x _ => hdiff x)
      (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hM 1 (by norm_num) x)
      convex_univ (mem_univ _) (mem_univ _)
    refine hlip.trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh]
    calc M * (h * ‖y - latticePoint z‖) ≤ M * (h * 2) := by
          gcongr
          exact norm_sub_lattice_le hy
      _ = 2 * M * h := by ring
  · have e2 : iteratedFDeriv ℝ i (fun y => φ (h • y) - φ (h • latticePoint z)) y =
        iteratedFDeriv ℝ i (fun y => φ (h • y)) y := by
      have hdi : ContDiff ℝ i fun y => φ (h • y) := hd.of_le (by exact_mod_cast hi)
      rw [show (fun y => φ (h • y) - φ (h • latticePoint z)) =
          (fun y => φ (h • y)) - fun _ => φ (h • latticePoint z) from rfl,
        iteratedFDeriv_sub_apply hdi.contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
      simp
    have h4 : ContDiff ℝ i φ := h2.of_le (by exact_mod_cast hi)
    rw [e2, congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) h h4) y, norm_smul, norm_pow,
      Real.norm_of_nonneg hh]
    have hp : h ^ i ≤ h := by
      simpa using pow_le_pow_of_le_one hh hh1 (show 1 ≤ i by omega)
    calc h ^ i * ‖iteratedFDeriv ℝ i φ (h • y)‖ ≤ h * M :=
          mul_le_mul hp (hM i hi _) (norm_nonneg _) hh
      _ ≤ 2 * M * h := by linarith only [mul_nonneg hM0 hh]

private lemma integrable_localInt (F : LocalFacts S C) (z : Fin 2 → ℤ) {ψ : Plane → Plane}
    {B : ℝ} (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ) :
    Integrable (S.localInt z ψ) S.μ := by
  have hU : MeasurableSet (S.haloAt z) := (Spaces.isOpen_openSquare _ _).measurableSet
  have hm : Measurable (S.localInt z ψ) := (F.sigmaMeas z ψ B hψ).mono (Drift.sigma_le hU) le_rfl
  exact Integrable.of_bound hm.aestronglyMeasurable (C * S.δ * B) (.of_forall (F.le z ψ B hψ))

/-- The data at one length and for one test function: `ω` and `φ` with the bounds `Kω` and `M`, the
support of `φ` in the disk of radius `K`. -/
private structure Data (S : Scales) (C K Kω M : ℝ) (ω φ : Plane → ℝ) : Prop where
  facts : LocalFacts S C
  C_pos : 0 < C
  K_pos : 0 < K
  profile : IsLatticeProfile ω
  one_le : 1 ≤ Kω
  omega_bound : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω
  test : IsTest univ φ
  support : tsupport φ ⊆ Metric.ball 0 K
  M_nonneg : 0 ≤ M
  bound : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M
  h_pos : 0 < S.h
  h_le : S.h ≤ 1

private lemma Data.isCkTest_diff (D : Data S C K Kω M ω φ) (z : Fin 2 → ℤ) :
    IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (Kω * (2 * M * S.h)))
      (diffFun S ω φ z) := by
  obtain ⟨h1, h2⟩ := diff_bound D.test D.bound D.M_nonneg D.h_pos.le D.h_le z
  have h0 : 0 ≤ 2 * M * S.h :=
    mul_nonneg (mul_nonneg zero_le_two D.M_nonneg) D.h_pos.le
  exact isCkTest_cell D.profile D.omega_bound h1 z h0 h2

private lemma Data.measurable (D : Data S C K Kω M ω φ) (z : Fin 2 → ℤ) :
    Measurable[Drift.sigma (S.haloAt z)] (term S ω φ z) :=
  (D.facts.sigmaMeas z _ _ (D.isCkTest_diff z)).const_mul _

private lemma Data.abs_term_le (D : Data S C K Kω M ω φ) (z : Fin 2 → ℤ) (b : Drift) :
    |term S ω φ z b| ≤ 8 * C * Kω * M * (S.h ^ 2 * S.δ) := by
  rw [term, abs_mul, abs_of_pos D.h_pos]
  refine (mul_le_mul_of_nonneg_left (D.facts.le z _ _ (D.isCkTest_diff z) b)
    D.h_pos.le).trans_eq ?_
  ring

private lemma Data.integrable (D : Data S C K Kω M ω φ) (z : Fin 2 → ℤ) :
    Integrable (term S ω φ z) S.μ :=
  (integrable_localInt D.facts z (D.isCkTest_diff z)).const_mul _

/-- The lattice points which matter. -/
private noncomputable def points (S : Scales) (K : ℝ) : Finset (Fin 2 → ℤ) :=
  near 0 (K / S.h + 1)

private lemma Data.phi_eq_zero (D : Data S C K Kω M ω φ) {z : Fin 2 → ℤ} (hz : z ∉ points S K) :
    φ (S.h • latticePoint z) = 0 := by
  by_contra h
  refine hz (mem_near.2 fun i => ?_)
  have a1 : ‖S.h • latticePoint z‖ < K := by
    simpa using D.support (subset_tsupport _ h)
  have a2 := PiLp.norm_apply_le (S.h • latticePoint z) i
  have a3 : S.h * |(z i : ℝ)| ≤ K := by
    simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos D.h_pos] at a2
    exact (a2.trans a1.le)
  have a4 : |(z i : ℝ)| ≤ K / S.h := by
    rw [le_div_iff₀ D.h_pos, mul_comm]; exact a3
  simpa using a4.trans (le_add_of_nonneg_right zero_le_one)

/-- `leading - 𝔼[leading] - S_r(φ) = ∑_z (X_z - 𝔼[X_z])`. -/
private lemma Data.identity (D : Data S C K Kω M ω φ) (b : Drift) :
    S.leading ω b (fun x => φ x • unitX) -
        (∫ d, S.leading ω d (fun x => φ x • unitX) ∂S.μ) - S.testSum ω φ b =
      ∑ z ∈ points S K, (term S ω φ z b - ∫ d, term S ω φ z d ∂S.μ) := by
  have hsupp : tsupport (fun x => φ x • unitX) ⊆ Metric.ball 0 K :=
    (tsupport_smul_subset_left φ fun _ => unitX).trans D.support
  have hz : ∀ z ∉ points S K, cellFun S ω (fun x => φ x • unitX) z = fun _ => 0 := by
    intro z hz
    refine cellFun_eq_zero D.profile D.h_pos hsupp ?_
    rw [smul_zero]
    exact hz
  have h2 : ContDiff ℝ 2 φ := D.test.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hu : ‖unitX‖ = 1 := by simp [unitX]
  -- the test fields `ω_z p`
  have hcell (z : Fin 2 → ℤ) : IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (Kω * 1))
      (fun y => ω (y - latticePoint z) • unitX) :=
    isCkTest_cell D.profile D.omega_bound (f := fun _ => unitX) contDiff_const z zero_le_one
      fun y _ i _ => by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [hu]
        · rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
          simp
  have hcell' (z : Fin 2 → ℤ) (c : ℝ) :
      IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (Kω * |c|))
        (fun y => c • (ω (y - latticePoint z) • unitX)) := by
    have := isCkTest_cell D.profile D.omega_bound (f := fun _ => c • unitX) contDiff_const z
      (abs_nonneg c) fun y _ i _ => by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [norm_smul, hu]
        · rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
          simp
    simpa only [smul_comm c] using this
  have hsplit (z : Fin 2 → ℤ) (d : Drift) :
      S.h * S.localInt z (cellFun S ω (fun x => φ x • unitX) z) d =
        term S ω φ z d + S.h * (φ (S.h • latticePoint z) * S.localCell ω unitX z d) := by
    have e : cellFun S ω (fun x => φ x • unitX) z = fun y => diffFun S ω φ z y +
        φ (S.h • latticePoint z) • (ω (y - latticePoint z) • unitX) := by
      funext y
      simp only [cellFun, diffFun]
      module
    have hw : ContDiff ℝ 2 fun y => ω (y - latticePoint z) • unitX := (hcell z).contDiff
    rw [e, D.facts.localInt_add z (D.isCkTest_diff z) (hcell' z _),
      D.facts.localInt_smul z hw, mul_add]
    rfl
  have hci (z : Fin 2 → ℤ) : Integrable (S.localCell ω unitX z) S.μ :=
    integrable_localInt D.facts z (hcell z)
  have hlead (d : Drift) : S.leading ω d (fun x => φ x • unitX) =
      ∑ z ∈ points S K, (term S ω φ z d +
        S.h * (φ (S.h • latticePoint z) * S.localCell ω unitX z d)) := by
    rw [leading_eq_sum hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => hsplit z d
  have hi (z : Fin 2 → ℤ) : Integrable
      (fun d => S.h * (φ (S.h • latticePoint z) * S.localCell ω unitX z d)) S.μ :=
    ((hci z).const_mul _).const_mul _
  have hE : ∫ d, S.leading ω d (fun x => φ x • unitX) ∂S.μ =
      ∑ z ∈ points S K, (∫ d, term S ω φ z d ∂S.μ +
        S.h * (φ (S.h • latticePoint z) * ∫ d, S.localCell ω unitX z d ∂S.μ)) := by
    simp only [hlead]
    rw [integral_finsetSum (points S K) fun z _ => by exact (D.integrable z).add (hi z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_add (D.integrable z) (hi z), integral_const_mul, integral_const_mul]
  have htest : S.testSum ω φ b = ∑ z ∈ points S K, S.h * (φ (S.h • latticePoint z) *
      (S.localCell ω unitX z b - ∫ d, S.localCell ω unitX z d ∂S.μ)) := by
    unfold Scales.testSum
    rw [← Finset.mul_sum]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun z hz' => ?_
    by_contra h
    exact hz' (by simp [D.phi_eq_zero h])
  rw [hlead, hE, htest, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- `(N+1)² ∑ B_z² ≤ C g^{11/10}`. -/
private lemma sum_sq_le (hS : Sharp.IsLarge S (1 / 100)) (hK : 0 < K) (C₁ : ℝ) :
    (S.N + 1 : ℝ) ^ 2 * ∑ _z ∈ points S K, (C₁ * (S.h ^ 2 * S.δ)) ^ 2 ≤
      (2 * K + 3) ^ 2 * C₁ ^ 2 * S.g ^ (1 + 1 / 10 : ℝ) := by
  have hg := hS.g_pos
  have hg1 : S.g ≤ 1 := hS.g_le.trans (by norm_num)
  have hh0 : 0 < S.h := (by positivity : 0 < S.g ^ (1 / 10 : ℝ) / 2).trans_le hS.le_h
  have hh1 : S.h ≤ 1 := hS.h_le.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  have hδ0 : 0 ≤ S.δ := (Real.sqrt_nonneg _).trans (hS.sqrt_le.trans hS.D_le)
  have hcard : ((points S K).card : ℝ) ≤ ((2 * K + 3) / S.h) ^ 2 := by
    refine (card_near_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [le_div_iff₀ hh0]
    have e : (2 * (K / S.h + 1) + 1) * S.h = 2 * K + 3 * S.h := by field_simp; ring
    linarith
  have hkey : (S.N + 1 : ℝ) * (S.h * S.δ) ≤ S.g ^ (58 / 100 : ℝ) := by
    have hδ : S.δ ≤ S.g ^ (49 / 100 : ℝ) := hS.δ_le.trans_eq (by norm_num)
    calc _ ≤ S.g ^ (-(1 / 100) : ℝ) * (S.g ^ (1 / 10 : ℝ) * S.g ^ (49 / 100 : ℝ)) :=
          mul_le_mul hS.N_le (mul_le_mul hS.h_le hδ hδ0 (by positivity))
            (mul_nonneg hh0.le hδ0) (by positivity)
      _ = _ := by rw [← Real.rpow_add hg, ← Real.rpow_add hg]; norm_num
  have hkey2 : ((S.N + 1 : ℝ) * (S.h * S.δ)) ^ 2 ≤ S.g ^ (1 + 1 / 10 : ℝ) := by
    refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg hh0.le hδ0)) hkey 2).trans ?_
    rw [← Real.rpow_natCast (S.g ^ _), ← Real.rpow_mul hg.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (S.N + 1 : ℝ) ^ 2 * ((points S K).card * (C₁ * (S.h ^ 2 * S.δ)) ^ 2)
      ≤ (S.N + 1 : ℝ) ^ 2 * (((2 * K + 3) / S.h) ^ 2 * (C₁ * (S.h ^ 2 * S.δ)) ^ 2) := by
        gcongr
    _ = (2 * K + 3) ^ 2 * C₁ ^ 2 * ((S.N + 1 : ℝ) * (S.h * S.δ)) ^ 2 := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey2 (by positivity)

private lemma data_of_isLarge {C' : ℝ} (hC' : 0 < C')
    (hF : ∀ S : Scales, 0 < S.η → 0 < S.r₀ → 4 ≤ S.N → 0 ≤ S.δ → S.σ ∈ Icc (1 / 2 : ℝ) 2 →
      LocalFacts S C') (hη : 0 < S.η) (hS : Sharp.IsLarge S (1 / 100)) (hK : 0 < K)
    (hω : IsLatticeProfile ω) (hKω : 1 ≤ Kω) (hω' : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω)
    (hφ : IsTest univ φ) (hs : tsupport φ ⊆ Metric.ball 0 K) (hM0 : 0 ≤ M)
    (hM : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) : Data S C' K Kω M ω φ := by
  have hg := hS.g_pos
  have hg1 : S.g ≤ 1 := hS.g_le.trans (by norm_num)
  have hr₀ : 0 < S.r₀ := zero_lt_one.trans_le hS.one_le_r₀
  have hN : 4 ≤ S.N := le_trans (by norm_num) hS.le_N
  have hδ0 : 0 ≤ S.δ := (Real.sqrt_nonneg _).trans (hS.sqrt_le.trans hS.D_le)
  have hh0 : 0 < S.h := (by positivity : 0 < S.g ^ (1 / 10 : ℝ) / 2).trans_le hS.le_h
  have hh1 : S.h ≤ 1 := hS.h_le.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  exact ⟨hF S hη hr₀ hN hδ0 hS.σ_mem, hC', hK, hω, hKω, hω', hφ, hs, hM0, hM, hh0, hh1⟩

end Frozen

open Frozen LeadingB in
/-- §13.1: `Sharp.Test.Frozen`, from `Residual.LocalField`, `Sharp.Test.Numbers` and
`Sharp.LocalSums`. -/
theorem Sharp.Test.Frozen.proof_of (hF : Residual.LocalField.Stmt)
    (hN : Sharp.Test.Numbers.Stmt) (hL : Sharp.LocalSums.Stmt) : Sharp.Test.Frozen.Stmt := by
  intro ω hω μ _ Q hlaw A hA
  obtain ⟨C, hC, hF'⟩ := localFacts hF
  obtain ⟨P₀, hP⟩ := hN μ Q hlaw A hA
  refine ⟨P₀, fun Cst P hCst hPP => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hP Cst P hCst hPP
  refine ⟨η₀, hη₀, fun η hηm hind φ hφ => ?_⟩
  have hlarge := hη η hηm hind (1 / 100) (by norm_num)
  obtain ⟨Kω, hKω, hω'⟩ := exists_profile_bound hω
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bound hφ
  obtain ⟨K, hK, hsupp⟩ := hφ.compact.isBounded.subset_ball_lt 0 (0 : Plane)
  have hD : ∀ᶠ n : ℕ in atTop,
      Data (Scales.family μ Q A Cst P η (2 ^ n)) C K Kω M ω φ :=
    hlarge.mono fun n hn =>
      data_of_isLarge hC hF' hηm.1 hn hK hω hKω hω' hφ hsupp hM0 hM
  have hsum := hL μ Q A Cst P η hlaw hηm.1
    (fun n => points (Scales.family μ Q A Cst P η (2 ^ n)) K)
    (fun n => term (Scales.family μ Q A Cst P η (2 ^ n)) ω φ)
    (fun n _ => 8 * C * Kω * M * ((Scales.family μ Q A Cst P η (2 ^ n)).h ^ 2 *
      (Scales.family μ Q A Cst P η (2 ^ n)).δ))
    ((2 * K + 3) ^ 2 * (8 * C * Kω * M) ^ 2) (1 / 10) (by norm_num)
    (hD.mono fun n hn z _ => ⟨hn.measurable z, .of_forall (hn.abs_term_le z)⟩)
    (hlarge.mono fun n hn => sum_sq_le hn hK _)
  filter_upwards [hsum] with b hb ε hε
  filter_upwards [hb ε hε, hD] with n hn hDn
  rwa [← hDn.identity b] at hn

end PlanarDrift
