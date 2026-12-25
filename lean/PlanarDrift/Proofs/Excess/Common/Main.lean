module

public import PlanarDrift.Proofs.Excess.AssemblyTheorems
public import PlanarDrift.Proofs.Excess.Common.Rate
public import PlanarDrift.Proofs.Excess.Theorems.DiffusivityChange
public import PlanarDrift.Proofs.Excess.Theorems.Rescale
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Statements.Good.DirichletLarge
public import PlanarDrift.Statements.Model.Theorems

/-! `Drift.Common`: Theorem A above the random length, Step 3 of its proof, §4.6, together
with Theorem B and (1.3) for the same `ahom`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open PlanarDrift.Common

namespace PlanarDrift

/-- Step 3 of the proof of Theorem A, §4.6: the estimate for every `R ≥ X`, if every square
with centre `0` and side `S ≥ X` is good (`Drift.GoodAbove`). -/
theorem homogenizesAboveOn_of (hDir : Good.DirichletLarge.Stmt)
    (hS : Drift.ShortLength.Stmt) {μ : Measure Drift} {Q : ℝ}
    (hQ : 0 < Q) {η₀ C₀ C C₁ : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hη₀ : η₀ ≤ 1) {ahom : ℝ → ℝ}
    {X : ℝ → Drift → ℝ≥0∞}
    (hahom : ∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4 : ℝ) (4 / 3))
    (hσ : ∀ η ∈ Ioc 0 η₀, ∀ r : ℝ, 1 ≤ r →
      runningDiffusivity μ η r ∈ Icc (3 / 4 : ℝ) (4 / 3) ∧
        |runningDiffusivity μ η r - ahom η| ≤ C * coupling η Q r)
    (hX : ∀ η ∈ Ioc 0 η₀, Measurable (X η) ∧ (∀ b, 4 ≤ X η b) ∧
      (∀ R : ℝ, 4 ≤ R →
        μ {b | ENNReal.ofReal R < X η b} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
      ∀ b, ∀ S : ℝ, X η b ≤ ENNReal.ofReal S → ∃ n : ℕ, 4 ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ S ∧
        S < 2 * 2 ^ n ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          C₁ * √(Real.log (Real.log S) / Real.log S) ≤ δ → IsGoodAt μ η (2 ^ n) δ 0 S b) :
    HomogenizesAboveOn μ η₀ C₀ ahom X := by
  refine ⟨fun η hη => ⟨hahom η hη, (hX η hη).1, (hX η hη).2.1, (hX η hη).2.2.1⟩, fun U hU => ?_⟩
  obtain ⟨K, hK, hV⟩ := Basic.exists_dilation hU.isBounded
  obtain ⟨r1, r2, r3, r4⟩ := Drift.Rescale.proof U K hU.isOpen hK
  set V := (K • ·) ⁻¹' U with hVd
  obtain ⟨δ₀, Cd, hδ₀, hCd, hDir⟩ := hDir V (r1 hU) hV
  obtain ⟨c, hc⟩ : ∃ c, c = min δ₀ 1 / C₁ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨Cs, hCs, hS⟩ := hS U hU.isOpen hU.isBounded (Real.exp (4 / c ^ 4))
  obtain ⟨Cc, hCc, hCh⟩ := Drift.DiffusivityChange.proof U hU.isOpen hU.isBounded
  have widen : Icc (3 / 4 : ℝ) (4 / 3) ⊆ Icc (1 / 2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hK0 : 0 < K := by linarith
  refine ⟨max (6 * Cs / c) (3 * K ^ 3 * Cd * C₁ + 4 * Cc * C), fun η hη b R hXR => ?_⟩
  intro f Df h Dh D2h hf hh uR ubar h1 h2
  have hη0 := hη.1
  have hη1 : η ≤ 1 := hη.2.trans hη₀
  obtain ⟨-, hX4, -, hX⟩ := hX η hη
  have hR4 : 4 ≤ R := by
    have := (hX4 b).trans hXR
    rwa [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ENNReal.ofReal_le_ofReal_iff', or_iff_left (by norm_num)] at this
  obtain ⟨S, hSd⟩ : ∃ S, S = K * R := ⟨_, rfl⟩
  have hRS : R ≤ S := by rw [hSd]; exact le_mul_of_one_le_left (by linarith) hK
  have hrR := rate_pos hR4
  have hrS := rate_pos (hR4.trans hRS)
  have hrSR := rate_le hR4 hRS
  have hinv := inv_log_le_rate hR4
  have hlR := (log_bounds hR4).1
  set ρ := √(Real.log (Real.log R) / Real.log R)
  set ρS := √(Real.log (Real.log S) / Real.log S)
  rcases le_or_gt (C₁ * ρS) (min δ₀ 1) with hδ | hδ
  · -- the square is good
    obtain ⟨n, hr4, hrS', hS2, hgood⟩ := hX b S (hXR.trans (ENNReal.ofReal_le_ofReal hRS))
    have hδ0 : 0 < C₁ * ρS := by positivity
    have hbg := hgood _ hδ0 (hδ.trans (min_le_right _ _)) le_rfl
    clear hgood
    generalize (2 : ℝ) ^ n = r at hr4 hrS' hS2 hbg
    have hr1 : 1 ≤ r := by linarith
    have hlr : Real.log R ≤ 2 * Real.log r := by
      have : R ≤ r ^ 2 := by
        rw [sq]
        exact hRS.trans (hS2.le.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hr4]) (by linarith only [hr1])))
      have := Real.log_le_log (by linarith) this
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlr0 : 0 < Real.log r := by linarith
    have hgr : coupling η Q r ≤ 4 * ρ := by
      have a1 : coupling η Q r ≤ (Real.log r)⁻¹ := by
        rw [← one_div, le_div_iff₀ hlr0]
        exact coupling_mul_log_le hη0 hQ hr1
      have a2 : (2 * Real.log r)⁻¹ ≤ (Real.log R)⁻¹ := inv_anti₀ (by linarith) hlr
      rw [mul_inv] at a2
      linarith
    obtain ⟨hsig, hsa⟩ := hσ η hη r hr1
    have hs0 : 0 < runningDiffusivity μ η r := lt_of_lt_of_le (by norm_num) hsig.1
    -- the solution for `ā_r`
    obtain ⟨w, hw, -⟩ := uniquelySolvable_of Killed.Data.proof hU.isOpen hU.isBounded hs0
      (b := 0) (β := 0) measurable_zero (fun x => by simp) hf.memLp hh.isH1
    have hw : SolvesDirichlet U (runningDiffusivity μ η r) 0 f h w := by
      simp only [zero_smul] at hw
      exact hw
    obtain ⟨p', ph', H', q1, q2, q3⟩ := r2 f h Df Dh D2h hf hh
    set N := h1Norm U f Df + h2Norm U h Dh D2h with hN
    have e1' : SolvesDirichlet V 1 (fun x => (η * S) • b (S • x)) (fun x => K ^ 2 * f (K • x))
        (fun x => h (K • x)) (fun x => uR (K • x)) := by
      convert r3 _ _ _ _ _ h1 using 2 with x
      rw [smul_smul, smul_smul, hSd]
      congr 1
      · ring
      · rw [mul_comm K R]
    have e2' : SolvesDirichlet V (runningDiffusivity μ η r) 0 (fun x => K ^ 2 * f (K • x))
        (fun x => h (K • x)) (fun x => w (K • x)) := by
      convert r3 _ _ _ _ _ hw using 1
      funext x; simp
    have e3 := hDir μ η r S _ b hη0 hr1 hrS' (widen hsig) hδ0 (hδ.trans (min_le_left _ _)) hbg
      _ _ _ _ p' ph' H' q1 q2 e1' e2'
    have e4 : eLpNorm (fun x => uR x - w x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (3 * K ^ 3 * Cd * C₁ * ρ) * N := by
      rw [r4]
      have a1 : K * (Cd * (C₁ * ρS) * K ^ 2) ≤ 3 * K ^ 3 * Cd * C₁ * ρ :=
        calc K * (Cd * (C₁ * ρS) * K ^ 2) = K ^ 3 * Cd * C₁ * ρS := by ring
          _ ≤ K ^ 3 * Cd * C₁ * (3 * ρ) := by gcongr
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (Cd * (C₁ * ρS)) * (ENNReal.ofReal (K ^ 2) * N)) := by
            gcongr; exact e3.trans (by gcongr)
        _ = ENNReal.ofReal (K * (Cd * (C₁ * ρS) * K ^ 2)) * N := by
            rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_mul (q := K ^ 2) (by positivity)]; ring
        _ ≤ _ := by gcongr
    have e5 : eLpNorm (fun x => w x - ubar x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (4 * Cc * C * ρ) * N := by
      have a2 : Cc * |runningDiffusivity μ η r - ahom η| ≤ 4 * Cc * C * ρ :=
        calc _ ≤ Cc * (C * (4 * ρ)) := by gcongr; exact hsa.trans (by gcongr)
          _ = _ := by ring
      exact (hCh _ (widen hsig) _ (widen (hahom η hη)) f h w ubar Df hf hw h2).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal a2) le_self_add)
    have e6 : (fun x => uR x - ubar x) = (fun x => uR x - w x) + fun x => w x - ubar x := by
      funext x; simp
    rw [e6]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add e4 e5).trans ?_)
    rw [← add_mul]
    gcongr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_right _ _
  · -- the length is bounded
    have hcS : c ≤ ρS := by
      rw [hc, div_le_iff₀ hC₁]; linarith
    have hRB : R ≤ Real.exp (4 / c ^ 4) :=
      hRS.trans (le_exp_of_le_rate (hR4.trans hRS) hc0 hcS)
    have mdrift : Measurable fun x : Plane => (η * R) • b (R • x) :=
      ((Drift.measurable_coe b).comp (measurable_const_smul R)).const_smul (η * R)
    have e1 := hS 1 ⟨by norm_num, by norm_num⟩ _ mdrift.aestronglyMeasurable
      (.of_forall fun x => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc η * R * ‖b (R • x)‖ ≤ 1 * R * 1 := by
              gcongr; exact Drift.norm_value_le b _
          _ ≤ _ := by linarith) f h uR Df Dh D2h hf hh h1
    have e2 := hS _ (widen (hahom η hη)) 0 aestronglyMeasurable_zero
      (.of_forall fun x => by simp [Real.exp_nonneg]) f h ubar Df Dh D2h hf hh h2
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add e1 e2).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add hCs.le hCs.le]
    gcongr
    calc Cs + Cs = 2 * Cs / c * c := by field_simp; ring
      _ ≤ 2 * Cs / c * (3 * ρ) := by gcongr; exact hcS.trans hrSR
      _ = 6 * Cs / c * ρ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- **`Drift.Common`**: Theorems A and B and (1.3) for a law on the space of drifts, with the same
`ahom`, for one `C_*` and every large `P`, §4.6. -/
theorem Drift.Common.proof_of (hL : Drift.Limit.Stmt) (hG : Drift.GoodSquare.Stmt)
    (hDir : Good.Dirichlet.Stmt) (hS : Drift.ShortLength.Stmt) (hA : Drift.GoodAbove.Stmt)
    (hDL : Good.DirichletLarge.Stmt) : Drift.Common.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨Cst, C, P₁, hCst, hC, hL⟩ := hL μ Q hQ
  obtain ⟨P₂, hG⟩ := hG μ Q hQ
  obtain ⟨P₃, hA⟩ := hA μ Q hQ
  refine ⟨Cst, max P₁ (max P₂ P₃), hCst, fun P hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨η₁, hη₁, hL⟩ := hL P hP.1
  obtain ⟨η₂, hη₂, hG⟩ := hG Cst P hCst hP.2.1
  obtain ⟨C₁, C₀, η₄, hC₁, hη₄, hA⟩ := hA Cst P hCst hP.2.2
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually (eventually_le one_pos) hQ0
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min 1 (min η₁ (min η₂ (min η₃ η₄))) := ⟨_, rfl⟩
  have hsub : ∀ η, η ∈ Ioc 0 η₀ →
      η ∈ Ioc 0 η₁ ∧ η ∈ Ioc 0 η₂ ∧ η ∈ Ioc 0 η₃ ∧ η ∈ Ioc 0 η₄ := fun η hη => by
    obtain ⟨h0, h⟩ := hη
    simp only [hη₀, le_min_iff] at h
    exact ⟨⟨h0, h.2.1⟩, ⟨h0, h.2.2.1⟩, ⟨h0, h.2.2.2.1⟩, ⟨h0, h.2.2.2.2⟩⟩
  have hη₀1 : η₀ ≤ 1 := hη₀ ▸ min_le_left _ _
  choose! ahom hahom hrun using fun η hη => (hL η hη).2.2
  choose! X hX using fun η (hη : η ∈ Ioc 0 η₀) =>
    hA η (hsub η hη).2.2.2 (hL η (hsub η hη).1).1
  refine ⟨η₀, C₀, C, by rw [hη₀]; positivity, ahom, X, ?_, ?_, fun η hη =>
    ⟨(hL η (hsub η hη).1).1, hrun η (hsub η hη).1⟩⟩
  · exact homogenizesAboveOn_of hDL hS hQ0 hC hC₁ hη₀1
      (fun η hη => hahom η (hsub η hη).1) (fun η hη r hr => ⟨(hL η (hsub η hη).1).2.1 r hr,
        (hrun η (hsub η hη).1).diffusivity r hr⟩) hX
  refine homogenizesOn_of hDir hS Drift.DiffusivityChange.proof Drift.Rescale.proof
    Killed.Data.proof hQ0 hC hη₀1
    (fun η hη => hahom η (hsub η hη).1) (fun η hη r hr => ⟨(hL η (hsub η hη).1).2.1 r hr,
      hst η (hsub η hη).2.2.1 r, ((hrun η (hsub η hη).1).diffusivity r hr).trans ?_⟩)
      fun ε δ₀ hε hδ₀ => ?_
  · have hg := coupling_pos hη.1 hQ0 r
    have h1 := hst η (hsub η hη).2.2.1 r
    gcongr
    calc coupling η Q r = coupling η Q r ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg h1 (by norm_num)
  obtain ⟨c₀, Cg, hc₀, h⟩ := hG ε δ₀ hε hδ₀
  exact ⟨c₀, Cg, hc₀, fun η hη => h η (hsub η hη).2.1 (hL η (hsub η hη).1).1⟩

end PlanarDrift
