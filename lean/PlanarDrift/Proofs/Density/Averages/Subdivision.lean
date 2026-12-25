module

public import PlanarDrift.Proofs.Density.Averages.Cells
public import PlanarDrift.Proofs.Bg.Hoelder.H1Lp
public import PlanarDrift.Proofs.Elliptic.Restrict
public import Mathlib.Algebra.Order.Chebyshev

/-! `Density.Subdivision`, Step 1 of the proof of Lemma 10.4, §10.3: the number `𝖬_r(z)` is
bounded by those of the squares of side `r/N`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensAv

/-- A family solution restricts to a smaller square, with the mass in units of its side. -/
lemma isFamilySol_restrict {η r s θ θ' lam : ℝ} {b : Plane → Plane} {z z' : Plane} {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsFamilySol η b r z θ lam u p)
    (hsub : openSquare z' (3 * s) ⊆ openSquare z (3 * r)) (hθ : θ' / s ^ 2 = θ / r ^ 2) :
    IsFamilySol η b s z' θ' lam u p := by
  have hU := (Norms.isOpen_openSquare z (3 * r)).measurableSet
  have hsub' : ∀ φ : Plane → ℝ, IsTest (openSquare z' (3 * s)) φ →
      ∀ x ∉ openSquare z' (3 * s), φ x = 0 ∧ ∇ φ x = 0 := fun φ hφ x hx => by
    have hx' : x ∉ tsupport φ := fun h => hx (hφ.support h)
    refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
    have h1 : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx' (support_fderiv_subset ℝ h)
    simp [gradient, h1]
  refine ⟨⟨h.isH1.memLp.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.isH1.gradMemLp.mono_measure (Measure.restrict_mono hsub le_rfl), fun φ hφ i => ?_⟩,
    fun φ hφ => ?_⟩
  · have hφ' : IsTest (openSquare z (3 * r)) φ := ⟨hφ.contDiff, hφ.compact, hφ.support.trans hsub⟩
    have e := h.isH1.weakGrad φ hφ' i
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub fun x hx => ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub fun x hx => ?_] at e
    · exact e
    · rw [(hsub' φ hφ x hx.2).1, mul_zero]
    · have hx' : x ∉ tsupport φ := fun h => hx.2 (hφ.support h)
      have h1 : fderiv ℝ φ x = 0 := by
        by_contra h
        exact hx' (support_fderiv_subset ℝ h)
      simp [h1]
  · have hφ' : IsTest (openSquare z (3 * r)) φ := ⟨hφ.contDiff, hφ.compact, hφ.support.trans hsub⟩
    have e := h.eqn φ hφ'
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub fun x hx => ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub fun x hx => ?_] at e
    · rw [hθ, e, mul_div_right_comm, mul_div_right_comm, hθ]
    · exact (hsub' φ hφ x hx.2).1
    · obtain ⟨h1, h2⟩ := hsub' φ hφ x hx.2
      simp [h1, h2]

/-- The fourth power of the normalized norm of `L⁴`. -/
lemma avgNorm_four_pow {z : Plane} {l : ℝ} (hl : 0 ≤ l) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l))) :
    avgNorm 4 z l f ^ 4 =
      (ENNReal.ofReal (l ^ 2))⁻¹ * ∫⁻ y in openSquare z l, ‖f y‖ₑ ^ 4 := by
  have hf' : AEStronglyMeasurable f (squareMeasure z l) := hf.smul_measure _
  have h : avgNorm 4 z l f ^ (4 : ℝ) = ∫⁻ y, ‖f y‖ₑ ^ (4 : ℝ) ∂squareMeasure z l := by
    rw [avgNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf',
      ← ENNReal.rpow_mul]
    norm_num
  rw [squareMeasure, lintegral_smul_measure, Norms.volume_openSquare z hl] at h
  exact_mod_cast h

lemma card_filter_le (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] (S : Finset (Fin 2 → ℤ))
    (a : Fin 2 → ℤ) (m : ℕ) (h : ∀ k ∈ S, P k → ∀ i, |k i - a i| ≤ m) :
    (S.filter P).card ≤ (2 * m + 1) ^ 2 := by
  rw [← card_box m]
  refine Finset.card_le_card_of_injOn (fun k => k - a) (fun k hk => ?_) fun _ _ _ _ h => by
    simpa using h
  rw [Finset.mem_coe, Finset.mem_filter] at hk
  exact Finset.mem_coe.2 (mem_box.2 (h k hk.1 hk.2))

/-- The squares of side `3s` cover each point at most `49` times. -/
lemma sum_avgNorm_four_le {z : Plane} {r s : ℝ} {n : ℕ} (hr : 0 < r) (hs : 0 < s) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare z (3 * r))))
    (hsub : ∀ k ∈ box n, openSquare (centre z s k) (3 * s) ⊆ openSquare z (3 * r)) :
    ∑ k ∈ box n, avgNorm 4 (centre z s k) (3 * s) f ^ 4 ≤
      ENNReal.ofReal (49 * (r / s) ^ 2) * avgNorm 4 z (3 * r) f ^ 4 := by
  classical
  have hQ := (Norms.isOpen_openSquare z (3 * r)).measurableSet
  have hQk := fun k => (Norms.isOpen_openSquare (centre z s k) (3 * s)).measurableSet
  set g : Plane → ℝ≥0∞ := (openSquare z (3 * r)).indicator fun y => ‖f y‖ₑ ^ 4 with hg
  have hgm : AEMeasurable g := (aemeasurable_indicator_iff hQ).2 (hf.enorm.pow_const 4)
  have h1 : ∀ k ∈ box n, avgNorm 4 (centre z s k) (3 * s) f ^ 4 =
      (ENNReal.ofReal ((3 * s) ^ 2))⁻¹ *
        ∫⁻ y, (openSquare (centre z s k) (3 * s)).indicator g y := fun k hk => by
    rw [avgNorm_four_pow (by positivity)
      (hf.mono_measure (Measure.restrict_mono (hsub k hk) le_rfl)),
      lintegral_indicator (hQk k)]
    congr 1
    refine setLIntegral_congr_fun (hQk k) fun y hy => ?_
    rw [hg, indicator_of_mem (hsub k hk hy)]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
    ← lintegral_finsetSum' _ fun k _ => hgm.indicator (hQk k), avgNorm_four_pow (by positivity) hf,
    ← lintegral_indicator hQ, ← hg]
  have h2 : ∀ y, ∑ k ∈ box n, (openSquare (centre z s k) (3 * s)).indicator g y ≤ 49 * g y :=
    fun y => by
      simp only [indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      have h3 := card_filter_le (fun k => y ∈ openSquare (centre z s k) (3 * s)) (box n)
        (fun i => ⌊2 * s⁻¹ * (y i - z i)⌋) 3 fun k _ hk i => by
          have h4 := hk i
          rw [centre_apply] at h4
          have h5 : |2 * s⁻¹ * (y i - z i) - k i| < 3 := by
            have e : 2 * s⁻¹ * (y i - z i) - k i = 2 * s⁻¹ * (y i - (z i + s / 2 * k i)) := by
              field_simp; ring
            rw [e, abs_mul, abs_of_pos (by positivity)]
            calc _ < 2 * s⁻¹ * (3 * s / 2) := by gcongr
              _ = 3 := by field_simp
          rw [abs_lt] at h5
          have h6 := Int.floor_le (2 * s⁻¹ * (y i - z i))
          have h7 := Int.lt_floor_add_one (2 * s⁻¹ * (y i - z i))
          have h8 : (k i : ℝ) < ⌊2 * s⁻¹ * (y i - z i)⌋ + 4 := by linarith
          have h9 : (⌊2 * s⁻¹ * (y i - z i)⌋ : ℝ) < k i + 3 := by linarith
          have h8' : k i < ⌊2 * s⁻¹ * (y i - z i)⌋ + 4 := by exact_mod_cast h8
          have h9' : ⌊2 * s⁻¹ * (y i - z i)⌋ < k i + 3 := by exact_mod_cast h9
          rw [abs_le]; push_cast; omega
      exact_mod_cast h3
  calc _ ≤ (ENNReal.ofReal ((3 * s) ^ 2))⁻¹ * ∫⁻ y, 49 * g y := by
        gcongr with y; exact h2 y
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          show (49 : ℝ≥0∞) = ENNReal.ofReal 49 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

/-- The arithmetic of §10.3: `D_i` is large for few indices only. -/
lemma sum_mul_le {ι : Type*} {S : Finset ι} {M U : ι → ℝ} {near : ι → Prop} [DecidablePred near]
    {A M' V L N : ℝ} (hN : 1 ≤ N) (hA : 0 ≤ A) (hM' : 0 ≤ M') (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hU : ∀ k ∈ S, 0 ≤ U k) (hMA : ∀ k ∈ S, M k ≤ A) (hMf : ∀ k ∈ S, ¬near k → M k ≤ M')
    (hcard : (S.card : ℝ) ≤ 9 * N ^ 2) (hnear : ((S.filter near).card : ℝ) ≤ 1681)
    (h4 : ∑ k ∈ S, U k ^ 4 ≤ 49 * N ^ 2 * V ^ 4) :
    ∑ k ∈ S, M k * (U k + L) ≤
      (5043 * √N * A + 14 * N ^ 2 * M') * (V + L) := by
  have hs : 1 ≤ √N := Real.one_le_sqrt.2 hN
  have hs2 : √N ^ 2 = N := Real.sq_sqrt (by linarith)
  -- one term
  have h1 : ∀ k ∈ S, U k + L ≤ 3 * √N * (V + L) := fun k hk => by
    have h2 : U k ^ 4 ≤ (3 * √N * V) ^ 4 := by
      calc U k ^ 4 ≤ ∑ k ∈ S, U k ^ 4 :=
            Finset.single_le_sum (f := fun k => U k ^ 4) (fun j _ => by positivity) hk
        _ ≤ 49 * N ^ 2 * V ^ 4 := h4
        _ ≤ 81 * N ^ 2 * V ^ 4 := by gcongr; norm_num
        _ = 81 * (√N ^ 2) ^ 2 * V ^ 4 := by rw [hs2]
        _ = _ := by ring
    have h3 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
    nlinarith
  -- the sum
  have h5 : ∑ k ∈ S, U k ≤ 14 * N ^ 2 * V := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have a1 := sq_sum_le_card_mul_sum_sq (s := S) (f := U)
    have a2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun k => U k ^ 2)
    simp only [← pow_mul] at a2
    norm_num at a2
    have a0 : 0 ≤ ∑ k ∈ S, U k := Finset.sum_nonneg hU
    calc (∑ k ∈ S, U k) ^ 4 = ((∑ k ∈ S, U k) ^ 2) ^ 2 := by ring
      _ ≤ (S.card * ∑ k ∈ S, U k ^ 2) ^ 2 := by gcongr
      _ = S.card ^ 2 * (∑ k ∈ S, U k ^ 2) ^ 2 := by ring
      _ ≤ S.card ^ 2 * (S.card * ∑ k ∈ S, U k ^ 4) := by gcongr
      _ ≤ (9 * N ^ 2) ^ 2 * ((9 * N ^ 2) * (49 * N ^ 2 * V ^ 4)) := by gcongr
      _ = 35721 * (N ^ 8 * V ^ 4) := by ring
      _ ≤ 38416 * (N ^ 8 * V ^ 4) := by gcongr; norm_num
      _ = _ := by ring
  have h6 : ∑ k ∈ S, (U k + L) ≤ 14 * N ^ 2 * (V + L) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) * L ≤ 9 * N ^ 2 * L := by gcongr
    have : 0 ≤ N ^ 2 * L := by positivity
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not S near, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ k ∈ S.filter near, A * (3 * √N * (V + L)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk := (Finset.mem_filter.1 hk).1
          have := hU k hk
          exact mul_le_mul (hMA k hk) (h1 k hk) (by positivity) hA
      _ = (S.filter near).card * (A * (3 * √N * (V + L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1681 * (A * (3 * √N * (V + L))) := by gcongr
      _ = _ := by ring
  · calc _ ≤ ∑ k ∈ S.filter fun k => ¬near k, M' * (U k + L) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk := Finset.mem_filter.1 hk
          have := hU k hk.1
          exact mul_le_mul_of_nonneg_right (hMf k hk.1 hk.2) (by positivity)
      _ ≤ ∑ k ∈ S, M' * (U k + L) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ => ?_
          have := hU k hk
          positivity
      _ = M' * ∑ k ∈ S, (U k + L) := by rw [Finset.mul_sum]
      _ ≤ M' * (14 * N ^ 2 * (V + L)) := by gcongr
      _ = _ := by ring

/-- The centres of the subdivision, in units of the side. -/
noncomputable def centres (N : ℕ) : Finset Plane := by
  classical exact (box N).image fun k => (1 / (2 * (N : ℝ))) • latticePoint k

lemma mem_centres {N : ℕ} {ζ : Plane} :
    ζ ∈ centres N ↔ ∃ k ∈ box N, (1 / (2 * (N : ℝ))) • latticePoint k = ζ := by
  classical
  simp [centres]

lemma add_smul_eq_centre {N : ℕ} (hN : 0 < N) (z : Plane) (r : ℝ) (k : Fin 2 → ℤ) :
    z + r • (1 / (2 * (N : ℝ))) • latticePoint k = centre z (r / N) k := by
  rw [centre_def, smul_smul]
  congr 2
  field_simp

end DensAv

open DensAv

/-- `u.s910.subdivision`, §10.3. -/
theorem Density.Subdivision.proof_of (hAv : Density.AverageBound.Stmt) :
    Density.Subdivision.Stmt := by
  classical
  obtain ⟨K, hK, hsum⟩ := exists_abs_integral_le hAv
  refine ⟨5043 * K + 9, by positivity, fun N hN2 => ⟨centres N, ?_, ?_, ?_⟩⟩
  · have h1 : (centres N).card ≤ (2 * N + 1) ^ 2 := by
      rw [← card_box N, centres]; exact Finset.card_image_le
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    calc ((centres N).card : ℝ) ≤ ((2 * N + 1) ^ 2 : ℕ) := by exact_mod_cast h1
      _ = (2 * (N : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ (3 * N) ^ 2 := by gcongr; linarith
      _ = 9 * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · intro ζ hζ i
    obtain ⟨k, hk, rfl⟩ := mem_centres.1 hζ
    have h1 : |(k i : ℝ)| ≤ N := by exact_mod_cast mem_box.1 hk i
    have h2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [PiLp.smul_apply, latticePoint, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by positivity)]
    calc _ ≤ 1 / (2 * (N : ℝ)) * N := by gcongr
      _ = _ := by field_simp
  intro η r A M' b z hη hr hb hb1 hM' hMA hMM
  have hN0 : 0 < N := by omega
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  set s : ℝ := r / N with hs
  have hs0 : 0 < s := by positivity
  have hsr : r = N * s := by rw [hs]; field_simp
  have hMA' : ∀ k ∈ box N, averageBound η b s (centre z s k) ≤ A := fun k hk => by
    have := hMA _ (mem_centres.2 ⟨k, hk, rfl⟩)
    rwa [add_smul_eq_centre hN0] at this
  have h0 : (0 : Fin 2 → ℤ) ∈ box N := mem_box.2 fun i => by simp
  have hA : 0 ≤ A := (averageBound_nonneg _ _ _ _).trans (hMA' 0 h0)
  have hsub : ∀ k ∈ box N, openSquare (centre z s k) (3 * s) ⊆ openSquare z (3 * r) := by
    intro k hk y hy i
    have h1 := hy i
    have h2 : |(k i : ℝ)| ≤ N := by exact_mod_cast mem_box.1 hk i
    rw [centre_apply] at h1
    have h3 : |s / 2 * (k i : ℝ)| ≤ s / 2 * N := by
      rw [abs_mul, abs_of_pos (by positivity)]; gcongr
    have h4 := abs_add_le (y i - (z i + s / 2 * k i)) (s / 2 * k i)
    rw [show y i - (z i + s / 2 * k i) + s / 2 * k i = y i - z i by ring] at h4
    rw [hsr]
    nlinarith
  -- a square with the largest value
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (box N)
    (fun k => averageBound η b s (centre z s k)) ⟨0, h0⟩
  have hfar : ∀ k ∈ box N, ¬(∀ i, |k i - k₀ i| ≤ (20 : ℕ)) →
      averageBound η b s (centre z s k) ≤ M' := fun k hk hd => by
    have h1 := hMM _ (mem_centres.2 ⟨k, hk, rfl⟩) _ (mem_centres.2 ⟨k₀, hk₀, rfl⟩) ?_
    · rw [add_smul_eq_centre hN0, add_smul_eq_centre hN0, ← hs, min_eq_left (hmax k hk)] at h1
      exact h1
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have h2 : (20 : ℝ) ≤ |(k i : ℝ) - k₀ i| := by exact_mod_cast hi.le
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h3 := PiLp.norm_apply_le (latticePoint k - latticePoint k₀) i
      simp only [latticePoint, PiLp.sub_apply, Real.norm_eq_abs] at h3
      calc 10 / (N : ℝ) = 1 / (2 * N) * 20 := by field_simp; norm_num
        _ ≤ 1 / (2 * N) * |(k i : ℝ) - k₀ i| := by gcongr
        _ ≤ _ := by gcongr; exact h3
  have hNr : (N : ℝ) ^ (-(1 / 2) : ℝ) = (√N)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  refine averageBound_le ⟨by positivity, fun ψ θ lam u p hψ hθ hu => ?_⟩
  have hG : ContDiff ℝ 2 fun y => ψ (r⁻¹ • (y - z)) :=
    hψ.contDiff.comp (by fun_prop)
  have h1 := hsum η s 1 lam N b (fun y => ψ (r⁻¹ • (y - z))) z u hη hs0 one_pos hb hb1 hG
    (fun i hi y => ?_) (fun y hy i => ?_) fun k hk => ⟨θ / N ^ 2, ?_, p,
      isFamilySol_restrict hu (hsub k hk) (by rw [hsr]; field_simp)⟩
  rotate_left
  · have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
    have h2 := norm_iteratedFDeriv_affine (hψ.contDiff.of_le hi') (-(r⁻¹ • z)) r⁻¹ y
    have e : (fun x => ψ (-(r⁻¹ • z) + r⁻¹ • x)) = fun y => ψ (r⁻¹ • (y - z)) := by
      funext x; congr 1; rw [smul_sub]; abel
    rw [e] at h2
    rw [h2, abs_of_pos (by positivity), ← mul_assoc, ← mul_pow]
    have h3 : s * r⁻¹ ≤ 1 := by
      rw [hsr, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc _ ≤ 1 ^ i * (1 : ℝ) := by gcongr; exact hψ.bound i hi _
      _ = 1 := by simp
  · have h2 := hψ.support (subset_tsupport _ hy) i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero,
      abs_mul, abs_inv, abs_of_pos hr] at h2
    rw [inv_mul_lt_iff₀ hr] at h2
    rw [show s / 2 * N = r * (1 / 2) by rw [hsr]; ring]
    exact h2
  · refine ⟨by have := hθ.1; positivity, (div_le_one (by positivity)).2 (hθ.2.trans ?_)⟩
    nlinarith
  -- the norms are finite
  have hfin : ∀ (y : Plane) (l : ℝ), 0 < l → openSquare y l ⊆ openSquare z (3 * r) →
      avgNorm 4 y l u ≠ ∞ := fun y l hl h =>
    ((Norms.memLp_squareMeasure_iff hl).2 ((hu.isH1.memLp_four (by positivity)).mono_measure
      (Measure.restrict_mono h le_rfl))).ne
  have h4 := sum_avgNorm_four_le hr hs0 hu.isH1.memLp.aestronglyMeasurable hsub
  have h5 : ∑ k ∈ box N, (avgNorm 4 (centre z s k) (3 * s) u).toReal ^ 4 ≤
      49 * (N : ℝ) ^ 2 * (avgNorm 4 z (3 * r) u).toReal ^ 4 := by
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (hfin z _ (by positivity) subset_rfl))) h4
    rw [ENNReal.toReal_sum fun k hk => ENNReal.pow_ne_top (hfin _ _ (by positivity) (hsub k hk)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
      show r / s = N by rw [hsr]; field_simp] at h6
    simpa only [ENNReal.toReal_pow] using h6
  have h7 := sum_mul_le (S := box N) (M := fun k => averageBound η b s (centre z s k))
    (U := fun k => (avgNorm 4 (centre z s k) (3 * s) u).toReal)
    (near := fun k => ∀ i, |k i - k₀ i| ≤ (20 : ℕ)) (A := A) (M' := M')
    (V := (avgNorm 4 z (3 * r) u).toReal) (L := |lam|) (N := N) (by linarith) hA hM'
    ENNReal.toReal_nonneg (abs_nonneg _) (fun _ _ => ENNReal.toReal_nonneg) hMA' hfar ?_ ?_ h5
  · rw [← Finset.mul_sum] at h1
    set W := (avgNorm 4 z (3 * r) u).toReal + |lam|
    have hW : 0 ≤ W := add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hq : (N : ℝ) = √N * √N := (Real.mul_self_sqrt (by positivity)).symm
    have hq0 : 0 < √(N : ℝ) := by positivity
    calc _ ≤ r⁻¹ * (K * 1 * s * ((5043 * √N * A + 14 * N ^ 2 * M') * W)) := by
          gcongr; exact h1.trans (by gcongr)
      _ = (5043 * K * (√N / N) * A + 14 * K * N * M') * W := by
          rw [hsr]; field_simp
      _ = (5043 * K * (√N)⁻¹ * A + 14 * K * N * M') * W := by
          congr 4
          rw [Real.sqrt_div_self', one_div]
      _ ≤ _ := by
          rw [hNr]
          gcongr <;> linarith
  · rw [card_box]
    push_cast
    calc _ ≤ (3 * (N : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  · have := card_filter_le (fun k => ∀ i, |k i - k₀ i| ≤ (20 : ℕ)) (box N) k₀ 20 fun k _ h => h
    calc _ ≤ (((2 * 20 + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by norm_num

end PlanarDrift
