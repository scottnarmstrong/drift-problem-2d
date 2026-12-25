module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Density.Shell.Periodic
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Shell
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Density.ShellWeight.Stmt` (`u.s910.nu`, §9.3): the densities `ν_t`, from
`Density.Ring.Stmt`. -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift

namespace DensShell

/-- A point of the square is within `4l/5` of its centre. -/
lemma dist_lt_of_mem_square {x z : Plane} {l : ℝ} (hl : 0 < l) (hx : x ∈ openSquare z l) :
    ‖x - z‖ < 4 / 5 * l := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_two]
  have h : ∀ i, ‖(x - z) i‖ ^ 2 ≤ (l / 2) ^ 2 := fun i => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
  nlinarith [h 0, h 1]

/-- The square is the union of its subsquares. -/
lemma setIntegral_square_eq_sum {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    {f : Plane → ℝ} (hf : IntegrableOn f (openSquare z l)) :
    ∫ x in openSquare z l, f x =
      ∑ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z l N k) (l / N), f x := by
  have hs := fun k : Fin 2 → Fin N => Triadic.subSquare_subset z hl.le k
  have hae : (⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N) : Set Plane) =ᵐ[volume]
      openSquare z l :=
    Filter.EventuallyLE.antisymm (iUnion_subset hs).eventuallyLE
      (ae_le_set.2 (Triadic.volume_subSquares_compl z hl hN))
  rw [← setIntegral_congr_set hae, integral_iUnion_fintype
      (fun k => NormsGrid.measurableSet_openSquare _ _)
    (Triadic.pairwise_disjoint_subSquare z hl.le N) fun k => hf.mono_set (hs k)]

/-- The average over a square is the average of the averages over its subsquares. -/
lemma average_square_eq_sum {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    {f : Plane → ℝ} (hf : IntegrableOn f (openSquare z l)) :
    ⨍ x in openSquare z l, f x =
      ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
        ⨍ x in openSquare (subCentre z l N k) (l / N), f x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ k : Fin 2 → Fin N, volume.real (openSquare (subCentre z l N k) (l / N)) =
      (l / N) ^ 2 := fun k => Hoelder.volume_real_openSquare _ (by positivity)
  simp only [setAverage_eq, smul_eq_mul, h1]
  rw [setIntegral_square_eq_sum hl hN hf, Hoelder.volume_real_openSquare z hl.le, ← Finset.mul_sum,
    ← mul_assoc]
  congr 1
  field_simp

lemma subCentre_add (z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) :
    subCentre z l N k = z + subCentre 0 l N k := by
  ext i
  simp only [subCentre, PiLp.add_apply, PiLp.zero_apply]
  ring

lemma norm_subCentre_lt {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin 2 → Fin N) :
    ‖subCentre 0 l N k‖ < 4 / 5 * l := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt (k 0).2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : subCentre 0 l N k ∈ openSquare 0 l := by
    refine Triadic.subSquare_subset 0 hl.le k fun i => ?_
    rw [sub_self, abs_zero]
    positivity
  simpa using dist_lt_of_mem_square hl h

lemma ringAverage_eq {h : ℝ} (hh : 0 < h) {n : ℕ} (a : Plane) :
    ringAverage (16 * n * h) h a = ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin n,
      ringDensity (16 * n * h) (a - subCentre 0 (n * h) n k) := by
  have e : ⌊16 * (n : ℝ) * h / (16 * h)⌋₊ = n := by
    rw [show 16 * (n : ℝ) * h / (16 * h) = n by field_simp, Nat.floor_natCast]
  unfold ringAverage
  rw [e, show 16 * (n : ℝ) * h / 16 = n * h by ring]

/-- The averages over the squares with side `h` of a bounded measurable function. -/
lemma measurable_average {F : Plane → ℝ} (hF : Measurable F) (h : ℝ) :
    StronglyMeasurable fun a : Plane => ⨍ x in openSquare a h, F x := by
  have h1 : ∀ a : Plane, ∫ x in openSquare a h, F x =
      ∫ x, (openSquare 0 h).indicator 1 (x - a) * F x := fun a => by
    rw [← integral_indicator (NormsGrid.measurableSet_openSquare a h)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : x ∈ openSquare a h ↔ x - a ∈ openSquare 0 h := by simp [openSquare]
    by_cases hx : x ∈ openSquare a h
    · simp [hx, this.1 hx]
    · simp [hx, mt this.2 hx]
  have h2 : ∀ a : Plane, volume.real (openSquare a h) = volume.real (openSquare 0 h) := fun a => by
    rw [measureReal_def, measureReal_def, Triadic.volume_openSquare, Triadic.volume_openSquare]
  simp only [setAverage_eq, h1, h2, smul_eq_mul]
  refine StronglyMeasurable.const_mul (StronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun a x : Plane => (openSquare 0 h).indicator 1 (x - a) * F x)
    (Measurable.stronglyMeasurable ?_)) _
  exact ((measurable_one.indicator (NormsGrid.measurableSet_openSquare 0 h)).comp
    (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd)

lemma abs_average_le {F : Plane → ℝ} {M : ℝ} (hM : ∀ x, |F x| ≤ M) (s : Set Plane) :
    |⨍ x in s, F x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := s)) with h | h
  · rw [← h]; simpa
  · rw [inv_mul_le_iff₀ h, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (f := F) (C := M) (lt_top_iff_ne_top.2 fun h' => by
      rw [measureReal_def, h'] at h; simp at h) fun x _ => hM x

section

variable (hR : Density.Ring.Stmt) {t h : ℝ} {n : ℕ}
include hR

lemma ring_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → (∀ y, ringDensity s y ≤ C * (s ^ 2)⁻¹) ∧
    ∀ x y, |ringDensity s x - ringDensity s y| ≤ C * (s ^ 3)⁻¹ * ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := hR
  obtain ⟨C₀, h0⟩ := h2 0
  obtain ⟨C₁, h1'⟩ := h2 1
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, fun s hs => ⟨fun y => ?_, fun x y => ?_⟩⟩
  · have h := (h0 s hs y).1
    rw [norm_iteratedFDeriv_zero, add_zero] at h
    refine (le_abs_self _).trans (h.trans ?_)
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hd := (h1 s hs).1.differentiable (by simp)
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (𝕜 := ℝ)
      (fun z _ => hd z) (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
    have h := (h1' s hs z).1
    rw [norm_iteratedFDeriv_one] at h
    refine h.trans ?_
    norm_num only
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- (i) and (iii) of `Density.ShellWeight.Stmt` for one translate of `ψ_t`. -/
lemma integrable_ring {t : ℝ} (ht : 0 < t) (c : Plane) :
    Integrable fun a => ringDensity t (a - c) := by
  obtain ⟨h1, -, h3, -⟩ := hR.1 t ht
  have hc : HasCompactSupport (ringDensity t) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t) fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    exact (h3 y hy).2.le
  exact (h1.continuous.integrable_of_hasCompactSupport hc).comp_sub_right c

lemma ringAverage_support (hh : 0 < h) (hn : 1 ≤ n) {a : Plane}
    (ha : ringAverage (16 * n * h) h a ≠ 0) :
    9 / 20 * (16 * n * h) < ‖a‖ ∧ ‖a‖ < 21 / 20 * (16 * n * h) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ringAverage_eq hh] at ha
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
  obtain ⟨h1, h2⟩ := (hR.1 (16 * n * h) (by positivity)).2.2.1 _ hk
  have h3 := norm_subCentre_lt (by positivity : 0 < n * h) k
  have h4 := norm_sub_norm_le a (subCentre 0 (n * h) n k)
  have h5 := norm_sub_le a (subCentre 0 (n * h) n k)
  constructor <;> linarith

lemma ringLogMean_eq (hh : 0 < h) (hn : 1 ≤ n) {w : Plane → ℝ}
    (hw : ContinuousOn w {x | 2 / 5 * (16 * n * h) ≤ ‖x‖ ∧ ‖x‖ ≤ 11 / 10 * (16 * n * h)})
    (hpos : ∀ x, 2 / 5 * (16 * n * h) ≤ ‖x‖ → ‖x‖ ≤ 11 / 10 * (16 * n * h) → 0 < w x) :
    ringLogMean (16 * n * h) 0 w = ∫ a, ringAverage (16 * n * h) h a * logMean h a w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnh : h ≤ n * h := le_mul_of_one_le_left hh.le hn1
  obtain ⟨A, hA⟩ : ∃ A : Set Plane, A = {x | 2 / 5 * (16 * n * h) ≤ ‖x‖ ∧
    ‖x‖ ≤ 11 / 10 * (16 * n * h)} := ⟨_, rfl⟩
  rw [← hA] at hw
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [hA]
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · refine (isBounded_closedBall (x := (0 : Plane)) (r := 11 / 10 * (16 * n * h))).subset
        fun x hx => ?_
      rw [hA] at hx
      rw [mem_closedBall, dist_zero_right]
      exact hx.2
  have hlog : ContinuousOn (fun x => Real.log (w x)) A := hw.log fun x hx => by
    rw [hA] at hx
    exact (hpos x hx.1 hx.2).ne'
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn hlog
  set F : Plane → ℝ := A.indicator fun x => Real.log (w x) with hF
  have hFm : Measurable F := by
    classical
    have := ContinuousOn.measurable_piecewise (g := (0 : Plane → ℝ)) hlog
      continuous_zero.continuousOn
      hAc.isClosed.measurableSet
    rwa [Set.piecewise_eq_indicator] at this
  have hFb : ∀ x, |F x| ≤ max M 0 := fun x => by
    by_cases hx : x ∈ A
    · rw [hF, indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
    · rw [hF, indicator_of_notMem hx]; simp
  have hFi : ∀ (z : Plane) (l : ℝ), IntegrableOn F (openSquare z l) := fun z l => by
    have : IsFiniteMeasure (volume.restrict (openSquare z l)) := ⟨by
      rw [Measure.restrict_apply_univ, Triadic.volume_openSquare]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hFm.aestronglyMeasurable (max M 0) (.of_forall hFb)
  have hsub : ∀ (a : Plane) (l : ℝ), 0 < l → l ≤ n * h → 9 / 20 * (16 * n * h) < ‖a‖ →
      ‖a‖ < 21 / 20 * (16 * n * h) → openSquare a l ⊆ A := fun a l hl hl' h1 h2 x hx => by
    have h3 := dist_lt_of_mem_square hl hx
    have h4 := norm_sub_norm_le a x
    have h5 := norm_sub_norm_le x a
    rw [norm_sub_rev] at h4
    rw [hA]
    constructor <;> linarith
  have hG := measurable_average hFm h
  have hGb : ∀ a, |⨍ x in openSquare a h, F x| ≤ max M 0 := fun a => abs_average_le hFb _
  have hψ := hR.1 (16 * n * h) (by positivity)
  have hmean : ∀ (a : Plane) (l : ℝ), openSquare a l ⊆ A →
      logMean l a w = ⨍ x in openSquare a l, F x := fun a l hal => by
    unfold logMean
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun (NormsGrid.measurableSet_openSquare a l) fun x hx => ?_
    rw [hF, indicator_of_mem (hal hx)]
  have h1 : ∀ x, ringDensity (16 * n * h) (x - 0) * logMean (16 * n * h / 16) x w =
      ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin n, ringDensity (16 * n * h) x *
        ⨍ y in openSquare (x + subCentre 0 (n * h) n k) h, F y := fun x => by
    rw [sub_zero, show 16 * (n : ℝ) * h / 16 = n * h by ring]
    by_cases hx : ringDensity (16 * n * h) x = 0
    · simp [hx]
    · obtain ⟨h2, h3⟩ := hψ.2.2.1 x hx
      rw [hmean x _ (hsub x _ (by positivity) le_rfl (by linarith) (by linarith)),
        average_square_eq_sum (by positivity) hn (hFi _ _), ← Finset.mul_sum]
      simp only [subCentre_add x, show (n : ℝ) * h / n = h by field_simp]
      ring
  have h2 : ∀ k : Fin 2 → Fin n, Integrable fun a =>
      ringDensity (16 * n * h) (a - subCentre 0 (n * h) n k) *
        ⨍ y in openSquare a h, F y := fun k =>
    (integrable_ring hR (by positivity) _).mul_bdd (c := max M 0) hG.aestronglyMeasurable
      (.of_forall hGb)
  have h2' : ∀ k : Fin 2 → Fin n, Integrable fun x => ringDensity (16 * n * h) x *
        ⨍ y in openSquare (x + subCentre 0 (n * h) n k) h, F y := fun k => by
    simpa using (h2 k).comp_add_right (subCentre 0 (n * h) n k)
  have h3 : ∀ a, ringAverage (16 * n * h) h a * logMean h a w =
      ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin n,
        ringDensity (16 * n * h) (a - subCentre 0 (n * h) n k) *
          ⨍ y in openSquare a h, F y := fun a => by
    rw [← Finset.sum_mul, ← mul_assoc, ← ringAverage_eq hh]
    by_cases ha : ringAverage (16 * n * h) h a = 0
    · simp [ha]
    · obtain ⟨h4, h5⟩ := ringAverage_support hR hh hn ha
      rw [hmean a h (hsub a h hh hnh h4 h5)]
  unfold ringLogMean
  simp only [h1, h3, integral_const_mul]
  rw [integral_finsetSum _ fun k _ => h2 k, integral_finsetSum _ fun k _ => h2' k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add_right_eq_self (fun a => ringDensity (16 * n * h)
    (a - subCentre 0 (n * h) n k) * ⨍ y in openSquare a h, F y) (subCentre 0 (n * h) n k)]
  simp only [add_sub_cancel_right]

end

end DensShell

open DensShell in
/-- `u.s910.nu`, §9.3. -/
theorem Density.ShellWeight.proof_of (hR : Density.Ring.Stmt) : Density.ShellWeight.Stmt := by
  obtain ⟨C, hC, hψ⟩ := ring_lipschitz hR
  refine ⟨max C (18 * Real.pi * C), fun t h n hh hn ht => ?_⟩
  subst ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < 16 * n * h := by positivity
  obtain ⟨hψ1, hψ2⟩ := hψ _ ht0
  obtain ⟨r1, r2, r3, r4, -⟩ := hR.1 _ ht0
  have hcard : ∀ x : ℝ, ((n : ℝ) ^ 2)⁻¹ * ∑ _k : Fin 2 → Fin n, x = x := fun x => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ringAverage_support hR hh hn ha,
    fun w hw hp => ringLogMean_eq hR hh hn hw hp, ?_⟩
  · simp only [funext fun a => ringAverage_eq (n := n) hh a]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
      r1.continuous.comp (continuous_id.sub continuous_const))
  · intro a
    rw [ringAverage_eq hh]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => r2 _)
  · simp only [ringAverage_eq (n := n) hh, integral_const_mul]
    rw [integral_finsetSum _ fun k _ => integrable_ring hR ht0 _]
    simp only [integral_sub_right_eq_self, r4, hcard]
  · intro a
    rw [ringAverage_eq hh, ← hcard (max C (18 * Real.pi * C) * ((16 * n * h) ^ 2)⁻¹)]
    gcongr with k
    exact (hψ1 _).trans (by gcongr; exact le_max_left _ _)
  · intro φ M hφ hM hper ht1
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hi : ∀ c, Integrable fun a => ringDensity (16 * n * h) (a - c) * φ a := fun c =>
      (integrable_ring hR ht0 c).mul_bdd (c := M) hφ.aestronglyMeasurable (.of_forall hM)
    have hk : ∀ c : Plane, |(∫ a, ringDensity (16 * n * h) (a - c) * φ a) -
        ∫ a in unitCell, φ a| ≤ 18 * Real.pi * C * (16 * n * h)⁻¹ * M := fun c => by
      have h1 := abs_integral_periodic_le (φ := fun a => φ (a + c)) r1.continuous
        (by positivity : 0 ≤ C * ((16 * n * h) ^ 3)⁻¹) hψ2 (fun y hy => (r3 y hy).2) r4 ht1
        (hφ.comp (measurable_id.add_const c)) (fun a => hM _) fun a z => by
          rw [add_right_comm, hper]
      have h2 := setIntegral_unitCell_add hper c
      simp only [add_comm c] at h2
      rw [h2] at h1
      rw [← integral_add_right_eq_self _ c]
      simp only [add_sub_cancel_right]
      refine h1.trans (le_of_eq ?_)
      field_simp
    have e : (∫ a, ringAverage (16 * n * h) h a * φ a) - ∫ a in unitCell, φ a =
        ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin n,
          ((∫ a, ringDensity (16 * n * h) (a - subCentre 0 (n * h) n k) * φ a) -
            ∫ a in unitCell, φ a) := by
      rw [Finset.sum_sub_distrib, mul_sub, hcard]
      congr 1
      have e' : ∀ a, ringAverage (16 * n * h) h a * φ a = ((n : ℝ) ^ 2)⁻¹ *
          ∑ k : Fin 2 → Fin n, ringDensity (16 * n * h) (a - subCentre 0 (n * h) n k) * φ a :=
        fun a => by rw [ringAverage_eq hh, mul_assoc, Finset.sum_mul]
      simp only [e', integral_const_mul]
      rw [integral_finsetSum _ fun k _ => hi _]
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) ^ 2)⁻¹),
      ← hcard (max C (18 * Real.pi * C) * (16 * n * h)⁻¹ * M)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hk _).trans ?_)
    gcongr
    exact le_max_right _ _

end PlanarDrift
