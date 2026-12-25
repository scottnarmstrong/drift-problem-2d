module

public import PlanarDrift.Proofs.Good.Potentials.Source
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! The function on the level set in Step 2 of the proof of Theorem 8.9, §8.4: an open set in
a square whose projection to one of the axes contains an interval of length `l/20` carries a bounded
density with a bounded norm in `H^{-9/10}`. Instead of finitely many segments we take a compact
subset of the set of the points at distance at most `τ` from a step function, with at least half of
its area. The step function is selected in `exists_step_selection`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

/-- Over a compact interval in the projection of an open set there is a step function whose
thickened graph lies in the set. No measurable selection theorem is needed. -/
theorem exists_step_selection {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a b : ℝ}
    (h : Icc a b ⊆ Prod.fst '' Ω) :
    ∃ (τ : ℝ) (f : ℝ → ℝ), 0 < τ ∧ Measurable f ∧ (range f).Finite ∧
      ∀ x ∈ Icc a b, ∀ s, |s - f x| ≤ τ → (x, s) ∈ Ω := by
  classical
  -- a square around a point of `Ω` over each point of the interval
  have h1 : ∀ x : Icc a b, ∃ (s ε : ℝ), 0 < ε ∧ ball (x : ℝ) ε ×ˢ ball s ε ⊆ Ω := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨x', s⟩, hp, rfl⟩ := h hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hΩ _ hp
    exact ⟨s, ε, hε, by rwa [ball_prod_same]⟩
  choose s ε hε hsub using h1
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun x : Icc a b => ball (x : ℝ) (ε x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε _)⟩)
  -- a step function that selects one of finitely many heights
  have h2 : ∀ t : Finset (Icc a b), ∃ (τ : ℝ) (f : ℝ → ℝ), 0 < τ ∧ Measurable f ∧
      (range f).Finite ∧ ∀ x ∈ ⋃ i ∈ t, ball (i : ℝ) (ε i), ∃ i ∈ t, x ∈ ball (i : ℝ) (ε i) ∧
        f x = s i ∧ τ < ε i := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, fun _ => 0, one_pos, measurable_const, by simp, by simp⟩
    | insert i t hi ih =>
      obtain ⟨τ, f, hτ, hf, hfin, H⟩ := ih
      refine ⟨min τ (ε i / 2), (ball (i : ℝ) (ε i)).piecewise (fun _ => s i) f, by
        have := hε i; positivity, measurable_const.piecewise measurableSet_ball hf, ?_, ?_⟩
      · refine (hfin.union (finite_singleton (s i))).subset ?_
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ ball (i : ℝ) (ε i)
        · simp [piecewise_eq_of_mem _ _ _ hx]
        · simp [piecewise_eq_of_notMem _ _ _ hx]
      · intro x hx
        by_cases hx' : x ∈ ball (i : ℝ) (ε i)
        · exact ⟨i, by simp, hx', piecewise_eq_of_mem _ _ _ hx',
            (min_le_right _ _).trans_lt (by have := hε i; linarith)⟩
        · have : x ∈ ⋃ j ∈ t, ball (j : ℝ) (ε j) := by
            simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx
            exact hx.resolve_left hx'
          obtain ⟨j, hj, h3, h4, h5⟩ := H x this
          exact ⟨j, by simp [hj], h3, by rw [piecewise_eq_of_notMem _ _ _ hx', h4],
            (min_le_left _ _).trans_lt h5⟩
  obtain ⟨τ, f, hτ, hf, hfin, H⟩ := h2 t
  refine ⟨τ, f, hτ, hf, hfin, fun x hx r hr => ?_⟩
  obtain ⟨i, -, h3, h4, h5⟩ := H x (ht hx)
  refine hsub i ⟨h3, ?_⟩
  rw [mem_ball, Real.dist_eq, ← h4]
  exact hr.trans_lt h5

/-- The point of the plane whose coordinate `i` is `q.1`, and whose other coordinate is `q.2`. -/
noncomputable def crd (i : Fin 2) (q : ℝ × ℝ) : Plane :=
  if i = 0 then Triadic.pt q else Triadic.pt q.swap

theorem crd_zero : crd 0 = Triadic.pt := by funext q; simp [crd]

theorem crd_one : crd 1 = fun q => Triadic.pt q.swap := by funext q; simp [crd]

theorem crd_apply (i : Fin 2) (q : ℝ × ℝ) : crd i q i = q.1 := by
  fin_cases i <;> simp [crd, Triadic.pt_apply_zero, Triadic.pt_apply_one]

theorem crd_surj (i : Fin 2) (x : Plane) : ∃ s, crd i (x i, s) = x := by
  fin_cases i
  · exact ⟨x 1, by simpa [crd] using Triadic.pt_coords x⟩
  · exact ⟨x 0, by simpa [crd] using Triadic.pt_coords x⟩

theorem continuous_crd : ∀ i : Fin 2, Continuous (crd i) := by
  have h : Continuous Triadic.pt := by
    have : Triadic.pt = fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane) := by
      funext q; exact Triadic.pt_eq_vec q.1 q.2
    rw [this]
    fun_prop
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [crd_zero]; exact h
  · rw [crd_one]; exact h.comp continuous_swap

theorem measurePreserving_crd : ∀ i : Fin 2, MeasurePreserving (crd i) volume volume := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [crd_zero]; exact Triadic.measurePreserving_pt
  · rw [crd_one]; exact Triadic.measurePreserving_pt.comp Measure.measurePreserving_swap

theorem measurableEmbedding_crd : ∀ i : Fin 2, MeasurableEmbedding (crd i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [crd_zero]; exact Triadic.measurableEmbedding_pt
  · rw [crd_one]
    exact Triadic.measurableEmbedding_pt.comp MeasurableEquiv.prodComm.measurableEmbedding

/-- It suffices to test a right side in `L²` with test functions. -/
theorem sourceNorm_le_of_test {z : Plane} {l Y s : ℝ} (hl : 0 < l) (hY : 0 ≤ Y) {q : Plane → ℝ}
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (h : ∀ φ, IsTest (openSquare z l) φ →
      ∫ x in openSquare z l, q x * φ x ≤ Y * (funNorm s z l φ (∇ φ)).toReal) :
    sourceNorm s z l (source z l 0 q) ≤ ENNReal.ofReal Y := by
  refine sourceNorm_le hY fun φ r hφ => ?_
  obtain ⟨ψ, hψ, h1, h2⟩ := hφ.approx
  have e0 : source z l 0 q φ r = ∫ x in openSquare z l, φ x * q x := by
    simp [source, mul_comm]
  rw [e0]
  have t1 := tendsto_integral_mul (fun n => (hψ n).memLp 2 _) hφ.memLp hq h1
  -- the error in the norm
  have hc : ∀ {E : Type} [NormedAddCommGroup E] (f : ℕ → Plane → E),
      (∀ n, AEStronglyMeasurable (f n) (volume.restrict (openSquare z l))) →
      Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict (openSquare z l))) atTop (𝓝 0) →
      Tendsto (fun n => avgNorm 2 z l (f n)) atTop (𝓝 0) := by
    intro E _ f hm hf
    have hv : (volume (openSquare z l))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hl)
    have := ENNReal.Tendsto.const_mul (a := (volume (openSquare z l))⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal)
      hf (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hv))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [avgNorm, squareMeasure, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ (hm n),
      smul_eq_mul]
  set d : ℕ → ℝ≥0∞ := fun n => avgNorm 2 z l (fun x => ψ n x - φ x) +
    ENNReal.ofReal l * avgNorm 2 z l (fun x => ∇ (ψ n) x - r x) with hd
  have t2 : Tendsto d atTop (𝓝 0) := by
    have m0 := fun n => (((hψ n).memLp 2 _).sub hφ.memLp).aestronglyMeasurable
    have m1 := fun n => (((hψ n).memLp_gradient 2 _).sub hφ.gradMemLp).aestronglyMeasurable
    have t3 := (hc _ m0 h1).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l) (hc _ m1 h2)
        (.inr ENNReal.ofReal_ne_top))
    rwa [mul_zero, add_zero] at t3
  have hN := funNorm_ne_top hl s hφ.toIsH1
  have t3 : Tendsto (fun n => Y * (funNorm s z l φ r + d n).toReal) atTop
      (𝓝 (Y * (funNorm s z l φ r).toReal)) := by
    refine Tendsto.const_mul _ ((ENNReal.tendsto_toReal hN).comp ?_)
    simpa using t2.const_add (funNorm s z l φ r)
  refine le_of_tendsto_of_tendsto t1 t3 ?_
  filter_upwards [t2.eventually_lt_const ENNReal.zero_lt_top] with n hn
  have h3 : funNorm s z l (ψ n) (∇ (ψ n)) ≤ funNorm s z l φ r + d n := by
    have m1 : MemLp (fun x => ∇ (ψ n) x - r x) 2 (volume.restrict (openSquare z l)) :=
      ((hψ n).memLp_gradient 2 _).sub hφ.gradMemLp
    have a1 : avgNorm 2 z l (ψ n) ≤ avgNorm 2 z l φ + avgNorm 2 z l (fun x => ψ n x - φ x) := by
      simpa using NormsGrid.avgNorm_add_le (z := z) (l := l) φ (fun x => ψ n x - φ x)
    have a2 : negNorm s z l (∇ (ψ n)) ≤
        negNorm s z l r + avgNorm 2 z l (fun x => ∇ (ψ n) x - r x) := by
      have := negNorm_add_le s hφ.gradMemLp m1
      simp only [add_sub_cancel] at this
      exact this.trans (by gcongr; exact negNorm_le_avgNorm hl s m1)
    calc _ ≤ (avgNorm 2 z l φ + avgNorm 2 z l (fun x => ψ n x - φ x)) + ENNReal.ofReal l *
          (negNorm s z l r + avgNorm 2 z l (fun x => ∇ (ψ n) x - r x)) := by
          unfold funNorm; gcongr
      _ = _ := by rw [hd, funNorm]; ring
  have h4 := h _ (hψ n)
  simp only [mul_comm (q _)] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hN, hn.ne⟩) h3) hY)

/-- §8.4: an open set in the square of side `l`, whose projection to an axis contains an
interval of length `l/20`, carries a bounded density with a bounded norm in `H^{-9/10}`. -/
theorem exists_density : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Plane) (l a : ℝ)
    (i : Fin 2) (Ω : Set Plane), 0 < l → IsOpen Ω → Ω ⊆ openSquare z l →
    Icc a (a + l / 20) ⊆ (fun x : Plane => x i) '' Ω →
    ∃ (T : Set Plane) (f : Plane → ℝ), IsCompact T ∧ T ⊆ Ω ∧ MemLp f ∞ volume ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∉ T, f x = 0) ∧ ∫ x, f x = 1 ∧
      sourceNorm (1 / 10) z l (source z l 0 f) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hL⟩ := TK.Lines.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨max 1 (2 * √(20 * C)), le_max_left _ _, fun z l a i Ω hl hΩ hΩl hI => ?_⟩
  have hl0 : 0 < l / 20 := by positivity
  -- the thickened graph
  have hΩ' : IsOpen (crd i ⁻¹' Ω) := hΩ.preimage (continuous_crd i)
  obtain ⟨τ, g, hτ, hg, -, hsel⟩ := exists_step_selection hΩ' (a := a) (b := a + l / 20) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := hI ht
    obtain ⟨s, hs⟩ := crd_surj i x
    exact ⟨(x i, s), by simpa [hs] using hx, rfl⟩)
  set S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a (a + l / 20) ∧ |q.2 - g q.1| ≤ τ} with hS
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun q : ℝ × ℝ => |q.2 - g q.1| := by fun_prop
    exact (measurable_fst measurableSet_Icc).inter (measurableSet_le h1 measurable_const)
  have hSΩ : S ⊆ crd i ⁻¹' Ω := fun q hq => hsel q.1 hq.1 q.2 hq.2
  have hslice : ∀ t, volume (Prod.mk t ⁻¹' S) =
      (Icc a (a + l / 20)).indicator (fun _ => ENNReal.ofReal (2 * τ)) t := by
    intro t
    by_cases ht : t ∈ Icc a (a + l / 20)
    · have : Prod.mk t ⁻¹' S = Icc (g t - τ) (g t + τ) := by
        ext s
        change (t ∈ Icc a (a + l / 20) ∧ |s - g t| ≤ τ) ↔ _
        rw [and_iff_right ht, abs_le, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [this, indicator_of_mem ht, Real.volume_Icc]
      congr 1; ring
    · have : Prod.mk t ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun s hs => ht hs.1
      rw [this, indicator_of_notMem ht, measure_empty]
  have hSv : volume S = ENNReal.ofReal (2 * τ * (l / 20)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- a compact subset with at least half of the area
  obtain ⟨K, hKS, hK, hKv⟩ := hSm.exists_lt_isCompact (μ := volume)
    (r := ENNReal.ofReal (τ * (l / 20))) (by
      rw [hSv]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith [mul_pos hτ hl0]))
  have hKt : volume K ≠ ∞ := hK.measure_lt_top.ne
  set v := volume.real K with hv
  have hvτ : τ * (l / 20) ≤ v := by
    have := ENNReal.toReal_mono hKt hKv.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hv0 : 0 < v := (by positivity : 0 < τ * (l / 20)).trans_le hvτ
  have hT : IsCompact (crd i '' K) := hK.image (continuous_crd i)
  have hTm := hT.isClosed.measurableSet
  have hTΩ : crd i '' K ⊆ Ω := image_subset_iff.2 (hKS.trans hSΩ)
  have hTv : volume.real (crd i '' K) = v := by
    rw [hv, measureReal_def, measureReal_def, ← (measurePreserving_crd i).measure_preimage_emb
      (measurableEmbedding_crd i), preimage_image_eq _ (measurableEmbedding_crd i).injective]
  have hf : MemLp ((crd i '' K).indicator fun _ => v⁻¹) ∞ volume :=
    (memLp_top_const _).indicator hTm
  refine ⟨crd i '' K, (crd i '' K).indicator fun _ => v⁻¹, hT, hTΩ, hf,
    fun x => indicator_nonneg (fun _ _ => (inv_pos.2 hv0).le) x,
    fun x hx => indicator_of_notMem hx _, ?_, ?_⟩
  · rw [integral_indicator hTm, setIntegral_const, hTv, smul_eq_mul, mul_inv_cancel₀ hv0.ne']
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  refine sourceNorm_le_of_test hl (by positivity) ((hf.restrict _).mono_exponent le_top)
    fun φ hφ => ?_
  set N := (funNorm (1 / 10) z l φ (∇ φ)).toReal with hN
  have hφ1 : IsH1 (openSquare z l) φ (∇ φ) := hφ.isH10.toIsH1
  have hNe : funNorm (1 / 10) z l φ (∇ φ) = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (funNorm_ne_top hl _ hφ1)).symm
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  -- the supremum on the lines
  set m : ℝ → ℝ≥0∞ := fun t => ⨆ s : ℝ, ‖φ (crd i (t, s))‖ₑ with hm
  have hmm : Measurable m := by
    refine (lowerSemicontinuous_iSup fun s => Continuous.lowerSemicontinuous ?_).measurable
    exact (hφ.continuous.comp ((continuous_crd i).comp (by fun_prop))).enorm
  have hm2 : ∫⁻ t in Icc a (a + l / 20), m t ^ 2 ≤ ENNReal.ofReal (C * l * N ^ 2) := by
    have h1 := hL z l hl φ _ hφ1 hφ.continuous.continuousOn i
    rw [hNe, ← ENNReal.ofReal_pow hN0, ← ENNReal.ofReal_mul (by positivity)] at h1
    refine le_trans ?_ h1
    refine (lintegral_mono_set fun t ht => ?_).trans (lintegral_mono fun t => ?_)
    · obtain ⟨x, hx, rfl⟩ := hI ht
      have := abs_lt.1 (hΩl hx i)
      exact ⟨by linarith, by linarith⟩
    · gcongr
      refine iSup_le fun s => ?_
      by_cases hs : crd i (t, s) ∈ openSquare z l
      · exact le_iSup₂_of_le (crd i (t, s)) ⟨hs, crd_apply i _⟩ le_rfl
      · simp [hφ.eq_zero_of_notMem hs]
  have hm1 : ∫⁻ t in Icc a (a + l / 20), m t ≤ ENNReal.ofReal (√(20 * C) * (l / 20) * N) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc a (a + l / 20)))
      Real.HolderConjugate.two_two hmm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have h2 : ∫⁻ t in Icc a (a + l / 20), m t ≤ (ENNReal.ofReal (C * l * N ^ 2)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (l / 20)) ^ (1 / 2 : ℝ) := by
      refine le_trans (le_of_eq (by simp)) (h1.trans ?_)
      gcongr
      · simpa using hm2
      · simp
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show C * l * N ^ 2 * (l / 20) = 20 * C * (l / 20 * N) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  -- the integral over the thickened graph
  have hint : ∫⁻ q in S, ‖φ (crd i q)‖ₑ ≤ ENNReal.ofReal (2 * τ * (√(20 * C) * (l / 20) * N)) := by
    have hF : Measurable (S.indicator fun q => ‖φ (crd i q)‖ₑ) :=
      ((hφ.continuous.comp (continuous_crd i)).enorm.measurable).indicator hSm
    rw [← lintegral_indicator hSm, Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
    calc _ ≤ ∫⁻ t, (Icc a (a + l / 20)).indicator (fun t => ENNReal.ofReal (2 * τ) * m t) t := by
          refine lintegral_mono fun t => ?_
          calc _ ≤ ∫⁻ s, (Prod.mk t ⁻¹' S).indicator (fun _ => m t) s := by
                refine lintegral_mono fun s => ?_
                by_cases hs : (t, s) ∈ S
                · rw [indicator_of_mem hs, indicator_of_mem (by exact hs)]
                  exact le_iSup (fun s => ‖φ (crd i (t, s))‖ₑ) s
                · rw [indicator_of_notMem hs]; exact zero_le
            _ = _ := by
                rw [lintegral_indicator (measurable_prodMk_left hSm), setLIntegral_const, hslice]
                by_cases ht : t ∈ Icc a (a + l / 20)
                · simp [ht, mul_comm]
                · simp [ht]
      _ = ENNReal.ofReal (2 * τ) * ∫⁻ t in Icc a (a + l / 20), m t := by
          rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul _ hmm]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (p := 2 * τ) (by positivity)]
          gcongr
  have hreal : ∫ q in K, |φ (crd i q)| ≤ 2 * τ * (√(20 * C) * (l / 20) * N) := by
    have h1 : ∫⁻ q in K, ‖φ (crd i q)‖ₑ ≤ _ := (lintegral_mono_set hKS).trans hint
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    refine le_trans (le_of_eq ?_) h2
    exact integral_norm_eq_lintegral_enorm
      (hφ.continuous.comp (continuous_crd i)).aestronglyMeasurable
  have e1 : ∫ x in openSquare z l, (crd i '' K).indicator (fun _ => v⁻¹) x * φ x =
      v⁻¹ * ∫ q in K, φ (crd i q) := by
    have h1 : (fun x => (crd i '' K).indicator (fun _ => v⁻¹) x * φ x) =
        (crd i '' K).indicator fun x => v⁻¹ * φ x := by
      funext x
      by_cases hx : x ∈ crd i '' K <;> simp [hx]
    rw [h1, setIntegral_indicator hTm, inter_eq_self_of_subset_right (hTΩ.trans hΩl),
      integral_const_mul]
    congr 1
    rw [← (measurePreserving_crd i).setIntegral_preimage_emb (measurableEmbedding_crd i),
      preimage_image_eq _ (measurableEmbedding_crd i).injective]
  rw [e1]
  have h1 : ∫ q in K, φ (crd i q) ≤ 2 * √(20 * C) * N * v := by
    calc _ ≤ ∫ q in K, |φ (crd i q)| := (le_abs_self _).trans (abs_integral_le_integral_abs)
      _ ≤ 2 * τ * (√(20 * C) * (l / 20) * N) := hreal
      _ = 2 * √(20 * C) * N * (τ * (l / 20)) := by ring
      _ ≤ _ := by gcongr
  calc v⁻¹ * ∫ q in K, φ (crd i q) ≤ v⁻¹ * (2 * √(20 * C) * N * v) := by gcongr
    _ = 2 * √(20 * C) * N := by field_simp
    _ ≤ _ := by gcongr; exact le_max_right _ _

end GoodPot

end PlanarDrift
