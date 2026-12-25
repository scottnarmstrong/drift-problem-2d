module

public import PlanarDrift.Proofs.Model.KilledA.Exhaust
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The double limit of `killedDensity` for square integrable `g ≥ 0`: the function
`∫ g(y) k(x, y) dy` is the solution in `H¹₀(U)`, for `𝓛` and for `𝓛*` (choice 3 of
; §7.1, §8.3). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H θ : ℝ} {b : Plane → Plane}

/-- A kernel is the double limit of the kernels `L n j` of the sums for the closed set
`innerSet U n` and the rate `rate H j`. -/
structure IsDouble (H θ : ℝ) (U : Set Plane) (k : ℝ → Plane → Plane → ℝ≥0∞)
    (L : ℕ → ℕ → Plane → Plane → ℝ≥0∞) (kk : Plane → Plane → ℝ≥0∞) : Prop where
  meas : ∀ n j, 0 < θ + rate H j → Measurable (Function.uncurry (L n j))
  ap_eq : ∀ n j, 0 < θ + rate H j → ∀ g, Measurable g → ap (L n j) g =
    tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) (innerSet U n) g
  mono : ∀ j x y, Monotone fun n => L n j x y
  eq : ∀ x y, kk x y = ⨆ n, ⨅ (j : ℕ) (_ : 0 < θ + rate H j), L n j x y

/-- A majorant of the sums which does not depend on the rate and on the closed set, for functions
which vanish outside `W`. -/
structure IsMajor (H θ : ℝ) (U W : Set Plane) (k : ℝ → Plane → Plane → ℝ≥0∞) (h : Plane → ℝ≥0∞)
    (C₁ C₂ : ℝ) (j₁ : ℕ) : Prop where
  meas : Measurable h
  nonneg₁ : 0 ≤ C₁
  nonneg₂ : 0 ≤ C₂
  int : ∫⁻ y, h y ≤ ENNReal.ofReal C₁
  sq : ∫⁻ y, h y ^ 2 ≤ ENNReal.ofReal (C₂ ^ 2)
  le : ∀ j, j₁ ≤ j → ∀ n, ∀ g : Plane → ℝ≥0∞, Measurable g → (∀ x ∉ W, g x = 0) →
    ∀ᵐ x, x ∈ innerSet U n → tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) (innerSet U n)
      g x ≤ conv h g x

theorem IsDouble.measurable {U : Set Plane} {k : ℝ → Plane → Plane → ℝ≥0∞}
    {L : ℕ → ℕ → Plane → Plane → ℝ≥0∞} {kk : Plane → Plane → ℝ≥0∞} (hL : IsDouble H θ U k L kk) :
    Measurable (Function.uncurry kk) := by
  have : Function.uncurry kk = fun q => ⨆ n, ⨅ (j : ℕ) (_ : 0 < θ + rate H j),
      Function.uncurry (L n j) q := funext fun q => hL.eq q.1 q.2
  rw [this]
  exact .iSup fun n => .iInf fun j => .iInf fun hj => hL.meas n j hj

theorem lintegral_iInf_rate {f : ℕ → Plane → ℝ≥0∞} (hf : ∀ j, 0 < θ + rate H j → Measurable (f j))
    (ha : ∀ i j, i ≤ j → 0 < θ + rate H i → ∀ᵐ y, f j y ≤ f i y)
    {j₂ : ℕ} (hj : 0 < θ + rate H j₂) (hfin : ∫⁻ y, f j₂ y ≠ ∞) :
    ∫⁻ y, ⨅ (j : ℕ) (_ : 0 < θ + rate H j), f j y =
      ⨅ (j : ℕ) (_ : 0 < θ + rate H j), ∫⁻ y, f j y := by
  have hm : ∀ {i j : ℕ}, i ≤ j → 0 < θ + rate H i → 0 < θ + rate H j := fun hij hi => by
    have h1 : rate H _ ≤ rate H _ := show 16 * H ^ 2 + _ ≤ 16 * H ^ 2 + _ by simpa using hij
    linarith
  have hp : ∀ i, 0 < θ + rate H (j₂ + i) := fun i => hm (Nat.le_add_right _ _) hj
  have e1 : ∀ᵐ y, ⨅ (j : ℕ) (_ : 0 < θ + rate H j), f j y = ⨅ i, f (j₂ + i) y := by
    have h1 : ∀ᵐ y, ∀ i j, i ≤ j → 0 < θ + rate H i → f j y ≤ f i y := by
      simp only [ae_all_iff]
      exact ha
    filter_upwards [h1] with y hy
    refine le_antisymm (le_iInf fun i => iInf₂_le (j₂ + i) (hp i)) (le_iInf₂ fun j hj' => ?_)
    exact (iInf_le _ j).trans (hy j (j₂ + j) (Nat.le_add_left _ _) hj')
  have e2 : ⨅ (j : ℕ) (_ : 0 < θ + rate H j), ∫⁻ y, f j y = ⨅ i, ∫⁻ y, f (j₂ + i) y := by
    refine le_antisymm (le_iInf fun i => iInf₂_le (j₂ + i) (hp i)) (le_iInf₂ fun j hj' => ?_)
    exact (iInf_le _ j).trans (lintegral_mono_ae (ha j (j₂ + j) (Nat.le_add_left _ _) hj'))
  rw [lintegral_congr_ae e1, e2]
  exact lintegral_iInf_ae (fun i => hf _ (hp i))
    (fun i => ha _ _ (Nat.le_succ _) (hp i)) hfin

theorem IsFam.ap_double {k : ℝ → Plane → Plane → ℝ≥0∞} (hk : IsFam α β H b k) (hθ : 0 ≤ θ)
    {U : Set Plane} {L : ℕ → ℕ → Plane → Plane → ℝ≥0∞} {kk : Plane → Plane → ℝ≥0∞}
    (hL : IsDouble H θ U k L kk) {g : Plane → ℝ≥0∞} (hg : Measurable g) {x : Plane}
    (hfin : ∀ n, ∃ j, 0 < θ + rate H j ∧ tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j))
      (innerSet U n) g x ≠ ∞) (hgf : ∀ y, g y ≠ ∞) :
    ap kk g x = ⨆ n, infTot k H θ (innerSet U n) g x := by
  have hK := fun n => (isClosed_innerSet U n).measurableSet
  have hanti : ∀ n i j, i ≤ j → 0 < θ + rate H i → ∀ᵐ y, L n j x y ≤ L n i x y := by
    intro n i j hij hi
    have h1 : rate H i ≤ rate H j := show 16 * H ^ 2 + _ ≤ 16 * H ^ 2 + _ by simpa using hij
    have hj : 0 < θ + rate H j := by linarith
    refine ae_le_of_ap_le (hL.meas n j hj) fun g hg => ?_
    rw [hL.ap_eq n j hj g hg, hL.ap_eq n i hi g hg]
    exact hk.tot_rate_anti hθ (hK n) hg hij hi x
  have hLm : ∀ n j, 0 < θ + rate H j → Measurable (L n j x) := fun n j hj =>
    (hL.meas n j hj).of_uncurry_left
  have h1 : ∀ n, ∫⁻ y, (⨅ (j : ℕ) (_ : 0 < θ + rate H j), L n j x y) * g y =
      infTot k H θ (innerSet U n) g x := by
    intro n
    obtain ⟨j₂, hj₂, hf⟩ := hfin n
    have e : ∀ y, (⨅ (j : ℕ) (_ : 0 < θ + rate H j), L n j x y) * g y =
        ⨅ (j : ℕ) (_ : 0 < θ + rate H j), L n j x y * g y := fun y => by
      simp only [iInf_subtype']
      exact ENNReal.iInf_mul' (fun h => absurd h (hgf y)) fun _ => ⟨⟨j₂, hj₂⟩⟩
    simp only [e]
    rw [lintegral_iInf_rate (f := fun j y => L n j x y * g y) (fun j hj => (hLm n j hj).mul hg)
      (fun i j hij hi => (hanti n i j hij hi).mono fun y hy => mul_le_mul_left hy _) hj₂ ?_]
    · refine iInf_congr fun j => iInf_congr fun hj => ?_
      rw [← hL.ap_eq n j hj g hg]
      rfl
    · rw [← hL.ap_eq n j₂ hj₂ g hg] at hf
      exact hf
  simp only [ap, hL.eq, ENNReal.iSup_mul]
  rw [lintegral_iSup]
  · exact iSup_congr h1
  · exact fun n => (Measurable.iInf fun j => .iInf fun hj => hLm n j hj).mul hg
  · intro n m hnm y
    exact mul_le_mul_left (iInf₂_mono fun j _ => hL.mono j x y hnm) _

/-- The function given by the double limit is the solution in `H¹₀(U)`. -/
theorem IsFam.exists_killed (hD : Bg.DriftHolder.Stmt) {k : ℝ → Plane → Plane → ℝ≥0∞}
    (hk : IsFam α β H b k) (hl : IsLocal H θ k) (hθ : 0 ≤ θ) {U W : Set Plane} (hU : IsOpen U)
    {L : ℕ → ℕ → Plane → Plane → ℝ≥0∞} {kk : Plane → Plane → ℝ≥0∞} (hL : IsDouble H θ U k L kk)
    {h : Plane → ℝ≥0∞} {C₁ C₂ : ℝ} {j₁ : ℕ} (hM : IsMajor H θ U W k h C₁ C₂ j₁)
    {g : Plane → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg2 : MemLp g 2 volume)
    (hgW : ∀ x ∉ W, g x = 0) :
    ∃ v p, (∀ x, ap kk (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal (v x)) ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x ∉ U, v x = 0) ∧ ContinuousOn v U ∧ IsH10 U v p ∧
      Eqn U α β b (fun _ => θ) g 0 v p := by
  obtain ⟨a, C, ha, hC0, hC⟩ := exists_holderOn hD
  have hH : 0 ≤ H := (abs_nonneg _).trans hk.alpha_le
  set gn : ℕ → Plane → ℝ := fun n x => min (g x) n with hgn
  have hgn0 : ∀ n x, 0 ≤ gn n x := fun n x => le_min (hg0 x) (Nat.cast_nonneg n)
  have hgnle : ∀ n x, gn n x ≤ g x := fun n x => min_le_left _ _
  have hgnm : ∀ n, Measurable (gn n) := fun n => hgm.min measurable_const
  have hgd : ∀ n, IsData (gn n) := fun n => ⟨hgnm n, hgn0 n, ⟨n, fun x => min_le_right _ _⟩,
    hg2.mono (hgnm n).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hgn0 n x), Real.norm_of_nonneg (hg0 x)]
      exact hgnle n x)⟩
  have hgt : ∀ x, Tendsto (fun n => gn n x) atTop (𝓝 (g x)) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈g x⌉₊] with n hn
    exact (min_eq_left (Nat.ceil_le.1 hn)).symm
  have hgmono : ∀ x, Monotone fun n => gn n x := fun x n m hnm =>
    min_le_min_left _ (Nat.cast_le.2 hnm)
  set G := ∫ x, g x ^ 2 with hG
  have hGn : ∀ n, ∫ x, gn n x ^ 2 ≤ G := fun n =>
    integral_mono (hgd n).memLp.integrable_sq hg2.integrable_sq fun x =>
      pow_le_pow_left₀ (hgn0 n x) (hgnle n x) 2
  set X := (1 + (4 * H ^ 2 + 4) * C₁ ^ 2) * G with hX
  have hbn : ∀ n l j, j₁ ≤ j → ∀ᵐ x, x ∈ innerSet U n →
      tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) (innerSet U n)
      (fun y => ENNReal.ofReal (gn l y)) x ≤ conv h (fun y => ENNReal.ofReal (gn l y)) x :=
    fun n l j hj => hM.le j hj n _ (hgnm l).ennreal_ofReal fun x hx => by
      simp [hgn, hgW x hx]
  have hst := fun n l => hk.exists_rate_limit hl
    (fun h1 h2 h3 h4 h5 h6 h7 => hC h1 h2 hk.alpha_le hk.beta_le hk.drift_meas hk.drift_le
      h3 h4 h5 h6 h7)
    hθ (isClosed_innerSet U n) hM.meas hM.nonneg₁ hM.nonneg₂ hM.int hM.sq (hgd l) (hbn n l)
    (X := X) (mul_le_mul_of_nonneg_left (hGn l) (by positivity))
  choose w q hw hw0 hwK hw1 hw2 hw3 hw4 using fun n => hst n n
  -- the kernel acts by the diagonal sequence
  have hgnE : ∀ n, Measurable fun y => ENNReal.ofReal (gn n y) := fun n => (hgnm n).ennreal_ofReal
  have hinf : ∀ {n m : ℕ} {l i : ℕ}, n ≤ m → l ≤ i → ∀ x,
      infTot k H θ (innerSet U n) (fun y => ENNReal.ofReal (gn l y)) x ≤
        infTot k H θ (innerSet U m) (fun y => ENNReal.ofReal (gn i y)) x := fun hnm hli x =>
    iInf₂_mono fun j _ => (tot_mono_set (innerSet_monotone U hnm) x).trans
      (tot_mono (fun y => ENNReal.ofReal_le_ofReal (hgmono y hli)) x)
  have hap : ∀ x, ap kk (fun y => ENNReal.ofReal (g y)) x = ⨆ n, ENNReal.ofReal (w n x) := by
    intro x
    have h1 : ∀ l, ap kk (fun y => ENNReal.ofReal (gn l y)) x =
        ⨆ n, infTot k H θ (innerSet U n) (fun y => ENNReal.ofReal (gn l y)) x := fun l => by
      refine hk.ap_double hθ hL (hgnE l) (fun n => ?_) fun y => ENNReal.ofReal_ne_top
      obtain ⟨v, _, hv, _⟩ := hst n l
      by_contra hcon
      push Not at hcon
      have h2 : infTot k H θ (innerSet U n) (fun y => ENNReal.ofReal (gn l y)) x = ∞ :=
        iInf₂_eq_top.2 hcon
      rw [hv] at h2
      exact ENNReal.ofReal_ne_top h2
    have h2 : Tendsto (fun l => ap kk (fun y => ENNReal.ofReal (gn l y)) x) atTop
        (𝓝 (ap kk (fun y => ENNReal.ofReal (g y)) x)) :=
      IsFam.tendsto_ap hL.measurable hgnE
        (fun y n m hnm => ENNReal.ofReal_le_ofReal (hgmono y hnm))
        (fun y => (ENNReal.continuous_ofReal.tendsto _).comp (hgt y)) x
    have h3 : Monotone fun l => ap kk (fun y => ENNReal.ofReal (gn l y)) x := fun l i hli =>
      ap_mono (fun y => ENNReal.ofReal_le_ofReal (hgmono y hli)) x
    rw [tendsto_nhds_unique h2 (tendsto_atTop_iSup h3)]
    simp only [h1, ← hw]
    refine le_antisymm (iSup₂_le fun l n => ?_) (iSup_le fun n => ?_)
    · exact (hinf (le_max_left n l) (le_max_right n l) x).trans
        (le_iSup (fun n => infTot k H θ (innerSet U n) (fun y => ENNReal.ofReal (gn n y)) x) _)
    · exact le_iSup₂ (f := fun l n => infTot k H θ (innerSet U n)
        (fun y => ENNReal.ofReal (gn l y)) x) n n
  have hwmono : ∀ x, Monotone fun n => w n x := fun x n m hnm => by
    have := hinf hnm hnm x
    rwa [hw, hw, ENNReal.ofReal_le_ofReal_iff (hw0 m x)] at this
  have hHol : ∀ {V : Set Plane} n, V ⊆ interior (innerSet U n) → ∀ i ≥ n,
      HolderOn C a H θ X G V (w i) := fun n hV i hi =>
    ((hw4 i).mono_data hC0 (hGn i)).mono
      (hV.trans (interior_mono (innerSet_monotone U hi)))
  have hint : ∀ x ∈ U, ∃ n, x ∈ interior (innerSet U n) := fun x hx => by
    obtain ⟨n, hn⟩ := (eventually_subset_interior hU (isCompact_singleton (x := x))
      (singleton_subset_iff.2 hx)).exists
    exact ⟨n, hn rfl⟩
  have hbdd : ∀ x, BddAbove (range fun n => w n x) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := hint x hx
      obtain ⟨l, hl0, hHl, hxl⟩ := exists_square isOpen_interior hn hH
      refine ⟨C * holderBound θ X G l, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp only
      have hx' := Hoelder.self_mem_openSquare x (half_pos hl0)
      have := (hHol n Subset.rfl (max n i) (le_max_left _ _) x l hl0 hHl hxl x hx' x hx').1
      exact (hwmono x (le_max_right n i)).trans ((le_abs_self _).trans this)
    · refine ⟨0, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (hwK i x fun h => hx (innerSet_subset U i h)).le
  set v : Plane → ℝ := fun x => ⨆ n, w n x with hv
  have hvt : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := fun x =>
    tendsto_atTop_ciSup (hwmono x) (hbdd x)
  have hwle : ∀ n x, w n x ≤ v x := fun n x => le_ciSup (hbdd x) n
  have hv0 : ∀ x, 0 ≤ v x := fun x => (hw0 0 x).trans (hwle 0 x)
  have hwm : ∀ n, MemLp (w n) 2 volume := fun n => by simpa using (hw1 n).memLp
  have hvL : MemLp v 2 volume := by
    have hvm : AEStronglyMeasurable v volume := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hwm n).aestronglyMeasurable) (.of_forall hvt)
    have h1 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (w n x ^ 2)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (v x ^ 2))) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => ((hwm n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)
        (.of_forall fun x n m hnm => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (hw0 n x) (hwmono x hnm) 2))
        (.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp ((hvt x).pow 2))
    have h2 : ∫⁻ x, ENNReal.ofReal (v x ^ 2) ≤ ENNReal.ofReal X := by
      refine le_of_tendsto' h1 fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hwm n).integrable_sq
        (.of_forall fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
        (integral_nonneg fun x => sq_nonneg _)).trans (hw2 n))
    rw [memLp_two_iff_integrable_sq hvm]
    refine ⟨hvm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  have hw10 : ∀ n, IsH10 U (w n) (q n) := fun n =>
    isH10_of_isClosed hU (isClosed_innerSet U n) (innerSet_subset U n) (hw1 n).toIsH1 (hwK n)
  have hen : ∀ n, (∫ x in U, w n x ^ 2) + ∫ x in U, ‖q n x‖ ^ 2 ≤ X := fun n => by
    have hq : MemLp (q n) 2 volume := by simpa using (hw1 n).gradMemLp
    exact (add_le_add (setIntegral_le_integral (hwm n).integrable_sq
      (.of_forall fun x => sq_nonneg _)) (setIntegral_le_integral
      (hq.integrable_norm_pow two_ne_zero) (.of_forall fun x => sq_nonneg _))).trans (hw2 n)
  have hdom : ∀ n x, |w n x| ≤ v x := fun n x => by
    rw [abs_of_nonneg (hw0 n x)]
    exact hwle n x
  obtain ⟨p, F, hF, hF', hvp, -, hT⟩ := exists_weak_limit hw10 hen (hvL.restrict U) hdom hvt
  refine ⟨v, p, fun x => ?_, hv0, fun x hx => ?_, fun x hx => ?_, hvp, fun φ hφ => ?_⟩
  · rw [hap]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun n m hnm =>
      ENNReal.ofReal_le_ofReal (hwmono x hnm)) ((ENNReal.continuous_ofReal.tendsto _).comp (hvt x))
  · have : ∀ n, w n x = 0 := fun n => hwK n x fun h => hx (innerSet_subset U n h)
    simp [hv, this]
  · obtain ⟨n, hn⟩ := hint x hx
    have h1 : HolderOn C a H θ X G (interior (innerSet U n)) v :=
      .of_tendsto ((eventually_ge_atTop n).mono fun i hi => hHol n Subset.rfl i hi) hvt
    exact ((h1.continuousOn isOpen_interior ha hH).continuousAt
      (isOpen_interior.mem_nhds hn)).continuousWithinAt
  · simp only [Pi.zero_apply, inner_zero_left, sub_zero]
    refine eqn_of_limit (fn := gn) hF' hw10 hvp (hvL.restrict U) hdom hvt hT hk.drift_meas
      hk.drift_le hφ ?_ ?_
    · refine tendsto_integral_of_dominated_convergence (fun x => |g x| * |φ x|)
        (fun n => ((hgnm n).aestronglyMeasurable.mul
          hφ.continuous.aestronglyMeasurable).restrict)
        ((hg2.restrict U).norm.integrable_mul (hφ.memLp 2 _).norm)
        (fun n => .of_forall fun x => ?_) (.of_forall fun x => (hgt x).mul_const _)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (hgn0 n x), abs_of_nonneg (hg0 x)]
      exact hgnle n x
    · filter_upwards [eventually_subset_interior hU hφ.compact.isCompact hφ.support] with n hn
      have hφ' : IsTest (interior (innerSet U n)) φ := ⟨hφ.contDiff, hφ.compact, hn⟩
      have e := hw3 n φ hφ'
      simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ'.eq_zero_of_notMem hx, hφ'.gradient_eq_zero_of_notMem hx]; simp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ'.eq_zero_of_notMem hx, mul_zero]] at e
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hφ.eq_zero_of_notMem hx, mul_zero], e]

end PlanarDrift.KilledAux
