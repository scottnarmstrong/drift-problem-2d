module

public import PlanarDrift.Defs.Resolvent
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! The algebra of the series `∑ₖ (m B 1_K)ᵏ B` of `observedDensity` (choice 3 of
§7.3), for any nonnegative kernel `B`: the sum is the least solution of
`u = B(g + m 1_K u)`, and it is monotone in the rate `m` and in the mass by the resolvent equation.
Everything is a statement on functions with values in `[0,∞]`, so nothing has to be finite. The
kernel `B` and the kernel with exchanged variables are treated together. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.KilledAux

/-- The operator of a kernel. -/
@[expose] noncomputable def ap (k : Plane → Plane → ℝ≥0∞) (g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, k x y * g y

/-- The operator `(m B 1_K)ʲ B`. -/
@[expose] noncomputable def iter (k : Plane → Plane → ℝ≥0∞) (m : ℝ≥0∞) (K : Set Plane) :
    ℕ → (Plane → ℝ≥0∞) → Plane → ℝ≥0∞
  | 0, g => ap k g
  | j + 1, g => fun x => m * ap k (K.indicator (iter k m K j g)) x

/-- The operator `∑ⱼ (m B 1_K)ʲ B`. -/
@[expose] noncomputable def tot (k : Plane → Plane → ℝ≥0∞) (m : ℝ≥0∞) (K : Set Plane)
    (g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ := ∑' j, iter k m K j g x

variable {k k' : Plane → Plane → ℝ≥0∞} {m m' d : ℝ≥0∞} {K K' : Set Plane}
  {g h v : Plane → ℝ≥0∞} {x : Plane}

private theorem tsum_split (f : ℕ → ℝ≥0∞) : ∑' j, f j = f 0 + ∑' j, f (j + 1) :=
  tsum_eq_zero_add' ENNReal.summable

theorem measurable_ap (hk : Measurable (Function.uncurry k)) (hg : Measurable g) :
    Measurable (ap k g) :=
  Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => k p.1 p.2 * g p.2)
    (hk.mul (hg.comp measurable_snd))

theorem ap_mono (h1 : ∀ y, g y ≤ h y) (x : Plane) : ap k g x ≤ ap k h x :=
  lintegral_mono fun y => mul_le_mul_right (h1 y) _

theorem ap_add (hk : Measurable (Function.uncurry k)) (hg : Measurable g) (x : Plane) :
    ap k (fun y => g y + h y) x = ap k g x + ap k h x := by
  simp only [ap, mul_add]
  exact lintegral_add_left (hk.of_uncurry_left.mul hg) _

theorem ap_const_mul (hk : Measurable (Function.uncurry k)) (hg : Measurable g) (c : ℝ≥0∞)
    (x : Plane) : ap k (fun y => c * g y) x = c * ap k g x := by
  simp only [ap, mul_left_comm _ c]
  exact lintegral_const_mul _ (hk.of_uncurry_left.mul hg)

theorem ap_tsum (hk : Measurable (Function.uncurry k)) {f : ℕ → Plane → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (x : Plane) :
    ap k (fun y => ∑' j, f j y) x = ∑' j, ap k (f j) x := by
  simp only [ap, ← ENNReal.tsum_mul_left]
  exact lintegral_tsum fun j => (hk.of_uncurry_left.mul (hf j)).aemeasurable

theorem measurable_iter (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (j : ℕ) : Measurable (iter k m K j g) := by
  induction j with
  | zero => exact measurable_ap hk hg
  | succ j ih => exact (measurable_ap hk (ih.indicator hK)).const_mul m

theorem measurable_tot (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) : Measurable (tot k m K g) :=
  Measurable.tsum fun j => measurable_iter hk hK hg j

/-- `u = B g + m B 1_K u` for the sum `u` of the series. -/
theorem tot_eq (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (x : Plane) :
    tot k m K g x = ap k g x + m * ap k (K.indicator (tot k m K g)) x := by
  have e : K.indicator (tot k m K g) = fun y => ∑' j, K.indicator (iter k m K j g) y := by
    funext y
    by_cases hy : y ∈ K <;> simp [hy, tot]
  rw [e, ap_tsum hk fun j => (measurable_iter hk hK hg j).indicator hK, ← ENNReal.tsum_mul_left]
  exact tsum_split _

theorem tot_eq' (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (x : Plane) :
    tot k m K g x = ap k (fun y => g y + m * K.indicator (tot k m K g) y) x := by
  rw [ap_add hk hg, ap_const_mul hk ((measurable_tot hk hK hg).indicator hK), tot_eq hk hK hg]

/-- The sum of the series is the least solution. -/
theorem tot_le (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (h1 : ∀ x, ap k g x + m * ap k (K.indicator v) x ≤ v x) (x : Plane) :
    tot k m K g x ≤ v x := by
  have key : ∀ n x, ∑ j ∈ Finset.range n, iter k m K j g x ≤ v x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Finset.sum_range_succ']
      refine le_trans (le_of_eq ?_) ((add_le_add_right (mul_le_mul_right
        (ap_mono (k := k) (fun y => indicator_le_indicator (s := K)
          (f := fun x => ∑ j ∈ Finset.range n, iter k m K j g x) (g := v) (ih y)) x) m)
            (ap k g x)).trans (h1 x))
      rw [add_comm]
      congr 1
      have e : (fun y => K.indicator (fun x => ∑ j ∈ Finset.range n, iter k m K j g x) y) =
          fun y => ∑ j ∈ Finset.range n, K.indicator (iter k m K j g) y := by
        funext y
        by_cases hy : y ∈ K <;> simp [hy]
      change _ = m * ap k (fun y => K.indicator (fun x => ∑ j ∈ Finset.range n,
        iter k m K j g x) y) x
      rw [e]
      simp only [ap, Finset.mul_sum]
      have hm : ∀ j ∈ Finset.range n,
          Measurable fun y => k x y * K.indicator (iter k m K j g) y := fun j _ =>
        hk.of_uncurry_left.mul ((measurable_iter hk hK hg j).indicator hK)
      rw [lintegral_finsetSum _ hm, Finset.mul_sum]
      rfl
  exact ENNReal.tsum_le_of_sum_range_le fun n => key n x

theorem tot_mono_set (h1 : K ⊆ K') (x : Plane) : tot k m K g x ≤ tot k m K' g x := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    refine mul_le_mul_right (ap_mono (fun y => ?_) x) m
    exact (indicator_le_indicator (ih y)).trans (indicator_le_indicator_of_subset h1
      (fun _ => zero_le) y)

theorem tot_mono (h1 : ∀ y, g y ≤ h y) (x : Plane) : tot k m K g x ≤ tot k m K h x := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  induction j generalizing x with
  | zero => exact ap_mono h1 x
  | succ j ih => exact mul_le_mul_right (ap_mono (fun y => indicator_le_indicator (ih y)) x) m

/-- The sum decreases if the mass outside `K`, or everywhere, increases. Here `k` belongs to the
mass `Λ` and `k'` to the mass `Λ + d`. -/
theorem tot_anti (hk : Measurable (Function.uncurry k)) (hk' : Measurable (Function.uncurry k'))
    (hK : MeasurableSet K) (hg : Measurable g)
    (hR : ∀ g, Measurable g → ∀ x, ap k g x = ap k' g x + d * ap k' (ap k g) x)
    (hm : m' ≤ m + d) (x : Plane) : tot k' m' K g x ≤ tot k m K g x := by
  have hG : Measurable (tot k m K g) := measurable_tot hk hK hg
  refine tot_le hk' hK hg (fun x => ?_) x
  set G := tot k m K g with hGdef
  have hI : Measurable (K.indicator G) := hG.indicator hK
  have hh : Measurable fun y => g y + m * K.indicator G y := hg.add (hI.const_mul m)
  have e : ap k (fun y => g y + m * K.indicator G y) = G :=
    funext fun y => (tot_eq' hk hK hg y).symm
  have e2 := hR _ hh x
  rw [e] at e2
  rw [e2, ← ap_const_mul hk' hI, ← ap_const_mul hk' hG, ← ap_add hk' hg, ← ap_add hk' hh]
  refine ap_mono (fun y => ?_) x
  rw [add_assoc]
  refine add_le_add_right ?_ _
  by_cases hy : y ∈ K
  · simp only [indicator_of_mem hy, ← add_mul]
    exact mul_le_mul_left hm _
  · simp [hy]

/-- The sum with the smaller mass by the sum with the larger mass, §7.3. -/
theorem tot_le_comm (hk : Measurable (Function.uncurry k))
    (hk' : Measurable (Function.uncurry k')) (hK : MeasurableSet K) (hg : Measurable g)
    (hR : ∀ g, Measurable g → ∀ x, ap k g x = ap k' g x + d * ap k (ap k' g) x) (x : Plane) :
    tot k m K g x ≤ tot k' m K g x + d * tot k m K (tot k' m K g) x := by
  have hq : Measurable (tot k' m K g) := measurable_tot hk' hK hg
  set q := tot k' m K g with hqdef
  have hq2 : Measurable (tot k m K q) := measurable_tot hk hK hq
  refine tot_le (v := fun x => q x + d * tot k m K q x) hk hK hg (fun x => ?_) x
  have hI : Measurable (K.indicator q) := hq.indicator hK
  have hI2 : Measurable (K.indicator (tot k m K q)) := hq2.indicator hK
  have hh : Measurable fun y => g y + m * K.indicator q y := hg.add (hI.const_mul m)
  have e : ap k' (fun y => g y + m * K.indicator q y) = q :=
    funext fun y => (tot_eq' hk' hK hg y).symm
  have e1 : K.indicator (fun x => q x + d * tot k m K q x) =
      fun y => K.indicator q y + d * K.indicator (tot k m K q) y := by
    funext y
    by_cases hy : y ∈ K <;> simp [hy]
  have e2 := hR _ hh x
  rw [e, ap_add hk hg, ap_const_mul hk hI] at e2
  rw [e1, ap_add hk hI, ap_const_mul hk hI2, mul_add, ← add_assoc, e2, tot_eq hk hK hq, mul_add,
    add_assoc, mul_left_comm]

/-! ### The kernels of the series -/

/-- The kernel of `(m B 1_K)ʲ B`. -/
@[expose] noncomputable def ker (k : Plane → Plane → ℝ≥0∞) (m : ℝ≥0∞) (K : Set Plane) :
    ℕ → Plane → Plane → ℝ≥0∞
  | 0, x, y => k x y
  | j + 1, x, y => m * ∫⁻ z in K, ker k m K j x z * k z y

theorem measurable_ker (hk : Measurable (Function.uncurry k)) (j : ℕ) :
    Measurable (Function.uncurry (ker k m K j)) := by
  induction j with
  | zero => exact hk
  | succ j ih =>
    refine Measurable.const_mul (Measurable.lintegral_prod_right'
      (f := fun p : (Plane × Plane) × Plane => ker k m K j p.1.1 p.2 * k p.2 p.1.2) ?_) m
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hk.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

private theorem iter_succ' (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (j : ℕ) :
    iter k m K j (fun y => m * K.indicator (ap k g) y) = iter k m K (j + 1) g := by
  induction j with
  | zero =>
    funext x
    exact ap_const_mul hk ((measurable_ap hk hg).indicator hK) m x
  | succ j ih =>
    funext x
    change m * ap k (K.indicator (iter k m K j _)) x = _
    rw [ih]
    rfl

theorem ap_ker (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K) (hg : Measurable g)
    (j : ℕ) : ap (ker k m K j) g = iter k m K j g := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    have hI := (measurable_ap hk hg).indicator hK
    rw [← iter_succ' hk hK hg, ← ih (hI.const_mul m)]
    funext x
    have h1 := measurable_ker (m := m) (K := K) hk j
    have h2 : Measurable (fun p : Plane × Plane => ker k m K j x p.2 * k p.2 p.1 * g p.1) :=
      ((h1.comp (measurable_const.prodMk measurable_snd)).mul
        (hk.comp (measurable_snd.prodMk measurable_fst))).mul (hg.comp measurable_fst)
    have h3 : ∀ y, Measurable fun z => ker k m K j x z * k z y := fun y =>
      h1.of_uncurry_left.mul hk.of_uncurry_right
    simp only [ap, ker]
    calc ∫⁻ y, m * (∫⁻ z in K, ker k m K j x z * k z y) * g y
        = ∫⁻ y, m * ∫⁻ z in K, ker k m K j x z * k z y * g y := by
          refine lintegral_congr fun y => ?_
          rw [mul_assoc, lintegral_mul_const _ (h3 y)]
      _ = m * ∫⁻ z in K, ∫⁻ y, ker k m K j x z * k z y * g y := by
          rw [lintegral_const_mul _ h2.lintegral_prod_right',
            lintegral_lintegral_swap h2.aemeasurable]
      _ = m * ∫⁻ z, ker k m K j x z * K.indicator (ap k g) z := by
          rw [← lintegral_indicator hK]
          congr 1
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ K
          · simp only [indicator_of_mem hz, ap, mul_assoc]
            exact lintegral_const_mul _ (hk.of_uncurry_left.mul hg)
          · simp [hz]
      _ = _ := by
          have h4 : Measurable fun z => ker k m K j x z * K.indicator (ap k g) z :=
            h1.of_uncurry_left.mul hI
          rw [← lintegral_const_mul _ h4]
          simp only [mul_left_comm m]

theorem ap_ker_flip (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) (j : ℕ) :
    ap (fun y x => ker k m K j x y) g = iter (fun y x => k x y) m K j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext y
    have h1 := measurable_ker (m := m) (K := K) hk j
    have h2 : Measurable (fun p : Plane × Plane => ker k m K j p.1 p.2 * k p.2 y * g p.1) :=
      (h1.mul (hk.of_uncurry_right.comp measurable_snd)).mul (hg.comp measurable_fst)
    have h3 : ∀ x, Measurable fun z => ker k m K j x z * k z y := fun y =>
      h1.of_uncurry_left.mul hk.of_uncurry_right
    change ∫⁻ x, m * (∫⁻ z in K, ker k m K j x z * k z y) * g x =
      m * ∫⁻ z, k z y * K.indicator (iter (fun y x => k x y) m K j g) z
    rw [← ih]
    calc ∫⁻ x, m * (∫⁻ z in K, ker k m K j x z * k z y) * g x
        = ∫⁻ x, m * ∫⁻ z in K, ker k m K j x z * k z y * g x := by
          refine lintegral_congr fun x => ?_
          rw [mul_assoc, lintegral_mul_const _ (h3 x)]
      _ = m * ∫⁻ z in K, ∫⁻ x, ker k m K j x z * k z y * g x := by
          rw [lintegral_const_mul _ h2.lintegral_prod_right',
            lintegral_lintegral_swap h2.aemeasurable]
      _ = _ := by
          rw [← lintegral_indicator hK]
          congr 1
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ K
          · simp only [indicator_of_mem hz, ap]
            have h4 : Measurable fun x => ker k m K j x z * g x := h1.of_uncurry_right.mul hg
            rw [← lintegral_const_mul _ h4]
            exact lintegral_congr fun x => by ring
          · simp [hz]

/-- The kernel of `∑ⱼ (m B 1_K)ʲ B`. -/
@[expose] noncomputable def kerSum (k : Plane → Plane → ℝ≥0∞) (m : ℝ≥0∞) (K : Set Plane)
    (x y : Plane) : ℝ≥0∞ := ∑' j, ker k m K j x y

theorem measurable_kerSum (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (kerSum k m K)) :=
  Measurable.tsum fun j => measurable_ker hk j

theorem ap_kerSum (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) : ap (kerSum k m K) g = tot k m K g := by
  funext x
  simp only [tot, ← ap_ker hk hK hg, ap, kerSum, ← ENNReal.tsum_mul_right]
  exact lintegral_tsum fun j => ((measurable_ker hk j).of_uncurry_left.mul hg).aemeasurable

theorem ap_kerSum_flip (hk : Measurable (Function.uncurry k)) (hK : MeasurableSet K)
    (hg : Measurable g) :
    ap (fun y x => kerSum k m K x y) g = tot (fun y x => k x y) m K g := by
  funext y
  simp only [tot, ← ap_ker_flip hk hK hg, ap, kerSum, ← ENNReal.tsum_mul_right]
  exact lintegral_tsum fun j => ((measurable_ker hk j).of_uncurry_right.mul hg).aemeasurable

/-- The kernel of the series, with the integral over the second variable of `B`, at every pair. -/
theorem kerSum_eq (hk : Measurable (Function.uncurry k)) (x y : Plane) :
    kerSum k m K x y = k x y + m * ∫⁻ z in K, kerSum k m K x z * k z y := by
  have h : ∀ j, Measurable fun z => ker k m K j x z * k z y := fun j =>
    (measurable_ker hk j).of_uncurry_left.mul hk.of_uncurry_right
  have e : ∫⁻ z in K, kerSum k m K x z * k z y = ∑' j, ∫⁻ z in K, ker k m K j x z * k z y := by
    simp only [kerSum, ← ENNReal.tsum_mul_right]
    exact lintegral_tsum fun j => (h j).aemeasurable
  rw [e, ← ENNReal.tsum_mul_left]
  exact tsum_split _

/-- An inequality between operators at a point gives the one between the kernels. -/
theorem ae_le_of_ap_le {k₁ k₂ : Plane → Plane → ℝ≥0∞} (h₁ : Measurable (Function.uncurry k₁))
    (h : ∀ g, Measurable g → ap k₁ g x ≤ ap k₂ g x) : ∀ᵐ y, k₁ x y ≤ k₂ x y := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite h₁.of_uncurry_left fun s hs _ => ?_
  have := h (s.indicator 1) (measurable_one.indicator hs)
  simpa only [ap, ← indicator_mul_right, lintegral_indicator hs, Pi.one_apply, mul_one] using this

theorem observedDensity_eq (η : ℝ) (b : Plane → Plane) (θ m : ℝ) (K : Set Plane) :
    observedDensity η b θ m K = kerSum (bornDensity η b (θ + m)) (ENNReal.ofReal m) K := by
  have h : ∀ j, observedTerm η b θ m K j =
      ker (bornDensity η b (θ + m)) (ENNReal.ofReal m) K j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext x y
      simp only [observedTerm, ker, ih]
  funext x y
  simp only [observedDensity, kerSum, h]

end PlanarDrift.KilledAux
