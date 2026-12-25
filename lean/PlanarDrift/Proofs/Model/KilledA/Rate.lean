module

public import PlanarDrift.Proofs.Model.KilledA.Hoelder
public import PlanarDrift.Proofs.Model.KilledA.Weak

/-! The first limit of choice 3 in : for a closed set `K`, the solutions with
the mass `θ + m 1_{ℝ²∖K}` decrease, as the rate `m` tends to infinity, to a function in `H¹(ℝ²)`
which vanishes outside `K` and solves the equation with the mass `θ` in the interior of `K`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H θ : ℝ} {b : Plane → Plane}

/-- The two sides of the equation, written for weak limits. -/
theorem integral_eqn_eq {V : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (hu : MemLp u 2 (volume.restrict V)) (hp : MemLp p 2 (volume.restrict V))
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} (hφ : IsTest V φ) :
    MemLp (fun x => ∇ φ x + (β * φ x) • b x) 2 (volume.restrict V) ∧
    MemLp (fun x => α * ⟪b x, ∇ φ x⟫ + θ * φ x) 2 (volume.restrict V) ∧
    ∫ x in V, (⟪p x + (α * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + θ * u x) * φ x) =
      (∫ x in V, ⟪p x, ∇ φ x + (β * φ x) • b x⟫) +
        ∫ x in V, u x * (α * ⟪b x, ∇ φ x⟫ + θ * φ x) := by
  have h1 : MemLp (fun x => ∇ φ x + (β * φ x) • b x) 2 (volume.restrict V) :=
    (hφ.memLp_gradient 2 _).add (memLp_smul_drift hb hb1 β (hφ.memLp 2 _))
  have h2 : MemLp (fun x => α * ⟪b x, ∇ φ x⟫ + θ * φ x) 2 (volume.restrict V) :=
    (memLp_inner_drift hb hb1 α (hφ.memLp_gradient 2 _)).add ((hφ.memLp 2 _).const_mul θ)
  refine ⟨h1, h2, ?_⟩
  have i : Integrable (fun x => u x * (α * ⟪b x, ∇ φ x⟫ + θ * φ x)) (volume.restrict V) :=
    hu.integrable_mul h2
  rw [← integral_add (integrable_inner hp h1) i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (b x) (p x)]
  ring

/-- The equation passes to weak limits. -/
theorem eqn_of_limit {V : Set Plane} {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane}
    {u G : Plane → ℝ} {p : Plane → Plane} {fn : ℕ → Plane → ℝ} {f : Plane → ℝ} {F : Filter ℕ}
    [F.NeBot] (hF : F ≤ atTop) (hn : ∀ n, IsH10 V (un n) (pn n)) (h : IsH10 V u p)
    (hG : MemLp G 2 (volume.restrict V)) (hD : ∀ n x, |un n x| ≤ G x)
    (hae : ∀ x, Tendsto (fun n => un n x) atTop (𝓝 (u x)))
    (hT : ∀ g, MemLp g 2 (volume.restrict V) →
        Tendsto (fun n => ∫ x in V, ⟪pn n x, g x⟫) F (𝓝 (∫ x in V, ⟪p x, g x⟫)))
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} (hφ : IsTest V φ)
    (hf : Tendsto (fun n => ∫ x in V, fn n x * φ x) atTop (𝓝 (∫ x in V, f x * φ x)))
    (heq : ∀ᶠ n in atTop, ∫ x in V, (⟪pn n x + (α * un n x) • b x, ∇ φ x⟫ +
      (β * ⟪b x, pn n x⟫ + θ * un n x) * φ x) = ∫ x in V, fn n x * φ x) :
    ∫ x in V, (⟪p x + (α * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + θ * u x) * φ x) =
      ∫ x in V, f x * φ x := by
  obtain ⟨h1, h2, e⟩ := integral_eqn_eq (α := α) (β := β) (θ := θ) h.memLp h.gradMemLp hb hb1 hφ
  rw [e]
  have t2 : Tendsto (fun n => ∫ x in V, un n x * (α * ⟪b x, ∇ φ x⟫ + θ * φ x)) atTop
      (𝓝 (∫ x in V, u x * (α * ⟪b x, ∇ φ x⟫ + θ * φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => G x * |α * ⟪b x, ∇ φ x⟫ + θ * φ x|)
      (fun n => (hn n).memLp.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (hG.integrable_mul h2.norm) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => (hae x).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD n x) (norm_nonneg _)
  refine tendsto_nhds_unique ((hT _ h1).add (t2.mono_left hF)) ((hf.mono_left hF).congr' ?_)
  filter_upwards [heq.filter_mono hF] with n hn'
  rw [← hn', (integral_eqn_eq (hn n).memLp (hn n).gradMemLp hb hb1 hφ).2.2]

/-- The rates of `killedDensity`. -/
@[expose] noncomputable def rate (H : ℝ) (j : ℕ) : ℝ := 16 * H ^ 2 + j

theorem rate_nonneg (H : ℝ) (j : ℕ) : 0 ≤ rate H j := by unfold rate; positivity

/-- At large masses the kernels are concentrated near the diagonal. -/
structure IsLocal (H θ : ℝ) (k : ℝ → Plane → Plane → ℝ≥0∞) : Prop where
  zero : ∀ x, Tendsto (fun j => ∫⁻ y, k (θ + rate H j) x y) atTop (𝓝 0)
  tail : ∀ x δ, 0 < δ → Tendsto (fun j => ENNReal.ofReal (rate H j) *
    ∫⁻ y in (Metric.ball x δ)ᶜ, k (θ + rate H j) x y) atTop (𝓝 0)

/-- The infimum over the rates in `killedDensity`, for the operators. -/
@[expose] noncomputable def infTot (k : ℝ → Plane → Plane → ℝ≥0∞) (H θ : ℝ) (K : Set Plane)
    (g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ⨅ (j : ℕ) (_ : 0 < θ + rate H j), tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) K g x

theorem IsFam.tot_rate_anti {k : ℝ → Plane → Plane → ℝ≥0∞} (hk : IsFam α β H b k) (hθ : 0 ≤ θ)
    {K : Set Plane} (hK : MeasurableSet K) {g : Plane → ℝ≥0∞} (hg : Measurable g) {i j : ℕ}
    (hij : i ≤ j) (hi : 0 < θ + rate H i) (x : Plane) :
    tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) K g x ≤
      tot (k (θ + rate H i)) (ENNReal.ofReal (rate H i)) K g x := by
  have h1 : rate H i ≤ rate H j := by simpa [rate] using hij
  have h0 : ∀ j, 16 * H ^ 2 ≤ θ + rate H j := fun j => by
    unfold rate
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : θ + rate H i ≤ θ + rate H j := by linarith
  refine tot_anti (d := ENNReal.ofReal ((θ + rate H j) - (θ + rate H i))) (hk.meas _ hi (h0 i))
    (hk.meas _ (hi.trans_le h2) (h0 j)) hK hg
    (fun g hg x => (hk.resolvent hi (h0 i) h2 hg x).1) ?_ x
  rw [← ENNReal.ofReal_add (rate_nonneg H i) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The limit of large rates for one closed set. -/
theorem IsFam.exists_rate_limit {k : ℝ → Plane → Plane → ℝ≥0∞} (hk : IsFam α β H b k)
    (hl : IsLocal H θ k) {C a : ℝ}
    (hC : ∀ {m X : ℝ} {K V : Set Plane} {g u : Plane → ℝ} {p : Plane → Plane}, IsOpen V →
      V ⊆ K → MemLp g 2 volume → IsH10 univ u p → Eqn univ α β b (mass θ m K) g 0 u p →
      Continuous u → ∫ x, u x ^ 2 ≤ X → HolderOn C a H θ X (∫ x, g x ^ 2) V u)
    (hθ : 0 ≤ θ) {K : Set Plane} (hK : IsClosed K)
    {h : Plane → ℝ≥0∞} (hh : Measurable h) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∫⁻ y, h y ≤ ENNReal.ofReal C₁) (h2 : ∫⁻ y, h y ^ 2 ≤ ENNReal.ofReal (C₂ ^ 2))
    {g : Plane → ℝ} (hg : IsData g) {j₁ : ℕ}
    (hb : ∀ j, j₁ ≤ j → ∀ᵐ x, x ∈ K → tot (k (θ + rate H j)) (ENNReal.ofReal (rate H j)) K
      (fun y => ENNReal.ofReal (g y)) x ≤ conv h (fun y => ENNReal.ofReal (g y)) x) {X : ℝ}
    (hX : (1 + (4 * H ^ 2 + 4) * C₁ ^ 2) * ∫ y, g y ^ 2 ≤ X) :
    ∃ v p, (∀ x, infTot k H θ K (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal (v x)) ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x ∉ K, v x = 0) ∧ IsH10 univ v p ∧
      (∫ x, v x ^ 2) + ∫ x, ‖p x‖ ^ 2 ≤ X ∧
      Eqn (interior K) α β b (fun _ => θ) g 0 v p ∧
      HolderOn C a H θ X (∫ x, g x ^ 2) (interior K) v := by
  have hKm := hK.measurableSet
  set j₂ := max j₁ (⌈2 * H ^ 2 + 2⌉₊) with hj₂
  have hr : ∀ i, 2 * H ^ 2 + 2 ≤ rate H (j₂ + i) := fun i => by
    have h3 : 2 * H ^ 2 + 2 ≤ (⌈2 * H ^ 2 + 2⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (⌈2 * H ^ 2 + 2⌉₊ : ℝ) ≤ (j₂ + i : ℕ) :=
      Nat.cast_le.2 ((le_max_right _ _).trans (Nat.le_add_right _ _))
    unfold rate
    nlinarith [sq_nonneg H]
  have hr0 : ∀ i, 0 < rate H (j₂ + i) := fun i => by nlinarith [hr i, sq_nonneg H]
  have hr1 : ∀ i, 16 * H ^ 2 ≤ rate H (j₂ + i) := fun i => by simp [rate]; positivity
  choose u p hu uc ue hu1 heq hub hen using fun i => hk.exists_tot hKm hθ (hr0 i) (hr1 i) (hr i)
    hh hC₁ hC₂ h1 h2 hg (hb (j₂ + i) ((le_max_left _ _).trans (Nat.le_add_right _ _)))
  have hen' : ∀ i, (∫ x, u i x ^ 2) + ∫ x, ‖p i x‖ ^ 2 ≤ X := fun i => (hen i).trans hX
  have hX0 : ∀ i, ∫ x, u i x ^ 2 ≤ X := fun i =>
    (le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)).trans (hen' i)
  have hgm : Measurable fun y => ENNReal.ofReal (g y) := hg.meas.ennreal_ofReal
  have hanti : ∀ x, Antitone fun i => u i x := fun x i i' hii => by
    have := hk.tot_rate_anti hθ hKm hgm (i := j₂ + i) (Nat.add_le_add_left hii j₂)
      (add_pos_of_nonneg_of_pos hθ (hr0 i)) x
    rwa [ue, ue, ENNReal.ofReal_le_ofReal_iff ((hu i).nonneg x)] at this
  set v : Plane → ℝ := fun x => ⨅ i, u i x with hv
  have hvt : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x)) := fun x =>
    tendsto_atTop_ciInf (hanti x) ⟨0, by rintro _ ⟨i, rfl⟩; exact (hu i).nonneg x⟩
  have hv0 : ∀ x, 0 ≤ v x := fun x => ge_of_tendsto' (hvt x) fun i => (hu i).nonneg x
  have hvle : ∀ i x, v x ≤ u i x := fun i x => (hanti x).le_of_tendsto (hvt x) i
  have hD : ∀ i x, |u i x| ≤ u 0 x := fun i x => by
    rw [abs_of_nonneg ((hu i).nonneg x)]
    exact hanti x (Nat.zero_le i)
  have L : ∀ {f : Plane → ℝ}, MemLp f 2 volume → MemLp f 2 (volume.restrict univ) :=
    fun h => by simpa using h
  obtain ⟨q, F, hF, hF', hvq, hvX, hT⟩ := exists_weak_limit hu1 (M := X)
    (fun i => by simpa using hen' i) (L (hu 0).memLp) hD hvt
  refine ⟨v, q, fun x => ?_, hv0, fun x hx => ?_, hvq, by simpa using hvX, fun φ hφ => ?_, ?_⟩
  · refine le_antisymm ?_ (le_iInf₂ fun j hj => ?_)
    · refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hvt x)) fun i => ?_
      have hp : 0 < θ + rate H (j₂ + i) := add_pos_of_nonneg_of_pos hθ (hr0 i)
      exact (iInf₂_le (j₂ + i) hp).trans_eq (ue i x)
    · refine (ENNReal.ofReal_le_ofReal (hvle j x)).trans ?_
      rw [← ue]
      exact hk.tot_rate_anti hθ hKm hgm (Nat.le_add_left j j₂) hj x
  · -- outside `K` the limit is zero
    obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
    obtain ⟨Cg, hCg⟩ := hg.bdd
    set c := C₂ * √(∫ y, g y ^ 2) with hc
    have hle : ∀ i, ENNReal.ofReal (u i x) ≤
        ENNReal.ofReal Cg * (∫⁻ y, k (θ + rate H (j₂ + i)) x y) +
        ENNReal.ofReal c * (ENNReal.ofReal (rate H (j₂ + i)) *
          ∫⁻ y in (Metric.ball x δ)ᶜ, k (θ + rate H (j₂ + i)) x y) := fun i => by
      have hm := hk.meas _ (add_pos_of_nonneg_of_pos hθ (hr0 i))
        ((hr1 i).trans (le_add_of_nonneg_left hθ))
      rw [← ue, tot_eq hm hKm hgm, ← lintegral_const_mul _ hm.of_uncurry_left,
        mul_left_comm, ← lintegral_const_mul _ hm.of_uncurry_left]
      refine add_le_add (lintegral_mono fun y => ?_) (mul_le_mul_right ?_ _)
      · rw [mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCg y)) _
      · rw [← lintegral_indicator Metric.isOpen_ball.measurableSet.compl]
        refine lintegral_mono_ae ((hub i).mono fun y hy => ?_)
        by_cases hyK : y ∈ K
        · have hyb : y ∈ (Metric.ball x δ)ᶜ := fun h => hδK h hyK
          rw [indicator_of_mem hyK, indicator_of_mem hyb, ue, mul_comm]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hy hyK)) _
        · simp [indicator_of_notMem hyK]
    have hs : Tendsto (fun i => j₂ + i) atTop atTop := tendsto_atTop_mono
      (fun i => Nat.le_add_left i j₂) tendsto_id
    have t1 := (ENNReal.Tendsto.const_mul ((hl.zero x).comp hs)
      (.inr (ENNReal.ofReal_ne_top (r := Cg)))).add (ENNReal.Tendsto.const_mul
      ((hl.tail x δ hδ).comp hs) (.inr (ENNReal.ofReal_ne_top (r := c))))
    simp only [mul_zero, add_zero] at t1
    have t2 := (ENNReal.continuous_ofReal.tendsto _).comp (hvt x)
    have := le_of_tendsto_of_tendsto' t2 t1 hle
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm this zero_le)) (hv0 x)
  · have hφ' : IsTest univ φ := hφ.mono (subset_univ _)
    have e := eqn_of_limit (α := α) (β := β) (θ := θ) (fn := fun _ => g) (f := g) hF' hu1 hvq
      (L (hu 0).memLp) hD hvt hT hk.drift_meas hk.drift_le hφ' tendsto_const_nhds
      (.of_forall fun i => by
        have e := heq i φ hφ'
        simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e
        rw [← e]
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ interior K
        · simp [mass, interior_subset hx]
        · simp [hφ.eq_zero_of_notMem hx])
    simp only [Pi.zero_apply, inner_zero_left, sub_zero]
    rw [Measure.restrict_univ] at e
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, mul_zero], e]
  · exact .of_tendsto (.of_forall fun i => hC isOpen_interior interior_subset hg.memLp (hu1 i)
      (heq i) (uc i) (hX0 i)) hvt

end PlanarDrift.KilledAux
