module

public import PlanarDrift.Proofs.Model.KilledA.Energy
public import PlanarDrift.Proofs.Model.KilledA.Iter
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! The kernels of `(Λ+𝓛)⁻¹` and `(Λ+𝓛*)⁻¹` in the plane at large masses, treated together:
`IsFam` collects what the resolvents in open sets need. From it follow the resolvent equation at
every point and the equation of the sums `∑ₖ (m B 1_K)ᵏ B g` (choice 3 of
). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H : ℝ} {b : Plane → Plane}

section Linear

variable {V : Set Plane} {g p p' : Plane → Plane} {μ μ' f f' u u' : Plane → ℝ}

theorem Eqn.congr {f' : Plane → ℝ} (h : Eqn V α β b μ f g u p)
    (hf : f =ᵐ[volume.restrict V] f') : Eqn V α β b μ f' g u p := fun φ hφ =>
  (h φ hφ).trans (integral_congr_ae (hf.mono fun x hx => by simp only [hx]))

theorem integrable_eqn (hu : MemLp u 2 (volume.restrict V)) (hp : MemLp p 2 (volume.restrict V))
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hμ : Measurable μ) {M : ℝ} (hM : ∀ x, |μ x| ≤ M)
    {φ : Plane → ℝ} (hφ : IsTest V φ) :
    Integrable (fun x => ⟪p x + (α * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + μ x * u x) * φ x)
      (volume.restrict V) :=
  (integrable_inner (hp.add (memLp_smul_drift hb hb1 α hu)) (hφ.memLp_gradient 2 _)).add
    (((memLp_inner_drift hb hb1 β hp).add (memLp_mass hμ hM hu)).integrable_mul (hφ.memLp 2 _))

/-- Linear combinations of solutions with the same mass. -/
theorem Eqn.comb (h : Eqn V α β b μ f 0 u p) (h' : Eqn V α β b μ f' 0 u' p') (c : ℝ)
    (hu : MemLp u 2 (volume.restrict V)) (hp : MemLp p 2 (volume.restrict V))
    (hu' : MemLp u' 2 (volume.restrict V)) (hp' : MemLp p' 2 (volume.restrict V))
    (hf : MemLp f 2 (volume.restrict V)) (hf' : MemLp f' 2 (volume.restrict V))
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hμ : Measurable μ) {M : ℝ}
    (hM : ∀ x, |μ x| ≤ M) :
    Eqn V α β b μ (fun x => f x + c * f' x) 0 (u + c • u') (p + c • p') := by
  intro φ hφ
  have i1 : Integrable (fun x => f x * φ x) (volume.restrict V) :=
    hf.integrable_mul (hφ.memLp 2 _)
  have i2 : Integrable (fun x => f' x * φ x) (volume.restrict V) :=
    hf'.integrable_mul (hφ.memLp 2 _)
  have e := h φ hφ
  have e' := h' φ hφ
  simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e e' ⊢
  have e3 : ∫ x in V, (f x + c * f' x) * φ x =
      (∫ x in V, f x * φ x) + c * ∫ x in V, f' x * φ x := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul c)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e3, ← e, ← e', ← integral_const_mul, ← integral_add
    (integrable_eqn hu hp hb hb1 hμ hM hφ)
    ((integrable_eqn hu' hp' hb hb1 hμ hM hφ).const_mul c)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

/-- Another mass, with another right side. -/
theorem Eqn.shift (h : Eqn V α β b μ f 0 u p) (hu : MemLp u 2 (volume.restrict V))
    (hp : MemLp p 2 (volume.restrict V)) (hf : MemLp f 2 (volume.restrict V))
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hμ : Measurable μ) (hμ' : Measurable μ')
    {M : ℝ} (hM : ∀ x, |μ x| ≤ M) (hM' : ∀ x, |μ' x| ≤ M) :
    Eqn V α β b μ' (fun x => f x + (μ' x - μ x) * u x) 0 u p := by
  intro φ hφ
  have i1 : Integrable (fun x => f x * φ x) (volume.restrict V) :=
    hf.integrable_mul (hφ.memLp 2 _)
  have i2 : Integrable (fun x => (μ' x - μ x) * u x * φ x) (volume.restrict V) := by
    have h1 := (memLp_mass hμ' hM' hu).integrable_mul (hφ.memLp 2 _)
    have h2 := (memLp_mass hμ hM hu).integrable_mul (hφ.memLp 2 _)
    refine (h1.sub h2).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have e := h φ hφ
  simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e ⊢
  have e3 : ∫ x in V, (f x + (μ' x - μ x) * u x) * φ x =
      (∫ x in V, f x * φ x) + ∫ x in V, (μ' x - μ x) * u x * φ x := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e3, ← e, ← integral_add (integrable_eqn hu hp hb hb1 hμ hM hφ) i2]
  exact integral_congr_ae (.of_forall fun x => by ring)

end Linear

/-- Nonnegative bounded measurable functions in `L²`. -/
structure IsData (g : Plane → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  bdd : ∃ C, ∀ x, g x ≤ C
  memLp : MemLp g 2 volume

/-- The kernels `k Λ` of `(Λ - ∇·(∇ · + α · b) + β b·∇)⁻¹` in the plane, for `Λ ≥ 16 H²`, where
`(α, β)` is `(0, η)` or `(η, 0)` and `H = |η|`. -/
structure IsFam (α β H : ℝ) (b : Plane → Plane) (k : ℝ → Plane → Plane → ℝ≥0∞) : Prop where
  drift_meas : Measurable b
  drift_le : ∀ x, ‖b x‖ ≤ 1
  prod : α = 0 ∨ β = 0
  alpha_le : |α| ≤ H
  beta_le : |β| ≤ H
  meas : ∀ Λ, 0 < Λ → 16 * H ^ 2 ≤ Λ → Measurable (Function.uncurry (k Λ))
  sol : ∀ Λ, 0 < Λ → 16 * H ^ 2 ≤ Λ → ∀ g, IsData g → ∃ u p, IsData u ∧ Continuous u ∧
    (∀ x, ap (k Λ) (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal (u x)) ∧ IsH10 univ u p ∧
    Eqn univ α β b (fun _ => Λ) g 0 u p

namespace IsFam

variable {k : ℝ → Plane → Plane → ℝ≥0∞} {Λ Λ' : ℝ}

theorem ae_unique (hk : IsFam α β H b k) (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ) {f u u' : Plane → ℝ}
    {p p' : Plane → Plane} (hf : MemLp f 2 volume) (hu : IsH10 univ u p) (hu' : IsH10 univ u' p')
    (h : Eqn univ α β b (fun _ => Λ) f 0 u p) (h' : Eqn univ α β b (fun _ => Λ) f 0 u' p')
    (hc : Continuous u) (hc' : Continuous u') : u = u' := by
  have := h.unique h' hu hu' hk.prod hk.alpha_le hk.beta_le hk.drift_meas hk.drift_le hΛ hH
    (by simpa using hf) MemLp.zero
  rw [Measure.restrict_univ] at this
  exact Continuous.ae_eq_iff_eq volume hc hc' |>.1 this

/-- The resolvent equation for data, in both orders. -/
private theorem resolvent_data (hk : IsFam α β H b k) (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ)
    (hΛ' : Λ ≤ Λ') {g : Plane → ℝ} (hg : IsData g) (x : Plane) :
    ap (k Λ) (fun y => ENNReal.ofReal (g y)) x =
      ap (k Λ') (fun y => ENNReal.ofReal (g y)) x + ENNReal.ofReal (Λ' - Λ) *
        ap (k Λ') (ap (k Λ) (fun y => ENNReal.ofReal (g y))) x ∧
    ap (k Λ) (fun y => ENNReal.ofReal (g y)) x =
      ap (k Λ') (fun y => ENNReal.ofReal (g y)) x + ENNReal.ofReal (Λ' - Λ) *
        ap (k Λ) (ap (k Λ') (fun y => ENNReal.ofReal (g y))) x := by
  have hL : 0 < Λ' := hΛ.trans_le hΛ'
  have hH' := hH.trans hΛ'
  have hb := hk.drift_meas
  have hb1 := hk.drift_le
  have cm : ∀ a : ℝ, Measurable (fun _ : Plane => a) := fun a => measurable_const
  have L : ∀ {f : Plane → ℝ}, MemLp f 2 volume → MemLp f 2 (volume.restrict univ) :=
    fun h => by simpa using h
  obtain ⟨u, p, hu, uc, ue, hu1, hu2⟩ := hk.sol Λ hΛ hH g hg
  obtain ⟨v, q, hv, vc, ve, hv1, hv2⟩ := hk.sol Λ' hL hH' g hg
  obtain ⟨w, r, hw, wc, we, hw1, hw2⟩ := hk.sol Λ' hL hH' u hu
  obtain ⟨z, s, hz, zc, ze, hz1, hz2⟩ := hk.sol Λ hΛ hH v hv
  have hd : 0 ≤ Λ' - Λ := sub_nonneg.2 hΛ'
  have key : ∀ {a c : Plane → ℝ}, IsData a → IsData c → ∀ x, ENNReal.ofReal (a x) +
      ENNReal.ofReal (Λ' - Λ) * ENNReal.ofReal (c x) = ENNReal.ofReal (a x + (Λ' - Λ) * c x) :=
    fun ha hc x => by
      rw [← ENNReal.ofReal_mul hd, ENNReal.ofReal_add (ha.nonneg x) (mul_nonneg hd (hc.nonneg x))]
  have bd : ∀ x : Plane, |Λ| ≤ |Λ| + |Λ'| ∧ |Λ'| ≤ |Λ| + |Λ'| := fun _ =>
    ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩
  have ue' : ap (k Λ) (fun y => ENNReal.ofReal (g y)) = fun y => ENNReal.ofReal (u y) :=
    funext ue
  have ve' : ap (k Λ') (fun y => ENNReal.ofReal (g y)) = fun y => ENNReal.ofReal (v y) :=
    funext ve
  rw [ue', ve', we, ze, key hv hw, key hv hz]
  constructor
  · have e1 := hu2.shift hu1.memLp hu1.gradMemLp (L hg.memLp) hb hb1 (cm Λ) (cm Λ')
      (fun x => (bd x).1) (fun x => (bd x).2)
    have e2 := hv2.comb hw2 (Λ' - Λ) hv1.memLp hv1.gradMemLp hw1.memLp hw1.gradMemLp
      (L hg.memLp) (L hu.memLp) hb hb1 (cm Λ') (fun _ => le_rfl)
    have := hk.ae_unique hL hH' (hg.memLp.add (hu.memLp.const_mul (Λ' - Λ))) hu1
      (hv1.add (hw1.const_smul _)) e1 e2 uc (vc.add (wc.const_smul (Λ' - Λ)))
    exact congrArg ENNReal.ofReal (congrFun this x)
  · have e1 := hv2.shift hv1.memLp hv1.gradMemLp (L hg.memLp) hb hb1 (cm Λ') (cm Λ)
      (fun x => (bd x).2) (fun x => (bd x).1)
    have e2 := (e1.comb hz2 (Λ' - Λ) hv1.memLp hv1.gradMemLp hz1.memLp hz1.gradMemLp
      ((L hg.memLp).add ((L hv.memLp).const_mul (Λ - Λ'))) (L hv.memLp) hb hb1 (cm Λ)
      (fun _ => le_rfl)).congr (f' := g) (.of_forall fun x => by simp only; ring)
    have := hk.ae_unique hΛ hH hg.memLp hu1
      (hv1.add (hz1.const_smul _)) hu2 e2 uc (vc.add (zc.const_smul (Λ' - Λ)))
    exact congrArg ENNReal.ofReal (congrFun this x)

/-- Truncation in the values and in space. -/
@[expose] noncomputable def trunc (g : Plane → ℝ≥0∞) (n : ℕ) (x : Plane) : ℝ≥0∞ :=
  (Metric.ball (0 : Plane) n).indicator (fun x => min (g x) n) x

theorem trunc_eq {g : Plane → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∃ g' : Plane → ℝ, IsData g' ∧ trunc g n = fun x => ENNReal.ofReal (g' x) := by
  have hm : Measurable (trunc g n) := (hg.min measurable_const).indicator measurableSet_ball
  have hle : ∀ x, trunc g n x ≤ n := fun x =>
    indicator_apply_le' (fun _ => min_le_right _ _) fun _ => zero_le
  have hf : ∀ x, trunc g n x ≠ ∞ := fun x =>
    ((hle x).trans_lt (ENNReal.natCast_lt_top n)).ne
  refine ⟨fun x => (trunc g n x).toReal, ⟨hm.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    ⟨n, fun x => ?_⟩, ?_⟩, funext fun x => (ENNReal.ofReal_toReal (hf x)).symm⟩
  · exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) (by simpa using hle x)
  · have : MemLp ((Metric.ball (0 : Plane) n).indicator fun _ => (n : ℝ)) 2 volume :=
      memLp_indicator_const 2 measurableSet_ball _ (.inr measure_ball_lt_top.ne)
    refine this.mono hm.ennreal_toReal.aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Plane) n
    · rw [indicator_of_mem hx, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) (by simpa using hle x)
    · simp [trunc, indicator_of_notMem hx]

theorem trunc_mono (g : Plane → ℝ≥0∞) (x : Plane) : Monotone fun n => trunc g n x := by
  intro n m hnm
  have h1 : (n : ℝ≥0∞) ≤ m := by exact_mod_cast hnm
  have h2 : Metric.ball (0 : Plane) n ⊆ Metric.ball (0 : Plane) m :=
    Metric.ball_subset_ball (Nat.cast_le.2 hnm)
  by_cases hx : x ∈ Metric.ball (0 : Plane) n
  · simp only [trunc, indicator_of_mem hx, indicator_of_mem (h2 hx)]
    exact min_le_min_left _ h1
  · simp only [trunc, indicator_of_notMem hx]
    exact zero_le

theorem tendsto_trunc (g : Plane → ℝ≥0∞) (x : Plane) :
    Tendsto (fun n => trunc g n x) atTop (𝓝 (g x)) := by
  have h1 : Tendsto (fun n : ℕ => min (g x) (n : ℝ≥0∞)) atTop (𝓝 (min (g x) ∞)) :=
    tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  rw [min_top_right] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with n hn
  have : x ∈ Metric.ball (0 : Plane) n := by
    rw [mem_ball_zero_iff]
    exact Nat.lt_of_ceil_lt hn
  simp [trunc, indicator_of_mem this]

theorem tendsto_ap {k : Plane → Plane → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {f : ℕ → Plane → ℝ≥0∞} {g : Plane → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (h1 : ∀ x, Monotone fun n => f n x) (h2 : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (x : Plane) : Tendsto (fun n => ap k (f n) x) atTop (𝓝 (ap k g x)) := by
  have h3 : ∀ y, g y = ⨆ n, f n y := fun y =>
    tendsto_nhds_unique (h2 y) (tendsto_atTop_iSup (h1 y))
  have h4 : ap k g x = ⨆ n, ap k (f n) x := by
    simp only [ap, h3, ENNReal.mul_iSup]
    exact lintegral_iSup (fun n => hk.of_uncurry_left.mul (hf n))
      fun n m hnm y => mul_le_mul_right (h1 y hnm) _
  rw [h4]
  exact tendsto_atTop_iSup fun n m hnm => ap_mono (fun y => h1 y hnm) x

/-- The resolvent equation at every point, in both orders. -/
theorem resolvent (hk : IsFam α β H b k) (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ)
    (hΛ' : Λ ≤ Λ') {g : Plane → ℝ≥0∞} (hg : Measurable g) (x : Plane) :
    ap (k Λ) g x = ap (k Λ') g x + ENNReal.ofReal (Λ' - Λ) * ap (k Λ') (ap (k Λ) g) x ∧
    ap (k Λ) g x = ap (k Λ') g x + ENNReal.ofReal (Λ' - Λ) * ap (k Λ) (ap (k Λ') g) x := by
  have m1 := hk.meas Λ hΛ hH
  have m2 := hk.meas Λ' (hΛ.trans_le hΛ') (hH.trans hΛ')
  have ht : ∀ n, Measurable (trunc g n) := fun n =>
    (hg.min measurable_const).indicator measurableSet_ball
  have t1 := fun x => tendsto_ap m1 ht (trunc_mono g) (tendsto_trunc g) x
  have t2 := fun x => tendsto_ap m2 ht (trunc_mono g) (tendsto_trunc g) x
  have mono : ∀ (k : Plane → Plane → ℝ≥0∞) x, Monotone fun n => ap k (trunc g n) x :=
    fun k x n m hnm => ap_mono (fun y => trunc_mono g y hnm) x
  have t3 := tendsto_ap m2 (fun n => measurable_ap m1 (ht n)) (mono (k Λ)) t1 x
  have t4 := tendsto_ap m1 (fun n => measurable_ap m2 (ht n)) (mono (k Λ')) t2 x
  have h : ∀ n, ap (k Λ) (trunc g n) x = ap (k Λ') (trunc g n) x + ENNReal.ofReal (Λ' - Λ) *
        ap (k Λ') (ap (k Λ) (trunc g n)) x ∧
      ap (k Λ) (trunc g n) x = ap (k Λ') (trunc g n) x + ENNReal.ofReal (Λ' - Λ) *
        ap (k Λ) (ap (k Λ') (trunc g n)) x := fun n => by
    obtain ⟨g', hg', e⟩ := trunc_eq hg n
    rw [e]
    exact hk.resolvent_data hΛ hH hΛ' hg' x
  have c : ∀ {s : ℕ → ℝ≥0∞} {a : ℝ≥0∞}, Tendsto s atTop (𝓝 a) →
      Tendsto (fun n => ENNReal.ofReal (Λ' - Λ) * s n) atTop (𝓝 (ENNReal.ofReal (Λ' - Λ) * a)) :=
    fun h => ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top)
  exact ⟨tendsto_nhds_unique (t1 x) (((t2 x).add (c t3)).congr fun n => (h n).1.symm),
    tendsto_nhds_unique (t1 x) (((t2 x).add (c t4)).congr fun n => (h n).2.symm)⟩

end IsFam

end PlanarDrift.KilledAux
