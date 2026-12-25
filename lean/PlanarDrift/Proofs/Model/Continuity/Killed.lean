module

public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Model.Continuity.Apriori
import PlanarDrift.Proofs.Model.Continuity.Joint
import PlanarDrift.Proofs.Model.Continuity.Modulus
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.SetupSpace
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import PlanarDrift.Proofs.Bg.Spaces.Local
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Target `Killed.Continuous` (`u.model.cont` in open sets, §1.8): the solutions of `(θ+𝓛)u = f`
and `(θ+𝓛*)u = f` in `H¹₀(U)` are continuous in the drift with values in `H¹(U)`, and continuous in
the drift and the point of `U` together.

The difference `v = uₙ - u` solves the equation for `bₙ` with the right side
`-β (bₙ - b)·∇u + ∇·(α u (bₙ - b))`, which tends to zero in `L²(U)` by dominated convergence, and
`exists_apriori` bounds `v` in `H¹(U)`. This does not need a cutoff if `U` is not bounded. The
values converge because of the common modulus of continuity. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ModelCont

variable {U : Set Plane} {α β θ : ℝ}

/-- Convergence in `H¹(U)`. -/
private theorem tendsto_h1 {M : ℝ}
    (hM : ∀ (b : Plane → Plane) (f : Plane → ℝ) (G : Plane → Plane) (v : Plane → ℝ)
        (q : Plane → Plane), (α = 0 → G = 0) → Measurable b →
        (∀ x, ‖b x‖ ≤ 1) → MemLp f 2 (volume.restrict U) → MemLp G 2 (volume.restrict U) →
        IsH10 U v q → LinEq U α β θ b f G v q →
        (∫ x in U, v x ^ 2) + ∫ x in U, ‖q x‖ ^ 2 ≤
          M * ((∫ x in U, f x ^ 2) + ∫ x in U, ‖G x‖ ^ 2))
    {bs : ℕ → Plane → Plane} {b : Plane → Plane} (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hlim : ∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) {f : Plane → ℝ}
    {us : ℕ → Plane → ℝ} {ps : ℕ → Plane → Plane}
    {u : Plane → ℝ} {p : Plane → Plane} (hus : ∀ n, IsH10 U (us n) (ps n)) (hu : IsH10 U u p)
    (h1 : ∀ n, LinEq U α β θ (bs n) f 0 (us n) (ps n)) (h2 : LinEq U α β θ b f 0 u p) :
    Tendsto (fun n => eLpNorm (fun x => us n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ps n x - p x) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have hd2 (n : ℕ) (x : Plane) : ‖bs n x - b x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [(hbs n).2 x, hb1 x])
  have hdm (n : ℕ) : Measurable fun x => bs n x - b x := (hbs n).1.sub hb
  set g : ℕ → Plane → ℝ := fun n x => -(β * ⟪bs n x - b x, p x⟫) with hg
  set G : ℕ → Plane → Plane := fun n x => (α * u x) • (bs n x - b x) with hG
  have hpm := hu.gradMemLp.aestronglyMeasurable
  have hum := hu.memLp.aestronglyMeasurable
  have g1 (n : ℕ) (x : Plane) : ‖g n x‖ ≤ 2 * |β| * ‖p x‖ := by
    rw [hg, norm_neg, norm_mul, Real.norm_eq_abs]
    calc _ ≤ |β| * (‖bs n x - b x‖ * ‖p x‖) := by gcongr; exact norm_inner_le_norm _ _
      _ ≤ |β| * (2 * ‖p x‖) := by gcongr; exact hd2 n x
      _ = _ := by ring
  have G1 (n : ℕ) (x : Plane) : ‖G n x‖ ≤ 2 * |α| * ‖u x‖ := by
    rw [hG, norm_smul, norm_mul, Real.norm_eq_abs α]
    calc _ ≤ |α| * ‖u x‖ * 2 := by gcongr; exact hd2 n x
      _ = _ := by ring
  have g2 (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict U) :=
    (((hdm n).aestronglyMeasurable.inner hpm).const_mul β).neg
  have G2 (n : ℕ) : AEStronglyMeasurable (G n) (volume.restrict U) :=
    (hum.const_mul α).smul (hdm n).aestronglyMeasurable
  have g3 (n : ℕ) : MemLp (g n) 2 (volume.restrict U) :=
    hu.gradMemLp.of_le_mul (g2 n) (.of_forall (g1 n))
  have G3 (n : ℕ) : MemLp (G n) 2 (volume.restrict U) :=
    hu.memLp.of_le_mul (G2 n) (.of_forall (G1 n))
  have hlim' : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => bs n x - b x) atTop (𝓝 0) :=
    ae_restrict_of_ae (hlim.mono fun x hx => by simpa using hx.sub_const (b x))
  have g4 : Tendsto (fun n => ∫ x in U, g n x ^ 2) atTop (𝓝 0) := by
    have h3 := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := fun n x => g n x ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => (2 * |β|) ^ 2 * ‖p x‖ ^ 2) (fun n => (g2 n).pow 2)
      ((integrable_norm_sq hu.gradMemLp).const_mul _) (fun n => .of_forall fun x => by
        rw [norm_pow, ← mul_pow]; gcongr; exact g1 n x) (hlim'.mono fun x hx => by
        have h4 := (((hx.inner (tendsto_const_nhds (x := p x))).const_mul β).neg).pow 2
        rwa [inner_zero_left, mul_zero, neg_zero, zero_pow two_ne_zero] at h4)
    simpa using h3
  have G4 : Tendsto (fun n => ∫ x in U, ‖G n x‖ ^ 2) atTop (𝓝 0) := by
    have h3 := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := fun n x => ‖G n x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => (2 * |α|) ^ 2 * ‖u x‖ ^ 2) (fun n => (G2 n).norm.pow 2)
      (hu.memLp.norm.integrable_sq.const_mul _) (fun n => .of_forall fun x => by
        rw [norm_pow, norm_norm, ← mul_pow]; gcongr; exact G1 n x) (hlim'.mono fun x hx => by
        have h4 := ((hx.const_smul (α * u x)).norm).pow 2
        rwa [smul_zero, norm_zero, zero_pow two_ne_zero] at h4)
    simpa using h3
  have hsub (n : ℕ) : IsH10 U (fun x => us n x - u x) (fun x => ps n x - p x) := (hus n).sub hu
  have key (n : ℕ) := hM (bs n) (g n) (G n) _ _ (fun h => by funext x; simp [hG, h]) (hbs n).1
    (hbs n).2 (g3 n) (G3 n) (hsub n) (LinEq.diff (hbs n).1 (hbs n).2 hb hb1 (hus n).toIsH1
      hu.toIsH1 (h1 n) h2)
  have hz : Tendsto (fun n => M * ((∫ x in U, g n x ^ 2) + ∫ x in U, ‖G n x‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (g4.add G4).const_mul M
  have p1 (n : ℕ) : 0 ≤ ∫ x in U, (us n x - u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have p2 (n : ℕ) : 0 ≤ ∫ x in U, ‖ps n x - p x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  constructor
  · rw [tendsto_eLpNorm_iff fun n => (hsub n).memLp]
    simp only [Real.norm_eq_abs, sq_abs]
    exact squeeze_zero p1 (fun n => by linarith [key n, p2 n]) hz
  · rw [tendsto_eLpNorm_iff fun n => (hsub n).gradMemLp]
    exact squeeze_zero p2 (fun n => by linarith [key n, p1 n]) hz

/-- Both parts of `Killed.Continuous`, for either operator. -/
private theorem continuous_of_apriori (hU : IsOpen U) {M : ℝ}
    (hM : ∀ (b : Plane → Plane) (f : Plane → ℝ) (G : Plane → Plane) (v : Plane → ℝ)
        (q : Plane → Plane), (α = 0 → G = 0) → Measurable b →
        (∀ x, ‖b x‖ ≤ 1) → MemLp f 2 (volume.restrict U) → MemLp G 2 (volume.restrict U) →
        IsH10 U v q → LinEq U α β θ b f G v q →
        (∫ x in U, v x ^ 2) + ∫ x in U, ‖q x‖ ^ 2 ≤
          M * ((∫ x in U, f x ^ 2) + ∫ x in U, ‖G x‖ ^ 2))
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) {sol : (Plane → Plane) → Plane → ℝ}
    (hsol : ∀ b, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ContinuousOn (sol b) U ∧
      ∃ p, IsH10 U (sol b) p ∧ LinEq U α β θ b f 0 (sol b) p) :
    ContinuousOn (fun q : Drift × Plane => sol q.1 q.2) (univ ×ˢ U) ∧
      ∀ (bs : ℕ → Drift) (b : Drift), Tendsto bs atTop (𝓝 b) →
        ∀ (ps : ℕ → Plane → Plane) (p : Plane → Plane), (∀ n, IsH10 U (sol (bs n)) (ps n)) →
        IsH10 U (sol b) p →
        Tendsto (fun n => eLpNorm (fun x => sol (bs n) x - sol b x) 2 (volume.restrict U) +
          eLpNorm (fun x => ps n x - p x) 2 (volume.restrict U)) atTop (𝓝 0) := by
  choose hc P hP1 hP2 using fun b : Drift => hsol b b.measurable_coe b.norm_value_le
  refine ⟨?_, fun bs b hb ps p hps hp => ?_⟩
  swap
  · refine tendsto_of_ae_seq hb fun k _ hk => ?_
    have hgr {q q' : Plane → Plane} {b : Drift} (h1 : IsH10 U (sol b) q) (h2 : IsH10 U (sol b) q')
        (h3 : LinEq U α β θ b f 0 (sol b) q) : LinEq U α β θ b f 0 (sol b) q' := fun φ hφ => by
      rw [← h3 φ hφ]
      refine integral_congr_ae ((IsH1.grad_unique hU h1.toIsH1 h2.toIsH1).mono fun x hx => ?_)
      simp only [hx]
    have h1 := tendsto_h1 hM (fun n => ⟨(bs (k n)).measurable_coe, (bs (k n)).norm_value_le⟩)
      b.measurable_coe b.norm_value_le hk (fun n => hps (k n)) hp
      (fun n => hgr (hP1 _) (hps _) (hP2 _)) (hgr (hP1 b) hp (hP2 b))
    simpa using h1.1.add h1.2
  -- the common modulus of continuity
  set F := ∫ x in U, f x ^ 2 with hF
  have hF0 : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hsolb (b : Drift) : ∫ x in U, sol b x ^ 2 ≤ M * F := by
    have h1 := hM b f 0 _ _ (fun _ => rfl) b.measurable_coe b.norm_value_le hf MemLp.zero (hP1 b)
      (hP2 b)
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, add_zero] at h1
    have h2 : 0 ≤ ∫ x in U, ‖P b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  set S := max |α| |β| with hS
  set N₀ := max √(M * F) √(2 * F + 2 * θ ^ 2 * (M * F)) with hN
  have hmod (x : Plane) (hx : x ∈ U) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (b : Drift) (y : Plane),
      dist y x < δ → dist (sol b y) (sol b x) < ε := by
    obtain ⟨δ, hδ, H⟩ := exists_modulus hU hx S N₀ hε
    refine ⟨δ, hδ, fun b y hy => ?_⟩
    have hu := (hP1 b).memLp
    have hp := (hP1 b).gradMemLp
    have hr : MemLp (fun z => f z - θ * sol b z) 2 (volume.restrict U) := hf.sub (hu.const_mul θ)
    have hnorm (γ : ℝ) (hγ : |γ| ≤ S) (z : Plane) : ‖γ • b z‖ ≤ S := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (b.norm_value_le z)).trans hγ
    refine H (fun z => α • b z) (fun z => β • b z) (P b) (sol b) (fun z => f z - θ * sol b z)
      (b.measurable_coe.const_smul α).aestronglyMeasurable
      (b.measurable_coe.const_smul β).aestronglyMeasurable
      (.of_forall fun z => ⟨hnorm α (le_max_left _ _) z, hnorm β (le_max_right _ _) z⟩)
      (KilledB.isH1Loc_of_isH1 (hP1 b).toIsH1) (hc b)
      (fun z l hz => hr.mono_measure (Measure.restrict_mono (subset_closure.trans hz) le_rfl))
      (fun φ hφ => ?_) (fun l _ hl => ⟨?_, ?_⟩) y hy
    · have h1 := hP2 b φ hφ
      have i1 : Integrable (fun z => ⟪P b z + (α * sol b z) • b z, ∇ φ z⟫ +
          (β * ⟪b z, P b z⟫ + θ * sol b z) * φ z) (volume.restrict U) :=
        (DirichletAux.integrable_inner (memLp_flux' b.measurable_coe b.norm_value_le hu hp α)
          (hφ.memLp_gradient 2 _)).add (((KilledB.memLp_drift b.measurable_coe b.norm_value_le hp
            β).add (hu.const_mul θ)).integrable_mul (hφ.memLp 2 _))
      have i2 : Integrable (fun z => θ * sol b z * φ z) (volume.restrict U) :=
        (hu.const_mul θ).integrable_mul (hφ.memLp 2 _)
      have i3 : Integrable (fun z => f z * φ z) (volume.restrict U) :=
        hf.integrable_mul (hφ.memLp 2 _)
      simp only [Pi.zero_apply, inner_zero_left, sub_zero] at h1
      simp only [sub_mul]
      rw [integral_sub i3 i2, ← h1, ← integral_sub i1 i2]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [smul_smul, real_inner_smul_left, mul_comm (sol b z)]
      ring
    · refine (Real.sqrt_le_sqrt ?_).trans (le_max_left _ _)
      exact (setIntegral_mono_set hu.integrable_sq (.of_forall fun _ => sq_nonneg _)
        (subset_closure.trans hl).eventuallyLE).trans (hsolb b)
    · refine (Real.sqrt_le_sqrt ?_).trans (le_max_right _ _)
      refine (setIntegral_mono_set hr.integrable_sq (.of_forall fun _ => sq_nonneg _)
        (subset_closure.trans hl).eventuallyLE).trans ?_
      have h1 : ∫ z in U, (f z - θ * sol b z) ^ 2 ≤
          ∫ z in U, (2 * f z ^ 2 + 2 * θ ^ 2 * sol b z ^ 2) :=
        integral_mono hr.integrable_sq ((hf.integrable_sq.const_mul 2).add
          (hu.integrable_sq.const_mul _)) fun z => by
            beta_reduce; nlinarith [sq_nonneg (f z + θ * sol b z)]
      rw [integral_add (hf.integrable_sq.const_mul 2) (hu.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hsolb b) (by positivity : 0 ≤ 2 * θ ^ 2)
      linarith
  refine continuousOn_joint (F := fun (b : Drift) x => sol b x) (fun x hx => ?_) hmod
  refine Drift.continuous_of_ae fun bs b hb => ?_
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_weak hU hx
    (d := fun n y => sol (bs n) y - sol b y) (fun n => (hc _).sub (hc _)) (fun φ hφ => ?_)
    fun ε hε => ?_)
  · have h1 := (tendsto_h1 hM (fun n => ⟨(bs n).measurable_coe, (bs n).norm_value_le⟩)
      b.measurable_coe b.norm_value_le hb (fun n => hP1 (bs n)) (hP1 b) (fun n => hP2 _)
      (hP2 b)).1
    have h2 := Spaces.tendsto_integral_mul (f := fun n y => sol (bs n) y - sol b y) (f₀ := 0)
      (fun n => (hP1 (bs n)).memLp.sub (hP1 b).memLp) MemLp.zero
      (hφ.memLp 2 (volume.restrict U)) (by simpa using h1)
    simpa using h2
  · obtain ⟨δ, hδ, h1⟩ := hmod x hx _ (half_pos hε)
    refine ⟨δ, hδ, fun n y hy => ?_⟩
    have h2 := h1 (bs n) y hy
    have h3 := h1 b y hy
    rw [Real.dist_eq] at h2 h3
    calc _ = |(sol (bs n) y - sol (bs n) x) - (sol b y - sol b x)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ ε := by linarith

end ModelCont

open ModelCont

theorem Killed.Continuous.proof_of (hS : Killed.Solves.Stmt) (hA : Killed.Adjoint.Stmt)
    (hK : Killed.Kernel.Stmt) (hR : Resolvent.Kernel.Stmt) : Killed.Continuous.Stmt := by
  intro U η θ hU hθ f hf sol hsol
  obtain ⟨M, -, hM⟩ := exists_apriori hS hK hR hU η hθ
  rcases hsol with rfl | rfl
  · refine continuous_of_apriori (α := 0) (β := η) (θ := θ)
      (sol := fun b => killedSol U η b θ f) hU
      (fun b f G v q h => hM 0 η b f G v q (Or.inl ⟨rfl, rfl, h rfl⟩)) hf fun b hb hb1 => ?_
    obtain ⟨-, -, h1, p, h2, h3, -⟩ := hS U η θ b hU hθ hb hb1 f hf
    exact ⟨h1, p, h2, linEq_drift h3⟩
  · refine continuous_of_apriori (α := η) (β := 0) (θ := θ)
      (sol := fun b => killedAdjoint U η b θ f) hU
      (fun b f G v q _ => hM η 0 b f G v q (Or.inr ⟨rfl, rfl⟩)) hf fun b hb hb1 => ?_
    obtain ⟨-, -, h1, p, h2, h3, -⟩ := hA U η θ b hU hθ hb hb1 f hf
    exact ⟨h1, p, h2, linEq_adjoint h3⟩

end PlanarDrift
