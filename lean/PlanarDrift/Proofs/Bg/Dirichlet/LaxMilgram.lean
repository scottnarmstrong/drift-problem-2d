-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Dirichlet.Space
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! The target `Bg.LaxMilgram` (`b.lax.milgram`, §8.3): the equation
`-∇·(𝐚∇u + u b₁) + b₂·∇u + m u = f + ∇·g` has exactly one solution in `H¹₀(U)` if the form is
coercive on test functions. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace DirichletAux

open Spaces

/-- The bilinear form of the equation, as a bounded form on a space `H` with projections `P₁` to
the function and `P₂` to the gradient. -/
private theorem exists_form {μ : Measure Plane} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (P₁ : H →L[ℝ] Lp ℝ 2 μ) (P₂ : H →L[ℝ] Lp Plane 2 μ)
    {ρ k m : Plane → ℝ} {b₁ b₂ : Plane → Plane} (hρ : MemLp ρ ∞ μ) (hk : MemLp k ∞ μ)
    (hm : MemLp m ∞ μ) (hb₁ : MemLp b₁ ∞ μ) (hb₂ : MemLp b₂ ∞ μ) :
    ∃ B : H →L[ℝ] H →L[ℝ] ℝ, ∀ x y,
      B x y = ∫ z, (⟪flux ρ k (P₂ x) z + P₁ x z • b₁ z, P₂ y z⟫ +
        (⟪b₂ z, P₂ x z⟫ + m z * P₁ x z) * P₁ y z) ∂μ := by
  let S : ℝ →L[ℝ] Plane →L[ℝ] Plane := ContinuousLinearMap.lsmul ℝ ℝ
  let I : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let A₁ : Lp Plane 2 μ →L[ℝ] Lp Plane 2 μ := S.holderL μ ∞ 2 2 (hρ.toLp ρ)
  let A₂ : Lp Plane 2 μ →L[ℝ] Lp Plane 2 μ :=
    (S.holderL μ ∞ 2 2 (hk.toLp k)).comp (rotL.compLpL 2 μ)
  let A₃ : Lp ℝ 2 μ →L[ℝ] Lp Plane 2 μ := S.flip.holderL μ ∞ 2 2 (hb₁.toLp b₁)
  let A₄ : Lp Plane 2 μ →L[ℝ] Lp ℝ 2 μ := I.holderL μ ∞ 2 2 (hb₂.toLp b₂)
  let A₅ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := M.holderL μ ∞ 2 2 (hm.toLp m)
  let F : H →L[ℝ] Lp Plane 2 μ := (A₁.comp P₂ - A₂.comp P₂) + A₃.comp P₁
  let G : H →L[ℝ] Lp ℝ 2 μ := A₄.comp P₂ + A₅.comp P₁
  have hA₁ : ∀ p : Lp Plane 2 μ, A₁ p =ᵐ[μ] fun z => ρ z • p z := by
    intro p
    filter_upwards [S.coeFn_holder (r := 2) (hρ.toLp ρ) p, hρ.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => S t (p z)) h2)
  have hA₂ : ∀ p : Lp Plane 2 μ, A₂ p =ᵐ[μ] fun z => k z • rot (p z) := by
    intro p
    filter_upwards [S.coeFn_holder (r := 2) (hk.toLp k) (rotL.compLp p), hk.coeFn_toLp,
      rotL.coeFn_compLp p] with z h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3, rotL_apply]
    rfl
  have hA₃ : ∀ u : Lp ℝ 2 μ, A₃ u =ᵐ[μ] fun z => u z • b₁ z := by
    intro u
    filter_upwards [S.flip.coeFn_holder (r := 2) (hb₁.toLp b₁) u, hb₁.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => S.flip t (u z)) h2)
  have hA₄ : ∀ p : Lp Plane 2 μ, A₄ p =ᵐ[μ] fun z => ⟪b₂ z, p z⟫ := by
    intro p
    filter_upwards [I.coeFn_holder (r := 2) (hb₂.toLp b₂) p, hb₂.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => I t (p z)) h2)
  have hA₅ : ∀ u : Lp ℝ 2 μ, A₅ u =ᵐ[μ] fun z => m z * u z := by
    intro u
    filter_upwards [M.coeFn_holder (r := 2) (hm.toLp m) u, hm.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => M t (u z)) h2)
  have hF : ∀ x, F x =ᵐ[μ] fun z => flux ρ k (P₂ x) z + P₁ x z • b₁ z := by
    intro x
    change ⇑(A₁ (P₂ x) - A₂ (P₂ x) + A₃ (P₁ x)) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (A₁ (P₂ x) - A₂ (P₂ x)) (A₃ (P₁ x)),
      Lp.coeFn_sub (A₁ (P₂ x)) (A₂ (P₂ x)), hA₁ (P₂ x), hA₂ (P₂ x), hA₃ (P₁ x)]
      with z h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, h5]
    rfl
  have hG : ∀ x, G x =ᵐ[μ] fun z => ⟪b₂ z, P₂ x z⟫ + m z * P₁ x z := by
    intro x
    change ⇑(A₄ (P₂ x) + A₅ (P₁ x)) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (A₄ (P₂ x)) (A₅ (P₁ x)), hA₄ (P₂ x), hA₅ (P₁ x)]
      with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  refine ⟨(innerSL ℝ).bilinearComp F P₂ + (innerSL ℝ).bilinearComp G P₁, fun x y => ?_⟩
  change ⟪F x, P₂ y⟫ + ⟪G x, P₁ y⟫ = _
  rw [L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hF x, hG x] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm (P₁ y z)]

/-- Lax-Milgram on a Hilbert space `H` which represents the pairs of `H¹₀(U)` through the
projections `P₁`, `P₂`. -/
private theorem solve {U : Set Plane} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P₁ : H →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (P₂ : H →L[ℝ] Lp Plane 2 (volume.restrict U)) (hP : ∀ x, IsH10 U (P₁ x) (P₂ x))
    (hrep : ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH10 U u p →
      ∃ x, P₁ x =ᵐ[volume.restrict U] u ∧ P₂ x =ᵐ[volume.restrict U] p)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2)
    (hlim : ∀ (x : H) (φ : ℕ → Plane → ℝ), (∀ n, IsTest U (φ n)) →
      Tendsto (fun n => eLpNorm (fun z => φ n z - P₁ x z) 2 (volume.restrict U)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun z => ∇ (φ n) z - P₂ x z) 2 (volume.restrict U)) atTop
        (𝓝 0) →
      ∃ xs : ℕ → H, (∀ n, P₁ (xs n) =ᵐ[volume.restrict U] φ n ∧
        P₂ (xs n) =ᵐ[volume.restrict U] ∇ (φ n)) ∧ Tendsto xs atTop (𝓝 x))
    {ρ k m : Plane → ℝ} {b₁ b₂ : Plane → Plane} {c : ℝ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : IsCoeff U ρ k) (hm : MemLp m ∞ (volume.restrict U))
    (hb₁ : MemLp b₁ ∞ (volume.restrict U)) (hb₂ : MemLp b₂ ∞ (volume.restrict U)) (hc0 : 0 < c)
    (hco : ∀ φ, IsTest U φ → c * ∫ x in U, ‖∇ φ x‖ ^ 2 ≤
      ∫ x in U, (ρ x * ‖∇ φ x‖ ^ 2 + φ x * ⟪b₁ x + b₂ x, ∇ φ x⟫ + m x * φ x ^ 2))
    {f : Plane → ℝ} {g : Plane → Plane} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    ∃ u p, IsH10 U u p ∧
      (∀ w r, IsH10 U w r → ∫ x in U, (⟪flux ρ k p x + u x • b₁ x, r x⟫ +
        (⟪b₂ x, p x⟫ + m x * u x) * w x) = ∫ x in U, (f x * w x - ⟪g x, r x⟫)) ∧
      ∀ u' p', IsH10 U u' p' →
        (∀ φ, IsTest U φ → ∫ x in U, (⟪flux ρ k p' x + u' x • b₁ x, ∇ φ x⟫ +
          (⟪b₂ x, p' x⟫ + m x * u' x) * φ x) = ∫ x in U, (f x * φ x - ⟪g x, ∇ φ x⟫)) →
        u' =ᵐ[volume.restrict U] u ∧ p' =ᵐ[volume.restrict U] p := by
  obtain ⟨B, hB⟩ := exists_form P₁ P₂ (memLp_rho hc) (memLp_k hc) hm hb₁ hb₂
  have hBl : ∀ (x y : H) (u : Plane → ℝ) (p : Plane → Plane),
      P₁ x =ᵐ[volume.restrict U] u → P₂ x =ᵐ[volume.restrict U] p →
      B x y = ∫ z in U, (⟪flux ρ k p z + u z • b₁ z, P₂ y z⟫ +
        (⟪b₂ z, p z⟫ + m z * u z) * P₁ y z) := by
    intro x y u p e1 e2
    refine (hB x y).trans (integral_congr_ae ?_)
    filter_upwards [e1, e2] with z h1 h2
    simp only [flux, h1, h2]
  have hBr : ∀ (x y : H) (w : Plane → ℝ) (r : Plane → Plane),
      P₁ y =ᵐ[volume.restrict U] w → P₂ y =ᵐ[volume.restrict U] r →
      B x y = ∫ z in U, (⟪flux ρ k (P₂ x) z + P₁ x z • b₁ z, r z⟫ +
        (⟪b₂ z, P₂ x z⟫ + m z * P₁ x z) * w z) := by
    intro x y w r e1 e2
    refine (hB x y).trans (integral_congr_ae ?_)
    filter_upwards [e1, e2] with z h1 h2
    simp only [h1, h2]
  -- coercivity on `H¹₀`, by density
  have hgrad : ∀ x : H, c * ‖P₂ x‖ ^ 2 ≤ B x x := by
    intro x
    obtain ⟨φ, hφ, h1, h2⟩ := (hP x).approx
    obtain ⟨xs, hxs, T⟩ := hlim x φ hφ h1 h2
    refine le_of_tendsto_of_tendsto'
      ((((P₂.continuous.tendsto x).comp T).norm.pow 2).const_mul c)
      ((B.continuous₂.tendsto (x, x)).comp (T.prodMk_nhds T)) fun n => ?_
    change c * ‖P₂ (xs n)‖ ^ 2 ≤ B (xs n) (xs n)
    have en : ‖P₂ (xs n)‖ ^ 2 = ∫ z in U, ‖∇ (φ n) z‖ ^ 2 := by
      have h := norm_toLp_sq (Lp.memLp (P₂ (xs n)))
      rw [Lp.toLp_coeFn] at h
      refine h.trans (integral_congr_ae ?_)
      filter_upwards [(hxs n).2] with z hz
      rw [hz]
    rw [en, hBl _ _ _ _ (hxs n).1 (hxs n).2]
    refine (hco _ (hφ n)).trans_eq (integral_congr_ae ?_)
    filter_upwards [(hxs n).1, (hxs n).2] with z h3 h4
    simp only [h3, h4, inner_add_left, inner_flux_self, real_inner_smul_left]
    ring
  -- the Poincaré inequality
  obtain ⟨C, hC, hPo⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hUl⟩ := exists_subset_openSquare hb
  have co : IsCoercive B := by
    refine ⟨c / (C * l ^ 2 + 1), div_pos hc0 (by positivity), fun x => ?_⟩
    have hp := IsH10.poincare_of_subset (C := C) hU hUl
      (fun v q h => (hPo 0 l hl v q).1 _ (isOpen_openSquare 0 l) Subset.rfl h) (hP x)
    have e1 : ‖P₁ x‖ ^ 2 = ∫ z in U, P₁ x z ^ 2 := by
      have h := norm_toLp_sq (Lp.memLp (P₁ x))
      rw [Lp.toLp_coeFn] at h
      simpa using h
    have e2 : ‖P₂ x‖ ^ 2 = ∫ z in U, ‖P₂ x z‖ ^ 2 := by
      have h := norm_toLp_sq (Lp.memLp (P₂ x))
      rwa [Lp.toLp_coeFn] at h
    rw [← e1, ← e2] at hp
    have hn : ‖x‖ ^ 2 ≤ (C * l ^ 2 + 1) * ‖P₂ x‖ ^ 2 := by
      rw [hnorm]
      linarith
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc c * ‖x‖ ^ 2 ≤ c * ((C * l ^ 2 + 1) * ‖P₂ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hn hc0.le
      _ = c * ‖P₂ x‖ ^ 2 * (C * l ^ 2 + 1) := by ring
      _ ≤ B x x * (C * l ^ 2 + 1) := mul_le_mul_of_nonneg_right (hgrad x) (by positivity)
  -- the right side
  let T : H →L[ℝ] ℝ := (innerSL ℝ (hf.toLp f)).comp P₁ - (innerSL ℝ (hg.toLp g)).comp P₂
  have hT : ∀ (y : H) (w : Plane → ℝ) (r : Plane → Plane), MemLp w 2 (volume.restrict U) →
      MemLp r 2 (volume.restrict U) → P₁ y =ᵐ[volume.restrict U] w →
      P₂ y =ᵐ[volume.restrict U] r → T y = ∫ z in U, (f z * w z - ⟪g z, r z⟫) := by
    intro y w r hw hr e1 e2
    change ⟪hf.toLp f, P₁ y⟫ - ⟪hg.toLp g, P₂ y⟫ = _
    have a : Integrable (fun z => f z * w z) (volume.restrict U) := hf.integrable_mul hw
    rw [integral_sub a (integrable_inner hg hr), L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, e1] with z h1 h2
      simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, e2] with z h1 h2
      simp only [h1, h2]
  set v := co.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm T) with hv
  have hsol : ∀ y, B v y = T y := fun y => by
    rw [← co.continuousLinearEquivOfBilin_apply, hv, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  refine ⟨P₁ v, P₂ v, hP v, fun w r h => ?_, ?_⟩
  · obtain ⟨y, e1, e2⟩ := hrep w r h
    rw [← hBr v y w r e1 e2, ← hT y w r h.memLp h.gradMemLp e1 e2]
    exact hsol y
  · intro u' p' h' heq
    have hF : MemLp (fun z => flux ρ k p' z + u' z • b₁ z) 2 (volume.restrict U) :=
      (hc.memLp_flux h'.gradMemLp).add (h'.memLp.smul (r := 2) hb₁)
    have hh : MemLp (fun z => ⟪b₂ z, p' z⟫ + m z * u' z) 2 (volume.restrict U) :=
      ((innerSL ℝ).memLp_of_bilin 2 hb₂ h'.gradMemLp).add (hm.smul (r := 2) h'.memLp)
    obtain ⟨x', x1, x2⟩ := hrep u' p' h'
    have hsol' : ∀ y, B x' y = T y := by
      intro y
      have hy := hP y
      rw [hBl x' y u' p' x1 x2, hT y _ _ hy.memLp hy.gradMemLp .rfl .rfl]
      exact eq_of_isTest hF hg hh hf heq hy
    have e : x' = v := by
      have h0 : B (x' - v) (x' - v) = 0 := by
        have : B (x' - v) = B x' - B v := map_sub B x' v
        rw [this, sub_apply, hsol', hsol, sub_self]
      obtain ⟨a, ha, hco'⟩ := co
      have h1 := hco' (x' - v)
      rw [h0, mul_assoc] at h1
      have h2 : ‖x' - v‖ * ‖x' - v‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 ha
      have h3 : ‖x' - v‖ = 0 := mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _))
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    rw [e] at x1 x2
    exact ⟨x1.symm, x2.symm⟩

end DirichletAux

open DirichletAux

/-- `b.lax.milgram`: existence and uniqueness in `H¹₀(U)` for a coercive form. -/
theorem Bg.LaxMilgram.proof : Bg.LaxMilgram.Stmt := by
  intro U ρ k m b₁ b₂ c hU hb hc hm hb₁ hb₂ hc0 hco f g hf hg
  refine solve (H10Space.fst U) (H10Space.snd U) H10Space.isH10
    (fun u p h => ⟨H10Space.mk h, H10Space.coeFn_fst_mk h, H10Space.coeFn_snd_mk h⟩)
    H10Space.norm_sq (fun x φ hφ h1 h2 => ?_) hU hb hc hm hb₁ hb₂ hc0 hco hf hg
  have hn : ∀ n, IsH10 U (φ n) (∇ (φ n)) := fun n => (hφ n).isH10
  have T := H10Space.tendsto_mk hn (H10Space.isH10 x) h1 h2
  rw [H10Space.mk_isH10] at T
  exact ⟨fun n => H10Space.mk (hn n),
    fun n => ⟨H10Space.coeFn_fst_mk (hn n), H10Space.coeFn_snd_mk (hn n)⟩, T⟩

end PlanarDrift
