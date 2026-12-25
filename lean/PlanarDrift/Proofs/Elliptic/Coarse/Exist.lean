module

public import PlanarDrift.Proofs.Elliptic.Coarse.Form
public import PlanarDrift.Proofs.Bg.Dirichlet.Space

/-! Existence of the minimizers of (3.9), node `u.CG.min` (§3.3), and the target
`CG.Minimizers`: the projection in `L² × L²` onto the image of the directions under
`(F, G) ↦ (ρ^{1/2} F, ρ^{-1/2} (G + kJF))`. The image is closed, since the map has a bounded
inverse and the gradients of `H¹₀(V)` are closed by Poincaré's inequality. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l : ℝ}

/-- A limit in `L²` of gradients of functions in `H¹₀` of a square is such a gradient. -/
theorem exists_isH10_of_tendsto (hl : 0 < l) {v : ℕ → Plane → ℝ} {G : ℕ → Plane → Plane}
    {F : Plane → Plane} (hv : ∀ n, IsH10 (openSquare z l) (v n) (G n))
    (hF : MemLp F 2 (volume.restrict (openSquare z l)))
    (h : Tendsto (fun n => eLpNorm (fun x => G n x - F x) 2 (volume.restrict (openSquare z l)))
      atTop (𝓝 0)) : ∃ u, IsH10 (openSquare z l) u F := by
  obtain ⟨C, hC, H⟩ := Bg.Poincare.proof
  have hle : ∀ n m, ‖(hv n).memLp.toLp (v n) - (hv m).memLp.toLp (v m)‖ ≤
      √(C * l ^ 2) * ‖(hv n).gradMemLp.toLp (G n) - (hv m).gradMemLp.toLp (G m)‖ := fun n m => by
    have h1 := (H z l hl _ _).1 _ (Spaces.isOpen_openSquare z l) subset_rfl ((hv n).sub (hv m))
    have h2 : ∫ x in openSquare z l, (v n - v m) x ^ 2 =
        ‖(hv n).memLp.toLp (v n) - (hv m).memLp.toLp (v m)‖ ^ 2 := by
      rw [← MemLp.toLp_sub, norm_toLp_sq]
      simp only [Real.norm_eq_abs, sq_abs]
    have h3 : ∫ x in openSquare z l, ‖(G n - G m) x‖ ^ 2 =
        ‖(hv n).gradMemLp.toLp (G n) - (hv m).gradMemLp.toLp (G m)‖ ^ 2 := by
      rw [← MemLp.toLp_sub, norm_toLp_sq]
    rw [h2, h3] at h1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hGc : CauchySeq fun n => (hv n).gradMemLp.toLp (G n) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G (fun n => (hv n).gradMemLp) F hF).2 h).cauchySeq
  have hwc : CauchySeq fun n => (hv n).memLp.toLp (v n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hGc ⊢
    have h4 := hGc.const_mul (√(C * l ^ 2))
    rw [mul_zero] at h4
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h4
    rw [dist_eq_norm, dist_eq_norm]
    exact hle q.1 q.2
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hwc
  refine ⟨u, IsH10.of_tendsto hv (Lp.memLp u) hF ?_ h⟩
  have hu' : Tendsto (fun n => (hv n).memLp.toLp (v n)) atTop
      (𝓝 ((Lp.memLp u).toLp u)) := by rwa [Lp.toLp_coeFn]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v (fun n => (hv n).memLp) u (Lp.memLp u)).1 hu'

theorem isOrth_of_tendsto {G : ℕ → Plane → Plane} {F : Plane → Plane}
    (hG : ∀ n, IsOrthGradients V (G n)) (hF : MemLp F 2 (volume.restrict V))
    (h : Tendsto (fun n => eLpNorm (fun x => G n x - F x) 2 (volume.restrict V)) atTop (𝓝 0)) :
    IsOrthGradients V F := by
  refine ⟨hF, fun v q hv => ?_⟩
  have h1 := DirichletAux.tendsto_integral_inner (fun n => (hG n).1) hF hv.gradMemLp h
  have h2 : ∀ n, ∫ x in V, ⟪q x, G n x⟫ = 0 := fun n => by
    simp only [real_inner_comm]
    exact (hG n).2 v q hv
  simp only [h2] at h1
  simp only [real_inner_comm (q _)]
  exact (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- The map onto the Hilbert space in which the form (3.9) is the square of the norm. -/
noncomputable def emb (ρ k : Plane → ℝ) (X : Pair) : Pair :=
  (fun x => √(ρ x) • X.1 x, fun x => (√(ρ x))⁻¹ • (X.2 x + k x • rot (X.1 x)))

lemma aesm_sqrt (hc : IsCoeff V ρ k) :
    AEStronglyMeasurable (fun x => √(ρ x)) (volume.restrict V) :=
  Real.continuous_sqrt.comp_aestronglyMeasurable hc.aestronglyMeasurable_rho

lemma aesm_sqrt_inv (hc : IsCoeff V ρ k) :
    AEStronglyMeasurable (fun x => (√(ρ x))⁻¹) (volume.restrict V) :=
  (aesm_sqrt hc).aemeasurable.inv.aestronglyMeasurable

/-- One bound for all coefficients. -/
lemma exists_bound (hc : IsCoeff V ρ k) : ∃ M : ℝ, 0 < M ∧ ∀ᵐ x ∂volume.restrict V,
    0 < √(ρ x) ∧ |√(ρ x)| ≤ M ∧ |(√(ρ x))⁻¹| ≤ M ∧ |k x| ≤ M := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  refine ⟨max M (√M), lt_max_of_lt_left hM, hb.mono fun x hx => ?_⟩
  have h0 : 0 < ρ x := (inv_pos.2 hM).trans_le hx.1
  have h1 := Real.sqrt_pos.2 h0
  refine ⟨h1, ?_, ?_, hx.2.2.trans (le_max_left _ _)⟩
  · rw [abs_of_pos h1]
    exact (Real.sqrt_le_sqrt hx.2.1).trans (le_max_right _ _)
  · rw [abs_of_pos (inv_pos.2 h1), ← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt (inv_le_of_inv_le₀ hM hx.1)).trans (le_max_right _ _)

lemma mem_emb (hc : IsCoeff V ρ k) {X : Pair} (hX : Mem V X) : Mem V (emb ρ k X) := by
  obtain ⟨M, -, hb⟩ := exists_bound hc
  exact ⟨memLp_mul_of_bound (aesm_sqrt hc) (hb.mono fun x hx => hx.2.1) hX.1,
    memLp_mul_of_bound (aesm_sqrt_inv hc) (hb.mono fun x hx => hx.2.2.1) (memLp_curl hc hX)⟩

lemma inner_emb (hc : IsCoeff V ρ k) (X Y : Pair) : ∀ᵐ x ∂volume.restrict V,
    ⟪(emb ρ k X).1 x, (emb ρ k Y).1 x⟫ + ⟪(emb ρ k X).2 x, (emb ρ k Y).2 x⟫ =
      den ρ k X Y x := by
  filter_upwards [ae_pos hc] with x hx
  have h1 : √(ρ x) * √(ρ x) = ρ x := Real.mul_self_sqrt hx.le
  have h2 : (√(ρ x))⁻¹ * (√(ρ x))⁻¹ = (ρ x)⁻¹ := by rw [← mul_inv, h1]
  simp only [emb, den, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← mul_assoc, h1, h2]

/-- The Hilbert space `L²(V) × L²(V)`. -/
abbrev Hil (V : Set Plane) : Type :=
  WithLp 2 (Lp Plane 2 (volume.restrict V) × Lp Plane 2 (volume.restrict V))

/-- The image of the directions. -/
noncomputable def dirSpace (V : Set Plane) (ρ k : Plane → ℝ) : Submodule ℝ (Hil V) where
  carrier := {y | ∃ X, Dir V X ∧ y.fst =ᵐ[volume.restrict V] (emb ρ k X).1 ∧
    y.snd =ᵐ[volume.restrict V] (emb ρ k X).2}
  add_mem' := by
    rintro y y' ⟨X, hX, h1, h2⟩ ⟨X', hX', h1', h2'⟩
    refine ⟨X + X', hX.add hX', ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add y.fst y'.fst, h1, h1'] with x e a b
      rw [WithLp.add_fst, e, Pi.add_apply, a, b]
      simp only [emb, Prod.fst_add, Pi.add_apply, smul_add]
    · filter_upwards [Lp.coeFn_add y.snd y'.snd, h2, h2'] with x e a b
      rw [WithLp.add_snd, e, Pi.add_apply, a, b]
      simp only [emb, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, rot_add]
      abel
  zero_mem' := by
    refine ⟨0, dir_zero V, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero Plane 2 (volume.restrict V)] with x e
      rw [WithLp.zero_fst, e]; simp [emb]
    · filter_upwards [Lp.coeFn_zero Plane 2 (volume.restrict V)] with x e
      rw [WithLp.zero_snd, e]; simp [emb, rot_zero]
  smul_mem' := by
    rintro c y ⟨X, hX, h1, h2⟩
    refine ⟨c • X, hX.smul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c y.fst, h1] with x e a
      rw [WithLp.smul_fst, e, Pi.smul_apply, a]
      simp only [emb, Prod.smul_fst, Pi.smul_apply]
      rw [smul_comm]
    · filter_upwards [Lp.coeFn_smul c y.snd, h2] with x e a
      rw [WithLp.smul_snd, e, Pi.smul_apply, a]
      simp only [emb, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, rot_smul]
      rw [smul_comm c, smul_add, smul_comm (k x) c]

/-- A sequence dominated by one that tends to zero. -/
lemma tendsto_of_le {f g : ℕ → Plane → Plane} {c : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict V))
    (h : ∀ n, ∀ᵐ x ∂volume.restrict V, ‖f n x‖ ≤ c * ‖g n x‖)
    (hg : Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hg (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf n) (h n) 2

theorem isClosed_dirSpace (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) :
    IsClosed (dirSpace (openSquare z l) ρ k : Set (Hil (openSquare z l))) := by
  obtain ⟨M, hM, hb⟩ := exists_bound hc
  refine IsSeqClosed.isClosed fun y y₀ hy hy₀ => ?_
  choose X hX h1 h2 using hy
  have t1 : Tendsto (fun n => (y n).fst) atTop (𝓝 y₀.fst) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y₀ |>.comp hy₀).fst_nhds
  have t2 : Tendsto (fun n => (y n).snd) atTop (𝓝 y₀.snd) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y₀ |>.comp hy₀).snd_nhds
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 t1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 t2
  set r : Plane → Plane := fun x => (√(ρ x))⁻¹ • y₀.fst x with hr
  set S : Plane → Plane := fun x => √(ρ x) • y₀.snd x with hS
  set G : Plane → Plane := fun x => S x - k x • rot (r x) with hG
  have mr : MemLp r 2 (volume.restrict (openSquare z l)) :=
    memLp_mul_of_bound (aesm_sqrt_inv hc) (hb.mono fun x hx => hx.2.2.1) (Lp.memLp _)
  have mS : MemLp S 2 (volume.restrict (openSquare z l)) :=
    memLp_mul_of_bound (aesm_sqrt hc) (hb.mono fun x hx => hx.2.1) (Lp.memLp _)
  have mkr : ∀ {q : Plane → Plane}, MemLp q 2 (volume.restrict (openSquare z l)) →
      MemLp (fun x => k x • rot (q x)) 2 (volume.restrict (openSquare z l)) := fun hq =>
    memLp_mul_of_bound hc.aestronglyMeasurable_k (hb.mono fun x hx => hx.2.2.2)
      (Spaces.memLp_rot hq)
  have mG : MemLp G 2 (volume.restrict (openSquare z l)) := mS.sub (mkr mr)
  have c1 : Tendsto (fun n => eLpNorm (fun x => (X n).1 x - r x) 2
      (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
    refine tendsto_of_le (c := M) (fun n => ((hX n).mem.1.sub mr).aestronglyMeasurable)
      (fun n => ?_) t1
    filter_upwards [h1 n, hb] with x e hx
    have : (X n).1 x - r x = (√(ρ x))⁻¹ • ((y n).fst x - y₀.fst x) := by
      rw [e, smul_sub]
      simp only [emb, smul_smul, inv_mul_cancel₀ hx.1.ne', one_smul, hr]
    rw [this, norm_smul, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right hx.2.2.1 (norm_nonneg _)
  have c2 : Tendsto (fun n => eLpNorm (fun x => ((X n).2 x + k x • rot ((X n).1 x)) - S x) 2
      (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
    refine tendsto_of_le (c := M)
      (fun n => ((memLp_curl hc (hX n).mem).sub mS).aestronglyMeasurable) (fun n => ?_) t2
    filter_upwards [h2 n, hb] with x e hx
    have : ((X n).2 x + k x • rot ((X n).1 x)) - S x = √(ρ x) • ((y n).snd x - y₀.snd x) := by
      rw [e, smul_sub]
      simp only [emb, smul_smul, mul_inv_cancel₀ hx.1.ne', one_smul, hS]
    rw [this, norm_smul, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right hx.2.1 (norm_nonneg _)
  have c3 : Tendsto (fun n => eLpNorm (fun x => -(k x • rot ((X n).1 x - r x))) 2
      (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
    refine tendsto_of_le (c := M)
      (fun n => (mkr ((hX n).mem.1.sub mr)).neg.aestronglyMeasurable) (fun n => ?_) c1
    filter_upwards [hb] with x hx
    rw [norm_neg, norm_smul, norm_rot]
    exact mul_le_mul_of_nonneg_right hx.2.2.2 (norm_nonneg _)
  have c4 : Tendsto (fun n => eLpNorm (fun x => (X n).2 x - G x) 2
      (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_add one_le_two c2 c3).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply, hG, rot_sub, smul_sub]
    abel
  choose φ hφ using fun n => (hX n).1
  refine ⟨(r, G), ⟨exists_isH10_of_tendsto hl hφ mr c1,
    isOrth_of_tendsto (fun n => (hX n).2) mG c4⟩, ?_, ?_⟩
  · filter_upwards [hb] with x hx
    simp only [emb, hr, smul_smul, mul_inv_cancel₀ hx.1.ne', one_smul]
  · filter_upwards [hb] with x hx
    simp only [emb, hG, hS, sub_add_cancel, smul_smul, inv_mul_cancel₀ hx.1.ne', one_smul]

/-- There is a minimizer for all data. -/
theorem exists_isMin (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) (v : Plane × Plane) :
    ∃ X, IsMin (openSquare z l) ρ k v X := by
  set V := openSquare z l with hV
  have hcl := isClosed_dirSpace hl hc
  have : CompleteSpace (dirSpace V ρ k) := hcl.completeSpace_coe
  have ma := mem_emb hc (mem_cst z l v)
  set a : Hil V := WithLp.toLp 2 (ma.1.toLp _, ma.2.toLp _) with ha
  obtain ⟨X, hX, h1, h2⟩ := (dirSpace V ρ k).starProjection_apply_mem a
  refine ⟨cst v - X, ?_, fun Y hY => ?_⟩
  · have := (dir_zero V).sub hX
    rwa [show cst v - X - cst v = 0 - X by abel]
  · have mY := mem_emb hc hY.mem
    set b : Hil V := WithLp.toLp 2 (mY.1.toLp _, mY.2.toLp _) with hb
    have hbm : b ∈ dirSpace V ρ k := ⟨Y, hY, mY.1.coeFn_toLp, mY.2.coeFn_toLp⟩
    have key := (dirSpace V ρ k).starProjection_inner_eq_zero a b hbm
    rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at key
    rw [bil, ← key]
    refine integral_congr_ae ?_
    filter_upwards [inner_emb hc (cst v - X) Y, mY.1.coeFn_toLp, mY.2.coeFn_toLp,
      ma.1.coeFn_toLp, ma.2.coeFn_toLp, h1, h2,
      Lp.coeFn_sub a.fst ((dirSpace V ρ k).starProjection a).fst,
      Lp.coeFn_sub a.snd ((dirSpace V ρ k).starProjection a).snd] with
      x e y1 y2 a1 a2 p1 p2 s1 s2
    have f1 : (a - (dirSpace V ρ k).starProjection a).fst x = (emb ρ k (cst v - X)).1 x := by
      rw [WithLp.sub_fst, s1, Pi.sub_apply, p1, show a.fst x = _ from a1]
      simp only [emb, Prod.fst_sub, Pi.sub_apply, smul_sub]
    have f2 : (a - (dirSpace V ρ k).starProjection a).snd x = (emb ρ k (cst v - X)).2 x := by
      rw [WithLp.sub_snd, s2, Pi.sub_apply, p2, show a.snd x = _ from a2]
      simp only [emb, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, smul_sub, smul_add, rot_sub]
      abel
    rw [← e]
    exact (congrArg₂ (· + ·) (congrArg₂ _ f1 y1) (congrArg₂ _ f2 y2)).symm

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf

/-- `u.CG.min`, §3.3: the minimum in (3.9) is attained. -/
theorem CG.Minimizers.proof : CG.Minimizers.Stmt := by
  intro z l ρ k hl hc p q
  obtain ⟨X, hX⟩ := exists_isMin hl hc (p, q)
  obtain ⟨φ, h1⟩ := hX.dir.1
  have e1 : ∀ x, p + (X - cst (p, q)).1 x = X.1 x := fun x => by simp [cst]
  have e2 : ∀ x, q + (X - cst (p, q)).2 x = X.2 x := fun x => by simp [cst]
  refine ⟨φ, _, _, h1, hX.dir.2, ?_, fun w t ht => ?_, fun H hH => ?_⟩
  · rw [hX.coarseForm_eq hc, setAverage_eq, smul_eq_mul, bil]
    simp only [den_self, e1, e2]
  · have := hX.eqs (t, 0) ⟨⟨w, ht⟩, isOrth_zero⟩
    rw [← this, bil]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e1, e2, den, Pi.zero_apply, zero_add, real_inner_smul_right, mul_assoc]
  · have := hX.eqs (0, H) ⟨⟨0, IsH10.zero⟩, hH⟩
    rw [← this, bil]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e1, e2, den, Pi.zero_apply, inner_zero_right, Spaces.rot_zero, smul_zero,
      add_zero, mul_zero, zero_add]

end PlanarDrift
