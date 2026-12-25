module

public import PlanarDrift.Proofs.Good.Dirichlet.Pairing
public import PlanarDrift.Proofs.Elliptic.Norms.Components
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.Interior.Tools
public import PlanarDrift.Proofs.Bg.FracNorms.Interior

/-! Tools for Proposition 4.6 (§8.2): the norm of order `1/10` in one Whitney square
of the test fields which occur, in units of the side, in terms of norms in `L²`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WDir

variable {y : Plane} {l : ℝ}

/-- The norm of a field and those of its components. -/
lemma posNorm_le_components (hl : 0 < l) (s : ℝ) {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict (openSquare y l))) :
    posNorm s y l f ≤ 2 * (posNorm s y l (fun x => f x 0) + posNorm s y l (fun x => f x 1)) := by
  refine NormsGrid.le_of_sq_le ?_
  have h1 : posNorm s y l f ^ 2 ≤
      2 * (posNorm s y l (fun x => f x 0) ^ 2 + posNorm s y l (fun x => f x 1) ^ 2) := by
    simp only [NormsGrid.posNorm_sq, fracSq]
    have a0 := (pow_le_pow_left' (NormsPf.avgNorm_le_components hf) 2).trans
      (NormsPf.add_sq_le_two _ _)
    have a1 : ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
        avgNorm 2 y l (fun x => f x - cellMean y l i f x) ^ 2 ≤
        2 * (∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
          avgNorm 2 y l (fun x => f x 0 - cellMean y l i (fun y => f y 0) x) ^ 2 +
          ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
          avgNorm 2 y l (fun x => f x 1 - cellMean y l i (fun y => f y 1) x) ^ 2) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      have h := (pow_le_pow_left' (NormsPf.avgNorm_sub_cellMean_le_components hl i hf) 2).trans
        (NormsPf.add_sq_le_two _ _)
      refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
      ring
    refine (add_le_add a0 a1).trans (le_of_eq ?_)
    ring
  refine h1.trans ?_
  set A := posNorm s y l (fun x => f x 0)
  set B := posNorm s y l (fun x => f x 1)
  calc 2 * (A ^ 2 + B ^ 2) ≤ 2 * (A ^ 2 + B ^ 2) + (2 * (A ^ 2 + B ^ 2) + 8 * (A * B)) :=
        le_self_add
    _ = _ := by ring

/-- A function in `H¹` of the square, by its norm in `L²` and that of the gradient. -/
lemma exists_pos_h1 : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l : ℝ), 0 < l → ∀ (v : Plane → ℝ)
    (p : Plane → Plane), IsH1 (openSquare y l) v p →
    ENNReal.ofReal l * posNorm (1 / 10) y l v ≤ ENNReal.ofReal C *
      (l2 (openSquare y l) (fun x => ‖v x‖ₑ) +
        ENNReal.ofReal l * l2 (openSquare y l) (fun x => ‖p x‖ₑ)) ∧
    ENNReal.ofReal l * posNorm (1 / 10) y l v ≤ ENNReal.ofReal C *
      (l2 (openSquare y l) (fun x => ‖v x‖ₑ) +
        ENNReal.ofReal l * (ENNReal.ofReal l * negNorm (1 / 10) y l p)) := by
  obtain ⟨C, hC, h⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, fun y l hl v p hv => ?_⟩
  obtain ⟨h1, -, h3⟩ := h y l hl v p hv
  rw [← mul_avgNorm hl hv.memLp.aestronglyMeasurable,
    ← mul_avgNorm hl hv.gradMemLp.aestronglyMeasurable]
  constructor
  · refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
    ring
  · rw [funNorm] at h1
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    ring

/-- A field with components in `H¹` of the square. -/
lemma exists_pos_field : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l : ℝ), 0 < l → ∀ (f : Plane → Plane)
    (H : Fin 2 → Plane → Plane), (∀ i, IsH1 (openSquare y l) (fun x => f x i) (H i)) →
    ENNReal.ofReal l * posNorm (1 / 10) y l f ≤ ENNReal.ofReal C *
      (l2 (openSquare y l) (fun x => ‖f x‖ₑ) + ENNReal.ofReal l *
        (l2 (openSquare y l) (fun x => ‖H 0 x‖ₑ) + l2 (openSquare y l) (fun x => ‖H 1 x‖ₑ))) := by
  obtain ⟨C, hC, h⟩ := exists_pos_h1
  refine ⟨4 * C, by positivity, fun y l hl f H hf => ?_⟩
  have hfm : MemLp f 2 (volume.restrict (openSquare y l)) :=
    MemLp.of_eval_piLp fun i => (hf i).memLp
  have hc : ∀ i, l2 (openSquare y l) (fun x => ‖f x i‖ₑ) ≤ l2 (openSquare y l) (fun x => ‖f x‖ₑ) :=
    fun i => l2_mono (Norms.isOpen_openSquare _ _).measurableSet fun x _ =>
      enorm_le_iff_norm_le.2 (PiLp.norm_apply_le (f x) i)
  have h0 := (h y l hl _ _ (hf 0)).1.trans (mul_le_mul' le_rfl (add_le_add (hc 0) le_rfl))
  have h1 := (h y l hl _ _ (hf 1)).1.trans (mul_le_mul' le_rfl (add_le_add (hc 1) le_rfl))
  set F := l2 (openSquare y l) (fun x => ‖f x‖ₑ)
  set H0 := l2 (openSquare y l) (fun x => ‖H 0 x‖ₑ)
  set H1 := l2 (openSquare y l) (fun x => ‖H 1 x‖ₑ)
  have e4 : ENNReal.ofReal (4 * C) = 4 * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  calc _ ≤ ENNReal.ofReal l * (2 * (posNorm (1 / 10) y l (fun x => f x 0) +
          posNorm (1 / 10) y l (fun x => f x 1))) :=
        mul_le_mul' le_rfl (posNorm_le_components hl _ hfm)
    _ = 2 * (ENNReal.ofReal l * posNorm (1 / 10) y l (fun x => f x 0) +
          ENNReal.ofReal l * posNorm (1 / 10) y l (fun x => f x 1)) := by ring
    _ ≤ 2 * (ENNReal.ofReal C * (F + ENNReal.ofReal l * H0) +
          ENNReal.ofReal C * (F + ENNReal.ofReal l * H1)) := by gcongr
    _ = ENNReal.ofReal C * (4 * F + 2 * (ENNReal.ofReal l * (H0 + H1))) := by ring
    _ ≤ ENNReal.ofReal C * (4 * F + 4 * (ENNReal.ofReal l * (H0 + H1))) := by
        gcongr; norm_num
    _ = _ := by rw [e4]; ring

/-- The product of a function with the residual. -/
lemma exists_pos_mul : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l K : ℝ), 0 < l → ∀ (e : Plane → Plane)
    (f : Plane → ℝ), holderNorm (1 / 8) y l e ≤ ENNReal.ofReal K →
    ENNReal.ofReal l * posNorm (1 / 10) y l (fun x => f x • e x) ≤
      ENNReal.ofReal (C * K) * (ENNReal.ofReal l * posNorm (1 / 10) y l f) := by
  obtain ⟨C, hC, h⟩ := InteriorAux.exists_products TK.Product.proof (s := 1 / 10) (by norm_num)
    (by norm_num)
  refine ⟨C, hC, fun y l K hl e f he => ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl ((h y l K hl).1 e f he)

/-- The gradient of a solution of `-Δw = g` in the doubled square. -/
lemma exists_pos_interior : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l : ℝ) (g w : Plane → ℝ)
    (r : Plane → Plane), 0 < l → MemLp g 2 (volume.restrict (openSquare y (2 * l))) →
    IsH1 (openSquare y (2 * l)) w r → (∀ φ, IsTest (openSquare y (2 * l)) φ →
      ∫ x in openSquare y (2 * l), ⟪r x, ∇ φ x⟫ = ∫ x in openSquare y (2 * l), g x * φ x) →
    ENNReal.ofReal l * posNorm (1 / 10) y l r ≤ ENNReal.ofReal C *
      (l2 (openSquare y (2 * l)) (fun x => ‖r x‖ₑ) +
        ENNReal.ofReal l * l2 (openSquare y (2 * l)) (fun x => ‖g x‖ₑ)) := by
  obtain ⟨C, h⟩ := Bg.InteriorHalf.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨max C 1, by positivity, fun y l g w r hl hg hw heq => ?_⟩
  have key : ∀ {E : Type} [NormedAddCommGroup E] {f : Plane → E},
      MemLp f 2 (volume.restrict (openSquare y (2 * l))) →
      ENNReal.ofReal l * avgNorm 2 y (2 * l) f ≤ l2 (openSquare y (2 * l)) (fun x => ‖f x‖ₑ) :=
    fun hf => by
      rw [← mul_avgNorm (by positivity) hf.aestronglyMeasurable]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  calc _ ≤ ENNReal.ofReal l * (ENNReal.ofReal C *
        (avgNorm 2 y (2 * l) r + ENNReal.ofReal l * avgNorm 2 y (2 * l) g)) :=
        mul_le_mul' le_rfl (h y l g w r hl hg hw heq)
    _ = ENNReal.ofReal C * (ENNReal.ofReal l * avgNorm 2 y (2 * l) r +
        ENNReal.ofReal l * (ENNReal.ofReal l * avgNorm 2 y (2 * l) g)) := by ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (add_le_add (key hw.gradMemLp) (mul_le_mul' le_rfl (key hg)))

end PlanarDrift.WDir
