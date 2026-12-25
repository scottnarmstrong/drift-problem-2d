module

public import Mathlib.Analysis.Normed.Operator.Mul

/-! For `Flow.FourLong.Stmt` (`u.s7.count`, §7.6): quantities `a`, `a'` at the lengths `K`,
`K'`, with leading parts `l`, `l'`. The size is `S`, the relative error of the leading part is `δ`,
the relative change between `K` and `K'` is `ρ`, and the change of the error is at most `S δ ρ`.
These bounds are stable under products. -/

public section

namespace PlanarDrift.CouplingB

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two values `a`, `a'` with leading parts `l`, `l'`. -/
structure Approx (S δ ρ : ℝ) (a a' l l' : E) : Prop where
  val : ‖a‖ ≤ S
  val' : ‖a'‖ ≤ S
  main : ‖l‖ ≤ S
  main' : ‖l'‖ ≤ S
  err : ‖a - l‖ ≤ S * δ
  err' : ‖a' - l'‖ ≤ S * δ
  dval : ‖a' - a‖ ≤ S * ρ
  dmain : ‖l' - l‖ ≤ S * ρ
  derr : ‖(a' - l') - (a - l)‖ ≤ S * δ * ρ

namespace Approx

variable {S S₁ S₂ δ ρ : ℝ}

omit [NormedSpace ℝ E] in
theorem nonneg {a a' l l' : E} (h : Approx S δ ρ a a' l l') : 0 ≤ S := (norm_nonneg _).trans h.val

omit [NormedSpace ℝ E] in
theorem mono {a a' l l' : E} (h : Approx S₁ δ ρ a a' l l') (hS : S₁ ≤ S₂) (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) : Approx S₂ δ ρ a a' l l' where
  val := h.val.trans hS
  val' := h.val'.trans hS
  main := h.main.trans hS
  main' := h.main'.trans hS
  err := h.err.trans (by gcongr)
  err' := h.err'.trans (by gcongr)
  dval := h.dval.trans (by gcongr)
  dmain := h.dmain.trans (by gcongr)
  derr := h.derr.trans (by gcongr)

/-- A bounded linear operator. -/
theorem map {a a' l l' : E} (h : Approx S δ ρ a a' l l') (T : E →L[ℝ] F) {M : ℝ}
    (hT : ∀ x, ‖T x‖ ≤ M * ‖x‖) (hM : 0 ≤ M) : Approx (M * S) δ ρ (T a) (T a') (T l) (T l') := by
  have key : ∀ {x : E} {t : ℝ}, ‖x‖ ≤ t → ‖T x‖ ≤ M * t := fun hx =>
    (hT _).trans (mul_le_mul_of_nonneg_left hx hM)
  refine ⟨key h.val, key h.val', key h.main, key h.main', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_sub, mul_assoc]; exact key h.err
  · rw [← map_sub, mul_assoc]; exact key h.err'
  · rw [← map_sub, mul_assoc]; exact key h.dval
  · rw [← map_sub, mul_assoc]; exact key h.dmain
  · rw [← map_sub, ← map_sub, ← map_sub, mul_assoc, mul_assoc, ← mul_assoc S]; exact key h.derr

/-- A bounded bilinear operator. -/
theorem bilin (B : E →L[ℝ] F →L[ℝ] G) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {a a' l l' : E}
    {b b' m m' : F} (h : Approx S₁ δ ρ a a' l l') (k : Approx S₂ δ ρ b b' m m') (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) :
    Approx (4 * (S₁ * S₂)) δ ρ (B a b) (B a' b') (B l m) (B l' m') := by
  have s1 := h.nonneg
  have s2 := k.nonneg
  have key : ∀ {x : E} {y : F} {s t : ℝ}, ‖x‖ ≤ s → ‖y‖ ≤ t → ‖B x y‖ ≤ s * t := fun hx hy =>
    (hB _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have pS : 0 ≤ S₁ * S₂ := by positivity
  have p1 : 0 ≤ S₁ * S₂ * δ := by positivity
  have p2 : 0 ≤ S₁ * S₂ * ρ := by positivity
  refine ⟨(key h.val k.val).trans (by linarith), (key h.val' k.val').trans (by linarith),
    (key h.main k.main).trans (by linarith), (key h.main' k.main').trans (by linarith),
    ?_, ?_, ?_, ?_, ?_⟩
  · have e : B a b - B l m = B (a - l) b + B l (b - m) := by simp
    rw [e]
    linarith [norm_add_le (B (a - l) b) (B l (b - m)), key h.err k.val, key h.main k.err]
  · have e : B a' b' - B l' m' = B (a' - l') b' + B l' (b' - m') := by simp
    rw [e]
    linarith [norm_add_le (B (a' - l') b') (B l' (b' - m')), key h.err' k.val', key h.main' k.err']
  · have e : B a' b' - B a b = B (a' - a) b' + B a (b' - b) := by simp
    rw [e]
    linarith [norm_add_le (B (a' - a) b') (B a (b' - b)), key h.dval k.val', key h.val k.dval]
  · have e : B l' m' - B l m = B (l' - l) m' + B l (m' - m) := by simp
    rw [e]
    linarith [norm_add_le (B (l' - l) m') (B l (m' - m)), key h.dmain k.main', key h.main k.dmain]
  · have e : B a' b' - B l' m' - (B a b - B l m) = B (a' - l' - (a - l)) b' + B (a - l) (b' - b) +
        (B (l' - l) (b' - m') + B l (b' - m' - (b - m))) := by simp; abel
    rw [e]
    have n1 := norm_add_le (B (a' - l' - (a - l)) b' + B (a - l) (b' - b))
      (B (l' - l) (b' - m') + B l (b' - m' - (b - m)))
    have n2 := norm_add_le (B (a' - l' - (a - l)) b') (B (a - l) (b' - b))
    have n3 := norm_add_le (B (l' - l) (b' - m')) (B l (b' - m' - (b - m)))
    linarith [key h.derr k.val', key h.err k.dval, key h.dmain k.err', key h.main k.derr]

/-- An operator applied to a vector. -/
theorem apply {T T' U U' : E →L[ℝ] F} {b b' m m' : E} (h : Approx S₁ δ ρ T T' U U')
    (k : Approx S₂ δ ρ b b' m m') (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    Approx (4 * (S₁ * S₂)) δ ρ (T b) (T' b') (U m) (U' m') :=
  bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) (fun T x => T.le_opNorm x) h k hδ hρ

/-- A product of numbers. -/
theorem mul {a a' l l' b b' m m' : ℝ} (h : Approx S₁ δ ρ a a' l l') (k : Approx S₂ δ ρ b b' m m')
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    Approx (4 * (S₁ * S₂)) δ ρ (a * b) (a' * b') (l * m) (l' * m') :=
  bilin (ContinuousLinearMap.mul ℝ ℝ) (fun x y => by simp) h k hδ hρ

/-- The change of the value is that of the leading part. -/
theorem abs_sub_le {a a' l l' : ℝ} (h : Approx S δ ρ a a' l l') :
    |(a' - a) - (l' - l)| ≤ S * δ * ρ := by
  have e : (a' - a) - (l' - l) = (a' - l') - (a - l) := by ring
  rw [e]
  exact h.derr

end Approx

end PlanarDrift.CouplingB
