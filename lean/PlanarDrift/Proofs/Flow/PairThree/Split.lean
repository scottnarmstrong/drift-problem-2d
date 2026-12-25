module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Proofs.Flow.PairThree.Pair

/-! For `Flow.PairThree.Stmt` (§7.6): the combination of three lengths for one
configuration. The term `γ ⟨second moments⟩` of the mean bond is split into the free bond (to which
`Flow.ShortBond.Stmt` applies), the change `E_k - E_{K/4}` of the bond (`Flow.MeanShort.Stmt`), the
part `γ E_{K/4}`, which disappears since `three γ` is constant, and the change of the
functionals. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowPairThree

open FlowDiff

/-! ### Algebra of the three lengths -/

theorem inv_sq_half (t : ℝ) : ((t / 2) ^ 2)⁻¹ = 4 * (t ^ 2)⁻¹ := by
  rw [div_pow, inv_div]; ring

theorem inv_sq_quarter (t : ℝ) : ((t / 4) ^ 2)⁻¹ = 16 * (t ^ 2)⁻¹ := by
  rw [div_pow, inv_div]; ring

/-- The splitting of the docstring of `Flow.PairThree.Stmt`. -/
theorem three_split {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : V →ₗ[ℝ] ℝ) (ρ m : ℝ → V)
    (E : ℝ → ℝ) (c : V) (K K' : ℝ) :
    three (fun k => (1 - (k ^ 2)⁻¹) * (Q (m k) + E k)) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) * (Q (m k) + E k)) K =
      Q (three (fun k => (1 - (k ^ 2)⁻¹) • ρ k) K' -
          three (fun k => (1 - (k ^ 2)⁻¹) • ρ k) K) +
        Q (three (fun k => (1 - (k ^ 2)⁻¹) • (m k - ρ k - c)) K' -
          three (fun k => (1 - (k ^ 2)⁻¹) • (m k - ρ k - c)) K) +
        (three (fun k => (1 - (k ^ 2)⁻¹) * E k) K' -
          three (fun k => (1 - (k ^ 2)⁻¹) * E k) K) := by
  simp only [three, map_sub, map_add, map_smul, smul_eq_mul, inv_sq_half, inv_sq_quarter]
  ring

theorem gamma_mem {a : ℝ} (ha : 1 ≤ a) : 0 ≤ 1 - (a ^ 2)⁻¹ ∧ 1 - (a ^ 2)⁻¹ ≤ 1 := by
  have h1 : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  have h2 : 0 ≤ (a ^ 2)⁻¹ := by positivity
  constructor <;> linarith

theorem gamma_sub_mem {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (1 - (b ^ 2)⁻¹) - (1 - (a ^ 2)⁻¹) ∧
      (1 - (b ^ 2)⁻¹) - (1 - (a ^ 2)⁻¹) ≤ (a ^ 2)⁻¹ := by
  have h1 : (b ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := by
    have : 0 < a := by linarith
    gcongr
  have h2 : 0 ≤ (b ^ 2)⁻¹ := by positivity
  constructor <;> linarith

theorem osc_gamma_le {ℓ a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (v w c : LocalSpace ℓ) :
    ((1 - (b ^ 2)⁻¹) • (w - c) - (1 - (a ^ 2)⁻¹) • (v - c)).osc ≤ (w - v).osc + (w - c).osc := by
  have e : (1 - (b ^ 2)⁻¹) • (w - c) - (1 - (a ^ 2)⁻¹) • (v - c) =
      (1 - (a ^ 2)⁻¹) • (w - v) + ((1 - (b ^ 2)⁻¹) - (1 - (a ^ 2)⁻¹)) • (w - c) := by module
  rw [e]
  have g1 := gamma_mem ha
  have g2 := gamma_sub_mem ha hab
  have g3 : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  refine (FlowBonds.osc_add_le _ _).trans (add_le_add ((FlowBonds.osc_smul_le _ _).trans ?_)
    ((FlowBonds.osc_smul_le _ _).trans ?_))
  · rw [abs_of_nonneg g1.1]
    exact mul_le_of_le_one_left (FlowBonds.osc_nonneg _) g1.2
  · rw [abs_of_nonneg g2.1]
    exact mul_le_of_le_one_left (FlowBonds.osc_nonneg _) (g2.2.trans g3)

/-- The combination of three lengths of `γ (Δ - Δ_{K/4})`, from the changes of `Δ` between
neighbouring lengths. -/
theorem osc_three_le {ℓ K K' e : ℝ} (hK : 4 ≤ K) (hle : K ≤ K') (Δ : ℝ → LocalSpace ℓ)
    (h0 : (Δ K' - Δ K).osc ≤ e) (h1 : (Δ (K' / 2) - Δ (K / 2)).osc ≤ e)
    (h2 : (Δ (K' / 4) - Δ (K / 4)).osc ≤ e) (h3 : (Δ (K / 2) - Δ (K / 4)).osc ≤ e)
    (h4 : (Δ K - Δ (K / 2)).osc ≤ e) :
    (three (fun k => (1 - (k ^ 2)⁻¹) • (Δ k - Δ (K / 4))) K' -
      three (fun k => (1 - (k ^ 2)⁻¹) • (Δ k - Δ (K / 4))) K).osc ≤ 8 * e := by
  have he : 0 ≤ e := (FlowBonds.osc_nonneg _).trans h0
  set c := Δ (K / 4)
  set f : ℝ → LocalSpace ℓ := fun k => (1 - (k ^ 2)⁻¹) • (Δ k - c) with hf
  have key : three f K' - three f K = (f K' - f K) + (-(1 / 2 : ℝ)) • (f (K' / 2) - f (K / 2)) +
      (1 / 16 : ℝ) • (f (K' / 4) - f (K / 4)) := by
    unfold three
    module
  have tri (u v w : LocalSpace ℓ) (hu : (u - v).osc ≤ e) (hv : (v - w).osc ≤ 2 * e) :
      (u - w).osc ≤ 3 * e := by
    have := FlowBonds.osc_add_le (u - v) (v - w)
    rw [sub_add_sub_cancel] at this
    linarith only [this, hu, hv]
  have c2 : (Δ (K / 2) - c).osc ≤ e := h3
  have c1 : (Δ K - c).osc ≤ 2 * e := by
    have := FlowBonds.osc_add_le (Δ K - Δ (K / 2)) (Δ (K / 2) - c)
    rw [sub_add_sub_cancel] at this
    linarith only [this, h4, c2]
  have d0 : (Δ K' - c).osc ≤ 3 * e := tri _ _ _ h0 c1
  have d1 : (Δ (K' / 2) - c).osc ≤ 3 * e := tri _ _ _ h1 (by linarith only [c2, he])
  have d2 : (Δ (K' / 4) - c).osc ≤ 3 * e := tri _ _ _ h2
    (by
      rw [sub_self]
      exact (FlowBonds.osc_le_norm _).trans (by rw [norm_zero]; linarith only [he]))
  have four {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (h : (Δ b - Δ a).osc ≤ e)
      (hb : (Δ b - c).osc ≤ 3 * e) : (f b - f a).osc ≤ 4 * e :=
    (osc_gamma_le ha hab _ _ _).trans ((add_le_add h hb).trans_eq (by ring))
  have q0 : (f K' - f K).osc ≤ 4 * e := four (by linarith only [hK]) hle h0 d0
  have q1 : (f (K' / 2) - f (K / 2)).osc ≤ 4 * e :=
    four (by linarith only [hK]) (by linarith only [hle]) h1 d1
  have q2 : (f (K' / 4) - f (K / 4)).osc ≤ 4 * e :=
    four (by linarith only [hK]) (by linarith only [hle]) h2 d2
  rw [key]
  have p1 := (FlowBonds.osc_smul_le (-(1 / 2 : ℝ)) (f (K' / 2) - f (K / 2))).trans
    (mul_le_mul_of_nonneg_left q1 (abs_nonneg _))
  have p2 := (FlowBonds.osc_smul_le (1 / 16 : ℝ) (f (K' / 4) - f (K / 4))).trans
    (mul_le_mul_of_nonneg_left q2 (abs_nonneg _))
  rw [show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_nonpos]] at p1
  rw [show |(1 / 16 : ℝ)| = 1 / 16 by norm_num [abs_of_nonneg]] at p2
  refine (FlowBonds.osc_add_le _ _).trans ((add_le_add (FlowBonds.osc_add_le _ _) le_rfl).trans ?_)
  linarith only [q0, p1, p2, he]

/-! ### The change of the functionals -/

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

/-- One pair of lengths: the difference of `γ (Ψ_T - Ψ_0)` of the term. -/
theorem abs_change_le (hc : Cor μ ℓ A D) {G H ε a b : ℝ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (h : Levels G ε a b ℓ Rm Rm' T) (h1 : Close H ε a ℓ Rm T) (h2 : Close H ε b ℓ Rm' T)
    (hH : 0 ≤ H) (hε : 0 ≤ ε) (hab : a ≤ b) {w x : Fin 2 → ℤ} (hw : ‖w‖ ≤ ℓ) (hx : ‖x‖ ≤ ℓ)
    {Φ : Oper ℓ →L[ℝ] ℝ} (hΦ : ∀ S : Oper ℓ,
      Φ S = (S (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i)).integral -
        2 * ∑ i, (S (LocalSpace.coord ℓ i)).moment i) :
    |(1 - (b ^ 2)⁻¹) * (secondMoment b Rm' T (pairOp μ D w (Rm' x)) w -
          Φ (pairOp μ D w (Rm' x))) -
        (1 - (a ^ 2)⁻¹) * (secondMoment a Rm T (pairOp μ D w (Rm x)) w -
          Φ (pairOp μ D w (Rm x)))| ≤
      500 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * (a ^ 2)⁻¹ := by
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have ha := h.fst.length
  have hA := hc.two_nonneg
  set δ := (a ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set S := pairOp μ D w (Rm x) with hS
  set S' := pairOp μ D w (Rm' x) with hS'
  have o1 : OscBd S' (2 * A * G * (2 * A)) := oscBd_pairOp hc w hG0 (h.snd.osc_le x)
  have hx' : ‖latticePoint x‖ ≤ 2 * G := (norm_lattice_le x).trans (by linarith [h.fst.side])
  have o2 : OscBd (S' - S) (2 * A * (3 * G ^ 2 * δ) * (2 * A)) := by
    have e : S' - S = pairOp μ D w (Rm' x - Rm x) := by
      simp only [hS, hS', ← pairLin_apply hc, map_sub]
    rw [e]
    refine oscBd_pairOp hc w (by positivity) fun u => ?_
    rw [_root_.sub_apply]
    refine (h.bond x u).trans ?_
    have h3 : 1 + ‖latticePoint x‖ ≤ 3 * G := by linarith
    calc _ ≤ G * δ * (3 * G) * ‖u‖ := by gcongr
      _ = _ := by ring
  have N1 : 0 ≤ 2 * A * G * (2 * A) := mul_nonneg (mul_nonneg hA hG0) hA
  have N2 : 0 ≤ 2 * A * (3 * G ^ 2 * δ) * (2 * A) := mul_nonneg (mul_nonneg hA (by positivity)) hA
  have t1 := abs_error_le h.snd h2 hH hε hw hΦ N1 o1
  have t2 := abs_second_diff_le h hε hw N1 o1
  have t3 := abs_error_le h.fst h1 hH hε hw hΦ N2 o2
  obtain ⟨M, hM⟩ := h.fst.exists_second w
  have e3 : secondMoment a Rm T (S' - S) w - Φ (S' - S) =
      (secondMoment a Rm T S' w - Φ S') - (secondMoment a Rm T S w - Φ S) := by
    rw [← hM, ← hM, ← hM, M.map_sub, Φ.map_sub]
    ring
  rw [e3] at t3
  have g1 := gamma_mem ha
  have g2 := gamma_sub_mem ha hab
  set E' := secondMoment b Rm' T S' w - Φ S' with hE'
  set E := secondMoment a Rm T S w - Φ S with hE
  set F := secondMoment a Rm T S' w - Φ S' with hF
  have e4 : E' - F = secondMoment b Rm' T S' w - secondMoment a Rm T S' w := by
    rw [hE', hF]; ring
  rw [← e4] at t2
  have key : (1 - (b ^ 2)⁻¹) * E' - (1 - δ) * E =
      ((1 - (b ^ 2)⁻¹) - (1 - δ)) * E' + (1 - δ) * (E' - F) + (1 - δ) * (F - E) := by ring
  have le1 {γ X B : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hX : |X| ≤ B) : |γ * X| ≤ B := by
    rw [abs_mul, abs_of_nonneg hγ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hγ1).trans hX
  have s1 : |((1 - (b ^ 2)⁻¹) - (1 - δ)) * E'| ≤
      δ * (100 * G ^ 2 * H * ε * (2 * A * G * (2 * A))) := by
    rw [abs_mul, abs_of_nonneg g2.1]
    exact mul_le_mul g2.2 t1 (abs_nonneg _) hδ0
  have s2 := le1 g1.1 g1.2 t2
  have s3 := le1 g1.1 g1.2 t3
  rw [key]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add s1 s2) s3).trans ?_
  set P := ε * (2 * A) ^ 2 * δ with hP
  have hP0 : 0 ≤ P := by positivity
  have k1 : G ^ 3 * (H * P) ≤ G ^ 4 * (H * P) := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG (by norm_num)) (mul_nonneg hH hP0)
  have k2 : 0 ≤ G ^ 4 * (H * P) := mul_nonneg (by positivity) (mul_nonneg hH hP0)
  have k3 : 0 ≤ G ^ 4 * P := mul_nonneg (by positivity) hP0
  calc _ = 100 * (G ^ 3 * (H * P)) + 100 * (G ^ 4 * P) + 300 * (G ^ 4 * (H * P)) := by
        rw [hP]; ring
    _ ≤ 500 * (G ^ 4 * P) + 500 * (G ^ 4 * (H * P)) := by linarith only [k1, k2, k3]
    _ = _ := by rw [hP]; ring

/-! ### One configuration -/

/-- The bound of `three` for three differences of the same size. -/
private theorem abs_three_sub_le {a b c a' b' c' B : ℝ} (h0 : |a - a'| ≤ B) (h1 : |b - b'| ≤ B)
    (h2 : |c - c'| ≤ B) :
    |(a - 1 / 2 * b + 1 / 16 * c) - (a' - 1 / 2 * b' + 1 / 16 * c')| ≤ 2 * B := by
  rw [abs_le] at *
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The combination of three lengths for one position `w` of the second correction. -/
theorem abs_three_config_le (hc : Cor μ ℓ A D) {G H M ε η K K' : ℝ}
    {R Rm : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : LocalSpace ℓ →L[ℝ] SourceSpace} (hK : 4 ≤ K) (hle : K ≤ K') (hle2 : K' ≤ 2 * K)
    (hG : 1 ≤ G) (h3 : 3 ≤ ℓ) (hside : (ℓ : ℝ) ≤ G) (hH : 0 ≤ H) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hη : 0 ≤ η)
    (lv : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * a → b ≤ K' → Levels G ε a b ℓ (Rm a) (Rm b) T)
    (cl : ∀ k : ℝ, 1 ≤ k → k ≤ K' → Close H ε k ℓ (Rm k) T)
    (ms : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * a → b ≤ K' → ∀ x u, ‖x‖ ≤ ℓ →
      ((Rm b x u - R b x u) - (Rm a x u - R a x u)).osc ≤
        M * (ε + (ε * a) ^ 3) * (a ^ 2)⁻¹ * ‖u‖)
    {w x : Fin 2 → ℤ} (hw : ‖w‖ ≤ ℓ) (hx : ‖x‖ ≤ ℓ)
    (sb : ∀ u, (three (fun k => (1 - (k ^ 2)⁻¹) • R k x u) K' -
      three (fun k => (1 - (k ^ 2)⁻¹) • R k x u) K).osc ≤ η * ‖u‖) :
    |three (fun k => (1 - (k ^ 2)⁻¹) * secondMoment k (Rm k) T (pairOp μ D w (Rm k x)) w) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) *
          secondMoment k (Rm k) T (pairOp μ D w (Rm k x)) w) K| ≤
      200 * G ^ 2 * (2 * A) ^ 2 * η +
        25600 * G ^ 2 * M * (2 * A) ^ 2 * ((ε + (ε * K) ^ 3) * (K ^ 2)⁻¹) +
        16000 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * (K ^ 2)⁻¹ := by
  have hA := hc.two_nonneg
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set e := 16 * M * (ε + (ε * K) ^ 3) * δ with he
  have hK0 : 0 ≤ ε * K := mul_nonneg hε (by linarith)
  have he0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨Φ, hΦ⟩ := exists_free ℓ w
  set Q : (SourceSpace →L[ℝ] LocalSpace ℓ) →ₗ[ℝ] ℝ := Φ.toLinearMap.comp (pairLin hc w) with hQ
  have hQa (X : SourceSpace →L[ℝ] LocalSpace ℓ) : Q X = Φ (pairOp μ D w X) := by
    rw [hQ, LinearMap.comp_apply, pairLin_apply]
    rfl
  set E : ℝ → ℝ := fun k => secondMoment k (Rm k) T (pairOp μ D w (Rm k x)) w -
    Φ (pairOp μ D w (Rm k x)) with hE
  have d : (fun k => (1 - (k ^ 2)⁻¹) * secondMoment k (Rm k) T (pairOp μ D w (Rm k x)) w) =
      fun k => (1 - (k ^ 2)⁻¹) * (Q (Rm k x) + E k) := by
    funext k
    rw [hQa, hE]
    ring
  rw [d, three_split Q (fun k => R k x) (fun k => Rm k x) E (Rm (K / 4) x - R (K / 4) x)]
  -- the free bond
  have bX : |Q (three (fun k => (1 - (k ^ 2)⁻¹) • R k x) K' -
      three (fun k => (1 - (k ^ 2)⁻¹) • R k x) K)| ≤ 200 * G ^ 2 * (2 * A * η * (2 * A)) := by
    rw [hQa]
    refine abs_free_le h3 hside hw hΦ (mul_nonneg (mul_nonneg hA hη) hA)
      (oscBd_pairOp hc w hη fun u => ?_)
    refine le_of_eq_of_le ?_ (sb u)
    simp only [three, _root_.sub_apply, _root_.add_apply, smul_apply]
  have inv_le (a : ℝ) (haK4 : K / 4 ≤ a) : (a ^ 2)⁻¹ ≤ 16 * δ := by
    rw [← inv_sq_quarter]
    have : 0 < K / 4 := by linarith only [hK]
    gcongr
  -- the change of the bond
  have bY : |Q (three (fun k => (1 - (k ^ 2)⁻¹) •
        (Rm k x - R k x - (Rm (K / 4) x - R (K / 4) x))) K' -
      three (fun k => (1 - (k ^ 2)⁻¹) •
        (Rm k x - R k x - (Rm (K / 4) x - R (K / 4) x))) K)| ≤
      200 * G ^ 2 * (2 * A * (8 * e) * (2 * A)) := by
    rw [hQa]
    have h8 : 0 ≤ 8 * e := by positivity
    refine abs_free_le h3 hside hw hΦ (mul_nonneg (mul_nonneg hA h8) hA)
      (oscBd_pairOp hc w h8 fun u => ?_)
    have step (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbK : b ≤ K')
        (haK : a ≤ K) (haK4 : K / 4 ≤ a) :
        ((Rm b x u - R b x u) - (Rm a x u - R a x u)).osc ≤ e * ‖u‖ := by
      refine (ms a b ha hab hb hbK x u hx).trans ?_
      have a0 : 0 ≤ a := zero_le_one.trans ha
      have q2 : (ε * a) ^ 3 ≤ (ε * K) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg hε a0) (mul_le_mul_of_nonneg_left haK hε) 3
      have q3 : 0 ≤ M * (ε + (ε * K) ^ 3) := by positivity
      calc _ ≤ M * (ε + (ε * K) ^ 3) * (16 * δ) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl q2) hM) (inv_le a haK4)
              (inv_nonneg.2 (sq_nonneg a)) q3) (norm_nonneg u)
        _ = _ := by rw [he]; ring
    have := osc_three_le (e := e * ‖u‖) hK hle (fun k => Rm k x u - R k x u)
      (step K K' (by linarith only [hK]) hle hle2 le_rfl le_rfl (by linarith only [hK]))
      (step (K / 2) (K' / 2) (by linarith only [hK]) (by linarith only [hle])
        (by linarith only [hle2]) (by linarith only [hK, hle]) (by linarith only [hK])
        (by linarith only [hK]))
      (step (K / 4) (K' / 4) (by linarith only [hK]) (by linarith only [hle])
        (by linarith only [hle2]) (by linarith only [hK, hle]) (by linarith only [hK]) le_rfl)
      (step (K / 4) (K / 2) (by linarith only [hK]) (by linarith only [hK])
        (by linarith only [hK]) (by linarith only [hK, hle]) (by linarith only [hK]) le_rfl)
      (step (K / 2) K (by linarith only [hK]) (by linarith only [hK]) (by linarith only [hK]) hle
        (by linarith only [hK]) (by linarith only [hK]))
    rw [mul_assoc]
    refine le_of_eq_of_le ?_ this
    simp only [three, _root_.sub_apply, _root_.add_apply, smul_apply]
  -- the change of the functionals
  have bE (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbK : b ≤ K')
      (haK4 : K / 4 ≤ a) : |(1 - (b ^ 2)⁻¹) * E b - (1 - (a ^ 2)⁻¹) * E a| ≤
        8000 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * δ := by
    refine (abs_change_le hc (lv a b ha hab hb hbK) (cl a ha (hab.trans hbK))
      (cl b (ha.trans hab) hbK) hH hε hab hw hx hΦ).trans ?_
    have q2 : 0 ≤ 500 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 := by positivity
    calc _ ≤ 500 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * (16 * δ) :=
          mul_le_mul_of_nonneg_left (inv_le a haK4) q2
      _ = _ := by ring
  have bD : |three (fun k => (1 - (k ^ 2)⁻¹) * E k) K' -
      three (fun k => (1 - (k ^ 2)⁻¹) * E k) K| ≤
      16000 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * δ := by
    have c0 := bE K K' (by linarith only [hK]) hle hle2 le_rfl (by linarith only [hK])
    have c1 := bE (K / 2) (K' / 2) (by linarith only [hK]) (by linarith only [hle])
      (by linarith only [hle2]) (by linarith only [hK, hle]) (by linarith only [hK])
    have c2 := bE (K / 4) (K' / 4) (by linarith only [hK]) (by linarith only [hle])
      (by linarith only [hle2]) (by linarith only [hK, hle]) le_rfl
    simp only [three, smul_eq_mul]
    exact (abs_three_sub_le c0 c1 c2).trans_eq (by ring)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add bX bY) bD).trans (le_of_eq ?_)
  rw [he]
  ring

end PlanarDrift.FlowPairThree
