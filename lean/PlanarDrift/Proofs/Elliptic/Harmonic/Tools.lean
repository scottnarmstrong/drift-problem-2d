module

public import PlanarDrift.Proofs.Elliptic.Harmonic.Classical
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Elliptic.Restrict
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Tools for Proposition 6.9, §6.5: the interior bounds of the solution with constant
coefficients, §6.5, the norm of order `1/10` of a Lipschitz field and of a field minus its average
in a small square, (6.16), and the products with a Hölder continuous field. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.HarmonicSq

open Norms

variable {z : Plane} {l : ℝ}

/-! ### Interior bounds -/

lemma ball_subset_square {x y : Plane} {a : ℝ} (hy : y ∈ openSquare x (a / 2)) :
    Metric.ball y (a / 4) ⊆ openSquare x a := by
  intro w hw i
  have h1 : |w i - y i| < a / 4 := by
    simpa using (PiLp.norm_apply_le (w - y) i).trans_lt (mem_ball_iff_norm.1 hw)
  have h2 := hy i
  have h3 := abs_sub_le (w i) (y i) (x i)
  linarith

/-- The bounds of `f̄` and of its derivatives up to order two, §6.5. -/
theorem exists_interior_bounds {κ : ℝ} (hκ : 0 < κ) : ∃ B : ℝ, 0 < B ∧
    ∀ (z x : Plane) (l σ c₃ M : ℝ) (h : Plane → ℝ), 0 < l → σ ∈ Icc (1 / 2 : ℝ) 2 →
      |c₃| * l ^ 2 ≤ 90 → 0 ≤ M → openSquare x (κ * l) ⊆ openSquare z l →
      ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z l) →
      (∀ y ∈ openSquare z l, -(σ * Δ h y) = c₃ * h y) → IsH1 (openSquare z l) h (∇ h) →
      avgNorm 2 z l h ≤ ENNReal.ofReal M → ∀ y ∈ openSquare x (κ * l / 2),
        |h y| ≤ B * M ∧ ‖∇ h y‖ ≤ B * M / l ∧ ‖iteratedFDeriv ℝ 2 h y‖ ≤ B * M / l ^ 2 := by
  obtain ⟨C, HC⟩ := Bg.InteriorDerivatives.proof (12 * κ ^ 2)
  set b : ℕ → ℝ := fun n => |C n| / (κ / 4) ^ (n + 1) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by positivity
  refine ⟨b 0 + b 1 + b 2 + 1, by linarith [hb0 0, hb0 1, hb0 2], ?_⟩
  intro z x l σ c₃ M h hl hσ h3 hM hsub hh heq hH hn y hy
  have hU := isOpen_openSquare z l
  have hσ0 : 0 < σ := by linarith [hσ.1]
  obtain ⟨v, hv, hvh, -, hd⟩ := HC _ (-c₃ / σ) h hU hH.memLp fun φ hφ =>
    integral_distribution hσ0 hH (fun ψ hψ => weak_of_classical hU hh heq hH.gradMemLp hψ) hφ
  have hEq : EqOn v h (openSquare z l) :=
    Measure.eqOn_open_of_ae_eq hvh hU hv.continuousOn hh.continuousOn
  have hball : Metric.ball y (κ * l / 4) ⊆ openSquare z l := (ball_subset_square hy).trans hsub
  have hyU : y ∈ openSquare z l := hball (Metric.mem_ball_self (by positivity))
  have hev : v =ᶠ[𝓝 y] h := hEq.eventuallyEq_of_mem (hU.mem_nhds hyU)
  have hμ : |-c₃ / σ| * (κ * l / 4) ^ 2 ≤ 12 * κ ^ 2 := by
    have e1 : |-c₃ / σ| ≤ 2 * |c₃| := by
      rw [abs_div, abs_neg, abs_of_pos hσ0, div_le_iff₀ hσ0]
      nlinarith [abs_nonneg c₃, hσ.1]
    calc _ ≤ 2 * |c₃| * (κ * l / 4) ^ 2 := by gcongr
      _ = |c₃| * l ^ 2 * (κ ^ 2 / 8) := by ring
      _ ≤ 90 * (κ ^ 2 / 8) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg κ]
  have hint : √(∫ w in Metric.ball y (κ * l / 4), h w ^ 2) ≤ l * M := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have e1 := Contraction.average_sq_le hl hH.memLp hM hn
    rw [setAverage_eq_integral, NormsGrid.integral_squareMeasure z hl, smul_eq_mul,
      inv_mul_le_iff₀ (by positivity)] at e1
    simp only [Real.norm_eq_abs, sq_abs] at e1
    refine le_trans ?_ (e1.trans (le_of_eq (by ring)))
    exact setIntegral_mono_set hH.memLp.integrable_sq (.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallySubset hball)
  have key : ∀ n, ‖iteratedFDeriv ℝ n h y‖ ≤ b n * M / l ^ n := fun n => by
    rw [← (hev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (hd n y (κ * l / 4) (by positivity) hball hμ).trans ?_
    calc _ ≤ |C n| / (κ * l / 4) ^ (n + 1) * (l * M) :=
          mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) hint
            (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
          have e : κ * l / 4 = κ / 4 * l := by ring
          simp only [hb]
          rw [e, mul_pow (κ / 4) l]
          field_simp
          ring
  have fin : ∀ n, b n ≤ b 0 + b 1 + b 2 + 1 →
      ‖iteratedFDeriv ℝ n h y‖ ≤ (b 0 + b 1 + b 2 + 1) * M / l ^ n := fun n hn =>
    (key n).trans (by gcongr)
  refine ⟨?_, ?_, fin 2 (by linarith [hb0 0, hb0 1])⟩
  · have := fin 0 (by linarith [hb0 1, hb0 2])
    simpa using this
  · rw [Basic.norm_gradient_eq_iteratedFDeriv]
    simpa using fin 1 (by linarith [hb0 0, hb0 2])

/-! ### Norms of order `1/10` -/

/-- The norm of order `1/10` of a bounded Lipschitz continuous field. -/
theorem exists_posNorm_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l a Λ : ℝ)
    (Ψ : Plane → Plane), 0 < l → 0 ≤ a → 0 ≤ Λ → (∀ x ∈ openSquare z l, ‖Ψ x‖ ≤ a) →
    (∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖Ψ x - Ψ y‖ ≤ Λ * ‖x - y‖) →
    posNorm (1 / 10) z l Ψ ≤ ENNReal.ofReal (C * (a + l * Λ)) := by
  obtain ⟨C, hC, h⟩ := TK.PosOfDecay.proof (1 / 10) 1 (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC, fun z l a Λ Ψ hl ha hΛ h0 h1 => ((h Plane z l hl Ψ).2).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hl.le]
  refine mul_le_mul_right (add_le_add (iSup₂_le fun x hx => ?_) ?_) _
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h0 x hx)
  · rw [Real.rpow_one]
    refine mul_le_mul_right (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) _
    rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hΛ]
    exact ENNReal.ofReal_le_ofReal (h1 x hx y hy)

/-- The seminorm controls the norm of the difference to the average. -/
theorem posNorm_sub_average (hl : 0 < l) (s : ℝ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    posNorm s z l (fun x => g x - ⨍ y in openSquare z l, g y) ≤ 2 * fracSemi s z l g := by
  refine NormsGrid.le_of_sq_le ?_
  rw [NormsGrid.posNorm_sq, NormsGrid.fracSq_sub_const hl s _ hg, mul_pow, NormsGrid.fracSemi_sq]
  have h0 : avgNorm 2 z l (fun x => g x - ⨍ y in openSquare z l, g y) ^ 2 ≤ fracSq s z l g := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    rw [avgNorm_congr (g := fun x => g x - cellMean z l 0 g x)]
    · simp
    · filter_upwards [ae_restrict_mem (isOpen_openSquare z l).measurableSet] with x hx
      rw [NormsGrid.cellMean_zero_of_mem hl g hx]
  calc _ ≤ fracSq s z l g + fracSq s z l g := add_le_add h0 le_rfl
    _ = 2 * fracSq s z l g := (two_mul _).symm
    _ ≤ 2 ^ 2 * fracSq s z l g := mul_le_mul' (by norm_num) le_rfl

/-- The field `𝐆_ℓ` of §6.5, with its bound from (6.16). -/
theorem exists_posNorm_small : ∃ C : ℝ, 0 < C ∧ ∀ (z x : Plane) (l l' T : ℝ) (G : Plane → Plane),
    0 < l → 0 < l' → openSquare x l' ⊆ openSquare z l →
    MemLp G 2 (volume.restrict (openSquare z l)) →
    ENNReal.ofReal l * posNorm (1 / 10) z l G ≤ ENNReal.ofReal T →
    ENNReal.ofReal l' * posNorm (1 / 10) x l' (fun y => G y - ⨍ w in openSquare x l', G w) ≤
      ENNReal.ofReal (C * (l' / l) ^ (1 / 10 : ℝ) * T) := by
  obtain ⟨C, hC, hSc⟩ := TK.Scaling.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, fun z x l l' T G hl hl' hsub hG hT => ?_⟩
  have hGV := hG.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h4 := (hSc Plane z x l l' hl hl' hsub G).trans
    (mul_le_mul_right (fracSemi_le_posNorm (1 / 10) G) _)
  calc _ ≤ ENNReal.ofReal l' * (2 * fracSemi (1 / 10) x l' G) :=
        mul_le_mul_right (posNorm_sub_average hl' _ hGV) _
    _ = 2 * (ENNReal.ofReal l' * fracSemi (1 / 10) x l' G) := by ring
    _ ≤ 2 * (ENNReal.ofReal (C * l * (l' / l) ^ (1 / 10 : ℝ)) * posNorm (1 / 10) z l G) :=
        mul_le_mul_right h4 _
    _ = ENNReal.ofReal (2 * C * (l' / l) ^ (1 / 10 : ℝ)) *
          (ENNReal.ofReal l * posNorm (1 / 10) z l G) := by
        have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity) (q := T)]
        exact mul_le_mul_right hT _

/-! ### Products with a Hölder continuous field -/

lemma holderNorm_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (T : E → F) (h0 : ∀ v, ‖T v‖ = ‖v‖) (h1 : ∀ v w, ‖T v - T w‖ = ‖v - w‖) (α : ℝ)
    (e : Plane → E) : holderNorm α z l (fun x => T (e x)) = holderNorm α z l e := by
  simp only [holderNorm, ← ofReal_norm, h0, h1]

/-- (6.12) for `f 𝐞` and for `𝐞 · p`, with `α = 1/8`. -/
theorem exists_products : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ) (e : Plane → Plane), 0 < l →
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
    (∀ f : Plane → ℝ, posNorm (1 / 10) z l (fun x => f x • e x) ≤
      ENNReal.ofReal (C * K) * posNorm (1 / 10) z l f) ∧
    ∀ p : Plane → Plane, negNorm (1 / 10) z l (fun x => ⟪e x, p x⟫) ≤
      ENNReal.ofReal (C * K) * negNorm (1 / 10) z l p := by
  obtain ⟨C, hC, h⟩ := TK.Product.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, fun z l K e hl he => ⟨fun f => ?_, fun p => ?_⟩⟩
  · refine (h ℝ Plane z l K hl (fun x => ContinuousLinearMap.toSpanSingleton ℝ (e x)) ?_ f).1
    refine (holderNorm_isometry (fun v => ContinuousLinearMap.toSpanSingleton ℝ v)
      (fun v => ?_) (fun v w => ?_) _ e).trans_le he
    · exact ContinuousLinearMap.norm_toSpanSingleton v
    · rw [← ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℝ) (v - w)]
      congr 1; ext; simp
  · refine (h Plane ℝ z l K hl (fun x => innerSL ℝ (e x)) ?_ p).2
    exact (holderNorm_isometry (fun v : Plane => innerSL ℝ v) (fun v => innerSL_apply_norm ℝ v)
      (fun v w => by rw [← map_sub, innerSL_apply_norm]) _ e).trans_le he

/-- A field with a finite Hölder norm is bounded and continuous. -/
lemma holder_regular (hl : 0 < l) {K : ℝ} (hK : 0 ≤ K) {e : Plane → Plane}
    (h : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K) :
    AEStronglyMeasurable e (volume.restrict (openSquare z l)) ∧
      ∀ᵐ x ∂volume.restrict (openSquare z l), ‖e x‖ ≤ K := by
  obtain ⟨h1, h2⟩ := holderNorm_bounds hl hK h
  have hm := (isOpen_openSquare z l).measurableSet
  refine ⟨ContinuousOn.aestronglyMeasurable (fun x hx => ?_) hm, ae_restrict_of_forall_mem hm h1⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy => h2 y hy x hx) ?_
  have hc : Continuous fun y : Plane => K * (‖y - x‖ / l) ^ (1 / 8 : ℝ) :=
    continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num))
  have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := openSquare z l))
  simpa using this

end PlanarDrift.HarmonicSq
