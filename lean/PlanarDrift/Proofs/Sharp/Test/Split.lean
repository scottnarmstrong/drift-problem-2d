module

public import PlanarDrift.Proofs.Sharp.Test.AffineSolution
public import PlanarDrift.Proofs.Sharp.Test.SplitBounds
public import PlanarDrift.Proofs.Bg.SpacesNew.Local
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.Norms.Product
import PlanarDrift.Proofs.Bg.Hoelder.Iterate
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Disk

/-! `Sharp.Test.Split`, (13.3), §13.1. The integral of `SplitIdentity` is estimated for a
test function in one square `2B` with `9B ⊆ V`, from `Sharp.Test.InteriorCompare` in `9B` (which is
the hypothesis) and
`Sharp.Test.AffineSolution` in `□`. The excess of `9B` is at most `S d`; if `S d > 1`, the estimate
of `SplitBounds` is enough. Then a partition of unity. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Split

variable {V : Set Plane} {L₀ L σ d : ℝ} {ρ k : Plane → ℝ} {e : Plane → Plane}
  {u w : Plane → ℝ} {p q : Plane → Plane} {y : Plane} {l : ℝ}

/-- The normalized norm in a square from the norm in a larger set. -/
lemma avgNorm_le {f : Plane → ℝ} (hl : 0 < l) (h : openSquare y l ⊆ V) :
    avgNorm 2 y l f ≤ ENNReal.ofReal l⁻¹ * eLpNorm f 2 (volume.restrict V) := by
  refine ((eLpNorm_smul_measure_le _ f 2 _).trans (le_of_eq ?_)).trans
    (mul_le_mul_right (eLpNorm_mono_measure f (Measure.restrict_mono_set volume h)) _)
  rw [smul_eq_mul, Hoelder.volume_openSquare, ← ENNReal.ofReal_pow hl.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by simp)]
  congr 2
  rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma side_le {a : ℝ} (hl : 0 < l) (ha : 0 < a) (h : openSquare y l ⊆ openSquare 0 a) :
    l ≤ a := by
  have h1 := measureReal_mono h (Spaces.volume_openSquare_ne_top 0 a)
  rw [Hoelder.volume_real_openSquare _ hl.le, Hoelder.volume_real_openSquare _ ha.le] at h1
  exact (sq_le_sq₀ hl.le ha.le).1 h1

lemma le_div_of_mul_le (hl : 0 < l) {N : ℝ≥0∞} {X : ℝ}
    (h : ENNReal.ofReal l * N ≤ ENNReal.ofReal X) : N ≤ ENNReal.ofReal (X / l) := by
  rw [ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hl))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- The excess of a square in `□`, from `TK.SquaresCover` with the one square `□`. -/
lemma excess_sub_le {S : ℝ} (hS0 : 0 < S)
    (hS : ∀ (z : Plane) (l r σ δ : ℝ) (ρ k : Plane → ℝ) (I : Finset Plane), 0 < l →
      0 < r → 0 < σ → IsCoeff (openSquare z l) ρ k →
      (∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r)) →
      volume (openSquare z l \ ⋃ y ∈ I, openSquare y r) = 0 →
      (∀ y ∈ I, excess y r ρ k σ ≤ ENNReal.ofReal δ) →
      excess z l ρ k σ ≤ ENNReal.ofReal (S * δ * max 1 (r / l) ^ (1 / 96 : ℝ)))
    (h : Setting V L₀ L σ d ρ k e u w p q) (hl : 0 < l) (hy : openSquare y l ⊆ V) :
    excess y l ρ k σ ≤ ENNReal.ofReal (S * max 1 (3 * L₀ / l) ^ (1 / 96 : ℝ) * d) := by
  have hsub := hy.trans h.subset'
  refine (hS y l L σ d ρ k {0} hl h.side_pos (by linarith [h.σ_mem.1]) (h.isCoeff.mono hsub)
    ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · simp [sdiff_eq_empty.2 hsub]
  · simpa using h.excess_le
  · have := h.d_mem.1
    have := h.side.2
    calc S * d * max 1 (L / l) ^ (1 / 96 : ℝ)
        ≤ S * d * max 1 (3 * L₀ / l) ^ (1 / 96 : ℝ) := by gcongr
      _ = _ := by ring

/-- The norms of `u` and of `u - w` in a square in `V`. -/
lemma norms_le {A : ℝ} (hA0 : 0 < A) (h : Setting V L₀ L σ d ρ k e u w p q)
    (hA : avgNorm 2 0 L (fun x => w x - x 0) ≤ ENNReal.ofReal (A * d * L)) (hl : 0 < l)
    (hy : openSquare y l ⊆ V) :
    avgNorm 2 y l u ≤ ENNReal.ofReal (l⁻¹ * (1 + 9 * A * L₀ ^ 2) + L₀) ∧
      avgNorm 2 y l (fun x => u x - w x) ≤
        ENNReal.ofReal (d * (l⁻¹ * (1 + 9 * A * L₀ ^ 2) + L₀)) := by
  have hL₀ := h.pos
  have hL := h.side_pos
  have hd := h.d_mem.1
  have hd1 := h.d_mem.2
  have a1 : avgNorm 2 y l (fun x => u x - x 0) ≤ ENNReal.ofReal (l⁻¹ * d) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (avgNorm_le hl hy).trans (mul_le_mul_right h.close _)
  have a2 : avgNorm 2 y l (fun x : Plane => x 0) ≤ ENNReal.ofReal L₀ := by
    have := Norms.isProbabilityMeasure_squareMeasure (z := y) hl
    refine (eLpNorm_le_of_ae_bound (C := L₀) (by fun_prop) ?_).trans (by simp)
    refine Norms.ae_squareMeasure ?_
    filter_upwards [ae_restrict_mem (Spaces.isOpen_openSquare y l).measurableSet] with x hx
    have := h.subset (hy hx) 0
    simp only [PiLp.zero_apply, sub_zero] at this
    rw [Real.norm_eq_abs]
    linarith
  have a3 : avgNorm 2 y l (fun x => w x - x 0) ≤ ENNReal.ofReal (l⁻¹ * (9 * A * L₀ ^ 2) * d) := by
    refine (Norms.avgNorm_restrict hL hl (hy.trans h.subset') _).trans ?_
    refine (mul_le_mul_right hA _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc L / l * (A * d * L) = l⁻¹ * (A * L ^ 2) * d := by ring
      _ ≤ l⁻¹ * (A * (3 * L₀) ^ 2) * d := by gcongr; exact h.side.2
      _ = _ := by ring
  constructor
  · have h1 := (NormsGrid.avgNorm_add_le (z := y) (l := l) (fun x => u x - x 0)
      fun x => x 0).trans (add_le_add a1 a2)
    simp only [sub_add_cancel] at h1
    refine h1.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hL₀.le]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact hd1.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (NormsGrid.avgNorm_sub_le (z := y) (l := l) (fun x => u x - x 0)
      fun x => w x - x 0).trans (add_le_add a1 a3)
    simp only [sub_sub_sub_cancel_right] at h1
    refine h1.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ d * L₀ := by positivity
    linarith

/-- The estimate for a test function in one square `2B`, `9B ⊆ V`, for small `d`, §13.1. -/
theorem exists_local (hA : Sharp.Test.AffineSolution.Stmt) (hI : Sharp.Test.InteriorCompare.Stmt)
    (hL₀ : 0 < L₀) (hV : V ⊆ openSquare 0 L₀) (hl : 0 < l) (hl1 : l ≤ 1)
    (hy : openSquare y (9 * l) ⊆ V) {ψ : Plane → ℝ} (hψ : IsTest (openSquare y (2 * l)) ψ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (L σ d : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (u w : Plane → ℝ)
        (p q : Plane → Plane), Setting V L₀ L σ d ρ k e u w p q → d ≤ c →
        |∫ x in V, term σ ρ k e p q ψ x| ≤ C * d ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := hA
  obtain ⟨I, hI0, hI⟩ := hI
  obtain ⟨S₀, hS₀, hS⟩ := TK.SquaresCover.proof
  obtain ⟨B, hB, hP⟩ := InteriorAux.exists_products TK.Product.proof (s := 1 / 10) (by norm_num)
    (by norm_num)
  obtain ⟨K, hK, hN⟩ := exists_test_norms hψ (3 * L₀)
  have h9 : 9 * l ≤ L₀ := side_le (by positivity) hL₀ (hy.trans hV)
  have h2 : openSquare y (2 * l) ⊆ V := (Hoelder.openSquare_mono y (by linarith)).trans hy
  set S := S₀ * max 1 (3 * L₀ / (9 * l)) ^ (1 / 96 : ℝ) with hSd
  have hS0 : 0 < S := by positivity
  set M := (9 * l)⁻¹ * (1 + 9 * A * L₀ ^ 2) + L₀ with hMd
  have hM : 0 < M := by positivity
  refine ⟨S⁻¹, 4 * l * I * M * B * K + 9 * L₀ ^ 2 * (A * (B * K)) + 4 * l * I * S * M * K,
    by positivity, by positivity, fun L σ d ρ k e u w p q h hdS => ?_⟩
  have hL := h.side_pos
  have hd := h.d_mem.1
  have hSd1 : S * d ≤ 1 := by
    rw [← mul_inv_cancel₀ hS0.ne']; gcongr
  have hψV := hψ.mono h2
  have h9R := hy.trans h.subset'
  have hVm := h.isOpen.measurableSet
  have hRm := (Spaces.isOpen_openSquare 0 L).measurableSet
  obtain ⟨-, -, -, w1, w2, -⟩ := hA 0 L σ d ρ k hL h.isCoeff h.σ_mem h.d_mem h.excess_le w q
    h.isH1' h.sol' h.isH10
  obtain ⟨n1, n2⟩ := norms_le hA0 h w1 (by positivity : 0 < 9 * l) hy
  have hE := excess_sub_le hS₀ hS h (by positivity : 0 < 9 * l) hy
  have hol9 : ENNReal.ofReal l * holderNorm (1 / 8) y (9 * l) e ≤ ENNReal.ofReal d := by
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hl1)).trans
      ((Norms.holderNorm_restrict (by norm_num) (by positivity) ?_ h9R e).trans h.holder)
    exact h9.trans h.side.1
  have h9o := Spaces.isOpen_openSquare y (9 * l)
  obtain ⟨r1, r2⟩ := hI y l σ (S * d) d M ρ k e hl (h.isCoeff.mono h9R) h.σ_mem
    ⟨by positivity, hSd1⟩ h.d_mem hM.le hE hol9 u w p q (h.isH1.mono h9o hy)
    (h.isH1'.mono h9o h9R) (Hoelder.isWeakSol_mono h.sol hVm hy)
    (Hoelder.isWeakSol_mono h.sol' hRm h9R) n1 n2
  have r1 := le_div_of_mul_le hl r1
  have r2 := le_div_of_mul_le hl r2
  have h2l : 0 < 2 * l := by positivity
  have h2R : 2 * l ≤ 3 * L₀ := by linarith
  -- the norms of `ψ 𝐞`
  have m1 : posNorm (1 / 10) y (2 * l) (fun x => ψ x • e x) ≤ ENNReal.ofReal (B * d * K) := by
    have h1 := (hP y (2 * l) d h2l).1 e ψ ((Norms.holderNorm_restrict (by norm_num) h2l.le
      (by linarith [h.side.1]) (h2.trans h.subset') e).trans h.holder)
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (p := B * d) (by positivity)]
    exact mul_le_mul_right (hN y (2 * l) h2l h2R).1 _
  have m2 : posNorm (1 / 10) 0 L (fun x => ψ x • e x) ≤ ENNReal.ofReal (B * d * K) := by
    refine ((hP 0 L d hL).1 e ψ h.holder).trans ?_
    rw [ENNReal.ofReal_mul (p := B * d) (by positivity)]
    exact mul_le_mul_right (hN 0 L hL h.side.2).1 _
  have b1 := abs_setIntegral_le h2l (by positivity) (by positivity) r1 m1
  have b2 := abs_setIntegral_le hL (by positivity) (by positivity) w2 m2
  have b3 := abs_setIntegral_le h2l (by positivity) hK.le r2 (hN y (2 * l) h2l h2R).2
  -- the three integrals over `V`
  have hsm := h.restrict (h.memLp_smul (hψ.memLp 2 _))
  have := h.isFinite
  have hq := h.restrict h.isH1'.gradMemLp
  have i1 : Integrable (fun x => ⟪p x - q x, ψ x • e x⟫) (volume.restrict V) :=
    DirichletAux.integrable_inner (h.isH1.gradMemLp.sub hq) hsm
  have i2 : Integrable (fun x => ⟪q x - unitX, ψ x • e x⟫) (volume.restrict V) :=
    DirichletAux.integrable_inner (hq.sub (memLp_const unitX)) hsm
  have i3 := DirichletAux.integrable_inner h.memLp_diff (hψ.memLp_gradient 2 _)
  have e1 : ∀ x, term σ ρ k e p q ψ x = ⟪p x - q x, ψ x • e x⟫ +
      ⟪q x - unitX, ψ x • e x⟫ +
      ⟪flux ρ k p x - flux ρ k q x - σ • (p x - q x), ∇ ψ x⟫ := fun x => by
    rw [term, ← inner_add_left, sub_add_sub_cancel]
  have z1 : ∀ x ∉ openSquare y (2 * l), ψ x • e x = 0 := fun x hx => by
    rw [hψ.eq_zero_of_notMem hx, zero_smul]
  have z2 : ∀ {W : Set Plane}, openSquare y (2 * l) ⊆ W → ∀ F : Plane → Plane, ∀ x ∉ W,
      ⟪F x, ψ x • e x⟫ = 0 := fun hW F x hx => by
    rw [z1 x fun hx' => hx (hW hx'), inner_zero_right]
  have z3 : ∀ {W : Set Plane}, openSquare y (2 * l) ⊆ W → ∀ F : Plane → Plane, ∀ x ∉ W,
      ⟪F x, ∇ ψ x⟫ = 0 := fun hW F x hx => by
    rw [hψ.gradient_eq_zero_of_notMem fun hx' => hx (hW hx'), inner_zero_right]
  simp only [e1]
  have i12 : Integrable (fun x => ⟪p x - q x, ψ x • e x⟫ +
    ⟪q x - unitX, ψ x • e x⟫) (volume.restrict V) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
    setIntegral_congr_of_zero (z2 h2 fun x => p x - q x) (z2 subset_rfl _),
    setIntegral_congr_of_zero (z2 h2 fun x => q x - unitX) (z2 (h2.trans h.subset') _),
    setIntegral_congr_of_zero (z3 h2 fun x => flux ρ k p x - flux ρ k q x - σ • (p x - q x))
      (z3 subset_rfl _)]
  have c2 : L ^ 2 * (A * d * (B * d * K)) ≤ (3 * L₀) ^ 2 * (A * d * (B * d * K)) := by
    gcongr; exact h.side.2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add b1 (b2.trans c2))) b3).trans (le_of_eq ?_))
  field_simp
  ring

/-- The same for all `d ≤ 1`. -/
theorem exists_square (hA : Sharp.Test.AffineSolution.Stmt)
    (hI : Sharp.Test.InteriorCompare.Stmt) (hL₀ : 0 < L₀) (hV : V ⊆ openSquare 0 L₀) (hl : 0 < l)
    (hl1 : l ≤ 1) (hy : openSquare y (9 * l) ⊆ V) {ψ : Plane → ℝ}
    (hψ : IsTest (openSquare y (2 * l)) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L σ d : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (u w : Plane → ℝ)
        (p q : Plane → Plane), Setting V L₀ L σ d ρ k e u w p q →
        |∫ x in V, term σ ρ k e p q ψ x| ≤ C * d ^ 2 := by
  have hψV := hψ.mono ((Hoelder.openSquare_mono y (by linarith : 2 * l ≤ 9 * l)).trans hy)
  obtain ⟨c, C, hc, hC, h1⟩ := exists_local hA hI hL₀ hV hl hl1 hy hψ
  obtain ⟨C', hC', h2⟩ := exists_rough hA L₀ hψV
  refine ⟨C + C' / c, by positivity, fun L σ d ρ k e u w p q h => ?_⟩
  have hd := h.d_mem.1
  rcases le_total d c with hdc | hdc
  · refine (h1 L σ d ρ k e u w p q h hdc).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [← h.defectOf_eq hψV]
    refine (h2 L σ d ρ k e u w p q h).trans ?_
    have h3 : 1 ≤ d / c := (one_le_div hc).2 hdc
    calc C' * d ≤ C' * d * (d / c) := le_mul_of_one_le_right (by positivity) h3
      _ = C' / c * d ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC

end PlanarDrift.Split

namespace PlanarDrift

open Split

theorem Sharp.Test.Split.proof_of (hI : Sharp.Test.InteriorCompare.Stmt) :
    Sharp.Test.Split.Stmt := by
  intro V φ L₀ hV hL₀ hVL hφ
  have hsq : ∀ x : V, ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ openSquare x.1 (9 * l) ⊆ V := fun x => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hV x x.2
    refine ⟨min 1 (ε / 9), by positivity, min_le_left _ _, ?_⟩
    refine (square_subset_ball _ (by positivity)).trans ((Metric.ball_subset_ball ?_).trans h)
    linarith [min_le_right 1 (ε / 9)]
  choose l hl hl1 hsub using hsq
  obtain ⟨s, ψ, hψ, hsum⟩ := hφ.exists_sum (V := fun x : V => openSquare x.1 (2 * l x))
    (fun x => Spaces.isOpen_openSquare _ _)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Hoelder.self_mem_openSquare x (by linarith [hl ⟨x, hx⟩])⟩
  have hψ2 := fun x => (hψ x).mono inter_subset_right
  choose C hC h1 using fun x : V => exists_square Sharp.Test.AffineSolution.proof hI hL₀ hVL
    (hl x) (hl1 x) (hsub x) (hψ2 x)
  have hC0 : 0 ≤ ∑ x ∈ s, C x := Finset.sum_nonneg fun x _ => hC x
  refine ⟨∑ x ∈ s, C x + 1, by positivity, ?_⟩
  intro L σ d ρ k e hL hc hσ hd he hex hol u w p q hu hs hcl hw hs' hw0
  have h : Setting V L₀ L σ d ρ k e u w p q :=
    ⟨hV, hL₀, hVL, hL, hc, hσ, hd, he, hex, hol, hu, hs, hcl, hw, hs', hw0⟩
  change |defectOf V L σ ρ k e u q φ| ≤ _
  rw [h.defectOf_eq hφ, h.integral_term_sum s (fun x => (hψ x).mono inter_subset_left) hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun x _ => h1 x L σ d ρ k e u w p q h).trans ?_)
  rw [← Finset.sum_mul]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end PlanarDrift
