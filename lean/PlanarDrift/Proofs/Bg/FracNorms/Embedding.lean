module

public import PlanarDrift.Proofs.Bg.Triadic.Multiscale
public import PlanarDrift.Proofs.Bg.FracNorms.Cells

/-! Target `Bg.FracLp`, node `b.frac.products` (§6.4, §12.3): the embeddings of the spaces
of orders `s` and `1-s` in `L^q`, with the rates for the distances from the averages, which
`Bg.FracMul` uses. The differences of the averages of consecutive generations are constant on
cells. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace FracNorms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {z : Plane}
  {l : ℝ}

/-- One step from the generation `j` to the next one, in `L^q`. -/
lemma avgNorm_step_le (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt) (hl : 0 < l) {q t : ℝ}
    (hq : 2 ≤ q) (ht : 0 < t) {F : Plane → E} (hF : MemLp F 2 (volume.restrict (openSquare z l)))
    {A : ℝ≥0∞} (hA : ∀ i : ℕ, avgNorm 2 z l (fun x => F x - cellMean z l i F x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(t * i))) * A) (j : ℕ) :
    avgNorm (ENNReal.ofReal q) z l (fun x => cellMean z l (j + 1) F x - cellMean z l j F x) ≤
      ENNReal.ofReal (6 * (3 : ℝ) ^ (-((t - (1 - 2 / q)) * j))) * A := by
  obtain ⟨-, h2, -, h4, -, -⟩ := hM E z l F F hl hF hF
  have hc : cellMean z l (j + 1) (fun x => cellMean z l (j + 1) F x - cellMean z l j F x)
      =ᵐ[volume] fun x => cellMean z l (j + 1) F x - cellMean z l j F x := by
    rw [cellMean_sub hC hl _ (h2 _).1 (h2 _).1]
    filter_upwards [h4 (j + 1) (j + 1) le_rfl, h4 j (j + 1) (Nat.le_succ j)] with x h h'
    rw [h, h']
  refine (avgNorm_le_of_const hC hl hq (j + 1) hc).trans ?_
  have h3 : avgNorm 2 z l (fun x => cellMean z l (j + 1) F x - cellMean z l j F x) ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(t * j))) * A := by
    have e : (fun x => cellMean z l (j + 1) F x - cellMean z l j F x) =
        (fun x => F x - cellMean z l j F x) - fun x => F x - cellMean z l (j + 1) F x := by
      funext x; simp
    rw [e, avgNorm]
    refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (hA j) (hA (j + 1))).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    gcongr
    · norm_num
    · exact Nat.le_succ j
  refine (mul_le_mul' le_rfl h3).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hq0 : 0 < q := by linarith
  have h1 : (3 : ℝ) ^ (1 - 2 / q) ≤ 3 := by
    conv_rhs => rw [← Real.rpow_one 3]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show 0 < 2 / q by positivity])
  calc (3 : ℝ) ^ ((1 - 2 / q) * ((j + 1 : ℕ) : ℝ)) * (2 * 3 ^ (-(t * j)))
      = 2 * (3 : ℝ) ^ (1 - 2 / q) * 3 ^ (-((t - (1 - 2 / q)) * j)) := by
        rw [show -((t - (1 - 2 / q)) * j) = (1 - 2 / q) * j + -(t * j) by ring,
          Real.rpow_add (by norm_num), Nat.cast_add_one, mul_add, mul_one,
          Real.rpow_add (by norm_num)]
        ring
    _ ≤ 2 * 3 * 3 ^ (-((t - (1 - 2 / q)) * j)) := by gcongr
    _ = _ := by norm_num

/-- The rate in `L^q` from the rate in `L²`. -/
lemma exists_avgNorm_tail (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt) {q t : ℝ} (hq : 2 ≤ q)
    (htq : 1 - 2 / q < t) : ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [CompleteSpace E] (z : Plane) (l : ℝ) (F : Plane → E) (A : ℝ≥0∞),
      0 < l → MemLp F 2 (volume.restrict (openSquare z l)) →
      (∀ i : ℕ, avgNorm 2 z l (fun x => F x - cellMean z l i F x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(t * i))) * A) →
      ∀ i : ℕ, avgNorm (ENNReal.ofReal q) z l (fun x => F x - cellMean z l i F x) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((t - (1 - 2 / q)) * i))) * A := by
  have hq0 : 0 < q := by linarith
  have ht : 0 < t := lt_of_le_of_lt (by rw [sub_nonneg, div_le_one hq0]; exact hq) htq
  set δ := t - (1 - 2 / q) with hδ
  have hδ0 : 0 < δ := sub_pos.2 htq
  have hr1 : (3 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < (3 : ℝ) ^ (-δ) := by positivity
  have hpow : ∀ i : ℕ, (3 : ℝ) ^ (-(δ * i)) = ((3 : ℝ) ^ (-δ)) ^ i := fun i => by
    rw [← neg_mul, Real.rpow_mul_natCast (by norm_num)]
  refine ⟨6 * (1 - (3 : ℝ) ^ (-δ))⁻¹, mul_pos (by norm_num) (inv_pos.2 (by linarith)),
    fun E _ _ _ z l F A hl hF hA i => ?_⟩
  obtain ⟨-, h2, -, -, -, h6⟩ := hM E z l F F hl hF hF
  have h2' : ∀ i, MemLp (cellMean z l i F) 2 (squareMeasure z l) := fun i =>
    (Norms.memLp_squareMeasure_iff hl).2 (h2 i).1
  have hq1 : 1 ≤ ENNReal.ofReal q := by rw [ENNReal.one_le_ofReal]; linarith
  have step : ∀ n : ℕ, avgNorm (ENNReal.ofReal q) z l
      (fun x => cellMean z l (i + n) F x - cellMean z l i F x) ≤
        ENNReal.ofReal (∑ k ∈ Finset.range n, 6 * ((3 : ℝ) ^ (-δ)) ^ (i + k)) * A := by
    intro n
    induction n with
    | zero => simp [avgNorm]
    | succ n ih =>
      have e : (fun x => cellMean z l (i + (n + 1)) F x - cellMean z l i F x) =
          (fun x => cellMean z l (i + n + 1) F x - cellMean z l (i + n) F x) +
            fun x => cellMean z l (i + n) F x - cellMean z l i F x := by
        funext x; simp [add_assoc]
      rw [e, avgNorm]
      refine (eLpNorm_add_le hq1).trans
        ((add_le_add (avgNorm_step_le hC hM hl hq ht hF hA (i + n)) ih).trans ?_)
      rw [← hδ, hpow, ← add_mul, ← ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity), Finset.sum_range_succ, add_comm]
  have bound : ∀ n : ℕ, eLpNorm (fun x => cellMean z l (i + n) F x - cellMean z l i F x)
      (ENNReal.ofReal q) (squareMeasure z l) ≤
        ENNReal.ofReal (6 * (1 - (3 : ℝ) ^ (-δ))⁻¹ * (3 : ℝ) ^ (-(δ * i))) * A := by
    intro n
    refine (step n).trans ?_
    gcongr
    simp_rw [pow_add, ← mul_assoc]
    rw [← Finset.mul_sum, hpow]
    have h := (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range n)
      fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one hr0.le hr1] at h
    calc 6 * ((3 : ℝ) ^ (-δ)) ^ i * ∑ k ∈ Finset.range n, ((3 : ℝ) ^ (-δ)) ^ k
        ≤ 6 * ((3 : ℝ) ^ (-δ)) ^ i * (1 - (3 : ℝ) ^ (-δ))⁻¹ := by gcongr
      _ = _ := by ring
  refine eLpNorm_le_of_tendstoInMeasure (u := atTop) (Eventually.of_forall bound)
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_)
    fun n => ((h2' _).sub (h2' _)).aestronglyMeasurable
  refine (h6.comp (tendsto_add_atTop_nat i)).congr fun n => ?_
  rw [Function.comp, avgNorm, ← eLpNorm_neg]
  congr 1
  funext x
  simp [add_comm i n]

omit [CompleteSpace E] in
/-- The rate in `L²` from the norm of order `s`. -/
lemma avgNorm_sub_cellMean_le_posNorm (s : ℝ) (Ψ : Plane → E) (i : ℕ) :
    avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(s * i))) * posNorm s z l Ψ := by
  have h : ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
      avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2 ≤ posNorm s z l Ψ ^ 2 := by
    rw [posNorm_sq, fracSq]
    exact (ENNReal.le_tsum (f := fun i : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
      avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2) i).trans le_add_self
  refine le_of_sq_le ?_
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
  calc _ = ENNReal.ofReal ((3 : ℝ) ^ (-(s * i) * (2 : ℕ))) * (ENNReal.ofReal
          ((3 : ℝ) ^ (2 * s * i)) * avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
        push_cast
        rw [show -(s * i) * 2 + 2 * s * i = 0 by ring]
        simp
    _ ≤ _ := by gcongr

/-- The rate in `L²` from the norm of order `1-s`. -/
lemma exists_funNorm_rate (hM : Bg.CellMean.Stmt) (hP : Bg.MultiscalePoincare.Stmt) {s : ℝ}
    (hs : 0 < s) (hs2 : s < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ) (f : Plane → ℝ)
      (p : Plane → Plane), 0 < l → IsH1 (openSquare z l) f p → ∀ i : ℕ,
      avgNorm 2 z l (fun x => f x - cellMean z l i f x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((1 - s) * i))) * (ENNReal.ofReal C * funNorm s z l f p) := by
  obtain ⟨C₀, h0⟩ := hP
  obtain ⟨C₁, h1⟩ := Bg.FracDuality.proof_of hM Plane s hs hs2
  set r := (3 : ℝ) ^ (-(1 - s)) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < r := by positivity
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 1) * r ^ j := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0.le])
    refine (a.add (summable_geometric_of_lt_one hr0.le hr1)).congr fun j => ?_
    ring
  set S := ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨|C₀| * |C₁| * S + 1, by positivity, fun z l f p hl hf i => ?_⟩
  have hpow : ∀ i : ℕ, (3 : ℝ) ^ (-((1 - s) * i)) = r ^ i := fun i => by
    rw [← neg_mul, Real.rpow_mul_natCast (by norm_num)]
  set N := negNorm s z l p with hN
  refine ((h0 z l f p hl).1 hf i).trans ?_
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) *
      avgNorm 2 z l (cellMean z l (i + j) p) ≤
        ENNReal.ofReal (|C₁| * r ^ i * (((j : ℝ) + 1) * r ^ j)) * N := by
    intro j
    refine (mul_le_mul' le_rfl ((h1 z l p hl hf.gradMemLp).2 (i + j))).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have e : (3 : ℝ) ^ (s * ((i + j : ℕ) : ℝ)) = 3 ^ (i + j) * r ^ (i + j) := by
      rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [e]
    calc (j + 1) / 3 ^ (i + j) * (C₁ * ((3 : ℝ) ^ (i + j) * r ^ (i + j)))
        = C₁ * (r ^ i * (((j : ℝ) + 1) * r ^ j)) := by rw [pow_add r]; field_simp
      _ ≤ |C₁| * (r ^ i * (((j : ℝ) + 1) * r ^ j)) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal (|C₀| * l) *
        ∑' j : ℕ, ENNReal.ofReal (|C₁| * r ^ i * (((j : ℝ) + 1) * r ^ j)) * N := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.tsum_le_tsum hterm)
        gcongr
        exact le_abs_self _
    _ = ENNReal.ofReal (|C₀| * l) * (ENNReal.ofReal (|C₁| * r ^ i * S) * N) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (hsum.mul_left _), tsum_mul_left]
    _ = ENNReal.ofReal (r ^ i) * (ENNReal.ofReal (|C₀| * |C₁| * S) * (ENNReal.ofReal l * N)) := by
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ ≤ _ := by
        rw [hpow]
        gcongr
        · linarith
        · exact le_add_self

/-- The embedding from the rate, for the field itself. -/
lemma avgNorm_le_of_tail (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt) (hl : 0 < l) {q : ℝ}
    (hq : 2 ≤ q) {F : Plane → E} (hF : MemLp F 2 (volume.restrict (openSquare z l))) :
    avgNorm (ENNReal.ofReal q) z l F ≤ avgNorm 2 z l F +
      avgNorm (ENNReal.ofReal q) z l (fun x => F x - cellMean z l 0 F x) := by
  obtain ⟨-, -, -, h4, -, -⟩ := hM E z l F F hl hF hF
  have e : F = cellMean z l 0 F + fun x => F x - cellMean z l 0 F x := by funext x; simp
  have hq1 : 1 ≤ ENNReal.ofReal q := by rw [ENNReal.one_le_ofReal]; linarith
  conv_lhs => rw [e, avgNorm]
  refine (eLpNorm_add_le hq1).trans (add_le_add ?_ le_rfl)
  have h := avgNorm_le_of_const hC hl hq 0 (h4 0 0 le_rfl)
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
  exact h.trans (avgNorm_cellMean_le hM hl hF 0)

end FracNorms

open FracNorms in
/-- `b.frac.products`, the embeddings. -/
theorem Bg.FracLp.proof_of (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt)
    (hP : Bg.MultiscalePoincare.Stmt) : Bg.FracLp.Stmt := by
  intro s q hs hs2 hq
  have hq0 : 0 < q := by linarith
  have key : ∀ t : ℝ, 1 - 2 / q < t → ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [CompleteSpace E] (z : Plane) (l : ℝ) (F : Plane → E) (A : ℝ≥0∞),
      0 < l → MemLp F 2 (volume.restrict (openSquare z l)) → avgNorm 2 z l F ≤ A →
      (∀ i : ℕ, avgNorm 2 z l (fun x => F x - cellMean z l i F x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(t * i))) * A) →
      avgNorm (ENNReal.ofReal q) z l F ≤ ENNReal.ofReal C * A := by
    intro t ht
    obtain ⟨C, hC0, h⟩ := exists_avgNorm_tail hC hM hq ht
    refine ⟨1 + C, by positivity, fun E _ _ _ z l F A hl hF hFA hA => ?_⟩
    refine (avgNorm_le_of_tail hC hM hl hq hF).trans
      ((add_le_add hFA (h E z l F A hl hF hA 0)).trans ?_)
    rw [ENNReal.ofReal_add zero_le_one hC0.le, add_mul]
    simp
  have h1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (z : Plane) (l : ℝ), 0 < l → q < 2 / (1 - s) →
      ∀ Ψ : Plane → Plane, MemLp Ψ 2 (volume.restrict (openSquare z l)) →
      avgNorm (ENNReal.ofReal q) z l Ψ ≤ ENNReal.ofReal C₁ * posNorm s z l Ψ := by
    by_cases h : q < 2 / (1 - s)
    · obtain ⟨C, hC0, H⟩ := key s (by
        rw [lt_div_iff₀ (by linarith)] at h
        rw [sub_lt_comm, lt_div_iff₀ hq0]; linarith)
      exact ⟨C, hC0, fun z l hl _ Ψ hΨ => H Plane z l Ψ _ hl hΨ (Norms.avgNorm_le_posNorm s Ψ)
        (avgNorm_sub_cellMean_le_posNorm s Ψ)⟩
    · exact ⟨1, one_pos, fun _ _ _ h' => absurd h' h⟩
  have h2 : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (z : Plane) (l : ℝ), 0 < l → q < 2 / s →
      ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
      avgNorm (ENNReal.ofReal q) z l f ≤ ENNReal.ofReal C₂ * funNorm s z l f p := by
    by_cases h : q < 2 / s
    · obtain ⟨C, hC0, H⟩ := key (1 - s) (by
        rw [lt_div_iff₀ hs] at h
        have : s < 2 / q := by rw [lt_div_iff₀ hq0]; linarith
        linarith)
      obtain ⟨D, hD0, HD⟩ := exists_funNorm_rate hM hP hs hs2
      refine ⟨C * (1 + D), by positivity, fun z l hl _ f p hf => ?_⟩
      rw [ENNReal.ofReal_mul hC0.le, mul_assoc]
      refine H ℝ z l f _ hl hf.memLp ?_ fun i => (HD z l f p hl hf i).trans ?_
      · refine le_trans (le_add_right le_rfl : _ ≤ funNorm s z l f p)
          (le_mul_of_one_le_left' ?_)
        rw [ENNReal.one_le_ofReal]; linarith
      · gcongr
        linarith
    · exact ⟨1, one_pos, fun _ _ _ h' => absurd h' h⟩
  obtain ⟨C₁, h1p, h1⟩ := h1
  obtain ⟨C₂, h2p, h2⟩ := h2
  refine ⟨C₁ + C₂, fun z l hl => ⟨fun h Ψ hΨ => (h1 z l hl h Ψ hΨ).trans ?_,
    fun h f p hf => (h2 z l hl h f p hf).trans ?_⟩⟩
  · gcongr; linarith
  · gcongr; linarith

/-- `b.frac.products`, the embeddings. -/
theorem Bg.FracLp.proof : Bg.FracLp.Stmt :=
  Bg.FracLp.proof_of Bg.Cells.proof Bg.CellMean.proof Bg.MultiscalePoincare.proof

end PlanarDrift
