module

public import PlanarDrift.Proofs.Bg.FracNorms.Duality
public import PlanarDrift.Proofs.Bg.Triadic.Multiscale
public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Statements.Elliptic.Norms

/-! `TK.NormsGradient` and `TK.FunToPos` (Lemma 6.3 (i), §6.3; interpolation
with `L²`, §6.4), from the multiscale Poincaré inequality and the bound of the averages over cells
by the dual norm. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace NormsPf

open NormsGrid

variable {z : Plane} {l : ℝ}

/-- The sum over the generations with the weights of the multiscale Poincaré inequality. -/
lemma tsum_rate {s : ℝ} (hs : s < 1) : ∃ B : ℝ, 0 < B ∧ ∀ (D : ℝ) (N : ℝ≥0∞) (i : ℕ)
    (a : ℕ → ℝ≥0∞), 0 ≤ D → (∀ n, a n ≤ ENNReal.ofReal (D * 3 ^ (s * n)) * N) →
    ∑' j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) * a (i + j) ≤
      ENNReal.ofReal (D * B * 3 ^ (-((1 - s) * i))) * N := by
  set q : ℝ := (3 : ℝ) ^ (-(1 - s)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 1) * q ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq0])
    have h2 := summable_geometric_of_lt_one hq0 hq1
    simpa only [pow_one, add_mul, one_mul] using h1.add h2
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1) * q ^ j := fun j => by positivity
  refine ⟨∑' j : ℕ, ((j : ℝ) + 1) * q ^ j, hsum.tsum_pos hnn 0 (by simp), ?_⟩
  intro D N i a hD ha
  have key : ∀ j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) * a (i + j) ≤
      ENNReal.ofReal (D * 3 ^ (-((1 - s) * i))) * N * ENNReal.ofReal (((j : ℝ) + 1) * q ^ j) := by
    intro j
    refine (mul_le_mul' le_rfl (ha _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e : (3 : ℝ) ^ (s * ((i + j : ℕ) : ℝ)) =
        3 ^ (i + j) * (3 ^ (-((1 - s) * i)) * q ^ j) := by
      rw [hq, ← Real.rpow_natCast ((3 : ℝ) ^ (-(1 - s))), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast 3 (i + j), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e]
    field_simp
  refine (ENNReal.tsum_le_tsum key).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- Poincaré's inequality in the cells: `‖u - u_i‖ ≤ C 3^{-i} l ‖∇u‖`. -/
lemma poincare_cells (hM : Bg.MultiscalePoincare.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH1 (openSquare z l) u p → ∀ i : ℕ, avgNorm 2 z l (fun x => u x - cellMean z l i u x) ≤
      ENNReal.ofReal (C * l * 3 ^ (-(i : ℝ))) * avgNorm 2 z l p) ∧
    (IsH10 (openSquare z l) u p →
      avgNorm 2 z l u ≤ ENNReal.ofReal (C * l) * avgNorm 2 z l p) := by
  obtain ⟨C, hM⟩ := hM
  obtain ⟨B, hB, hr⟩ := tsum_rate (s := 0) one_pos
  refine ⟨(|C| + 1) * B, by positivity, fun z l hl u p => ?_⟩
  have hC : C * l ≤ (|C| + 1) * l := by nlinarith [le_abs_self C]
  have ha : MemLp p 2 (volume.restrict (openSquare z l)) → ∀ n : ℕ,
      avgNorm 2 z l (cellMean z l n p) ≤
        ENNReal.ofReal (1 * 3 ^ ((0 : ℝ) * n)) * avgNorm 2 z l p := fun hp n => by
    simpa using avgNorm_cellMean_le hl n hp
  constructor
  · intro hu i
    refine ((hM z l u p hl).1 hu i).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hC)
      (hr 1 _ i _ zero_le_one (ha hu.gradMemLp))).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [sub_zero, one_mul]
    ring
  · intro hu
    refine ((hM z l u p hl).2 hu).trans ?_
    have h := hr 1 _ 0 _ zero_le_one (ha hu.gradMemLp)
    simp only [zero_add] at h
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) h).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp
    ring

/-- `‖Ψ‖_{H^s} ≤ ‖Ψ‖ + [Ψ]_s`. -/
lemma posNorm_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ)
    (Ψ : Plane → E) : posNorm s z l Ψ ≤ avgNorm 2 z l Ψ + fracSemi s z l Ψ := by
  refine le_of_sq_le ?_
  rw [posNorm_sq, ← fracSemi_sq, add_sq, add_right_comm]
  exact le_self_add

/-- Young's inequality with a power, for the interpolation. -/
lemma young_pow {θ C₀ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hC₀ : 0 < C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ ε a M : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ a → 0 ≤ M →
      C₀ * (a ^ (1 - θ) * M ^ θ) ≤ ε * M + C * ε ^ (-C) * a := by
  have h1' : 0 < 1 - θ := by linarith
  set τ : ℝ := θ / (1 - θ) with hτ
  have hτ0 : 0 < τ := by positivity
  set A : ℝ := C₀ * C₀ ^ τ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A + τ, by positivity, fun ε a M hε hε1 ha hM => ?_⟩
  set δ : ℝ := ε / C₀ with hδ
  have hδ0 : 0 < δ := by positivity
  have hCε : C₀ * δ = ε := by rw [hδ]; field_simp
  have hbig : A * ε ^ (-τ) ≤ (A + τ) * ε ^ (-(A + τ)) :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith))
      (by positivity) (by positivity)
  rcases le_total a (δ ^ (1 / (1 - θ)) * M) with h | h
  · have h2 : a ^ (1 - θ) * M ^ θ ≤ δ * M := by
      calc a ^ (1 - θ) * M ^ θ ≤ (δ ^ (1 / (1 - θ)) * M) ^ (1 - θ) * M ^ θ := by gcongr
        _ = δ * M := by
          rw [Real.mul_rpow (by positivity) hM, ← Real.rpow_mul hδ0.le,
            one_div_mul_cancel h1'.ne', Real.rpow_one, mul_assoc, ← Real.rpow_add' hM (by simp)]
          simp
    calc C₀ * (a ^ (1 - θ) * M ^ θ) ≤ C₀ * (δ * M) := by gcongr
      _ = ε * M := by rw [← mul_assoc, hCε]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h3 : M ≤ δ ^ (-(1 / (1 - θ))) * a := by
      rw [Real.rpow_neg hδ0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
      exact h
    have h2 : a ^ (1 - θ) * M ^ θ ≤ δ ^ (-τ) * a := by
      calc a ^ (1 - θ) * M ^ θ ≤ a ^ (1 - θ) * (δ ^ (-(1 / (1 - θ))) * a) ^ θ := by gcongr
        _ = δ ^ (-τ) * a := by
          rw [Real.mul_rpow (by positivity) ha, ← Real.rpow_mul hδ0.le, mul_left_comm,
            ← Real.rpow_add' ha (by simp)]
          congr 2
          · rw [hτ]; ring
          · simp
    have h4 : C₀ * δ ^ (-τ) = A * ε ^ (-τ) := by
      rw [hδ, Real.div_rpow hε.le hC₀.le, Real.rpow_neg hC₀.le, hA]
      field_simp
    calc C₀ * (a ^ (1 - θ) * M ^ θ) ≤ C₀ * (δ ^ (-τ) * a) := by gcongr
      _ = A * ε ^ (-τ) * a := by rw [← mul_assoc, h4]
      _ ≤ (A + τ) * ε ^ (-(A + τ)) * a := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end NormsPf

open NormsGrid NormsPf

theorem TK.NormsGradient.proof_of (hM : Bg.MultiscalePoincare.Stmt)
    (hD : Bg.FracDuality.Stmt) : TK.NormsGradient.Stmt := by
  intro s hs hs'
  obtain ⟨C, hM⟩ := hM
  obtain ⟨D, hD⟩ := hD Plane s hs hs'
  obtain ⟨B, hB, hr⟩ := tsum_rate (s := s) (by linarith)
  refine ⟨(|C| + 1) * ((|D| + 1) * B), by positivity, fun z l hl v p hv => ?_⟩
  have hC : C * l ≤ (|C| + 1) * l := by nlinarith [le_abs_self C]
  have ha : ∀ n : ℕ, avgNorm 2 z l (cellMean z l n p) ≤
      ENNReal.ofReal ((|D| + 1) * 3 ^ (s * n)) * negNorm s z l p := fun n => by
    refine ((hD z l p hl hv.gradMemLp).2 n).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (by positivity)
  have key : ∀ i : ℕ, avgNorm 2 z l (fun x => v x - cellMean z l i v x) ≤
      ENNReal.ofReal ((|C| + 1) * ((|D| + 1) * B) * l * 3 ^ (-((1 - s) * i))) *
        negNorm s z l p := by
    intro i
    refine ((hM z l v p hl).1 hv i).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) (hr _ _ i _ (by positivity) ha)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  refine ⟨key, ?_, fun hv0 => ?_⟩
  · have h := key 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h
    refine le_trans (le_of_eq (Norms.avgNorm_congr ?_)) h
    filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
    rw [cellMean_zero_of_mem hl v hx]
  · refine ((hM z l v p hl).2 hv0).trans ?_
    have h := hr _ _ 0 _ (by positivity) ha
    simp only [zero_add, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) h).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring

theorem TK.FunToPos.proof_of (hG : TK.NormsGradient.Stmt) : TK.FunToPos.Stmt := by
  intro s s' hs hs2 hs' hss
  obtain ⟨C₁, hC₁, hG⟩ := hG s hs hs2
  have h1s : 0 < 1 - s := by linarith
  -- the exponents
  set t : ℝ := (s' + (1 - s)) / 2 with ht
  have hst : s' < t := by rw [ht]; linarith
  have hts : t < 1 - s := by rw [ht]; linarith
  have ht0 : 0 < t := hs'.trans hst
  set θ : ℝ := t / (1 - s) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one h1s).2 hts
  obtain ⟨C₂, hC₂, hP⟩ := TK.PosOfDecay.proof s' t hs' hst (by linarith)
  obtain ⟨C₃, hC₃, hY⟩ := young_pow (C₀ := C₂ * C₁ ^ θ) hθ0 hθ1 (by positivity)
  set K : ℝ := 1 + C₃ with hK
  -- the interpolation inequality
  have main : ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (v : Plane → ℝ) (p : Plane → Plane),
      IsH1 (openSquare z l) v p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      posNorm s' z l v ≤ ENNReal.ofReal ε * funNorm s z l v p +
        ENNReal.ofReal (K * ε ^ (-K)) * avgNorm 2 z l v := by
    intro z l hl v p hv ε hε hε1
    set a : ℝ := (avgNorm 2 z l v).toReal with ha
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hae : avgNorm 2 z l v = ENNReal.ofReal a :=
      (ENNReal.ofReal_toReal (avgNorm_ne_top hl hv.memLp)).symm
    have hNt := Norms.negNorm_ne_top hl s hv.gradMemLp
    set N : ℝ := (negNorm s z l p).toReal with hN
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    have hNe : negNorm s z l p = ENNReal.ofReal N := (ENNReal.ofReal_toReal hNt).symm
    set M : ℝ := l * N with hMdef
    have hM0 : 0 ≤ M := by positivity
    have hdec : ∀ i : ℕ, avgNorm 2 z l (fun x => v x - cellMean z l i v x) ≤
        ENNReal.ofReal (a ^ (1 - θ) * (C₁ * M) ^ θ * 3 ^ (-(t * i))) := by
      intro i
      have h1 := (hG z l hl v p hv).1 i
      have h2 := avgNorm_sub_cellMean_le hl i hv.memLp
      rw [hNe, ← ENNReal.ofReal_mul (by positivity)] at h1
      rw [hae] at h2
      have hf : avgNorm 2 z l (fun x => v x - cellMean z l i v x) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
      rw [← ENNReal.ofReal_toReal hf] at h1 h2 ⊢
      set d := (avgNorm 2 z l (fun x => v x - cellMean z l i v x)).toReal
      have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1 h2
      refine ENNReal.ofReal_le_ofReal ?_
      calc d = d ^ (1 - θ) * d ^ θ := by rw [← Real.rpow_add' hd0 (by simp)]; simp
        _ ≤ a ^ (1 - θ) * (C₁ * l * 3 ^ (-((1 - s) * i)) * N) ^ θ := by
          have : 0 ≤ 1 - θ := by linarith
          gcongr
        _ = _ := by
          rw [show C₁ * l * 3 ^ (-((1 - s) * i)) * N = C₁ * M * 3 ^ (-((1 - s) * (i : ℝ))) by
            rw [hMdef]; ring, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num), mul_assoc]
          congr 4
          rw [hθ]; field_simp
    have h3 := (hP ℝ z l hl v).1 _ hdec
    refine (posNorm_le_add s' v).trans ((add_le_add le_rfl h3).trans ?_)
    have h4 := hY ε a M hε hε1 ha0 hM0
    have h5 : C₂ * (a ^ (1 - θ) * (C₁ * M) ^ θ) = C₂ * C₁ ^ θ * (a ^ (1 - θ) * M ^ θ) := by
      rw [Real.mul_rpow hC₁.le hM0]; ring
    have h6 : 1 + C₃ * ε ^ (-C₃) ≤ K * ε ^ (-K) := by
      have e1 : 1 ≤ ε ^ (-K) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
      have e2 : ε ^ (-C₃) ≤ ε ^ (-K) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      rw [hK, add_mul, one_mul, ← hK]
      gcongr
    rw [funNorm, hNe, hae, ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add ha0 hM0,
      ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h5]
    nlinarith [mul_le_mul_of_nonneg_right h6 ha0, mul_nonneg hε.le ha0]
  have hK0 : 0 < K := by positivity
  have first : ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (v : Plane → ℝ) (p : Plane → Plane),
      IsH1 (openSquare z l) v p →
      posNorm s' z l v ≤ ENNReal.ofReal (1 + K) * funNorm s z l v p := by
    intro z l hl v p hv
    have h := main z l hl v p hv 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h
    rw [ENNReal.ofReal_add zero_le_one hK0.le, add_mul]
    refine h.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
    exact le_self_add
  refine ⟨1 + K, by positivity, fun z l hl v p hv => ⟨first z l hl v p hv, ?_, ?_⟩⟩
  · intro ε hε hε1
    refine (main z l hl v p hv ε hε hε1).trans (add_le_add le_rfl (mul_le_mul' ?_ le_rfl))
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith))
      (by positivity) (by positivity)
  · refine (first z l hl v p hv).trans (mul_le_mul' le_rfl ?_)
    rw [funNorm]
    gcongr
    exact Norms.negNorm_le_avgNorm hl s hv.gradMemLp

theorem TK.NormsGradient.proof : TK.NormsGradient.Stmt :=
  TK.NormsGradient.proof_of Bg.MultiscalePoincare.proof Bg.FracDuality.proof

theorem TK.FunToPos.proof : TK.FunToPos.Stmt :=
  TK.FunToPos.proof_of TK.NormsGradient.proof

end PlanarDrift
