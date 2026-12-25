module

public import PlanarDrift.Proofs.Excess.Contraction.Cell
public import PlanarDrift.Proofs.Excess.Contraction.Weights
public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
import PlanarDrift.Proofs.Elliptic.CoeffMono

/-! `Excess.CellPairs`: Step 2 of the proof of Lemma 12.2, (12.8), §12.2.

With `t = 3^{-m/10}` all errors are powers of `t`: `h = t¹⁰`, `ℰ(U) ≤ t³⁰`, and the claim is a bound
by `C t⁵`. No condition on `m` is needed: the points where `ϑ` does not vanish and the cells whose
centre is such a point have distance at least `t l / 2` from the boundary for every `m`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Contraction

/-- The powers of three in terms of `t = 3^{-m/10}`. -/
lemma powers (m : ℕ) {t : ℝ} (ht : t = (3 : ℝ) ^ (-(m : ℝ) / 10)) :
    t ∈ Ioc (0 : ℝ) 1 ∧ ((3 : ℝ) ^ m)⁻¹ = t ^ 10 ∧ (3 : ℝ) ^ (-(3 * m : ℝ)) = t ^ 30 ∧
      (3 : ℝ) ^ (-(m : ℝ) / 2) = t ^ 5 ∧ (3 : ℝ) ^ ((m : ℝ) / 10) = t⁻¹ ∧
      (3 : ℝ) ^ ((m : ℝ) / 96) * t ^ 30 ≤ t ^ 10 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have pw : ∀ n : ℕ, t ^ n = (3 : ℝ) ^ (-(m : ℝ) / 10 * n) := fun n => by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
  refine ⟨⟨by rw [ht]; positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  · rw [pw, ← Real.rpow_natCast, ← Real.rpow_neg h3.le]; congr 1; push_cast; ring
  · rw [pw]; congr 1; push_cast; ring
  · rw [pw]; congr 1; push_cast; ring
  · rw [ht, ← Real.rpow_neg h3.le]; congr 1; ring
  · rw [pw, pw, ← Real.rpow_add h3]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith

/-- The arithmetic in one cell: `W = Z(v)²`, `X = Z(v-u)²`, and `D` bounds the distance of the
averages `p`, `q` of the two gradients. -/
lemma cell_arith {a σ W X e τ : ℝ} {p q : Plane} (ha : a ∈ Icc (0 : ℝ) 1)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hW : 0 ≤ W) (hτ : τ ∈ Ioc (0 : ℝ) 1) (he : e ≤ τ)
    (hp : ‖p‖ ^ 2 ≤ 8 * W) (hX : X ≤ W - σ * ‖p‖ ^ 2 + 3 * e * W) :
    a * X ≤ a * W - σ * (a * ‖q‖ ^ 2) + 19 * τ * W + 4 / τ * ‖p - q‖ ^ 2 := by
  have hτ0 := hτ.1
  set D := ‖p - q‖ with hD
  have hq : ‖q‖ ≤ ‖p‖ + D := by
    have := norm_sub_le p (p - q)
    rwa [sub_sub_cancel] at this
  have h1 : ‖q‖ ^ 2 ≤ (‖p‖ + D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have h2 : 2 * ‖p‖ * D ≤ τ * ‖p‖ ^ 2 + D ^ 2 / τ := by
    have h := sq_nonneg (τ * ‖p‖ - D)
    rw [← sub_nonneg]
    have : τ * ‖p‖ ^ 2 + D ^ 2 / τ - 2 * ‖p‖ * D = (τ * ‖p‖ - D) ^ 2 / τ := by field_simp; ring
    rw [this]; positivity
  have h3 : D ^ 2 ≤ D ^ 2 / τ := by
    rw [le_div_iff₀ hτ0]; exact mul_le_of_le_one_right (sq_nonneg _) hτ.2
  have h4 : ‖q‖ ^ 2 - ‖p‖ ^ 2 ≤ 8 * τ * W + 2 * (D ^ 2 / τ) := by nlinarith
  have h5 : 0 ≤ 8 * τ * W + 2 * (D ^ 2 / τ) := by positivity
  have h6 : a * σ * (‖q‖ ^ 2 - ‖p‖ ^ 2) ≤ 2 * (8 * τ * W + 2 * (D ^ 2 / τ)) := by
    have haσ : a * σ ≤ 2 := by nlinarith [ha.1, ha.2, hσ.1, hσ.2]
    have haσ0 : 0 ≤ a * σ := mul_nonneg ha.1 (by linarith [hσ.1])
    exact (mul_le_mul_of_nonneg_left h4 haσ0).trans (mul_le_mul_of_nonneg_right haσ h5)
  have h7 : a * (3 * e * W) ≤ 3 * τ * W := by
    have : a * (3 * e * W) ≤ a * (3 * τ * W) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha.1
    exact this.trans (mul_le_of_le_one_left (by positivity) ha.2)
  have h8 := mul_le_mul_of_nonneg_left hX ha.1
  have h9 : 4 / τ * D ^ 2 = 2 * (2 * (D ^ 2 / τ)) := by ring
  rw [h9]
  nlinarith

/-- The final sum of the errors. -/
lemma sum_arith {A C B K t : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ht : t ∈ Ioc (0 : ℝ) 1) :
    A * t ^ 10 / t + C * t ^ 30 / t ^ 2 + 2 * ((A + 4) * B ^ 2 * t ^ 10 / t ^ 5) + 19 * t ^ 10 +
      4 / t ^ 10 * (K * t⁻¹ * (C * t ^ 30)) ^ 2 ≤
    (A + C + 2 * (A + 4) * B ^ 2 + 19 + 4 * (K * C) ^ 2) * t ^ 5 := by
  have ht0 := ht.1
  have e1 : A * t ^ 10 / t = A * t ^ 9 := by field_simp
  have e2 : C * t ^ 30 / t ^ 2 = C * t ^ 28 := by field_simp
  have e3 : (A + 4) * B ^ 2 * t ^ 10 / t ^ 5 = (A + 4) * B ^ 2 * t ^ 5 := by field_simp
  have e4 : 4 / t ^ 10 * (K * t⁻¹ * (C * t ^ 30)) ^ 2 = 4 * (K * C) ^ 2 * t ^ 48 := by field_simp
  have le : ∀ n : ℕ, 5 ≤ n → t ^ n ≤ t ^ 5 := fun n hn => pow_le_pow_of_le_one ht0.le ht.2 hn
  rw [e1, e2, e3, e4]
  have f1 := mul_le_mul_of_nonneg_left (le 9 (by norm_num)) hA
  have f2 := mul_le_mul_of_nonneg_left (le 28 (by norm_num)) hC
  have f3 := le 10 (by norm_num)
  have f4 := mul_le_mul_of_nonneg_left (le 48 (by norm_num))
    (by positivity : (0 : ℝ) ≤ 4 * (K * C) ^ 2)
  linarith

/-- The harmonic function of Step 1 for `v`, and what Step 2 needs of it. -/
theorem exists_harmonic (hR : Excess.HarmonicReplacement.Stmt) (hDir : Bg.Dirichlet.Stmt)
    (hI : Bg.InteriorDerivatives.Stmt) (A : ℝ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ E t : ℝ),
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 →
      excess z l ρ k σ ≤ ENNReal.ofReal E → t ∈ Ioc (0 : ℝ) 1 →
      ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare z l) v Dv →
        IsWeakSol (openSquare z l) ρ k 0 0 Dv → avgEnergy (openSquare z l) ρ Dv ≤ 1 →
        ∀ θ, IsCellCutoff z l t A θ →
        ∃ DH g : Plane → Plane, MemLp DH 2 (volume.restrict (openSquare z l)) ∧
          negNorm (1 / 10) z l (fun x => Dv x - DH x) ≤ ENNReal.ofReal (C * E) ∧
          (⨍ x in openSquare z l, θ x * (ρ x * ‖Dv x‖ ^ 2)) ≤
            σ * (⨍ x in openSquare z l, θ x * ‖DH x‖ ^ 2) + C * E / t ^ 2 ∧
          g =ᵐ[volume.restrict (openSquare z ((1 - t) * l))] DH ∧
          (∀ x ∈ openSquare z ((1 - t) * l), ‖g x‖ ≤ B / t ^ 2) ∧
          ∀ x ∈ openSquare z ((1 - t) * l), ∀ y ∈ openSquare z ((1 - t) * l),
            ‖g x - g y‖ ≤ B / (t ^ 3 * l) * ‖x - y‖ := by
  obtain ⟨C, hC, HR⟩ := hR A
  obtain ⟨B, hB, HB⟩ := exists_interior_gradient hI hC.le
  refine ⟨C, B, hC, hB, fun z l hl ρ k σ E t hc hσ hE hex ht v Dv hv hs hZ θ hθ => ?_⟩
  set a := ⨍ x in openSquare z l, v x with ha
  have hv1 : IsH1 (openSquare z l) (fun x => v x - a) Dv := by
    have h := hv.sub (IsH1.const (U := openSquare z l) a)
    rw [sub_zero] at h
    exact h
  have hmean : ⨍ x in openSquare z l, (v x - a) = 0 := by
    rw [average_sub (hv.memLp.integrable one_le_two) (integrableOn_const
      (Spaces.volume_openSquare_ne_top z l)), average_const z hl, ← ha, sub_self]
  obtain ⟨H, DH, hH, h0, hsH, -⟩ := hDir (openSquare z l) (fun _ => 1) 0 0
    (Norms.isOpen_openSquare z l) (Spaces.isBounded_openSquare z l) (coeff_const _ one_pos) le_rfl
    (fun x => v x - a) Dv hv1 0 0 MemLp.zero MemLp.zero
  have hsH' : IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH := by
    intro φ hφ; simpa using hsH φ hφ
  have h0' : IsH10 (openSquare z l) (fun x => (v x - a) - H x) (fun x => Dv x - DH x) := by
    refine h0.neg.congr_ae (.of_forall fun x => ?_) (.of_forall fun x => ?_) <;> simp
  obtain ⟨b1, b2, b3⟩ := HR z l hl ρ k σ E hc hσ hE hex _ H Dv DH hv1 hs hmean hZ hH hsH' h0'
  obtain ⟨g, g1, g2, g3⟩ := HB z l t H DH hl ht hH hsH' b2
  refine ⟨DH, g, hH.gradMemLp, cancel_side hl (le_add_self.trans b1), ?_, g1, g2, g3⟩
  linarith [(abs_le.1 (b3 t θ ht hθ)).2]

end PlanarDrift.Contraction

namespace PlanarDrift

open Contraction

/-- Step 2 of the proof of Lemma 12.2, (12.8). -/
theorem Excess.CellPairs.proof_of (hR : Excess.HarmonicReplacement.Stmt)
    (hPE : Excess.PairEnergy.Stmt) (hFP : Excess.FluxDefectPair.Stmt) (hFG : TK.FluxGradient.Stmt)
    (hFD : Bg.FracDuality.Stmt) (hI : Bg.InteriorDerivatives.Stmt) :
    Excess.CellPairs.Stmt := by
  have hC := Bg.Cells.proof
  have hW := Bg.WeakSolH10.proof
  obtain ⟨K₀, hK₀, HK⟩ := exists_mean_sq_le hFD TK.CellMeanNorm.proof
  intro A
  obtain ⟨C, B, hC0, hB, HH⟩ := exists_harmonic hR Bg.Dirichlet.proof hI A
  refine ⟨|A| + C + 2 * (|A| + 4) * B ^ 2 + 19 + 4 * (K₀ * C) ^ 2, by positivity, ?_⟩
  intro z l hl ρ k σ m hc hσ hex v Dv hv hs hZ θ hθ u w φ Du Dw Dφ hP
  set t : ℝ := (3 : ℝ) ^ (-(m : ℝ) / 10) with ht'
  obtain ⟨ht, p1, p2, p3, p4, p5⟩ := powers m ht'
  have ht0 := ht.1
  have hA := Cutoff.const_nonneg hl ht0 hθ
  rw [p2] at hex
  rw [p3, abs_of_nonneg hA]
  have hE : t ^ 30 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ ht0.le ht.2⟩
  have hτ : t ^ 10 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ ht0.le ht.2⟩
  obtain ⟨DH, g, hDH, n1, n2, g1, g2, g3⟩ :=
    HH z l hl ρ k σ (t ^ 30) t hc hσ hE hex ht v Dv hv hs hZ θ hθ
  have hW1 : ⨍ x in openSquare z l, ρ x * ‖Dv x‖ ^ 2 ≤ 1 := by
    rw [← avgEnergy_sq hc]; exact pow_le_one₀ (avgEnergy_nonneg _ _ _) hZ
  have hiH : IntegrableOn DH (openSquare z l) := hDH.integrable one_le_two
  have hien := integrable_energy hc hv.gradMemLp
  -- the four comparisons
  have s1 := weighted_energy_le hC hl ht0 hθ m hien
    ((coeff_nonneg hc).mono fun x hx => by positivity)
  have s2 := harmonic_energy_le hC hl ht hθ m (by
    rw [p1]; exact pow_le_of_le_one ht0.le ht.2 (by norm_num)) hDH hB g1 g2 g3
  have s3 := HK z l hl m _ (C * t ^ 30) (hv.gradMemLp.sub hDH) (by positivity) n1
  have s4 := average_cells_real hC hl m hien
  rw [p1] at s1 s2
  rw [p4] at s3
  -- the inequality in one cell
  have cellK : ∀ K, θ (subCentre z l (3 ^ m) K) *
      avgEnergy (cell z l m K) ρ (fun x => Dv x - Du K x) ^ 2 ≤
      θ (subCentre z l (3 ^ m) K) * (⨍ x in cell z l m K, ρ x * ‖Dv x‖ ^ 2) -
        σ * (θ (subCentre z l (3 ^ m) K) * ‖⨍ x in cell z l m K, DH x‖ ^ 2) +
        19 * t ^ 10 * (⨍ x in cell z l m K, ρ x * ‖Dv x‖ ^ 2) +
        4 / t ^ 10 * ‖⨍ x in cell z l m K, (Dv - DH) x‖ ^ 2 := fun K => by
    have hsub := cell_subset hC hl m K (z := z)
    have hcK := IsCoeff.mono hc hsub
    have hvK := Bg.H1Restrict.proof _ _ (Norms.isOpen_openSquare _ _) hsub v Dv hv
    have hd : defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal (t ^ 10) := by
      refine (defect_cell_le z l ρ k σ m K).trans ((mul_le_mul_right hex _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal p5
    obtain ⟨c1, c2, -⟩ := cell_estimates hFG hPE hFP hW (by positivity) hcK hσ ⟨hτ.1.le, hτ.2⟩ hd
      hvK (weakSol_mono hs hsub) (hP K)
    have i1 : IntegrableOn Dv (cell z l m K) := hvK.gradMemLp.integrable one_le_two
    have i2 : IntegrableOn DH (cell z l m K) := hiH.mono_set hsub
    have e : ⨍ x in cell z l m K, (Dv - DH) x =
        (⨍ x in cell z l m K, Dv x) - ⨍ x in cell z l m K, DH x := Contraction.average_sub i1 i2
    rw [e, ← avgEnergy_sq hcK]
    exact cell_arith (hθ.mem_Icc _) hσ (sq_nonneg _) hτ le_rfl c1 c2
  have total := mean_mono m cellK
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add, mul_sub]
    at total
  set N : ℝ := (9 ^ m : ℝ)⁻¹
  set S₁ := ∑ K, θ (subCentre z l (3 ^ m) K) * ⨍ x in cell z l m K, ρ x * ‖Dv x‖ ^ 2
  set S₂ := ∑ K, θ (subCentre z l (3 ^ m) K) * ‖⨍ x in cell z l m K, DH x‖ ^ 2
  set S₃ := ∑ K, ⨍ x in cell z l m K, ρ x * ‖Dv x‖ ^ 2
  set S₄ := ∑ K, ‖⨍ x in cell z l m K, (Dv - DH) x‖ ^ 2
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have q1 : A * t ^ 10 / t * ⨍ x in openSquare z l, ρ x * ‖Dv x‖ ^ 2 ≤ A * t ^ 10 / t :=
    mul_le_of_le_one_right (by positivity) hW1
  have q2 : σ * (⨍ x in openSquare z l, θ x * ‖DH x‖ ^ 2) ≤
      σ * (N * S₂) + 2 * ((A + 4) * B ^ 2 * t ^ 10 / t ^ 5) := by
    refine (mul_le_mul_of_nonneg_left s2 hσ0.le).trans ?_
    rw [mul_add]
    have : 0 ≤ (A + 4) * B ^ 2 * t ^ 10 / t ^ 5 := by positivity
    linarith [mul_le_mul_of_nonneg_right hσ.2 this]
  have q3 : N * (19 * t ^ 10 * S₃) ≤ 19 * t ^ 10 := by
    rw [mul_left_comm, ← s4]
    exact mul_le_of_le_one_right (by positivity) hW1
  have q4 : N * (4 / t ^ 10 * S₄) ≤ 4 / t ^ 10 * (K₀ * t⁻¹ * (C * t ^ 30)) ^ 2 := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left s3 (by positivity)
  have q5 : N * (σ * S₂) = σ * (N * S₂) := mul_left_comm _ _ _
  refine le_trans ?_ (sum_arith (B := B) (K := K₀) hA hC0.le ht)
  linarith

end PlanarDrift
