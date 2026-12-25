module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Density.Averages
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Model.Continuity

/-! Assembly of Proposition 4.9 (§10.4) from the bounds at a point, `Density.PointUpper`,
`Density.PointLower`, `Density.PointGauge`, and the Hölder estimate `Density.ResidualHolder`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

section

variable {E : Type*} [NormedAddCommGroup E]

/-- The power `q` of the normalized norm of `L^q`. -/
lemma avgNorm_rpow {q : ℝ} (hq : 0 < q) {z : Plane} {l : ℝ} {f : Plane → E}
    (hf : AEStronglyMeasurable f (squareMeasure z l)) :
    avgNorm (ENNReal.ofReal q) z l f ^ q = ∫⁻ y, ‖f y‖ₑ ^ q ∂squareMeasure z l := by
  rw [avgNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne',
    ENNReal.rpow_one]

variable {q l : ℝ} {f : Drift → Plane → E}

/-- The powers of the normalized norms of a continuous family are measurable. -/
lemma measurable_avgNorm_rpow (hq : 0 < q) (hl : 0 < l) (z : Plane)
    (hf : Continuous fun x : Drift × Plane => f x.1 x.2) :
    Measurable fun b => avgNorm (ENNReal.ofReal q) z l (f b) ^ q := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h : ∀ b, AEStronglyMeasurable (f b) (squareMeasure z l) := fun b =>
    (hf.comp (Continuous.prodMk_right b)).aestronglyMeasurable
  simp only [fun b => avgNorm_rpow hq (h b)]
  exact (hf.enorm.measurable.pow_const q).lintegral_prod_right'

/-- Fubini's theorem for the moment of a normalized norm: a bound for the moments at each point is
one for the moment of the norm. -/
lemma lintegral_avgNorm_rpow_le {μ : Measure Drift} [SFinite μ] (hq : 0 < q) (hl : 0 < l)
    (z : Plane) (hf : Continuous fun x : Drift × Plane => f x.1 x.2) {K : ℝ≥0∞}
    (hK : ∀ y, ∫⁻ b, ‖f b y‖ₑ ^ q ∂μ ≤ K) :
    ∫⁻ b, avgNorm (ENNReal.ofReal q) z l (f b) ^ q ∂μ ≤ K := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h : ∀ b, AEStronglyMeasurable (f b) (squareMeasure z l) := fun b =>
    (hf.comp (Continuous.prodMk_right b)).aestronglyMeasurable
  simp only [fun b => avgNorm_rpow hq (h b)]
  rw [lintegral_lintegral_swap (hf.enorm.measurable.pow_const q).aemeasurable]
  calc _ ≤ ∫⁻ _, K ∂squareMeasure z l := lintegral_mono hK
    _ = K := by simp

end

lemma rpow_add_three_le {q : ℝ} (hq : 0 ≤ q) (a b c : ℝ≥0∞) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  have h : a + b + c ≤ 3 * max a (max b c) := by
    calc a + b + c ≤ max a (max b c) + max a (max b c) + max a (max b c) := by gcongr <;> simp
      _ = _ := by ring
  calc (a + b + c) ^ q ≤ (3 * max a (max b c)) ^ q := ENNReal.rpow_le_rpow h hq
    _ = 3 ^ q * max a (max b c) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
    _ ≤ _ := by
      gcongr
      rcases max_choice a (max b c) with h | h
      · rw [h, add_assoc]; exact le_self_add
      · rw [h]
        rcases max_choice b c with h | h
        · rw [h, add_assoc]; exact le_add_left le_self_add
        · rw [h]; exact le_add_self

lemma rpow_le_one_add_rpow {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (a : ℝ≥0∞) :
    a ^ p ≤ 1 + a ^ q := by
  rcases le_total a 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpq).trans le_add_self

/-- `|t - 1|^q ≤ 1 + t^q` for `t ≥ 0`. -/
lemma enorm_sub_one_rpow_le {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖t - 1‖ₑ ^ q ≤ 1 + ENNReal.ofReal (t ^ q) := by
  have h : ‖t - 1‖ₑ ≤ max 1 (ENNReal.ofReal t) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_max]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left 1 t], by linarith [le_max_right 1 t]⟩
  refine (ENNReal.rpow_le_rpow h hq).trans ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg ht hq]
  rcases max_choice 1 (ENNReal.ofReal t) with h | h
  · rw [h, ENNReal.one_rpow]; exact le_self_add
  · rw [h]; exact le_add_self

/-- The moment of the Hölder norm of the residual from the moments at each point, §10.4. -/
lemma lintegral_residualNorm_le (hC : Model.Continuous.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {η r p q C : ℝ} {z : Plane} {G : ℝ≥0∞} (hη : 0 < η) (hr : 0 < r)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hG : 1 ≤ G)
    (hH : ∀ b : Drift, residualNorm η r z b ≤ ENNReal.ofReal C *
      (avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => r • residual η b r y) +
        avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => density η b r y - 1) +
        avgNorm (ENNReal.ofReal q) z (2 * r) (stream η b r)))
    (h₁ : ∀ y, ∫⁻ b : Drift, ENNReal.ofReal (density η b r y ^ q) ∂μ ≤ G)
    (h₂ : ∀ y, ∫⁻ b : Drift, (ENNReal.ofReal (‖r • residual η b r y‖ ^ q) +
      ENNReal.ofReal (|stream η b r y| ^ q)) ∂μ ≤ G) :
    ∫⁻ b, residualNorm η r z b ^ p ∂μ ≤ 1 + ENNReal.ofReal C ^ q * (3 ^ q * (4 * G)) := by
  obtain ⟨c₁, c₂, c₃, -⟩ := hC η r hη.le hr
  have c₂' : Continuous fun x : Drift × Plane => r • residual η x.1 r x.2 := c₂.const_smul r
  have c₁' : Continuous fun x : Drift × Plane => density η x.1 r x.2 - 1 := c₁.sub continuous_const
  have hl : 0 < 2 * r := by linarith
  have a₁ := lintegral_avgNorm_rpow_le (μ := μ) (K := G) hq hl z
    (f := fun (b : Drift) y => r • residual η b r y) c₂' fun y => by
      refine le_trans (lintegral_mono fun b => ?_) (h₂ y)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      exact le_self_add
  have a₃ := lintegral_avgNorm_rpow_le (μ := μ) (K := G) hq hl z
    (f := fun (b : Drift) y => stream η b r y) c₃ fun y => by
      refine le_trans (lintegral_mono fun b => ?_) (h₂ y)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
        Real.norm_eq_abs]
      exact le_add_self
  have a₂ := lintegral_avgNorm_rpow_le (μ := μ) (K := G + G) hq hl z
    (f := fun (b : Drift) y => density η b r y - 1) c₁' fun y => by
      calc _ ≤ ∫⁻ b : Drift, (1 + ENNReal.ofReal (density η b r y ^ q)) ∂μ :=
            lintegral_mono fun b => enorm_sub_one_rpow_le hq.le ENNReal.toReal_nonneg
        _ = 1 + ∫⁻ b : Drift, ENNReal.ofReal (density η b r y ^ q) ∂μ := by
            rw [lintegral_add_left measurable_const]; simp
        _ ≤ G + G := add_le_add hG (h₁ y)
  have m₁ := measurable_avgNorm_rpow hq hl z (f := fun (b : Drift) y => r • residual η b r y) c₂'
  have m₂ := measurable_avgNorm_rpow hq hl z (f := fun (b : Drift) y => density η b r y - 1) c₁'
  have m₁₂ : Measurable fun b : Drift =>
      avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => r • residual η b r y) ^ q +
        avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => density η b r y - 1) ^ q := m₁.add m₂
  calc _ ≤ ∫⁻ b : Drift, (1 + ENNReal.ofReal C ^ q * (3 ^ q *
          (avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => r • residual η b r y) ^ q +
            avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => density η b r y - 1) ^ q +
            avgNorm (ENNReal.ofReal q) z (2 * r) (stream η b r) ^ q))) ∂μ := by
        refine lintegral_mono fun b => (rpow_le_one_add_rpow hp hpq _).trans ?_
        gcongr
        refine (ENNReal.rpow_le_rpow (hH b) hq.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        gcongr
        exact rpow_add_three_le hq.le _ _ _
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by finiteness),
          lintegral_const_mul' _ _ (by finiteness), lintegral_add_left m₁₂,
          lintegral_add_left m₁]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
        calc _ ≤ G + (G + G) + G := by gcongr
          _ = 4 * G := by ring

/-- The four moments at one length, with a common bound `G`. -/
lemma lintegral_moments_le (hC : Model.Continuous.Stmt) {μ : Measure Drift} {η r p : ℝ}
    {x z : Plane} {G H : ℝ≥0∞} (hη : 0 < η) (hr : 0 < r)
    (h₁ : ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ p) ∂μ ≤ G)
    (h₂ : ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ (-p)) ∂μ ≤ G)
    (h₃ : ∫⁻ b : Drift, (ENNReal.ofReal (‖r • residual η b r x‖ ^ p) +
      ENNReal.ofReal (|stream η b r x| ^ p)) ∂μ ≤ G)
    (h₄ : ∫⁻ b, residualNorm η r z b ^ p ∂μ ≤ H) :
    ∫⁻ b : Drift, (ENNReal.ofReal (density η b r x ^ p) +
        ENNReal.ofReal (density η b r x ^ (-p)) + ENNReal.ofReal (|stream η b r x| ^ p) +
        residualNorm η r z b ^ p) ∂μ ≤ G + G + G + H := by
  obtain ⟨c₁, -, c₃, -⟩ := hC η r hη.le hr
  have d₁ : Measurable fun b : Drift => density η b r x :=
    (c₁.comp (Continuous.prodMk_left x)).measurable
  have d₃ : Measurable fun b : Drift => |stream η b r x| :=
    (c₃.comp (Continuous.prodMk_left x)).abs.measurable
  have e₁ := (d₁.pow_const p).ennreal_ofReal
  have e₂ := (d₁.pow_const (-p)).ennreal_ofReal
  have e₃ := (d₃.pow_const p).ennreal_ofReal
  have e₁₂ : Measurable fun b : Drift => ENNReal.ofReal (density η b r x ^ p) +
    ENNReal.ofReal (density η b r x ^ (-p)) := e₁.add e₂
  have e₁₂₃ : Measurable fun b : Drift => ENNReal.ofReal (density η b r x ^ p) +
    ENNReal.ofReal (density η b r x ^ (-p)) + ENNReal.ofReal (|stream η b r x| ^ p) := e₁₂.add e₃
  rw [lintegral_add_left e₁₂₃, lintegral_add_left e₁₂, lintegral_add_left e₁]
  gcongr
  exact (lintegral_mono fun b => le_add_self).trans h₃

/-- Proposition 4.9, §10.4. -/
theorem Density.Moments.proof_of (hU : Density.PointUpper.Stmt) (hL : Density.PointLower.Stmt)
    (hG : Density.PointGauge.Stmt) (hH : Density.ResidualHolder.Stmt)
    (hC : Model.Continuous.Stmt) : Density.Moments.Stmt := by
  intro μ _ Q hQ p hp
  obtain ⟨q, hpq, hq200⟩ : ∃ q, p ≤ q ∧ 200 ≤ q := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hq0 : 0 < q := by linarith
  obtain ⟨B₁, P₁, hB₁, h₁⟩ := hU μ Q hQ p hp
  obtain ⟨B₂, P₂, hB₂, h₂⟩ := hL μ Q hQ p hp
  obtain ⟨B₃, P₃, hB₃, h₃⟩ := hG μ Q hQ p hp
  obtain ⟨B₄, P₄, hB₄, h₄⟩ := hU μ Q hQ q (by linarith)
  obtain ⟨B₅, P₅, hB₅, h₅⟩ := hG μ Q hQ q (by linarith)
  obtain ⟨C, hC'⟩ := hH q hq200
  obtain ⟨S, hS⟩ : ∃ S, S = B₁ + B₂ + B₃ + B₄ + B₅ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = 4 + ENNReal.ofReal C ^ q * (3 ^ q * 4) := ⟨_, rfl⟩
  have hKtop : K ≠ ∞ := by rw [hK]; finiteness
  have hs := UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ.nondegenerate
    ((eventually_absorb K.toReal (lt_add_one S)).and (eventually_le one_pos))
  refine ⟨S + 1, _, by linarith,
    (((h₁.and h₂).and h₃).and ((h₄.and h₅).and hs)).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR ⟨⟨⟨k₁, k₂⟩, k₃⟩, ⟨k₄, k₅⟩, k₆⟩ r hr x z
  have hr0 : 0 < r := by linarith [hr.1]
  obtain ⟨hg0, hgD, hg1⟩ := k₆ r
  have hpow := fun B (hB : B ≤ S) => ofReal_rpow_neg_mono hg0 hg1 hB
  have hone := hpow 0 (by linarith)
  rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one] at hone
  have hres := lintegral_residualNorm_le hC (μ := μ) (z := z) hη hr0 (by linarith) hpq hq0 hone
    (fun b => hC' η r b z hη hr0) (fun y => (k₄ r hr y).trans (hpow B₄ (by linarith)))
    fun y => (k₅ r hr y).trans (hpow B₅ (by linarith))
  refine (lintegral_moments_le hC hη hr0 ((k₁ r hr x).trans (hpow B₁ (by linarith)))
    ((k₂ r hr x).trans (hpow B₂ (by linarith))) ((k₃ r hr x).trans (hpow B₃ (by linarith)))
    hres).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal hgD))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKtop, hK]
  generalize ENNReal.ofReal (coupling η Q r ^ (-S)) = G at hone ⊢
  calc _ ≤ G + G + G + (G + ENNReal.ofReal C ^ q * (3 ^ q * (4 * G))) := by gcongr
    _ = _ := by ring

end PlanarDrift
