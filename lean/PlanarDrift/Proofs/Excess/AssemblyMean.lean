module

public import PlanarDrift.Statements.Excess.Mean
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Assembly of Lemma 12.4 (§12.4): the absorption by the negative term `-½⟨ξ²⟩`, with
expectations over the event `𝒢`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

lemma matVec_single (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    matVec A (EuclideanSpace.single j 1) i = A i j := by
  simp [matVec, Matrix.mulVec, dotProduct]

lemma opNormLE_of_entries {A : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ} (h : ∀ i j, |A i j| ≤ δ) :
    OpNormLE A (4 * δ) := by
  intro p
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0 0)
  have hp : ∀ j, |p j| ≤ ‖p‖ := fun j => by
    simpa using PiLp.norm_apply_le p j
  have hc : ∀ i, |matVec A p i| ≤ 2 * δ * ‖p‖ := by
    intro i
    have : matVec A p i = A i 0 * p 0 + A i 1 * p 1 := by
      simp [matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
    calc |A i 0 * p 0 + A i 1 * p 1| ≤ |A i 0| * |p 0| + |A i 1| * |p 1| := by
          simpa [abs_mul] using abs_add_le (A i 0 * p 0) (A i 1 * p 1)
      _ ≤ δ * ‖p‖ + δ * ‖p‖ :=
          add_le_add (mul_le_mul (h _ _) (hp _) (abs_nonneg _) hδ)
            (mul_le_mul (h _ _) (hp _) (abs_nonneg _) hδ)
      _ = _ := by ring
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only [Real.norm_eq_abs]
  have hx : 0 ≤ 2 * δ * ‖p‖ := by positivity
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h0 2)
    (pow_le_pow_left₀ (abs_nonneg _) h1 2)).trans ?_
  linarith only [sq_nonneg (δ * ‖p‖)]

lemma sq_coord_le (v : Plane) (i : Fin 2) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
  have h : |v i| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v i
  exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)

/-- The entries of the corrected flux defect. -/
lemma correctedFluxDefect_apply (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) (i j : Fin 2) :
    correctedFluxDefect V ρ k σ i j =
      matVec (fluxDefect V ρ k σ) (EuclideanSpace.single j 1) i -
        (σ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * (⨍ x in V, (ρ x - 1)) +
          rotMatrix i j * ⨍ x in V, k x := by
  rw [matVec_single]
  simp only [correctedFluxDefect, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

lemma one_le_of_moments {μ : Measure Drift} [IsProbabilityMeasure μ] {η r M : ℝ}
    (h : GaugeMomentsLE μ η r M) : 1 ≤ M := by
  have h0 := h 0
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ h0
    calc (1 : ℝ≥0∞) = ∫⁻ _ : Drift, 1 ∂μ := by simp
      _ ≤ _ := lintegral_mono fun b => by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ density η b r 0 ^ 8 := by positivity
        have h2 : 0 ≤ (density η b r 0)⁻¹ ^ 8 := by positivity
        have h3 : 0 ≤ |stream η b r 0| ^ 8 := by positivity
        have h4 : 0 ≤ ‖r • residual η b r 0‖ ^ 8 := by positivity
        linarith only [h1, h2, h3, h4]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff'] at this
  exact this.resolve_right (by norm_num)

/-- The numbers of §12.4: the negative term `-A₀/2` absorbs the others. `s`, `a`, `n` are the
expectations of `S`, `a`, `n` on the event, `x = |⟨ξ𝐞⟩|`, `e = ε²`. -/
lemma mean_scalar {s a n m x A₀ C₁ C₂ γ e : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hγ : 0 ≤ γ)
    (he : 0 < e)
    (he1 : e ≤ 1) (hm : m ≤ 1) (hA₀ : 0 ≤ A₀) (h1 : 0 ≤ s + a / 4 + C₁ * e * (m + n))
    (hs : s ≤ -(A₀ / 2) + x + 4 * (C₂ * γ)) (ha : a ≤ A₀ + C₂ * γ) (hn : n ≤ 2 + C₂ * γ)
    (hx : x ≤ a / 8 + C₂ * γ + 2 * e) :
    let K := 7 * C₂ + 2 + 3 * C₁ + C₁ * C₂
    x ≤ 2 * K * (e + γ) ∧
      s + C₁ * (a + e * (m + n)) ≤ (3 * K + C₁ * (8 * K + 2 * C₂ + 3)) * (e + γ) := by
  intro K
  have r1 : 0 ≤ C₂ * γ := by positivity
  have r2 : 0 ≤ C₁ * γ := by positivity
  have r3 : 0 ≤ C₂ * e := by positivity
  have r4 : 0 ≤ C₁ * C₂ * e := by positivity
  have r5 : 0 ≤ C₁ * e := by positivity
  have r6 : 0 ≤ C₁ * (C₂ * γ) := by positivity
  have r7 : e * (C₂ * γ) ≤ C₂ * γ := mul_le_of_le_one_left r1 he1
  have q0 : e * (m + n) ≤ 3 * e + C₂ * γ := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hm, hn] : m + n ≤ 3 + C₂ * γ) he.le
    linarith only [this, r7]
  have q1 : C₁ * e * (m + n) ≤ 3 * (C₁ * e) + C₁ * (C₂ * γ) := by
    have := mul_le_mul_of_nonneg_left q0 hC₁.le
    linarith only [this]
  have q2 : K * (e + γ) = 7 * (C₂ * e) + 7 * (C₂ * γ) + 2 * e + 2 * γ +
      3 * (C₁ * e) + 3 * (C₁ * γ) + C₁ * C₂ * e + C₁ * (C₂ * γ) := by
    simp only [K]; ring
  have eA : A₀ ≤ 8 * (K * (e + γ)) := by linarith only [h1, hs, ha, hx, q1, q2, r1, r2, r3, r4, hγ]
  have ex : x ≤ 2 * (K * (e + γ)) := by
    linarith only [hx, ha, eA, q2, r1, r2, r3, r4, r5, r6, hγ, he.le]
  have es : s ≤ 3 * (K * (e + γ)) := by
    linarith only [hs, hA₀, ex, q2, r1, r2, r3, r4, r5, r6, hγ, he.le]
  refine ⟨ex.trans_eq (by ring), ?_⟩
  have q3 : a + e * (m + n) ≤ 8 * (K * (e + γ)) + (2 * C₂ + 3) * (e + γ) := by
    linarith only [ha, eA, q0, r3, hγ]
  have := mul_le_mul_of_nonneg_left q3 hC₁.le
  linarith only [es, this]

/-- The expectation of `p·⨍(𝐚+σ)∇Φ` on the event is `2σ + p·Ξ + O(γ)`. -/
lemma mean_inner {A B p Ξ : Plane} {σ δ : ℝ} (hp : ‖p‖ = 1) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (eA : ‖A - (σ • p + Ξ)‖ ≤ δ) (eB : ‖B - p‖ ≤ δ) : 2 * σ - ‖Ξ‖ - 3 * δ ≤ ⟪p, A + σ • B⟫ := by
  have e : A + σ • B = (2 * σ) • p + (Ξ + ((A - (σ • p + Ξ)) + σ • (B - p))) := by module
  rw [e, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]
  have q := abs_le.1 (abs_real_inner_le_norm p (Ξ + ((A - (σ • p + Ξ)) + σ • (B - p))))
  have q2 : ‖Ξ + ((A - (σ • p + Ξ)) + σ • (B - p))‖ ≤ ‖Ξ‖ + 3 * δ := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add le_rfl ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hσ.1])]
    have := mul_le_mul hσ.2 eB (norm_nonneg _) (by norm_num)
    linarith only [this, eA]
  rw [hp, one_mul] at q
  linarith only [q.1, q2]

/-- Expectation of `S`. -/
lemma mean_S {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] {A B : Ω → Plane}
    {n : Ω → ℝ} (hA : Integrable A ν) (hB : Integrable B ν) (hn : Integrable n ν)
    (p : Plane) (σ : ℝ) :
    Integrable (fun b => n b - ⟪p, A b + σ • B b⟫ + σ) ν ∧
      ∫ b, n b - ⟪p, A b + σ • B b⟫ + σ ∂ν =
        (∫ b, n b ∂ν) - ⟪p, (∫ b, A b ∂ν) + σ • ∫ b, B b ∂ν⟫ + σ * ν.real univ := by
  have iB : Integrable (fun b => σ • B b) ν := hB.smul σ
  have iV : Integrable (fun b => A b + σ • B b) ν := hA.add iB
  have iI : Integrable (fun b => ⟪p, A b + σ • B b⟫) ν := iV.const_inner p
  have iN : Integrable (fun b => n b - ⟪p, A b + σ • B b⟫) ν := hn.sub iI
  refine ⟨iN.add (integrable_const σ), ?_⟩
  rw [integral_add iN (integrable_const σ), integral_sub hn iI, integral_inner iV p,
    integral_add hA iB, integral_smul]
  simp [mul_comm]

/-- The arithmetic of §12.4 for one entry. `ν` is the measure on the event `𝒢`; `A`, `B`, `X`
are the averages of `𝐚∇Φ`, `∇Φ`, `ξ𝐞`; `Ξ = ⟨ξ𝐞⟩`, `A₀ = ⟨ξ²⟩/r²`, `γ` as in (12.26). First
part: the expectation of the right side of the second bound in `Excess.PhiLocal`. -/
lemma mean_energy {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) {A B X : Ω → Plane} {n a : Ω → ℝ} (hA : Integrable A ν)
    (hB : Integrable B ν) (hX : Integrable X ν) (hn : Integrable n ν) (ha : Integrable a ν)
    {p Ξ : Plane} (hp : ‖p‖ = 1) {σ ε γ C₁ C₂ A₀ N : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hγ : 0 ≤ γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hA₀ : 0 ≤ A₀) (hN : N ≤ σ - A₀ / 2)
    (h1 : ∀ᵐ b ∂ν, 0 ≤ (n b - ⟪p, A b + σ • B b⟫ + σ) + a b / 4 + C₁ * ε ^ 2 * (1 + n b))
    (h3 : ∀ᵐ b ∂ν, ‖X b‖ ≤ a b / 8 + 2 * ε ^ 2)
    (eA : ‖(∫ b, A b ∂ν) - (σ • p + Ξ)‖ ≤ C₂ * γ) (eB : ‖(∫ b, B b ∂ν) - p‖ ≤ C₂ * γ)
    (eX : ‖(∫ b, X b ∂ν) - Ξ‖ ≤ C₂ * γ) (en : ∫ b, n b ∂ν ≤ N + C₂ * γ)
    (ea : ∫ b, a b ∂ν ≤ A₀ + C₂ * γ) :
    let K := 7 * C₂ + 2 + 3 * C₁ + C₁ * C₂
    ‖Ξ‖ ≤ 2 * K * (ε ^ 2 + γ) ∧
      ∫ b, (n b - ⟪p, A b + σ • B b⟫ + σ) + C₁ * (a b + ε ^ 2 * (1 + n b)) ∂ν ≤
        (3 * K + C₁ * (8 * K + 2 * C₂ + 3)) * (ε ^ 2 + γ) := by
  intro K
  obtain ⟨iS, eS⟩ := mean_S ν hA hB hn p σ
  have hg : 0 ≤ C₂ * γ := by positivity
  have hν0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hin := mean_inner hp hσ eA eB
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have iP : Integrable (fun b => 1 + n b) ν := (integrable_const 1).add hn
  have eP : ∫ b, 1 + n b ∂ν = ν.real univ + ∫ b, n b ∂ν := by
    rw [integral_add (integrable_const 1) hn]; simp
  have eX' : ‖∫ b, X b ∂ν‖ ≤ (∫ b, a b ∂ν) / 8 + 2 * ε ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hX.norm ((ha.div_const 8).add (integrable_const _)) h3).trans ?_
    have : ∫ b, (a b / 8 + 2 * ε ^ 2) ∂ν =
        (∫ b, a b ∂ν) / 8 + ν.real univ * (2 * ε ^ 2) := by
      rw [integral_add (ha.div_const 8) (integrable_const _), integral_div]
      simp
    refine this.le.trans ?_
    have := mul_le_mul_of_nonneg_right hν (by positivity : 0 ≤ 2 * ε ^ 2)
    linarith only [this]
  have eΞ : ‖Ξ‖ ≤ (∫ b, a b ∂ν) / 8 + C₂ * γ + 2 * ε ^ 2 := by
    have : ‖Ξ‖ ≤ ‖∫ b, X b ∂ν‖ + ‖(∫ b, X b ∂ν) - Ξ‖ := by
      have := norm_sub_le (∫ b, X b ∂ν) ((∫ b, X b ∂ν) - Ξ)
      simpa using this
    linarith only [this, eX', eX]
  have i1 : Integrable (fun b => (n b - ⟪p, A b + σ • B b⟫ + σ) + a b / 4) ν :=
    iS.add (ha.div_const 4)
  have h1' := integral_nonneg_of_ae h1
  rw [integral_add i1 (iP.const_mul _), integral_const_mul, integral_add iS (ha.div_const 4),
    integral_div, eP] at h1'
  have iR : Integrable (fun b => a b + ε ^ 2 * (1 + n b)) ν := ha.add (iP.const_mul _)
  have hs : ∫ b, n b - ⟪p, A b + σ • B b⟫ + σ ∂ν ≤ -(A₀ / 2) + ‖Ξ‖ + 4 * (C₂ * γ) := by
    rw [eS]
    have := mul_le_mul_of_nonneg_left hν (by linarith only [hσ.1] : 0 ≤ σ)
    linarith only [en, hin, this, hN]
  rw [integral_add iS (iR.const_mul _), integral_const_mul, integral_add ha (iP.const_mul _),
    integral_const_mul, eP]
  exact mean_scalar hC₁ hC₂ hγ hε2 hε21 hν hA₀ h1' hs ea (by linarith only [en, hN, hσ.2, hA₀]) eΞ

/-- Second part: from the energy to one entry `c` of the corrected flux defect. -/
lemma mean_core {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) {A B : Ω → Plane} {T ρ₁ k₁ c : Ω → ℝ} (hA : Integrable A ν)
    (hB : Integrable B ν) (hT : Integrable T ν)
    (hρ : Integrable ρ₁ ν) (hk : Integrable k₁ ν) (hc : Integrable c ν) {p Ξ : Plane}
    {σ ε γ C₁ D L δ κ : ℝ} (i : Fin 2) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hε : 0 < ε) (hC₁ : 0 < C₁)
    (hδ : |δ| ≤ 1) (hκ : |κ| ≤ 1)
    (h2 : ∀ᵐ b ∂ν, (A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b - c b) ^ 2 ≤ C₁ * ε ^ 2 * T b)
    (eA : ‖(∫ b, A b ∂ν) - (σ • p + Ξ)‖ ≤ D) (eB : ‖(∫ b, B b ∂ν) - p‖ ≤ D)
    (eρ : |∫ b, ρ₁ b ∂ν| ≤ D) (ek : |∫ b, k₁ b ∂ν| ≤ D) (eΞ : ‖Ξ‖ ≤ L) (eT : ∫ b, T b ∂ν ≤ γ) :
    |∫ b, c b ∂ν| ≤ L + 6 * D + (C₁ * ε ^ 2 + γ) / 2 := by
  have iAi : Integrable (fun b => A b i) ν := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hA
  have iBi : Integrable (fun b => B b i) ν := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hB
  have id1 : Integrable (fun b => A b i - σ * B b i) ν := iAi.sub (iBi.const_mul σ)
  have id2 : Integrable (fun b => A b i - σ * B b i - σ * δ * ρ₁ b) ν := id1.sub (hρ.const_mul _)
  have id3 : Integrable (fun b => A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b) ν :=
    id2.add (hk.const_mul κ)
  have idd : Integrable (fun b => A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b - c b) ν := id3.sub hc
  have hx : 0 < C₁ * ε ^ 2 := by positivity
  have q : ∀ᵐ b ∂ν, |A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b - c b| ≤
      (C₁ * ε ^ 2 + T b) / 2 := by
    filter_upwards [h2] with b hb
    generalize A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b - c b = d at hb
    generalize C₁ * ε ^ 2 = y at hb hx
    have hT0 : 0 ≤ T b := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hx (not_le.1 hneg)
      linarith only [this, hb, sq_nonneg d]
    refine abs_le_of_sq_le_sq (hb.trans ?_) (by positivity)
    linarith only [sq_nonneg (y - T b)]
  have ed : |∫ b, A b i - σ * B b i - σ * δ * ρ₁ b + κ * k₁ b - c b ∂ν| ≤ (C₁ * ε ^ 2 + γ) / 2 := by
    have iu : Integrable (fun b => C₁ * ε ^ 2 + T b) ν := (integrable_const _).add hT
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_ae idd.abs (iu.div_const 2) q).trans ?_)
    rw [integral_div, integral_add (integrable_const _) hT, integral_const, smul_eq_mul]
    have := mul_le_mul_of_nonneg_right hν hx.le
    linarith only [this, eT]
  have hEAi : ∫ b, A b i ∂ν = (∫ b, A b ∂ν) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hA
  have hEBi : ∫ b, B b i ∂ν = (∫ b, B b ∂ν) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hB
  rw [integral_sub id3 hc, integral_add id2 (hk.const_mul κ), integral_sub id1 (hρ.const_mul _),
    integral_sub iAi (iBi.const_mul σ), integral_const_mul, integral_const_mul, integral_const_mul,
    hEAi, hEBi] at ed
  have hi : ∀ v : Plane, |v i| ≤ ‖v‖ := fun v => by simpa using PiLp.norm_apply_le v i
  have u1 := abs_le.1 ((hi _).trans eA)
  have u2 := (hi _).trans eB
  have u3 := abs_le.1 ((hi Ξ).trans eΞ)
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at u1 u2
  have hσ0 : 0 ≤ σ := by linarith only [hσ.1]
  have u4 : |σ * δ * ∫ b, ρ₁ b ∂ν| ≤ 2 * D := by
    rw [abs_mul, abs_mul, abs_of_nonneg hσ0]
    calc σ * |δ| * |∫ b, ρ₁ b ∂ν| ≤ 2 * 1 * D :=
          mul_le_mul (mul_le_mul hσ.2 hδ (abs_nonneg _) zero_le_two) eρ (abs_nonneg _)
            (by norm_num)
      _ = _ := by ring
  have u5 : |κ * ∫ b, k₁ b ∂ν| ≤ D := by
    rw [abs_mul]
    calc |κ| * |∫ b, k₁ b ∂ν| ≤ 1 * D := mul_le_mul hκ ek (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have u6 : |σ * ((∫ b, B b ∂ν) i - p i)| ≤ 2 * D := by
    rw [abs_mul, abs_of_nonneg hσ0]
    exact mul_le_mul hσ.2 u2 (abs_nonneg _) zero_le_two
  have v4 := abs_le.1 u4
  have v5 := abs_le.1 u5
  have v6 := abs_le.1 u6
  have v7 := abs_le.1 ed
  rw [abs_le]
  constructor <;> linarith only [u1.1, u1.2, u3.1, u3.2, v4.1, v4.2, v5.1, v5.2,
    v6.1, v6.2, v7.1, v7.2]

/-- `ξ ∈ H¹` of every square. -/
lemma meanShift_isH1 (h1 : Bg.H1OfContDiff.Stmt) (hreg : Excess.MeanShiftRegular.Stmt) {η r : ℝ}
    (hη : 0 < η) (hr : 0 < r) (b : Drift) (p z : Plane) (l : ℝ) :
    IsH1 (openSquare z l) (meanShift η b r p) (∇ (meanShift η b r p)) := by
  obtain ⟨⟨K, hK⟩, -⟩ := hreg η r hη hr
  obtain ⟨hc, hb⟩ := hK b p
  have := Spaces.isFiniteMeasure_openSquare z l
  have hg : Continuous (∇ (meanShift η b r p)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
  refine h1 _ (Spaces.isOpen_openSquare z l) _ hc.contDiffOn
    (MemLp.of_bound hc.continuous.aestronglyMeasurable (K * ‖p‖)
      (ae_of_all _ fun x => (hb x).1))
    (MemLp.of_bound hg.aestronglyMeasurable (K * ‖p‖ + ‖p‖) (ae_of_all _ fun x => ?_))
  have h2 := (hb x).2
  have : ∇ (meanShift η b r p) x = positionGrad η b r p x - p := by simp [positionGrad]
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add h2 le_rfl)

/-- **Lemma 12.4** from its steps. No measurability of the flux defect in the drift is used: if an
entry is not integrable on `𝒢`, then its integral is zero. -/
theorem Excess.Mean.proof_of (hH1 : Bg.H1OfContDiff.Stmt)
    (hreg : Excess.MeanShiftRegular.Stmt)
    (hgauge : Excess.LocalGauge.Stmt) (hPhi : Excess.PhiEquation.Stmt)
    (hloc : Excess.PhiLocal.Stmt) (hen : Excess.MeanEnergy.Stmt)
    (hfl : Excess.MeanFlux.Stmt) (hint : Excess.FieldsIntegrable.Stmt)
    (hres : Excess.Restrict.Stmt) : Excess.Mean.Stmt := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hloc⟩ := hloc
  obtain ⟨C₂, hC₂, hres⟩ := hres
  set K := 7 * (2 * C₂) + 2 + 3 * C₁ + C₁ * (2 * C₂) with hK
  set K' := 3 * K + C₁ * (8 * K + 2 * (2 * C₂) + 3) with hK'
  have hK0 : 0 < K := by positivity
  have hK'0 : 0 < K' := by positivity
  set C := 4 * (2 * K + 12 * C₂ + C₁ + K') with hC
  refine ⟨C, min ε₁ 1, by positivity, by positivity, ?_⟩
  intro μ _ Q hQ η r ε hη hr hε hσ x G M hG hM hgood
  have hr0 : 0 < r := by linarith only [hr]
  have hε1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 := hε.2.trans (min_le_right _ _)
  have hM1 := one_le_of_moments hM
  set γ := (1 / r + μ.real Gᶜ ^ (1 / 4 : ℝ)) * M with hγ
  have hγr : 1 / r ≤ γ := by
    have h1 : 0 ≤ 1 / r := by positivity
    have h2 : 0 ≤ μ.real Gᶜ ^ (1 / 4 : ℝ) := by positivity
    rw [hγ]
    exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_right (by positivity) hM1)
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγr
  set σ := runningDiffusivity μ η r with hσd
  have hfin : C * ε ^ 2 + C * γ = 4 * ((2 * K + 12 * C₂ + C₁ + K') * (ε ^ 2 + γ)) := by
    rw [hC]; ring
  rw [hfin]
  refine opNormLE_of_entries fun i j => ?_
  set p : Plane := EuclideanSpace.single j 1 with hp
  have hp1 : ‖p‖ = 1 := by simp [hp]
  have hrhs : 0 ≤ (2 * K + 12 * C₂ + C₁ + K') * (ε ^ 2 + γ) := by positivity
  by_cases hc : IntegrableOn (fun b : Drift => correctedFluxDefect (openSquare x r) (density η b r)
      (stream η b r) σ i j) G μ
  swap
  · rw [integral_undef hc, abs_zero]; exact hrhs
  obtain ⟨iA, iB, iX, iρ, ik, ien, ia⟩ := hint μ η r hη hr0 p x r hr0
  obtain ⟨rA, rB, rX, rρ, rk, ren, ra⟩ := hres μ Q hQ η r hη hr hσ x p G M hp1 hG hM
  obtain ⟨fA, fB, fρ, fk⟩ := hfl μ Q hQ η r hη hr0 p
  have hE := hen μ Q hQ η r hη hr0 p hp1
  rw [fA] at rA
  rw [fB] at rB
  rw [fρ, sub_zero] at rρ
  rw [fk, sub_zero] at rk
  set Ξ := stationaryMean μ (fun b y => meanShift η b r p y • residual η b r y) with hΞ
  set A₀ := stationaryMean μ (fun b y => (meanShift η b r p y / r) ^ 2) with hA₀
  have hA₀0 : 0 ≤ A₀ := integral_nonneg fun b => integral_nonneg fun y => sq_nonneg _
  have hdens : ∀ (b : Drift) y, 0 ≤ density η b r y := fun b y => ENNReal.toReal_nonneg
  have hA₁0 : 0 ≤ stationaryMean μ
      (fun b y => density η b r y * (meanShift η b r p y / r) ^ 2) :=
    integral_nonneg fun b => integral_nonneg fun y => mul_nonneg (hdens b y) (sq_nonneg _)
  have hCr : C₂ / r ≤ C₂ * γ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hγr hC₂.le
  have hCγ : C₂ * γ ≤ 2 * C₂ * γ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC₂.le one_le_two) hγ0
  have hν : (μ.restrict G).real univ ≤ 1 := by simp
  -- the deterministic statement on the event
  have key := fun (b : Drift) (hb : b ∈ G) => hloc x r σ ε (density η b r) (stream η b r)
    (residual η b r) hr0 hσ ⟨hε.1, hε1⟩ (hgauge η r b hη hr0 x r hr0).isCoeff (hgood b hb).1
    (hgauge η r b hη hr0 x r hr0).contDiffOn.continuousOn (hgood b hb).2 p (meanShift η b r p)
    (∇ (meanShift η b r p)) hp1 (meanShift_isH1 hH1 hreg hη hr0 b p x r)
    (hPhi η r b p hη hr0 x r hr0)
  have hae : ∀ᵐ b ∂μ.restrict G, b ∈ G := ae_restrict_mem hG
  have en := (setIntegral_le_integral (s := G) ien (ae_of_all _ fun b =>
    average_nonneg fun y => mul_nonneg (hdens b y) (sq_nonneg _))).trans ren
  have ea := (setIntegral_le_integral (s := G) ia (ae_of_all _ fun b =>
    average_nonneg fun y => sq_nonneg _)).trans ra
  obtain ⟨eΞ, eT⟩ := mean_energy (μ.restrict G) hν iA.restrict iB.restrict iX.restrict ien.restrict
    ia.restrict hp1 hσ hε.1 hε2 hγ0 hC₁ (by positivity : 0 < 2 * C₂) hA₀0 (N := σ - A₀ / 2) le_rfl
    (hae.mono fun b hb => (key b hb).1) (hae.mono fun b hb => (key b hb).2.2)
    (rA.trans hCγ) (rB.trans hCγ) (rX.trans hCγ)
    (en.trans (by rw [hE]; linarith only [hCr, hCγ, hA₁0])) (ea.trans (by linarith only [hCr, hCγ]))
  have hS := (mean_S (μ.restrict G) iA.restrict iB.restrict ien.restrict p σ).1
  have iT := hS.add ((ia.restrict (s := G)).add
    (((integrable_const 1).add (ien.restrict (s := G))).const_mul (ε ^ 2)) |>.const_mul C₁)
  have hδ : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hκ : |rotMatrix i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [rotMatrix]
  have fin := mean_core (μ.restrict G) hν iA.restrict iB.restrict iT iρ.restrict ik.restrict hc
    (Ξ := Ξ) (γ := K' * (ε ^ 2 + γ)) (D := 2 * C₂ * γ) i hσ hε.1 hC₁ hδ hκ
    (hae.mono fun b hb => ?_) (rA.trans hCγ) (rB.trans hCγ) (rρ.trans hCγ) (rk.trans hCγ) eΞ eT
  · refine fin.trans ?_
    have e1 : 0 ≤ C₂ * ε ^ 2 := by positivity
    have e2 : 0 ≤ C₁ * γ := by positivity
    have e3 : 0 ≤ C₁ * ε ^ 2 := by positivity
    have e4 : 0 ≤ K' * (ε ^ 2 + γ) := by positivity
    linarith only [e1, e2, e3, e4]
  · refine le_trans (le_trans (le_of_eq ?_) (sq_coord_le _ i)) (key b hb).2.1
    rw [correctedFluxDefect_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change _ = ((⨍ y in openSquare x r,
      flux (density η b r) (stream η b r) (positionGrad η b r p) y) i -
        σ * (⨍ y in openSquare x r, positionGrad η b r p y) i - _) ^ 2
    ring

end PlanarDrift
