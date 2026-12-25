module

public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Bg.ProbTilt
public import PlanarDrift.Statements.Sharp.Iterated

/-! (13.6) and (13.7), §13.2: the assembly of `Sharp.Tails`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

namespace SharpIterated

/-- `Bg.TiltedTails` for a sum whose variance `v²` is any positive number. -/
lemma tails_scaled {C : ℝ} {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hC : ∀ (s : Finset ι) (Z : ι → Ω → ℝ) (β : ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i ∈ s, ∀ᵐ ω ∂P, |Z i ω| ≤ β) →
      (∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) → ∑ i ∈ s, Var[Z i; P] = 1 →
      ∀ l : ℝ, 0 ≤ l → C * β * (1 + l) ^ 3 ≤ 1 →
        P {ω | l ≤ |∑ i ∈ s, Z i ω|} ≤ ENNReal.ofReal (6 * Real.exp (-(l ^ 2 / 2))) ∧
        ENNReal.ofReal (Real.exp (-(l ^ 2 / 2 + 2 * l)) / 6) ≤ P {ω | l - 2 ≤ ∑ i ∈ s, Z i ω})
    (s : Finset ι) (X : ι → Ω → ℝ) (M l : ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hb : ∀ i ω, |X i ω| ≤ M) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hv : 0 < Var[fun ω => ∑ i ∈ s, X i ω; P]) (hl : 0 ≤ l)
    (hs : C * (M / √Var[fun ω => ∑ i ∈ s, X i ω; P]) * (1 + l) ^ 3 ≤ 1) :
    P {ω | l * √Var[fun ω => ∑ i ∈ s, X i ω; P] ≤ |∑ i ∈ s, X i ω|} ≤
        ENNReal.ofReal (6 * Real.exp (-(l ^ 2 / 2))) ∧
      ENNReal.ofReal (Real.exp (-(l ^ 2 / 2 + 2 * l)) / 6) ≤
        P {ω | (l - 2) * √Var[fun ω => ∑ i ∈ s, X i ω; P] ≤ ∑ i ∈ s, X i ω} := by
  set V := Var[fun ω => ∑ i ∈ s, X i ω; P] with hV
  have hv' : 0 < √V := Real.sqrt_pos.2 hv
  have h2 : ∀ i, MemLp (X i) 2 P := fun i =>
    MemLp.of_bound (hm i).aestronglyMeasurable M (.of_forall fun ω => hb i ω)
  have hsum : V = ∑ i ∈ s, Var[X i; P] := by
    have h3 := IndepFun.variance_sum (s := s) (μ := P) (fun i _ => h2 i)
      fun i _ j _ hij => hi.indepFun hij
    rw [← h3, hV]
    congr 1
    ext ω
    simp
  have h4 := hC s (fun i ω => (√V)⁻¹ * X i ω) (M / √V) (fun i => (hm i).const_mul _)
    (hi.comp (fun _ x => (√V)⁻¹ * x) fun _ => measurable_const_mul _)
    (fun i _ => .of_forall fun ω => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hv'), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hb i ω) hv'.le)
    (fun i _ => by rw [integral_const_mul, h0, mul_zero])
    (by
      simp_rw [variance_const_mul]
      rw [← Finset.mul_sum, ← hsum, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne'])
    l hl hs
  have e1 : ∀ ω, ∑ i ∈ s, (√V)⁻¹ * X i ω = (∑ i ∈ s, X i ω) / √V := fun ω => by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  simp_rw [e1, abs_div, abs_of_pos hv', le_div_iff₀ hv'] at h4
  exact h4

/-- `β (1+λ)³ → 0`. -/
lemma tendsto_error {g : ℕ → ℝ} (hg : ∀ n, 0 < g n) (hg0 : Tendsto g atTop (𝓝 0)) (α : ℝ)
    (hα : 0 ≤ α) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n in atTop, K * g n ^ (1 / 20 : ℝ) * (1 + α * √(2 * Real.log (g n)⁻¹)) ^ 3 ≤ 1 := by
  set B := 1 + α * √120 with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : Tendsto (fun n => K * B ^ 3 * g n ^ (1 / 40 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow] using (hg0.rpow_const (p := (1 / 40 : ℝ))
      (Or.inr (by norm_num))).const_mul (K * B ^ 3)
  filter_upwards [h1.eventually_le_const one_pos, hg0.eventually_le_const one_pos] with n h2 h3
  refine le_trans ?_ h2
  have hgn := hg n
  have h4 : 1 ≤ g n ^ (-(1 / 120) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hgn h3 (by norm_num)
  have h5 : √(2 * Real.log (g n)⁻¹) ≤ √120 * g n ^ (-(1 / 120) : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 := Real.log_le_rpow_div (inv_nonneg.2 hgn.le) (show (0 : ℝ) < 1 / 60 by norm_num)
    rw [Real.inv_rpow hgn.le, ← Real.rpow_neg hgn.le] at h6
    have h7 : (g n ^ (-(1 / 120) : ℝ)) ^ 2 = g n ^ (-(1 / 60) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgn.le]; norm_num
    rw [mul_pow, h7, Real.sq_sqrt (by norm_num)]
    linarith
  have h8 : 1 + α * √(2 * Real.log (g n)⁻¹) ≤ B * g n ^ (-(1 / 120) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h5 hα
    rw [hB, add_mul, one_mul]
    linarith
  have h9 : g n ^ (1 / 20 : ℝ) * (g n ^ (-(1 / 120) : ℝ)) ^ 3 = g n ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hgn.le, ← Real.rpow_add hgn]; norm_num
  calc _ ≤ K * g n ^ (1 / 20 : ℝ) * (B * g n ^ (-(1 / 120) : ℝ)) ^ 3 := by gcongr
    _ = K * B ^ 3 * (g n ^ (1 / 20 : ℝ) * (g n ^ (-(1 / 120) : ℝ)) ^ 3) := by ring
    _ = _ := by rw [h9]

end SharpIterated

open SharpFrame SharpIterated in
/-- (13.6) and (13.7), §13.2. -/
theorem Sharp.Tails.proof_of (hN : Sharp.Numbers.Stmt) (hT : Bg.TiltedTails.Stmt)
    (hB : Sharp.Blocks.Stmt) (hV : Sharp.MainVariance.Stmt) : Sharp.Tails.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C₀, -, hN⟩ := hN μ Q hμ
  obtain ⟨C, hC1, hT⟩ := hT
  obtain ⟨A₁, hB⟩ := hB ω hω μ Q hμ
  obtain ⟨A₂, hV⟩ := hV ω hω μ Q hμ
  refine ⟨max 100 (max A₁ A₂), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (hN A hA.1) (atAll_and (hB A hA.2.1) (hV A hA.2.2))) ?_
  rintro Cst P η - hη - ⟨hN, hB, hV⟩ ahom hah φ ρ hφ hρ hpos α hα
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have hg0 : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝 0) := tendsto_coupling η Q
  -- the limit `ā` is at least `1/2`
  have hr0 : Tendsto (fun n : ℕ => (S (2 ^ n)).r₀) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [hN (max B 1)⁻¹ 1 1 (by positivity) one_pos] with n h
    have := h.1.le_r₀
    rw [inv_inv] at this
    exact (le_max_left _ _).trans this
  have hah1 : 1 / 2 ≤ ahom := by
    refine ge_of_tendsto (hah.comp hr0) ?_
    exact (hN 1 1 1 one_pos one_pos).mono fun n h => h.1.σ_mem.1
  set V := 4 * Real.pi * ahom ^ 2 * ∫ x, φ x ^ 2 with hVdef
  have hV0 : 0 < V := by
    have : 0 < ahom := by linarith
    positivity
  have hVl := (hV ahom hah φ ρ hφ hρ).eventually_const_le (show V / 2 < V by linarith)
  filter_upwards [hB φ hφ, hVl, hg0.eventually_le_const one_pos,
    tendsto_error hg hg0 α hα.1.le (C * (√(V / 2))⁻¹) (by positivity)] with n h1 h2 h3 h4
  obtain ⟨m1, m2, m3, m4⟩ := h1
  have hgn := hg n
  rw [le_div_iff₀ hgn] at h2
  have hL : 0 ≤ Real.log (S (2 ^ n)).g⁻¹ := Real.log_nonneg ((one_le_inv₀ hgn).2 h3)
  set l := α * √(2 * Real.log (S (2 ^ n)).g⁻¹) with hl
  have hl0 : 0 ≤ l := mul_nonneg hα.1.le (Real.sqrt_nonneg _)
  have hvar : 0 < Var[(S (2 ^ n)).mainSum ω φ ρ; μ] := lt_of_lt_of_le (by positivity) h2
  have hsmall : C * ((S (2 ^ n)).g ^ (11 / 20 : ℝ) / √Var[(S (2 ^ n)).mainSum ω φ ρ; μ]) *
      (1 + l) ^ 3 ≤ 1 := by
    refine le_trans ?_ h4
    rw [mul_assoc C (√(V / 2))⁻¹]
    gcongr
    rw [div_le_iff₀ (Real.sqrt_pos.2 hvar)]
    have h5 : √(V / 2) * √(S (2 ^ n)).g ≤ √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h2
    have h6 : (S (2 ^ n)).g ^ (11 / 20 : ℝ) =
        (S (2 ^ n)).g ^ (1 / 20 : ℝ) * √(S (2 ^ n)).g := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hgn]; norm_num
    have h7 : 0 < √(V / 2) := Real.sqrt_pos.2 (by positivity)
    calc _ = (√(V / 2))⁻¹ * (S (2 ^ n)).g ^ (1 / 20 : ℝ) * (√(V / 2) * √(S (2 ^ n)).g) := by
          rw [h6]; field_simp
      _ ≤ _ := by gcongr
  have h8 := tails_scaled (fun s Z β => hT Drift (Fin 2 → ℤ) μ s Z β) ((S (2 ^ n)).blocks ρ)
    (fun k => (S (2 ^ n)).blockPart ω φ k) _ l m1 m4 m2 m3 hvar hl0 hsmall
  have e1 : Real.exp (-(l ^ 2 / 2)) = (S (2 ^ n)).g ^ (α ^ 2) := by
    rw [Real.rpow_def_of_pos hgn, hl, mul_pow, Real.sq_sqrt (by positivity), Real.log_inv]
    congr 1
    ring
  have e2 : Real.exp (-(l ^ 2 / 2 + 2 * l)) =
      (S (2 ^ n)).g ^ (α ^ 2) * Real.exp (-(2 * l)) := by
    rw [neg_add, Real.exp_add, e1]
  rw [e1, e2] at h8
  exact h8

end PlanarDrift
