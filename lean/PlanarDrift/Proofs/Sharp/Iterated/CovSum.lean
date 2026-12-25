module

public import PlanarDrift.Proofs.Residual.LeadingA.Cells
public import PlanarDrift.Proofs.Residual.LeadingB.Numbers
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Statements.Sharp.Iterated

/-! Target `Sharp.CovSum`, (11.10), §11.4 and §13.2: the sum of the covariances of the
`ξ̂_z` is `η² Q_{r₀}` up to `g^{3/2}`, on both sides.

The covariances `γ` of the `ξ̂_z` vanish for `|z|_∞ > N` (`cov_localCell_eq_zero`), and by
Lemma 11.7 they differ from the covariances `γ'` of the `ξ̃_z` by `O(g^{P/5})`. Then `sum_box_le`,
applied to `γ` and to `-γ`, gives `|∑ γ - ∑ γ'| ≤ ∑_{|z| > g⁻³} |γ'| + 9 g⁻⁶ e (2M + e)`. The
first term is at most `g²` (`Sharp.CovTail`), the second one too, since `P ≥ 45`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace CovSum

/-- The error from Lemma 11.7, summed over `|z|_∞ ≤ g⁻³`, is at most `g²`. -/
private lemma local_error {g P B M D e : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 45 ≤ P) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hMD : M ≤ D) (he : e = g ^ (P / 5) * B) (hs : 9 * (B * (2 * D + B)) * g ≤ 1) :
    9 * (g ^ (-3 : ℝ)) ^ 2 * (e * (2 * M + e)) ≤ g ^ 2 := by
  have hD : 0 ≤ D := hM.trans hMD
  have h1 : g ^ (P / 5) ≤ g ^ (9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
  have h2 : g ^ (P / 5) ≤ 1 := Real.rpow_le_one hg.le hg1 (by linarith only [hP])
  have h0 : 0 < g ^ (P / 5) := by positivity
  have h3 : e * (2 * M + e) ≤ g ^ (9 : ℝ) * (B * (2 * D + B)) := by
    have h4 : e ≤ B := by rw [he]; exact mul_le_of_le_one_left hB h2
    calc e * (2 * M + e) ≤ e * (2 * D + B) := by
          have : 0 ≤ e := by rw [he]; positivity
          gcongr
      _ = g ^ (P / 5) * (B * (2 * D + B)) := by rw [he]; ring
      _ ≤ _ := by gcongr
  have h5 : (g ^ (-3 : ℝ)) ^ 2 * g ^ (9 : ℝ) = g ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_add hg, ← Real.rpow_natCast]
    norm_num
  calc _ ≤ 9 * (g ^ (-3 : ℝ)) ^ 2 * (g ^ (9 : ℝ) * (B * (2 * D + B))) := by gcongr
    _ = 9 * ((g ^ (-3 : ℝ)) ^ 2 * g ^ (9 : ℝ)) * (B * (2 * D + B)) := by ring
    _ = (9 * (B * (2 * D + B)) * g) * g ^ 2 := by rw [h5]; ring
    _ ≤ 1 * g ^ 2 := by gcongr
    _ = _ := one_mul _

/-- The number `P` is at least `45`, under the standing assumptions. -/
private lemma standing_le_P {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} :
    Standing μ Q A fun S _ => 45 ≤ S.P :=
  ⟨45, fun _ _ _ hP => ⟨1, 1, le_rfl, one_pos, fun _ _ _ _ _ _ _ => hP⟩⟩

end CovSum

open LeadingB LeadingLocal CovSum in
/-- (11.10) on both sides, §11.4 and §13.2. -/
theorem Sharp.CovSum.proof_of (hF : Residual.LocalField.Stmt) (hLo : Residual.Local.Stmt)
    (hSC : Residual.SumCov.Stmt) (hPa : Residual.Params.Stmt) (hT : Sharp.CovTail.Stmt) :
    Sharp.CovSum.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, hC, hF⟩ := hF
  obtain ⟨B, hB, hψ⟩ := exists_isCkTest_cell hω
  obtain ⟨A₁, hLo⟩ := hLo μ Q hμ
  obtain ⟨C₂, A₂, hSC⟩ := hSC ω hω μ Q hμ
  obtain ⟨A₃, hT⟩ := hT ω hω μ Q hμ
  set K := max 100 (9 * (B * (2 * (C * B) + B))) with hK
  have hK1 : 100 ≤ K := le_max_left _ _
  refine ⟨max 100 (max A₁ (max A₂ A₃)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine standing_mono hμ (standing_and (standing_numbers Residual.SmallPower.proof hPa hμ
    (by linarith : 1 ≤ K) hA.1) (standing_and (standing_le_P (μ := μ) (Q := Q) (A := A))
    (standing_and (hLo A hA.2.1) (standing_and (hSC A hA.2.2.1) (hT A hA.2.2.2))))) ?_
  rintro S - - hSl ⟨N, hP, hLo, hSC, hT⟩ p hp
  have hg := N.g_pos
  have hg100 : S.g ≤ 1 / 100 := by
    have := (mul_le_mul_of_nonneg_right hK1 hg.le).trans N.small
    linarith only [this]
  have hg1 : S.g ≤ 1 := by linarith only [hg100]
  have hr1 := N.one_le_r₀
  have hr0 : 0 < S.r₀ := by linarith only [hr1]
  have hη0 := N.eta_mem.1
  have hN4 := N.four_le
  have hδ := N.δ_nonneg
  have hδ1 : S.δ ≤ 1 := by
    have h1 : S.g ^ (-(1 / 200) : ℝ) * √S.g ≤ 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]
      exact Real.rpow_le_one hg.le hg1 (by norm_num)
    have h2 := N.δ_le.trans h1
    exact (le_mul_of_one_le_left hδ (by linarith only [hK1] : (1 : ℝ) ≤ K)).trans h2
  set M := C * S.δ * B with hM
  have hM0 : 0 ≤ M := by positivity
  have hMD : M ≤ C * B := by
    rw [hM, mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) hδ1
  have hX := fun z => (hF S z hη0 hr0 hN4 hδ N.sigma).2.2 _ B (hψ p hp z)
  have hXs : ∀ z, Measurable[Drift.sigma (S.haloAt z)] (S.localCell ω p z) := fun z => (hX z).1
  have hXm : ∀ z, Measurable (S.localCell ω p z) := fun z =>
    (hXs z).mono (Drift.sigma_le (measurableSet_haloAt S z)) le_rfl
  have hXn : ∀ z, eLpNorm (S.localCell ω p z) 2 S.μ ≤ ENNReal.ofReal M := fun z =>
    eLpNorm_le_of_bound (hXm z) (hX z).2.2
  have hX2 := fun z => memLp_of_eLpNorm_le (hXn z)
  have hd : ∀ z, eLpNorm (fun b => S.localCell ω p z b - S.trueCell ω p z b) 2 S.μ ≤
      ENNReal.ofReal (S.g ^ (S.P / 5) * B) := fun z => hLo z _ B (hψ p hp z)
  have hY2 : ∀ z, MemLp (S.trueCell ω p z) 2 S.μ := fun z => by
    have e : S.trueCell ω p z = S.localCell ω p z -
        fun b => S.localCell ω p z b - S.trueCell ω p z b := by ext b; simp
    rw [e]
    exact (hX2 z).sub (memLp_of_eLpNorm_le (hd z))
  set γ : (Fin 2 → ℤ) → ℝ := fun w => cov[S.localCell ω p 0, S.localCell ω p w; S.μ] with hγ
  set γ' : (Fin 2 → ℤ) → ℝ := fun w => cov[S.trueCell ω p 0, S.trueCell ω p w; S.μ] with hγ'
  set e := S.g ^ (S.P / 5) * B with he
  have he0 : 0 ≤ e := by positivity
  have hγ0 : ∀ w ∉ box S.N, γ w = 0 := fun w hw => cov_localCell_eq_zero hSl hr1 hXs hX2 hw
  have hγd : ∀ w, |γ w - γ' w| ≤ e * (2 * M + e) := fun w =>
    abs_cov_sub_le (hX2 0) (hX2 w) (hY2 0) (hY2 w) hM0 he0 (hXn 0) (hXn w) (hd 0) (hd w)
  obtain ⟨hsum, -⟩ := hSC p hp
  have hT := hT p hp
  have hsum' : HasSum γ' (S.η ^ 2 * runningStrength S.μ S.η S.r₀) := hsum
  -- the box of side `2N` lies in the disk of radius `g⁻³`
  have hgi : 100 ≤ S.g⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hg]
    linarith only [hg100]
  have hR3 : S.g ^ (-3 : ℝ) = S.g⁻¹ ^ 3 := by
    rw [Real.rpow_neg hg.le, inv_pow]; norm_cast
  have hR4 : 4 * S.g⁻¹ ≤ S.g⁻¹ ^ 3 := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hg.le)
    nlinarith only [hgi]
  have hR1 : 1 ≤ S.g ^ (-3 : ℝ) := by rw [hR3]; linarith only [hR4, hgi]
  have hNR : 2 * (S.N : ℝ) ≤ S.g ^ (-3 : ℝ) := by
    have h1 := Numbers.n_le N (by linarith only [hK1] : (1 : ℝ) ≤ K)
    have h2 : S.g ^ (-(1 / 100) : ℝ) ≤ S.g⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    rw [hR3]
    linarith only [N.N_le, h1, h2, hR4]
  have he2 : 0 ≤ e * (2 * M + e) := by positivity
  have s1 := sum_box_le hR1 hNR he2 hγ0 hγd hsum'.summable
  have s2 := sum_box_le (γ := fun w => -γ w) (γ' := fun w => -γ' w) hR1 hNR he2
    (fun w hw => by rw [hγ0 w hw, neg_zero])
    (fun w => by rw [neg_sub_neg, abs_sub_comm]; exact hγd w) hsum'.summable.neg
  simp only [abs_neg, Finset.sum_neg_distrib, tsum_neg] at s2
  rw [hsum'.tsum_eq] at s1 s2
  have err : 9 * (S.g ^ (-3 : ℝ)) ^ 2 * (e * (2 * M + e)) ≤ S.g ^ 2 :=
    local_error hg hg1 hP hB.le hM0 hMD he
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le).trans N.small)
  have hfin : 2 * S.g ^ 2 ≤ S.g ^ (3 / 2 : ℝ) := by
    have h1 : √S.g ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [hg100]⟩
    have h2 : S.g ^ 2 = √S.g * S.g ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg, ← Real.rpow_natCast]
      norm_num
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hg.le (3 / 2 : ℝ))
    linarith only [h3]
  change |∑ w ∈ box S.N, γ w - S.η ^ 2 * runningStrength S.μ S.η S.r₀| ≤ _
  rw [abs_le]
  constructor <;> linarith only [s1, s2, hT, err, hfin]

end PlanarDrift
