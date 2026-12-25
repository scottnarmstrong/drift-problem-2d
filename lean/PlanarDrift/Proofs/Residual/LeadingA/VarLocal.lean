module

public import PlanarDrift.Proofs.Residual.LeadingA.Cells
public import PlanarDrift.Proofs.Residual.LeadingA.Local

/-! `Residual.VarLocal`, Step 1 of the proof of Lemma 11.8, §11.4, with (11.10).
The covariances of the `ξ̂_z` are summed over the pairs of points of the block; they vanish for
`|z|_∞ > N`, and for `|z| ≤ g⁻³` they are close to those of the `ξ̃_z`, by l.CU.local. The
errors are `C n N³ δ² ≤ n² g / 2`, since `N³ δ² ≤ Λ g` and `n ≥ g^{-1/100}`, and
`C n² g^{P/5-6} ≤ n² g / 2`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace LeadingLocal

/-- The error at the boundary of the block. -/
private lemma boundary_error {A Cst P g l M D : ℝ} {N n : ℕ} (hP : 0 ≤ P)
    (hg : 0 < g) (hl : 1 ≤ l) (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ A * P * l + 2)
    (hM : M ^ 2 = D ^ 2 * (A ^ 2 * Cst ^ 2 * N ^ 4 * (P * g) * l ^ 2))
    (hn : 36 * D ^ 2 * A ^ 2 * Cst ^ 2 * P * (A * P + 2) ^ 7 * l ^ 9 ≤ n) :
    (2 * N + 1) ^ 2 * (2 * N * n) * M ^ 2 ≤ (n : ℝ) ^ 2 * (g / 2) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2 : (N : ℝ) ≤ (A * P + 2) * l := by linarith only [hN, hl]
  have h3 : (N : ℝ) ^ 7 ≤ (A * P + 2) ^ 7 * l ^ 7 := by
    rw [← mul_pow]
    gcongr
  set c := D ^ 2 * A ^ 2 * Cst ^ 2 * P with hc
  have hc0 : 0 ≤ c := by positivity
  have h4 : 36 * c * (N : ℝ) ^ 7 * l ^ 2 ≤ n := by
    refine le_trans ?_ hn
    calc 36 * c * (N : ℝ) ^ 7 * l ^ 2 ≤ 36 * c * ((A * P + 2) ^ 7 * l ^ 7) * l ^ 2 := by gcongr
      _ = _ := by rw [hc]; ring
  have h5 : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * N ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (show 2 * (N : ℝ) + 1 ≤ 3 * N by linarith only [h1])
      2).trans_eq (by ring)
  calc (2 * (N : ℝ) + 1) ^ 2 * (2 * N * n) * M ^ 2
      ≤ 9 * N ^ 2 * (2 * N * n) * M ^ 2 := by gcongr
    _ = (36 * c * (N : ℝ) ^ 7 * l ^ 2) * (n * (g / 2)) := by rw [hM, hc]; ring
    _ ≤ n * (n * (g / 2)) := by gcongr
    _ = _ := by ring

/-- The error in (11.10). -/
private lemma local_error {g P B M D e : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 80 ≤ P) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hMD : M ≤ D) (he : e = g ^ (P / 5) * B) (hs : 18 * (B * (2 * D + B)) * g ≤ 1) :
    9 * (g ^ (-3 : ℝ)) ^ 2 * (e * (2 * M + e)) ≤ g / 2 := by
  have hD : 0 ≤ D := hM.trans hMD
  have h1 : g ^ (P / 5) ≤ g ^ (8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
  have h2 : g ^ (P / 5) ≤ 1 := Real.rpow_le_one hg.le hg1 (by linarith only [hP])
  have h0 : 0 < g ^ (P / 5) := by positivity
  have h3 : e * (2 * M + e) ≤ g ^ (8 : ℝ) * (B * (2 * D + B)) := by
    have h4 : e ≤ B := by rw [he]; exact mul_le_of_le_one_left hB h2
    calc e * (2 * M + e) ≤ e * (2 * D + B) := by
          have : 0 ≤ e := by rw [he]; positivity
          gcongr
      _ = g ^ (P / 5) * (B * (2 * D + B)) := by rw [he]; ring
      _ ≤ _ := by gcongr
  have h5 : (g ^ (-3 : ℝ)) ^ 2 * g ^ (8 : ℝ) = g * g := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_add hg]
    norm_num
    ring
  calc _ ≤ 9 * (g ^ (-3 : ℝ)) ^ 2 * (g ^ (8 : ℝ) * (B * (2 * D + B))) := by gcongr
    _ = 9 * ((g ^ (-3 : ℝ)) ^ 2 * g ^ (8 : ℝ)) * (B * (2 * D + B)) := by ring
    _ = (18 * (B * (2 * D + B)) * g) * (g / 2) := by rw [h5]; ring
    _ ≤ 1 * (g / 2) := by gcongr
    _ = _ := one_mul _

end LeadingLocal

open LeadingLocal

theorem Residual.VarLocal.proof_of (hF : Residual.LocalField.Stmt)
    (hSh : Residual.LocalShift.Stmt) (hLo : Residual.Local.Stmt) (hPa : Residual.Params.Stmt)
    (hSP : Residual.SmallPower.Stmt) : Residual.VarLocal.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, hC, hF⟩ := hF
  obtain ⟨B, hB, hψ⟩ := exists_isCkTest_cell hω
  obtain ⟨A₁, hLo⟩ := hLo μ Q hμ
  obtain ⟨Cp, -, hPa⟩ := hPa μ Q hμ
  refine ⟨max 100 A₁, fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  set K := 18 * (B * (2 * (C * B) + B))
  have hK : 0 < K := by positivity
  have hε0 : 0 < min (1 / 2) K⁻¹ := by positivity
  obtain ⟨P₁, hLo⟩ := hLo A hA.2
  obtain ⟨P₂, hPa⟩ := hPa A (min (1 / 2) K⁻¹) hA.1 hε0
  refine ⟨max 80 (max P₁ P₂), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨L₁, e₁, -, he₁, hLo⟩ := hLo Cst P hCst hP.2.1
  obtain ⟨L₂, e₂, -, he₂, hPa⟩ := hPa Cst P hCst hP.2.2
  obtain ⟨e₃, he₃, hSP⟩ := hSP Q (1 / 100)
    (36 * (C * B) ^ 2 * A ^ 2 * Cst ^ 2 * P * (A * P + 2) ^ 7) 9 hμ.nondegenerate (by norm_num)
  refine ⟨1, min 1 (min e₁ (min e₂ e₃)), le_rfl, by positivity, ?_⟩
  intro η hη R hR hInd r hr p hp hsum a
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨hη01, hη1, hη2, hη3⟩ := hη
  have hreg := hPa η ⟨hη0, hη2⟩ R hR hInd r hr
  have hLo := hLo η ⟨hη0, hη1⟩ R hR hInd r hr
  have hSP := (hSP η ⟨hη0, hη3⟩ r).2.2
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg := hreg.g_pos
  have hg2 : S.g ≤ 1 / 2 := hreg.g_le.trans (min_le_left _ _)
  have hgK : K * S.g ≤ 1 := by
    have := hreg.g_le.trans (min_le_right _ _)
    calc K * S.g ≤ K * K⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have hεi : 2 ≤ (min (1 / 2) K⁻¹)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    exact (min_le_left _ _).trans (by norm_num)
  have hl1 : 1 ≤ Real.log S.g⁻¹ := by linarith only [hreg.le_log, hεi]
  have hr1 : 1 ≤ S.r₀ := by linarith only [hreg.le_r₀, hεi]
  have hr0 : 0 < S.r₀ := by linarith only [hr1]
  have hA0 : (0 : ℝ) ≤ A := le_trans (by norm_num) hA.1
  have hP0 : (0 : ℝ) ≤ P := le_trans (by norm_num) hP.1
  have hN4 : 4 ≤ S.N := by
    have h1 : A * P * Real.log S.g⁻¹ ≤ S.N := hreg.le_N
    have h2 : 100 * 80 ≤ A * P := mul_le_mul hA.1 hP.1 (by norm_num) hA0
    have : (4 : ℝ) ≤ S.N :=
      ((show (4 : ℝ) ≤ 100 * 80 by norm_num).trans h2).trans
        ((le_mul_of_one_le_right (mul_nonneg hA0 hP0) hl1).trans h1)
    exact_mod_cast this
  have hδ := hreg.δ_pos.le
  have hδ1 : S.δ ≤ 1 := (hreg.δ_le.trans (min_le_left _ _)).trans (by norm_num)
  -- the variables
  set M := C * S.δ * B with hM
  have hM0 : 0 ≤ M := by positivity
  have hMD : M ≤ C * B := by
    rw [hM, mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) hδ1
  have hX := fun z => (hF S z hη0 hr0 hN4 hδ hreg.σ_mem).2.2 _ B (hψ p hp z)
  have hXs : ∀ z, Measurable[Drift.sigma (S.haloAt z)] (S.localCell ω p z) := fun z => (hX z).1
  have hXm : ∀ z, Measurable (S.localCell ω p z) := fun z =>
    (hXs z).mono (Drift.sigma_le (measurableSet_haloAt S z)) le_rfl
  have hXn : ∀ z, eLpNorm (S.localCell ω p z) 2 S.μ ≤ ENNReal.ofReal M := fun z =>
    eLpNorm_le_of_bound (hXm z) (hX z).2.2
  have hX2 := fun z => memLp_of_eLpNorm_le (hXn z)
  have hd : ∀ z, eLpNorm (fun b => S.localCell ω p z b - S.trueCell ω p z b) 2 S.μ ≤
      ENNReal.ofReal (S.g ^ (P / 5) * B) := fun z => hLo z _ B (hψ p hp z)
  have hY2 : ∀ z, MemLp (S.trueCell ω p z) 2 S.μ := fun z => by
    have e : S.trueCell ω p z = S.localCell ω p z -
        fun b => S.localCell ω p z b - S.trueCell ω p z b := by ext b; simp
    rw [e]
    exact (hX2 z).sub (memLp_of_eLpNorm_le (hd z))
  -- the covariances
  set γ : (Fin 2 → ℤ) → ℝ := fun w => cov[S.localCell ω p 0, S.localCell ω p w; S.μ]
  set e := S.g ^ (P / 5) * B with he
  have he0 : 0 ≤ e := by positivity
  have hγ0 : ∀ w ∉ box S.N, γ w = 0 := fun w hw => cov_localCell_eq_zero hμ hr1 hXs hX2 hw
  have hγm : ∀ w, |γ w| ≤ M ^ 2 := fun w => by
    rw [sq]
    exact abs_cov_le_mul (hX2 0) (hX2 w) hM0 hM0 (hXn 0) (hXn w)
  have hγd : ∀ w, |γ w - cov[S.trueCell ω p 0, S.trueCell ω p w; S.μ]| ≤ e * (2 * M + e) :=
    fun w => abs_cov_sub_le (hX2 0) (hX2 w) (hY2 0) (hY2 w) hM0 he0 (hXn 0) (hXn w) (hd 0) (hd w)
  have hR3 : S.g⁻¹ ^ 3 = S.g ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hg.le, inv_pow]
    norm_cast
  have hgi : 2 ≤ S.g⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hg]
    linarith only [hg2]
  -- `2N ≤ g⁻³`
  have hr' : 0 < S.r := lt_of_lt_of_le (by linarith only [one_le_length hη0 hη01 hR]) hr.1
  obtain ⟨-, m2, m3⟩ := r₀_mem hreg hε0 (min_le_left _ _) hP.1 hr'
  obtain ⟨-, l2, -, -, -, -, -, l5, -⟩ := hreg.lengths S.r₀ m2 m3
  have hNg : (S.N : ℝ) ≤ S.g⁻¹ := l5.trans (inv_anti₀ hg l2)
  have hg4 : 4 * S.g⁻¹ ≤ S.g⁻¹ ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le
      (pow_le_pow_left₀ zero_le_two hgi 2)) (inv_nonneg.2 hg.le)
  have hR1 : 1 ≤ S.g ^ (-3 : ℝ) := by rw [← hR3]; linarith only [hg4, hgi]
  have hNR : 2 * (S.N : ℝ) ≤ S.g ^ (-3 : ℝ) := by rw [← hR3]; linarith only [hNg, hg4, hgi]
  have s1 := sum_box_le hR1 hNR (by positivity) hγ0 hγd hsum
  have s2 := sum_pairs_le (n := S.n) hγm hγ0 a
  have hv : Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] =
      ∑ z ∈ cube S.n a, ∑ z' ∈ cube S.n a, γ (z' - z) := by
    rw [variance_fun_sum' fun z _ => hX2 z]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
      cov_localCell_shift hSh hω hμ hη0 hr0 hN4 hδ hp hXm z z'
  have hn : 36 * (C * B) ^ 2 * A ^ 2 * Cst ^ 2 * P * (A * P + 2) ^ 7 * Real.log S.g⁻¹ ^ 9 ≤
      S.n := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.rpow_neg hg.le, ← one_div (S.g ^ (1 / 100 : ℝ)), le_div_iff₀ (by positivity)]
    exact hSP
  have hM2 : M ^ 2 = (C * B) ^ 2 *
      (A ^ 2 * Cst ^ 2 * S.N ^ 4 * (P * S.g) * Real.log S.g⁻¹ ^ 2) := by
    have h1 : √(P * S.g) ^ 2 = P * S.g := Real.sq_sqrt (by positivity)
    have h2 : S.δ = A * Cst * S.N ^ 2 * √(P * S.g) * Real.log S.g⁻¹ := rfl
    rw [hM, h2]
    linear_combination (C ^ 2 * B ^ 2 * A ^ 2 * Cst ^ 2 * (S.N : ℝ) ^ 4 *
      Real.log S.g⁻¹ ^ 2) * h1
  have b1 := boundary_error hP0 hg hl1 (le_trans (by norm_num) hN4) hreg.N_le hM2 hn
  have b2 := local_error hg (by linarith only [hg2]) hP.1 hB.le hM0 hMD he hgK
  rw [hv]
  refine s2.trans ((add_le_add (mul_le_mul_of_nonneg_left s1 (by positivity)) b1).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [b2]) (by positivity)

end PlanarDrift
