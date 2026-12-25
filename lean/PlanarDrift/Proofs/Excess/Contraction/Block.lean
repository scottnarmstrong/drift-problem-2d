module

public import PlanarDrift.Proofs.Excess.Contraction.Close
public import PlanarDrift.Proofs.Excess.Contraction.Good
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.SourceApi

/-! `Excess.Block`: Step 3 of the proof of Lemma 12.2, (12.6), §12.2 and
§12.2. The case of small `m`, where there are no cells far from the boundary, needs no other
argument: then every cell is counted as a cell close to the boundary. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Contraction

/-- The Cauchy–Schwarz inequality for means over the cells. -/
lemma mean_mul_le (m : ℕ) (f g : (Fin 2 → Fin (3 ^ m)) → ℝ) {a b : ℝ}
    (ha : (9 ^ m : ℝ)⁻¹ * ∑ K, f K ^ 2 ≤ a) (hb : (9 ^ m : ℝ)⁻¹ * ∑ K, g K ^ 2 ≤ b) :
    (9 ^ m : ℝ)⁻¹ * ∑ K, f K * g K ≤ √a * √b := by
  have hN : (0 : ℝ) ≤ (9 ^ m : ℝ)⁻¹ := by positivity
  calc (9 ^ m : ℝ)⁻¹ * ∑ K, f K * g K
      ≤ (9 ^ m : ℝ)⁻¹ * (√(∑ K, f K ^ 2) * √(∑ K, g K ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ f g) hN
    _ = √((9 ^ m : ℝ)⁻¹ * ∑ K, f K ^ 2) * √((9 ^ m : ℝ)⁻¹ * ∑ K, g K ^ 2) := by
        rw [Real.sqrt_mul hN, Real.sqrt_mul hN, mul_mul_mul_comm, Real.mul_self_sqrt hN]
    _ ≤ √a * √b := by gcongr

/-- The operator norms of a matrix and of its transpose have the same bounds. -/
lemma opNormLE_transpose {A : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ} (h : OpNormLE A M) :
    OpNormLE A.transpose M := by
  intro p
  set q := matVec A.transpose p with hq
  have e : ⟪q, q⟫ = ⟪matVec A q, p⟫ := by
    have : ∀ r : Plane, ⟪matVec A.transpose p, r⟫ = ⟪matVec A r, p⟫ := fun r => by
      simp only [matVec, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
      ring
    exact this q
  rw [real_inner_self_eq_norm_sq] at e
  have h1 : ‖q‖ ^ 2 ≤ M * ‖q‖ * ‖p‖ := by
    rw [e]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h q) (norm_nonneg _))
  rcases (norm_nonneg q).eq_or_lt with h0 | h0
  · rw [← h0]
    have := (norm_nonneg _).trans (h p)
    exact this
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- The average of `(𝐚-σ)∇v` over the square for `Z(v) ≤ 1`, §12.2. -/
theorem exists_flux_bound (hCP : Excess.CellPairs.Stmt) (hPE : Excess.PairEnergy.Stmt)
    (hFP : Excess.FluxDefectPair.Stmt) (hFG : TK.FluxGradient.Stmt) (hEx : TK.PairExists.Stmt)
    (hC : Bg.Cells.Stmt) (hW : Bg.WeakSolH10.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ) (m : ℕ),
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
      excess z l ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) →
      ∀ E M : ℝ, 0 ≤ E → 0 ≤ M →
      (∀ K, defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal E) →
      (∀ K, OpNormLE (fluxDefect (cell z l m K) ρ k σ) M) →
      ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare z l) v Dv →
        IsWeakSol (openSquare z l) ρ k 0 0 Dv → avgEnergy (openSquare z l) ρ Dv ≤ 1 →
        ‖⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)‖ ≤
          C * ((3 : ℝ) ^ (-(m : ℝ) / 20) * E + M) := by
  classical
  obtain ⟨A, HA⟩ := exists_good_cells
  obtain ⟨C, hC0, HC⟩ := hCP A
  refine ⟨3 + 2 * √C + 2 * √12, by positivity, ?_⟩
  intro z l hl ρ k σ m hc hσ hex E M hE hM hdE hdM v Dv hv hs hZ
  set t : ℝ := (3 : ℝ) ^ (-(m : ℝ) / 10) with ht'
  obtain ⟨ht, p1, p2, p3, -, p5⟩ := powers m ht'
  have ht0 := ht.1
  have hsqt : (3 : ℝ) ^ (-(m : ℝ) / 20) = √t := by
    rw [ht', Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  obtain ⟨G, hG, hGθ⟩ := HA z l hl m t ht
    (by rw [p1]; exact pow_le_of_le_one ht0.le ht.2 (by norm_num))
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hsσ : √σ ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hσ.2])
  have hτ : t ^ 10 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ ht0.le ht.2⟩
  have hs3 : 0 < l / 3 ^ m := by positivity
  have hsub := fun K => cell_subset hC hl m K (z := z)
  have hcK := fun K => IsCoeff.mono hc (hsub K)
  have hvK := fun K => Bg.H1Restrict.proof _ _ (Norms.isOpen_openSquare _ _) (hsub K) v Dv hv
  have hsK := fun K => weakSol_mono hs (hsub K)
  have hd : ∀ K, defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal (t ^ 10) := fun K => by
    refine (defect_cell_le z l ρ k σ m K).trans ((mul_le_mul_right hex _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), p2]
    exact ENNReal.ofReal_le_ofReal p5
  choose u w φ Du Dw Dφ hP using fun K => hEx (subCentre z l (3 ^ m) K) (l / 3 ^ m) σ ρ k hs3 hσ0
    (hcK K) (⨍ x in cell z l m K, Dv x)
  set Z : (Fin 2 → Fin (3 ^ m)) → ℝ := fun K => avgEnergy (cell z l m K) ρ Dv with hZdef
  set X : (Fin 2 → Fin (3 ^ m)) → ℝ := fun K =>
    avgEnergy (cell z l m K) ρ (fun x => Dv x - Du K x) with hXdef
  have hZ0 : ∀ K, 0 ≤ Z K := fun K => avgEnergy_nonneg _ _ _
  have hX0 : ∀ K, 0 ≤ X K := fun K => avgEnergy_nonneg _ _ _
  -- the bound in one cell
  have cellK : ∀ K, ‖⨍ x in cell z l m K, (flux ρ k Dv x - σ • Dv x)‖ ≤
      3 * M * (1 * Z K) + 2 * E * (1 * if K ∈ G then X K else 0) +
        2 * E * ((if K ∈ G then 0 else 1) * Z K) := fun K => by
    obtain ⟨c1, -, c3⟩ := cell_estimates hFG hPE hFP hW hs3 (hcK K) hσ hτ (hd K) (hvK K) (hsK K)
      (hP K)
    have hMZ : 0 ≤ 3 * M * (1 * Z K) := mul_nonneg (by positivity) (by simpa using hZ0 K)
    by_cases hK : K ∈ G
    · simp only [hK, ite_true, zero_mul, mul_zero, add_zero, one_mul]
      refine (c3 E hE (hdE K)).trans (add_le_add ?_ ?_)
      · have hp : ‖⨍ x in cell z l m K, Dv x‖ ≤ 3 * Z K := by
          refine le_of_sq_le_sq (c1.trans ?_) (by linarith [hZ0 K])
          have : 0 ≤ Z K ^ 2 := sq_nonneg _
          rw [mul_pow]
          change 8 * Z K ^ 2 ≤ _
          linarith
        calc _ ≤ M * ‖⨍ x in cell z l m K, Dv x‖ := hdM K _
          _ ≤ M * (3 * Z K) := by gcongr
          _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsσ hE) (hX0 K)
    · simp only [hK, ite_false, mul_zero, add_zero, one_mul] at hMZ ⊢
      have h := norm_flux_sub_le hFG hs3 (hcK K) hσ0 hE (hdE K) (hvK K) (hsK K)
      refine (h.trans ?_).trans (le_add_of_nonneg_left hMZ)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsσ hE) (hZ0 K)
  -- the means of the squares
  have mZ : (9 ^ m : ℝ)⁻¹ * ∑ K, Z K ^ 2 ≤ 1 := by
    have h : ⨍ x in openSquare z l, ρ x * ‖Dv x‖ ^ 2 ≤ 1 := by
      rw [← avgEnergy_sq hc]; exact pow_le_one₀ (avgEnergy_nonneg _ _ _) hZ
    rw [average_cells_real hC hl m (integrable_energy hc hv.gradMemLp)] at h
    simpa only [hZdef, avgEnergy_sq (hcK _)] using h
  have m1 : (9 ^ m : ℝ)⁻¹ * ∑ _K : Fin 2 → Fin (3 ^ m), (1 : ℝ) ^ 2 ≤ 1 := by
    rw [mean_const]; norm_num
  have mX : (9 ^ m : ℝ)⁻¹ * ∑ K, (if K ∈ G then X K else 0) ^ 2 ≤ C * t := by
    rcases hGθ with rfl | ⟨θ, hθ, hθ1⟩
    · simp only [Finset.notMem_empty, ite_false]
      have : (9 ^ m : ℝ)⁻¹ * ∑ _K : Fin 2 → Fin (3 ^ m), (0 : ℝ) ^ 2 = 0 := by simp
      rw [this]; positivity
    · have h := HC z l hl ρ k σ m hc hσ hex v Dv hv hs hZ θ hθ u w φ Du Dw Dφ hP
      rw [p3] at h
      refine (mean_mono m fun K => ?_).trans (h.trans ?_)
      · by_cases hK : K ∈ G
        · simp only [hK, ite_true, hθ1 K hK, one_mul]; exact le_rfl
        · simp only [hK, ite_false, zero_pow two_ne_zero]
          exact mul_nonneg (hθ.mem_Icc _).1 (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht0.le ht.2 (by norm_num)) hC0.le
  have mG : (9 ^ m : ℝ)⁻¹ * ∑ K, (if K ∈ G then (0 : ℝ) else 1) ^ 2 ≤ 12 * t := by
    have e : ∑ K, (if K ∈ G then (0 : ℝ) else 1) ^ 2 = ((Gᶜ).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (fun K => K ∈ G)]
      rw [Finset.sum_eq_zero fun K hK => by simp [(Finset.mem_filter.1 hK).2], zero_add]
      refine Finset.sum_congr (by ext K; simp) fun K hK => ?_
      simp [Finset.mem_compl.1 hK]
    rw [e, inv_mul_le_iff₀ (by positivity)]
    linarith
  -- the sum
  have hi : IntegrableOn (fun x => flux ρ k Dv x - σ • Dv x) (openSquare z l) :=
    ((memLp_flux hc hv.gradMemLp).sub (hv.gradMemLp.const_smul σ)).integrable one_le_two
  rw [average_cells hC hl m hi, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (by positivity : (0 : ℝ) ≤ (9 ^ m : ℝ)⁻¹)).trans (mean_mono m cellK)
  refine h1.trans ?_
  simp only [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have r1 := mean_mul_le m (fun _ => 1) Z m1 mZ
  have r2 := mean_mul_le m (fun _ => 1) (fun K => if K ∈ G then X K else 0) m1 mX
  have r3 := mean_mul_le m (fun K => if K ∈ G then (0 : ℝ) else 1) Z mG mZ
  simp only [Real.sqrt_one, one_mul] at r1 r2
  rw [Real.sqrt_one, mul_one, Real.sqrt_mul (by norm_num)] at r3
  rw [Real.sqrt_mul hC0.le] at r2
  rw [hsqt, mul_left_comm _ (3 * M), mul_left_comm _ (2 * E), mul_left_comm _ (2 * E)]
  have t1 := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 3 * M)
  have t2 := mul_le_mul_of_nonneg_left r2 (by positivity : (0 : ℝ) ≤ 2 * E)
  have t3 := mul_le_mul_of_nonneg_left r3 (by positivity : (0 : ℝ) ≤ 2 * E)
  refine (add_le_add (add_le_add t1 t2) t3).trans ?_
  have x1 : 0 ≤ √t * E := by positivity
  have x2 : 0 ≤ √C * M := by positivity
  have x3 : 0 ≤ √12 * M := by positivity
  linarith

end PlanarDrift.Contraction

namespace PlanarDrift

open Contraction

/-- Step 3 of the proof of Lemma 12.2, (12.6). -/
theorem Excess.Block.proof_of (hCP : Excess.CellPairs.Stmt) (hPE : Excess.PairEnergy.Stmt)
    (hFP : Excess.FluxDefectPair.Stmt) (hFT : Excess.FluxDefectTranspose.Stmt)
    (hFG : TK.FluxGradient.Stmt) (hDS : TK.DefectSharp.Stmt) (hEx : TK.PairExists.Stmt) :
    Excess.Block.Stmt := by
  obtain ⟨C, hC0, HC⟩ := exists_flux_bound hCP hPE hFP hFG hEx Bg.Cells.proof
    Bg.WeakSolH10.proof
  refine ⟨2 * C, by positivity, ?_⟩
  intro z l hl ρ k σ m hc hσ hex E M hE hM hdE hdM
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set B : ℝ := C * ((3 : ℝ) ^ (-(m : ℝ) / 20) * E + M) with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ k', k' = k ∨ k' = -k → ∀ v p, IsH1 (openSquare z l) v p →
      IsWeakSol (openSquare z l) ρ k' 0 0 p → avgEnergy (openSquare z l) ρ p ≤ 1 →
      ‖⨍ x in openSquare z l, (flux ρ k' p x - σ • p x)‖ ≤ B := by
    rintro k' (rfl | rfl) v p hv hs hZ
    · exact HC z l hl ρ k' σ m hc hσ hex E M hE hM hdE hdM v p hv hs hZ
    · refine HC z l hl ρ (-k) σ m (hc.neg) hσ ?_ E M hE hM (fun K => ?_) (fun K => ?_)
        v p hv hs hZ
      · rwa [Coarse.excess_neg]
      · rw [Coarse.defect_neg]; exact hdE K
      · rw [hFT]; exact opNormLE_transpose (hdM K)
  refine (hDS z l σ B ρ k hl hσ0 hc hB0 fun k' hk' v p hv hs => ?_).trans ?_
  · -- homogeneity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set s := avgEnergy (openSquare z l) ρ p + ε / (B + 1) with hs'
    have hZ := avgEnergy_nonneg (openSquare z l) ρ p
    have hs0 : 0 < s := by positivity
    have h1 := key k' hk' (s⁻¹ • v) (s⁻¹ • p) (hv.const_smul s⁻¹) (weakSol_smul s⁻¹ hs) (by
      rw [avgEnergy_smul _ _ (by positivity), inv_mul_le_iff₀ hs0, mul_one, hs']
      exact le_add_of_nonneg_right (by positivity))
    have e : ∀ x, flux ρ k' (s⁻¹ • p) x - σ • (s⁻¹ • p) x =
        s⁻¹ • (flux ρ k' p x - σ • p x) := fun x => by
      rw [flux_smul, Pi.smul_apply, smul_sub, smul_comm σ]
    simp only [e] at h1
    rw [average_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hs0] at h1
    refine h1.trans ?_
    have h2 : ε / (B + 1) * B ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    rw [hs', add_mul, mul_comm _ B]
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 / 2 ≤ √σ := Real.le_sqrt_of_sq_le (by linarith [hσ.1])
    rw [div_le_iff₀ (by positivity)]
    calc B = 2 * B * (1 / 2) := by ring
      _ ≤ 2 * B * √σ := by gcongr
      _ = _ := by rw [hB]; ring

end PlanarDrift
