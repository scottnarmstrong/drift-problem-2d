module

public import PlanarDrift.Proofs.Elliptic.Norms.Dual
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `TK.NormsSource` (Lemma 6.3 (iii), §6.3) and `TK.SourceBounds` (§6.3, §6.2,
§6.4). For the first the test field is `A_m g = g + ∑_{i<m} 9^{si} (g - g_i)`; no theorem on
bidual norms is needed. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace NormsPf

open NormsGrid

variable {z : Plane} {l : ℝ}

/-- Cauchy–Schwarz for a sum with weights and one more term. -/
lemma cauchy_weight (x y : ℝ) (m : ℕ) (w a b : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    x * y + ∑ i ∈ Finset.range m, w i * (a i * b i) ≤
      √(x ^ 2 + ∑ i ∈ Finset.range m, w i * a i ^ 2) *
        √(y ^ 2 + ∑ i ∈ Finset.range m, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ Finset.range m, w i * a i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ Finset.range m, w i * b i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hD : (∑ i ∈ Finset.range m, w i * (a i * b i)) ^ 2 ≤
      (∑ i ∈ Finset.range m, w i * a i ^ 2) * ∑ i ∈ Finset.range m, w i * b i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun i => √(w i) * a i)
      fun i => √(w i) * b i
    have e : ∀ i, √(w i) * a i * (√(w i) * b i) = w i * (a i * b i) := fun i => by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
    simpa only [e, mul_pow, Real.sq_sqrt (hw _)] using h
  set A := ∑ i ∈ Finset.range m, w i * a i ^ 2
  set B := ∑ i ∈ Finset.range m, w i * b i ^ 2
  set D := ∑ i ∈ Finset.range m, w i * (a i * b i)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : 2 * (x * y) * D ≤ x ^ 2 * B + y ^ 2 * A := by
    refine le_of_abs_le (abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2)
    have h2 : (2 * (x * y) * D) ^ 2 ≤ 4 * (x ^ 2 * y ^ 2) * (A * B) := by
      calc (2 * (x * y) * D) ^ 2 = 4 * (x ^ 2 * y ^ 2) * D ^ 2 := by ring
        _ ≤ _ := by gcongr
    nlinarith [sq_nonneg (x ^ 2 * B - y ^ 2 * A)]
  nlinarith

/-- The norm `P_s` with finitely many generations. -/
noncomputable def partSq (s : ℝ) (z : Plane) (l : ℝ) (m : ℕ) (g : Plane → Plane) : ℝ :=
  (avgNorm 2 z l g).toReal ^ 2 + ∑ i ∈ Finset.range m, (3 : ℝ) ^ (2 * s * i) *
    (avgNorm 2 z l (fun x => g x - cellMean z l i g x)).toReal ^ 2

/-- The test field `A_m g`. -/
noncomputable def testField (s : ℝ) (z : Plane) (l : ℝ) (m : ℕ) (g : Plane → Plane)
    (x : Plane) : Plane :=
  g x + ∑ i ∈ Finset.range m, (3 : ℝ) ^ (2 * s * i) • (g x - cellMean z l i g x)

lemma partSq_nonneg (s : ℝ) (m : ℕ) (g : Plane → Plane) : 0 ≤ partSq s z l m g :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => by positivity)

lemma ofReal_partSq (hl : 0 < l) (s : ℝ) (m : ℕ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal (partSq s z l m g) = avgNorm 2 z l g ^ 2 +
      ∑ i ∈ Finset.range m, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
        avgNorm 2 z l (fun x => g x - cellMean z l i g x) ^ 2 := by
  have hd : ∀ i, avgNorm 2 z l (fun x => g x - cellMean z l i g x) ≠ ∞ := fun i =>
    avgNorm_ne_top hl (hg.sub (memLp_cellMean _ _ _ _ _ _))
  rw [partSq, ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ENNReal.ofReal_pow
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (avgNorm_ne_top hl hg)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hd i)]

lemma memLp_testField (s : ℝ) (m : ℕ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    MemLp (testField s z l m g) 2 (volume.restrict (openSquare z l)) :=
  hg.add (memLp_finsetSum _ fun i _ =>
    (hg.sub (memLp_cellMean _ _ _ _ _ _)).const_smul ((3 : ℝ) ^ (2 * s * i)))

lemma memLp_sub_cellMean (i : ℕ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => g x - cellMean z l i g x) 2 (volume.restrict (openSquare z l)) :=
  hg.sub (memLp_cellMean _ _ _ _ _ _)

/-- `⨍ (g - g_i) · Φ = ⨍ (g - g_i) · (Φ - Φ_i)`. -/
lemma average_sub_inner (hl : 0 < l) (i : ℕ) {g Φ : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l)))
    (hΦ : MemLp Φ 2 (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, ⟪g x - cellMean z l i g x, Φ x⟫ =
      ⨍ x in openSquare z l, ⟪g x - cellMean z l i g x, Φ x - cellMean z l i Φ x⟫ := by
  have hm : ∀ f : Plane → Plane, MemLp (cellMean z l i f) 2 (volume.restrict (openSquare z l)) :=
    fun f => memLp_cellMean _ _ _ _ _ _
  have hint : ∀ {f h : Plane → Plane}, MemLp f 2 (volume.restrict (openSquare z l)) →
      MemLp h 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => ⟪f x, h x⟫) (squareMeasure z l) := fun hf hh =>
    (Norms.integrable_inner hf hh).smul_measure
      (ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hl))
  have h1 := integral_inner_step hl hg (isStep_cellMean hl i Φ)
  simp only [Norms.setAverage_eq_integral, inner_sub_right]
  rw [integral_sub (hint (memLp_sub_cellMean i hg) hΦ) (hint (memLp_sub_cellMean i hg) (hm Φ))]
  simp only [inner_sub_left (g _) (cellMean z l i g _) (cellMean z l i Φ _)]
  rw [integral_sub (hint hg (hm Φ)) (hint (hm g) (hm Φ)), h1, sub_self, sub_zero]

lemma average_testField (hl : 0 < l) (s : ℝ) (m : ℕ) {g Φ : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l)))
    (hΦ : MemLp Φ 2 (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, ⟪testField s z l m g x, Φ x⟫ =
      (⨍ x in openSquare z l, ⟪g x, Φ x⟫) + ∑ i ∈ Finset.range m, (3 : ℝ) ^ (2 * s * i) *
        ⨍ x in openSquare z l, ⟪g x - cellMean z l i g x, Φ x - cellMean z l i Φ x⟫ := by
  have hint : ∀ i : ℕ, Integrable (fun x => (3 : ℝ) ^ (2 * s * i) * ⟪g x - cellMean z l i g x, Φ x⟫)
      (volume.restrict (openSquare z l)) := fun i =>
    (Norms.integrable_inner (memLp_sub_cellMean i hg) hΦ).const_mul _
  simp only [testField, inner_add_left, sum_inner, real_inner_smul_left]
  rw [Norms.average_add' (Norms.integrable_inner hg hΦ) (integrable_finsetSum _ fun i _ => hint i)]
  congr 1
  rw [setAverage_eq, integral_finsetSum _ fun i _ => hint i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← average_sub_inner hl i hg hΦ, setAverage_eq, smul_eq_mul, smul_eq_mul]
  ring

lemma average_testField_self (hl : 0 < l) (s : ℝ) (m : ℕ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, ⟪testField s z l m g x, g x⟫ = partSq s z l m g := by
  rw [average_testField hl s m hg hg, partSq, toReal_avgNorm_sq hl hg]
  simp only [real_inner_self_eq_norm_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toReal_avgNorm_sq hl (memLp_sub_cellMean i hg)]

/-- `N_s(A_m g) ≤ P^m(g)`. -/
lemma negNorm_testField_le (hl : 0 < l) (s : ℝ) (m : ℕ) {g : Plane → Plane}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    negNorm s z l (testField s z l m g) ≤ ENNReal.ofReal √(partSq s z l m g) := by
  refine (Norms.negNorm_le_iff (Real.sqrt_nonneg _)).2 fun Φ hΦ hP => ?_
  have h1 : partSq s z l m Φ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_partSq hl s m hΦ, ENNReal.ofReal_one]
    have h := pow_le_pow_left' hP 2
    rw [posNorm_sq, one_pow] at h
    exact (add_le_add le_rfl (ENNReal.sum_le_tsum _)).trans h
  rw [average_testField hl s m hg hΦ]
  have hd : ∀ {f : Plane → Plane}, MemLp f 2 (volume.restrict (openSquare z l)) → ∀ i,
      MemLp (fun x => f x - cellMean z l i f x) 2 (volume.restrict (openSquare z l)) :=
    fun hf i => hf.sub (memLp_cellMean _ _ _ _ _ _)
  refine (add_le_add ((le_abs_self _).trans (average_inner_le hl hg hΦ))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (average_inner_le hl (hd hg i) (hd hΦ i))) (by positivity))).trans ?_
  refine (cauchy_weight _ _ m (fun i => (3 : ℝ) ^ (2 * s * i)) _ _
    fun i => by positivity).trans ?_
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 h1)

end NormsPf

open NormsGrid NormsPf

theorem TK.NormsSource.proof_of (hD : TK.NormsDual.Stmt) : TK.NormsSource.Stmt := by
  intro s hs hs'
  obtain ⟨C, hC, hD⟩ := hD s hs hs'
  refine ⟨C, hC, fun z l Y hl hY F h hF hh hL => ?_⟩
  obtain ⟨y, g, hyg⟩ := exists_sol (σ := 1) (α := 0) one_pos le_rfl hF.neg hh
  have hg := hyg.isH10.gradMemLp
  have hsol : ∀ φ r, IsH10 (openSquare z l) φ r →
      ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) = ∫ x in openSquare z l, ⟪g x, r x⟫ := by
    intro φ r hφ
    have e := hyg.sol φ r hφ
    simp only [Pi.neg_apply, inner_neg_left, integral_neg, one_mul, zero_mul, add_zero] at e
    rw [e, integral_add (Norms.integrable_inner hF hφ.gradMemLp) (integrable_mul hh hφ.memLp)]
    ring
  -- the bound of the averages of `g · Ψ`
  have hpair : ∀ (Ψ : Plane → Plane) (N : ℝ), 0 ≤ N →
      MemLp Ψ 2 (volume.restrict (openSquare z l)) → negNorm s z l Ψ ≤ ENNReal.ofReal N →
      l * ⨍ x in openSquare z l, ⟪Ψ x, g x⟫ ≤ C * Y * N := by
    intro Ψ N hN hΨ hΨN
    obtain ⟨w, r, -, hw, hw', -⟩ := Bg.Dirichlet.proof (openSquare z l) (fun _ => 1) 0 0
      (Norms.isOpen_openSquare z l) (Spaces.isBounded_openSquare z l) (isCoeff_const one_pos _)
      le_rfl 0 0 IsH1.zero (fun x => -Ψ x) (fun _ => 0) hΨ.neg MemLp.zero
    simp only [Pi.zero_apply, sub_zero] at hw
    have hs : IsSol z l 1 0 (fun x => -Ψ x) (fun _ => 0) w r :=
      .of_weak one_pos hΨ.neg MemLp.zero hw hw'
    have e1 := hs.sol y g hyg.isH10
    simp only [inner_neg_left, integral_neg, one_mul, zero_mul, add_zero,
      integral_zero, zero_sub, neg_neg] at e1
    have hn := hD z l 1 0 hl ⟨by norm_num, by norm_num⟩ le_rfl (fun x => -Ψ x) (fun _ => 0)
      w r hΨ.neg MemLp.zero hw hw'
    rw [Norms.negNorm_zero, mul_zero, add_zero, Norms.negNorm_neg] at hn
    have hn' : (funNorm s z l w r).toReal ≤ C * l * N := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hn.trans ?_)
      rw [ENNReal.ofReal_mul (p := C * l) (by positivity)]
      exact mul_le_mul' le_rfl hΨN
    have h1 := Norms.le_of_sourceNorm_le hl hY (fun c φ r => by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Pi.smul_apply, real_inner_smul_right, smul_eq_mul]
      ring) hL hw
    have h2 : ∫ x in openSquare z l, ⟪Ψ x, g x⟫ ≤ Y * (C * l * N) := by
      rw [← e1]
      simp only [real_inner_comm (g _) (r _)]
      rw [← hsol w r hw]
      exact h1.trans (by gcongr)
    rw [Hoelder.setIntegral_eq_sq_mul hl] at h2
    have h3 : l * (l * ⨍ x in openSquare z l, ⟪Ψ x, g x⟫) ≤ l * (C * Y * N) := by
      calc _ = l ^ 2 * ⨍ x in openSquare z l, ⟪Ψ x, g x⟫ := by ring
        _ ≤ Y * (C * l * N) := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hl
  have hpart : ∀ m, partSq s z l m g ≤ (C * Y / l) ^ 2 := by
    intro m
    have h1 := hpair _ _ (Real.sqrt_nonneg _) (memLp_testField s m hg)
      (negNorm_testField_le hl s m hg)
    rw [average_testField_self hl s m hg] at h1
    have h0 := partSq_nonneg (z := z) (l := l) s m g
    set a := √(partSq s z l m g) with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : partSq s z l m g = a ^ 2 := (Real.sq_sqrt h0).symm
    rw [ha2] at h1 ⊢
    refine pow_le_pow_left₀ ha0 ?_ 2
    rw [le_div_iff₀ hl]
    rcases ha0.eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]; positivity
    · refine le_of_mul_le_mul_right ?_ h2
      linarith
  refine ⟨g, hg, ?_, hsol⟩
  have hpos : posNorm s z l g ≤ ENNReal.ofReal (C * Y / l) := by
    refine le_of_sq_le ?_
    rw [posNorm_sq, fracSq, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine iSup_le fun m => ?_
    rw [← ofReal_partSq hl s m hg, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpart m)
  refine (mul_le_mul' le_rfl hpos).trans_eq ?_
  rw [← ENNReal.ofReal_mul hl.le]
  congr 1
  field_simp

theorem TK.SourceBounds.proof_of (hF : TK.FunToPos.Stmt) : TK.SourceBounds.Stmt := by
  intro s s' hs hs2 hs' hss
  obtain ⟨C, hC, hP⟩ := hF s s' hs hs2 hs' hss
  refine ⟨C, hC, fun z l hl => ⟨fun F hF => ?_, fun h hh => ?_⟩⟩
  · refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun hn => ?_
    rcases eq_or_ne (posNorm s z l F) ∞ with htop | htop
    · rw [htop, ENNReal.mul_top (by simpa using hl)]; exact le_top
    have h1 := Norms.pairing_le hl s (G := r) htop
    simp only [real_inner_comm (F _) (r _)] at h1
    change ENNReal.ofReal (∫ x in openSquare z l, ⟪F x, r x⟫) ≤ _
    rw [Hoelder.setIntegral_eq_sq_mul hl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hl.le]
    calc _ ≤ ENNReal.ofReal l ^ 2 * (negNorm s z l r * posNorm s z l F) := by gcongr
      _ = ENNReal.ofReal l * negNorm s z l r * (ENNReal.ofReal l * posNorm s z l F) := by ring
      _ ≤ 1 * (ENNReal.ofReal l * posNorm s z l F) := by
        gcongr
        exact le_add_self.trans hn
      _ = _ := one_mul _
  · refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun hn => ?_
    have h2 : posNorm s' z l φ ≤ ENNReal.ofReal C :=
      ((hP z l hl φ r hφ.toIsH1).1).trans (mul_le_of_le_one_right' hn)
    have h1 := Norms.pairing_le hl s' (G := h) (h2.trans_lt ENNReal.ofReal_lt_top).ne
    simp only [RCLike.inner_apply, conj_trivial] at h1
    simp only [mul_comm (φ _) (h _)] at h1
    change ENNReal.ofReal (∫ x in openSquare z l, h x * φ x) ≤ _
    rw [Hoelder.setIntegral_eq_sq_mul hl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le]
    calc _ ≤ ENNReal.ofReal (l ^ 2) * (negNorm s' z l h * ENNReal.ofReal C) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

theorem TK.NormsSource.proof : TK.NormsSource.Stmt :=
  TK.NormsSource.proof_of TK.NormsDual.proof

theorem TK.SourceBounds.proof : TK.SourceBounds.Stmt :=
  TK.SourceBounds.proof_of TK.FunToPos.proof

end PlanarDrift
