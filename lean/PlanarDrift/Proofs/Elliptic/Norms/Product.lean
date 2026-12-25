module

public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
public import PlanarDrift.Statements.Elliptic.Norms

/-! `TK.Product` (6.12), §6.3: on a cell of generation `i` the field `AΨ` is compared
with `A(c) Ψ_i`, where `c` is the centre of the cell. The part for `N_s` is by duality, with the
adjoint of `A x`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace NormsPf

open NormsGrid

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {z : Plane} {l : ℝ}

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A step field with given values on the cells. -/
lemma exists_step (hl : 0 < l) (i : ℕ) (a : Idx i → F) :
    ∃ H : Plane → F, IsStep z l i H ∧ ∀ k, ∀ x ∈ cell z l i k, H x = a k := by
  refine ⟨fun x => ∑ k, (cell z l i k).indicator (fun _ => a k) x, ?_⟩
  have h : ∀ k, ∀ x ∈ cell z l i k,
      ∑ k, (cell z l i k).indicator (fun _ => a k) x = a k := by
    intro k x hx
    rw [Finset.sum_eq_single k]
    · rw [indicator_of_mem hx]
    · intro k' _ hk
      exact indicator_of_notMem (fun hx' => (disjoint_left.1 (cell_disjoint hl hk)) hx' hx) _
    · simp
  exact ⟨fun k => ⟨a k, h k⟩, h⟩

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma continuousOn_of_holder {α K : ℝ} (hα : 0 < α) {A : Plane → F}
    (h : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖A x - A y‖ ≤ K * (‖x - y‖ / l) ^ α) :
    ContinuousOn A (openSquare z l) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => K * (‖y - x‖ / l) ^ α) (𝓝[openSquare z l] x) (𝓝 0) := by
    have h2 : Continuous fun y : Plane => K * (‖y - x‖ / l) ^ α :=
      continuous_const.mul ((((continuous_id.sub continuous_const).norm).div_const l).rpow_const
        fun _ => Or.inr hα.le)
    have h3 := h2.tendsto x
    rw [sub_self, norm_zero, zero_div, Real.zero_rpow hα.ne', mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y hy x hx

lemma add_sq_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast add_sq_le (a := a) (b := b)

omit [CompleteSpace E] in
/-- The distance of `AΨ` from its averages on the cells of generation `i`. -/
lemma avgNorm_mul_sub_cellMean_le (hl : 0 < l) {α K : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    {A : Plane → E →L[ℝ] F} (h1 : ∀ x ∈ openSquare z l, ‖A x‖ ≤ K)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖A x - A y‖ ≤ K * (‖x - y‖ / l) ^ α)
    {Ψ : Plane → E} (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l)))
    (hm : MemLp (fun x => A x (Ψ x)) 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    avgNorm 2 z l (fun x => A x (Ψ x) - cellMean z l i (fun x => A x (Ψ x)) x) ≤
      ENNReal.ofReal K * avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) +
        ENNReal.ofReal (2 * K * 3 ^ (-(α * i))) * avgNorm 2 z l Ψ := by
  have hs := side_pos hl i
  obtain ⟨H, hH, hval⟩ := exists_step (z := z) hl i
    fun k => A (subCentre z l (3 ^ i) k) (⨍ y in cell z l i k, Ψ y)
  have h3 : avgNorm 2 z l (fun x => A x (Ψ x) - cellMean z l i (fun x => A x (Ψ x)) x) ≤
      avgNorm 2 z l (fun x => A x (Ψ x) - H x) :=
    le_of_sq_le (le_self_add.trans_eq (avgNorm_sq_sub_step hl hm hH).symm)
  refine h3.trans ?_
  have hd : MemLp (fun x => Ψ x - cellMean z l i Ψ x) 2 (volume.restrict (openSquare z l)) :=
    hΨ.sub (memLp_cellMean _ _ _ _ _ _)
  have hpt : ∀ᵐ x ∂squareMeasure z l, ‖A x (Ψ x) - H x‖ ≤
      ‖K • ‖Ψ x - cellMean z l i Ψ x‖ + (2 * K * 3 ^ (-(α * i))) • ‖Ψ x‖‖ := by
    refine Norms.ae_squareMeasure ?_
    filter_upwards [ae_mem_iUnion_cells (z := z) hl i] with x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    set c := subCentre z l (3 ^ i) k
    have hck : c ∈ cell z l i k := fun d => by simpa [c] using half_pos hs
    have hxs := cell_subset hl k hk
    have hcs := cell_subset hl k hck
    have h4 : ‖A x - A c‖ ≤ 2 * K * 3 ^ (-(α * i)) := by
      refine (h2 x hxs c hcs).trans ?_
      have h5 : ‖x - c‖ / l ≤ 2 * ((3 : ℝ) ^ i)⁻¹ := by
        rw [div_le_iff₀ hl]
        refine (norm_sub_le_of_mem_openSquare hk hck).trans_eq ?_
        ring
      have h6 : (2 * ((3 : ℝ) ^ i)⁻¹) ^ α ≤ 2 * 3 ^ (-(α * i)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by norm_num)
        · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1).trans_eq
            (Real.rpow_one 2)
        · rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
      refine (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (by positivity) h5 hα.le).trans h6) hK).trans_eq ?_
      ring
    rw [hval k x hk, cellMean_of_mem hl Ψ hk, Real.norm_of_nonneg (by positivity), smul_eq_mul,
      smul_eq_mul]
    set m := ⨍ y in cell z l i k, Ψ y
    calc ‖A x (Ψ x) - A c m‖ = ‖A c (Ψ x - m) + (A x - A c) (Ψ x)‖ := by
          congr 1; simp
      _ ≤ ‖A c‖ * ‖Ψ x - m‖ + ‖A x - A c‖ * ‖Ψ x‖ :=
          (norm_add_le _ _).trans (add_le_add ((A c).le_opNorm _) ((A x - A c).le_opNorm _))
      _ ≤ _ := by gcongr; exact h1 c hcs
  have hdm := aesm_squareMeasure hd.aestronglyMeasurable
  have hΨm := aesm_squareMeasure hΨ.aestronglyMeasurable
  refine (eLpNorm_mono_ae (aesm_squareMeasure
    (hm.sub (hH.memLp hl)).aestronglyMeasurable) hpt).trans ?_
  refine (avgNorm_add_le (fun x => K • ‖Ψ x - cellMean z l i Ψ x‖)
    (fun x => (2 * K * 3 ^ (-(α * i))) • ‖Ψ x‖)).trans ?_
  rw [Norms.avgNorm_const_smul, Norms.avgNorm_const_smul, Real.enorm_eq_ofReal hK,
    Real.enorm_eq_ofReal (by positivity), avgNorm, avgNorm, eLpNorm_norm _ hdm,
    eLpNorm_norm _ hΨm]
  rfl

/-- The product, for `P_s`. -/
lemma posNorm_mul_le {s α : ℝ} (hs : 0 < s) (hsα : s < α) (hα1 : α ≤ 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      (z : Plane) (l K : ℝ), 0 < l → ∀ A : Plane → E →L[ℝ] F,
      holderNorm α z l A ≤ ENNReal.ofReal K → ∀ Ψ : Plane → E,
      posNorm s z l (fun x => A x (Ψ x)) ≤ ENNReal.ofReal (C * K) * posNorm s z l Ψ := by
  set q : ℝ := (3 : ℝ) ^ (-(2 * (α - s))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set S : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (q ^ i) with hS
  have hStop : S ≠ ∞ := (summable_geometric_of_lt_one hq0 hq1).tsum_ofReal_ne_top
  set σ : ℝ := S.toReal with hσ
  have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have hSσ : S = ENNReal.ofReal σ := (ENNReal.ofReal_toReal hStop).symm
  refine ⟨3 + 8 * σ, by positivity, fun E F _ _ _ _ _ _ z l K hl A hA Ψ => ?_⟩
  rcases le_or_gt K 0 with hK | hK
  · have hA0 : holderNorm α z l A ≤ ENNReal.ofReal 0 := by
      rwa [ENNReal.ofReal_zero, ← ENNReal.ofReal_of_nonpos hK]
    have h0 := (Norms.holderNorm_bounds hl le_rfl hA0).1
    have h1 : (fun x => A x (Ψ x)) =ᵐ[volume.restrict (openSquare z l)]
        fun x => (0 : ℝ) • (0 : F) := by
      filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
      rw [norm_le_zero_iff.1 (h0 x hx)]; simp
    rw [Norms.posNorm_congr hl s h1, Norms.posNorm_const_smul]
    simp
  rcases eq_or_ne (posNorm s z l Ψ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  obtain ⟨h1, h2⟩ := Norms.holderNorm_bounds hl hK.le hA
  have hα := hs.trans hsα
  have hΨ := memLp_of_posNorm_ne_top hl htop
  have hAc : AEStronglyMeasurable A (volume.restrict (openSquare z l)) :=
    (continuousOn_of_holder hα h2).aestronglyMeasurable (measurableSet_openSquare z l)
  have hb : ∀ᵐ x ∂volume.restrict (openSquare z l), ‖A x (Ψ x)‖ ≤ K * ‖Ψ x‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
    exact ((A x).le_opNorm _).trans (by gcongr; exact h1 x hx)
  have hm : MemLp (fun x => A x (Ψ x)) 2 (volume.restrict (openSquare z l)) :=
    hΨ.of_le_mul (c := K)
      ((ContinuousLinearMap.apply ℝ F : E →L[ℝ] _).flip.aestronglyMeasurable_comp₂ hAc
        hΨ.aestronglyMeasurable) hb
  set n := avgNorm 2 z l Ψ
  have hn : avgNorm 2 z l (fun x => A x (Ψ x)) ≤ ENNReal.ofReal K * n := by
    refine (eLpNorm_mono_ae (g := fun x => K • Ψ x) (aesm_squareMeasure hm.aestronglyMeasurable)
      (Norms.ae_squareMeasure (hb.mono fun x hx => ?_))).trans_eq ?_
    · rwa [norm_smul, Real.norm_of_nonneg hK.le]
    · exact (Norms.avgNorm_const_smul 2 K Ψ).trans (by rw [Real.enorm_eq_ofReal hK.le])
  have hterm : ∀ i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) * avgNorm 2 z l
      (fun x => A x (Ψ x) - cellMean z l i (fun x => A x (Ψ x)) x) ^ 2 ≤
      ENNReal.ofReal K ^ 2 * (2 * (ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
        avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2) +
          8 * n ^ 2 * ENNReal.ofReal (q ^ i)) := by
    intro i
    refine (mul_le_mul' le_rfl ((pow_le_pow_left'
      (avgNorm_mul_sub_cellMean_le hl hα hα1 hK.le h1 h2 hΨ hm i) 2).trans
        (add_sq_le_two _ _))).trans_eq ?_
    have e : q ^ i = (3 : ℝ) ^ (2 * s * i) * ((3 : ℝ) ^ (-(α * i))) ^ 2 := by
      rw [hq, ← Real.rpow_natCast ((3 : ℝ) ^ (-(α * i))), ← Real.rpow_natCast
        ((3 : ℝ) ^ (-(2 * (α - s)))), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e, ENNReal.ofReal_mul (p := (3 : ℝ) ^ (2 * s * i)) (by positivity),
      ENNReal.ofReal_mul (p := 2 * K) (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_pow (p := (3 : ℝ) ^ (-(α * i))) (by positivity), ENNReal.ofReal_ofNat]
    ring
  have hfr : fracSq s z l (fun x => A x (Ψ x)) ≤
      ENNReal.ofReal K ^ 2 * (2 * fracSq s z l Ψ + 8 * n ^ 2 * S) := by
    refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    rfl
  refine le_of_sq_le ?_
  rw [mul_pow, posNorm_sq, posNorm_sq, mul_comm (3 + 8 * σ) K, ENNReal.ofReal_mul hK.le, mul_pow,
    mul_assoc]
  refine (add_le_add (pow_le_pow_left' hn 2) hfr).trans ?_
  rw [mul_pow, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  have hC1 : (1 : ℝ) ≤ 3 + 8 * σ := by linarith
  have hC : (3 + 8 * S : ℝ≥0∞) ≤ ENNReal.ofReal (3 + 8 * σ) ^ 2 := by
    refine le_trans (le_of_eq ?_) (le_self_pow (ENNReal.one_le_ofReal.2 hC1) two_ne_zero)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num), hSσ]
    simp
  refine le_trans ?_ (mul_le_mul' hC le_rfl)
  calc n ^ 2 + (2 * fracSq s z l Ψ + 8 * n ^ 2 * S)
      ≤ n ^ 2 + (2 * fracSq s z l Ψ + 8 * n ^ 2 * S) +
        (2 * n ^ 2 + fracSq s z l Ψ + 8 * S * fracSq s z l Ψ) := le_self_add
    _ = _ := by ring

end NormsPf

open NormsGrid NormsPf

theorem TK.Product.proof : TK.Product.Stmt := by
  intro s α hs _ hsα hα1
  obtain ⟨C, hC, h⟩ := posNorm_mul_le hs hsα hα1
  refine ⟨C, hC, fun E F _ _ _ _ _ _ z l K hl A hA Ψ => ⟨h E F z l K hl A hA Ψ, ?_⟩⟩
  have hA' : holderNorm α z l (fun x => ContinuousLinearMap.adjoint (A x)) ≤
      ENNReal.ofReal K := by
    refine le_trans (le_of_eq ?_) hA
    simp only [holderNorm, ← map_sub, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  refine iSup_le fun Φ => iSup_le fun hm => iSup_le fun hΦ => ?_
  have h1 : posNorm s z l (fun x => ContinuousLinearMap.adjoint (A x) (Φ x)) ≤
      ENNReal.ofReal (C * K) := (h F E z l K hl _ hA' Φ).trans (mul_le_of_le_one_right' hΦ)
  have h2 := Norms.pairing_le hl s (G := Ψ) (h1.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [ContinuousLinearMap.adjoint_inner_right] at h2
  exact h2.trans ((mul_comm _ _).trans_le (mul_le_mul' h1 le_rfl))

end PlanarDrift
