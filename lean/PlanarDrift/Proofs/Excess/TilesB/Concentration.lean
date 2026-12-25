module

public import PlanarDrift.Proofs.Bg.Sums.Hoeffding
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Excess.AssemblyFluxes
public import PlanarDrift.Proofs.Closing.Model1

/-! `Excess.Concentration` (§12.6): the matrices `𝖥_I°` of the cells `I` of one of the sixteen
classes modulo four depend on the drift in halos with distances at least one, so they are
independent, and Hoeffding's inequality applies to each class. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace TilesB

/-- The class of a cell: its position modulo four in both directions. -/
def cellClass {n : ℕ} (K : Fin 2 → Fin n) : Fin 2 → Fin 4 :=
  fun a => ⟨(K a : ℕ) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The halos of two cells of one class have distance at least the side. -/
theorem one_le_dist_halo {z : Plane} {S s : ℝ} {n : ℕ} (hs : S / n = s) (hs1 : 1 ≤ s)
    {K K' : Fin 2 → Fin n} (hK : K ≠ K') (hc : cellClass K = cellClass K') {x y : Plane}
    (hx : x ∈ halo 3 s (subCentre z S n K)) (hy : y ∈ halo 3 s (subCentre z S n K')) :
    1 ≤ dist x y := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hK
  have hm : (K a : ℕ) % 4 = (K' a : ℕ) % 4 := congrArg Fin.val (congrFun hc a)
  have hne : (K a : ℕ) ≠ (K' a : ℕ) := fun h => ha (Fin.ext h)
  have hx := abs_lt.1 (hx a)
  have hy := abs_lt.1 (hy a)
  simp only [subCentre, hs] at hx hy
  push_cast at hx hy
  have hd : |x a - y a| ≤ dist x y := by
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) a
  refine le_trans ?_ hd
  rcases lt_or_gt_of_ne hne with h | h
  · have h4 : ((K a : ℕ) : ℝ) + 4 ≤ (K' a : ℕ) := by
      have : (K a : ℕ) + 4 ≤ (K' a : ℕ) := by omega
      exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ s)
    exact le_abs.2 (Or.inr (by linarith [hx.1, hx.2, hy.1, hy.2]))
  · have h4 : ((K' a : ℕ) : ℝ) + 4 ≤ (K a : ℕ) := by
      have : (K' a : ℕ) + 4 ≤ (K a : ℕ) := by omega
      exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ s)
    exact le_abs.2 (Or.inl (by linarith [hx.1, hx.2, hy.1, hy.2]))

/-- The bound of Hoeffding's inequality is smaller than any power of `g`. -/
theorem eventually_exp_le (P : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 32 * Real.exp (-(c * g ^ (-(998 / 1000) : ℝ))) ≤ g ^ (P + 4) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((P + 4) / (998 / 1000)) c hc
  have h2 : Tendsto (fun g : ℝ => g⁻¹ ^ (998 / 1000 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [(h1.comp h2).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
    eventually_pos] with g h hg
  simp only [Function.comp] at h
  rw [← Real.rpow_mul (inv_pos.2 hg).le, mul_div_cancel₀ _ (by norm_num), Real.inv_rpow hg.le,
    Real.inv_rpow hg.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hg _)] at h
  rw [Real.rpow_neg hg.le, ← neg_mul]
  linarith

end TilesB

open TilesB

/-- **`Excess.Concentration`**. -/
theorem Excess.Concentration.proof_of (hflow : Excess.TileFlow.Stmt)
    (hbound : Excess.LocalFluxBound.Stmt) (hloc : Residual.LocalMean.Stmt)
    (hgood : Residual.GoodMeasurable.Stmt) (hM : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) : Excess.Concentration.Stmt := by
  obtain ⟨Cb, hCb, hbound⟩ := hbound
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨_, P₀, -, hP₀, hflow⟩ := hflow μ Q hQ
  refine ⟨P₀, hP₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hflow⟩ := hflow Cst P hCst hP
  have hc : 0 < 1 / (512 * Cb ^ 2) := by positivity
  obtain ⟨η₂, hη₂, hsm⟩ := exists_eta_of_eventually
    ((eventually_le one_pos).and (eventually_exp_le P hc)) hQ0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr z S i hs1 hsR h9 a a'
  obtain ⟨hg1, hexp⟩ := hsm η ⟨hη0, hη.trans (min_le_right _ _)⟩ r
  obtain ⟨hdiff, -, -⟩ := hflow η ⟨hη0, hη.trans (min_le_left _ _)⟩ R hR hS r hr
  have hg : 0 < coupling η Q r := coupling_pos hη0 hQ0 r
  set g := coupling η Q r with hgd
  set s := S / 3 ^ i with hsd
  have hs0 : 0 < s := by linarith
  have hσ := hdiff s ⟨hs1.le, by linarith⟩
  have hε : tileEps g ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hg _, Real.rpow_le_one hg.le hg1 (by norm_num)⟩
  set ε := tileEps g with hεd
  set X : (Fin 2 → Fin (3 ^ i)) → Drift → ℝ := fun K b =>
    localFluxDefect μ Q η P ε s (subCentre z S (3 ^ i) K) b a a' with hX
  have hsn : S / ((3 ^ i : ℕ) : ℝ) = s := by rw [hsd]; push_cast; rfl
  have hU : ∀ y, MeasurableSet (halo 3 s y) := fun y => (Norms.isOpen_openSquare _ _).measurableSet
  have hXs : ∀ K, Measurable[Drift.sigma (halo 3 s (subCentre z S (3 ^ i) K))] (X K) := by
    intro K
    have hl : X K = Drift.localMean μ (halo 3 s (subCentre z S (3 ^ i) K))
        (goodHalo μ Q η P 3 ε s (subCentre z S (3 ^ i) K)) (fun d => correctedFluxDefect
          (openSquare (subCentre z S (3 ^ i) K) s) (density η d s) (stream η d s)
          (runningDiffusivity μ η s) a a') := funext fun b => ite_eq_right (not_le.2 hs1)
    rw [hl]
    exact (hloc ℝ μ _ _ (hU _) (hgood μ Q η P ε s 3 _ hη0 hs0).1).1 _
      (measurable_correctedFluxDefect hM hC hη0.le hs0 _ _ a a')
  have hXm : ∀ K, Measurable (X K) := fun K => (hXs K).mono (Drift.sigma_le (hU _)) le_rfl
  have hXb : ∀ K b, |X K b| ≤ Cb * ε := fun K b =>
    hbound μ Q η P ε s _ hη0 hs1.le ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hε b a a'
  have hind : ∀ c, iIndepFun (fun K : {K // cellClass K = c} => X K.1) μ := by
    intro c
    refine (Drift.Independent.proof μ Q hQ {K // cellClass K = c}
      (fun K => halo 3 s (subCentre z S (3 ^ i) K.1)) (fun K => Norms.isOpen_openSquare _ _)
      fun K K' hK x hx y hy => ?_).2 (fun _ => ℝ) (fun K => X K.1) (fun K => hXm K.1) fun K b => ?_
    · exact one_le_dist_halo hsn hs1.le (fun h => hK (Subtype.ext h)) (K.2.trans K'.2.symm) hx hy
    · simp only [hX, localFluxDefect, Drift.localMean, Drift.cut_cut (hU _) (hU _) subset_rfl]
  have hcard : (Fintype.card (Fin 2 → Fin 4) : ℝ) = 16 := by norm_num
  have hH := Bg.ColoredHoeffding.proof Drift (Fin 2 → Fin (3 ^ i)) (Fin 2 → Fin 4) μ cellClass X
    (fun b => ∑ K, (X K b - ∫ d, X K d ∂μ)) (fun _ => Cb * ε) (9 ^ i * (Cb * ε) ^ 2)
    (fun K => (hXm K).aemeasurable) hind (fun K => ae_of_all _ (hXb K))
    (fun t => by
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells])
    (ae_of_all _ fun b => hasSum_fintype _) (9 ^ i * √g) (by positivity)
  have h9p : (0 : ℝ) < 9 ^ i := by positivity
  refine (measure_mono fun b hb => ?_).trans (hH.trans (ENNReal.ofReal_le_ofReal ?_))
  · have hb : √g < |(9 ^ i : ℝ)⁻¹ * ∑ K, (X K b - ∫ d, X K d ∂μ)| := hb
    rw [abs_mul, abs_of_pos (inv_pos.2 h9p), lt_inv_mul_iff₀ h9p] at hb
    exact hb
  · refine le_trans ?_ hexp
    rw [hcard]
    have hε2 : ε ^ 2 = (g ^ (-(998 / 1000) : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hg.le, hεd, tileEps, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      norm_num
    have hw : 0 < g ^ (-(998 / 1000) : ℝ) := Real.rpow_pos_of_pos hg _
    have e : (9 ^ i * √g) ^ 2 / (2 * 16 ^ 2 * (9 ^ i * (Cb * ε) ^ 2)) =
        9 ^ i * g * (1 / (512 * Cb ^ 2) * g ^ (-(998 / 1000) : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hg.le, mul_pow, hε2]
      field_simp
      norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right h9 (mul_pos hc hw).le
    rw [one_mul] at this
    calc _ = 32 * Real.exp (-(9 ^ i * g * (1 / (512 * Cb ^ 2) * g ^ (-(998 / 1000) : ℝ)))) := by
          norm_num
      _ ≤ _ := by gcongr

end PlanarDrift
