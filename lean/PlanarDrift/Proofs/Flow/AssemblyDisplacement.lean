module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Flow.Units

/-! Assembly of Proposition 4.5 (§§7.8–7.9) from Lemma 7.3, Proposition 4.3, the clauses of `𝒮(R)`
at the length `s = min r R`, and the change of units. -/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PlanarDrift

lemma Drift.dilate_dilate_inv {s : ℝ} (hs : s ≠ 0) (b : Drift) :
    Drift.dilate s⁻¹ (Drift.dilate s b) = b := by
  refine Drift.ext_ae ?_
  have h0 : ∀ᵐ x : Plane, Drift.dilate s b (s⁻¹ • x) = b (s • s⁻¹ • x) := by
    have h := Drift.dilate_ae_eq b s
    rw [EventuallyEq, ae_iff] at h
    rw [ae_iff]
    have h1 := Measure.addHaar_preimage_smul (volume : Measure Plane) (inv_ne_zero hs)
      {x | ¬Drift.dilate s b x = b (s • x)}
    rw [h, mul_zero] at h1
    exact h1
  filter_upwards [Drift.dilate_ae_eq (Drift.dilate s b) s⁻¹, h0] with x h1 h2
  rw [h1, h2, smul_inv_smul₀ hs]

/-- The map `b ↦ b(s ·)` is a bijection, so the law of `b(s ·)` is known also on sets which are not
measurable. -/
lemma map_dilate_apply (μ : Measure Drift) {s : ℝ} (hs : s ≠ 0) (S : Set Drift) :
    μ.map (Drift.dilate s) S = μ (Drift.dilate s ⁻¹' S) := by
  let e : Drift ≃ᵐ Drift :=
    { toFun := Drift.dilate s
      invFun := Drift.dilate s⁻¹
      left_inv := Drift.dilate_dilate_inv hs
      right_inv := fun b => by
        have := Drift.dilate_dilate_inv (inv_ne_zero hs) b
        rwa [inv_inv] at this
      measurable_toFun := (Drift.continuous_dilate hs).measurable
      measurable_invFun := (Drift.continuous_dilate (inv_ne_zero hs)).measurable }
  exact e.map_apply S

lemma IsGood.mono {ρ k : Plane → ℝ} {e : Plane → Plane} {σ r δ δ' : ℝ} {x : Plane} {S : ℝ}
    (h : IsGood ρ k e σ r δ x S) (hδ : δ ≤ δ') : IsGood ρ k e σ r δ' x S :=
  ⟨h.residual.trans (ENNReal.ofReal_le_ofReal hδ),
    fun z hz => (h.excess z hz).trans (ENNReal.ofReal_le_ofReal hδ)⟩

/-- `𝒮(R)` in units of `s`: the hypothesis of l.FL.displacement. -/
lemma isAnchored_dilate {μ : Measure Drift} {η Q s δ p : ℝ} (hη : 0 ≤ η) (hs : 1 ≤ s)
    (hU : ∀ (η σ δ : ℝ) (b : Drift) (z : Plane), 0 ≤ η →
      (IsGood (density η b s) (stream η b s) (residual η b s) σ s δ (s • z) s ↔
        IsGoodCell (s * η) (Drift.dilate s b) σ δ z))
    (hA : ∀ x : Plane, μ {b | ¬IsGoodAt μ η s (coupling η Q s ^ (49 / 100 : ℝ)) x s b} ≤
      ENNReal.ofReal (coupling η Q s ^ p))
    {p' : ℝ} (hδ : coupling η Q s ^ (49 / 100 : ℝ) ≤ δ) (hp : coupling η Q s ^ p ≤ p') :
    IsAnchored (μ.map (Drift.dilate s)) (s * η) (runningDiffusivity μ η s) δ p' := by
  intro z
  rw [map_dilate_apply μ (by linarith)]
  refine le_trans (measure_mono fun b hb => ?_)
    ((hA (s • latticePoint z)).trans (ENNReal.ofReal_le_ofReal hp))
  exact fun h => hb ((hU η _ δ b _ hη).1 (IsGood.mono h hδ))

lemma openSquare_cover {K : ℝ} (hK : K ≤ 2) (x : Plane) : ∀ y ∈ openSquare x K,
    ∃ k : Fin 2 → Fin 3, y ∈ openSquare (x + !₂[((k 0 : ℕ) : ℝ) / 2 - 1 / 2,
      ((k 1 : ℕ) : ℝ) / 2 - 1 / 2]) 1 := by
  have key : ∀ t : ℝ, |t| < 1 → ∃ k : Fin 3, |t - (((k : ℕ) : ℝ) / 2 - 1 / 2)| < 1 / 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases lt_trichotomy t 0 with h | h | h
    · exact ⟨0, by rw [abs_lt]; constructor <;> norm_num <;> linarith⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [abs_lt]; constructor <;> norm_num <;> linarith⟩
  intro y hy
  have hy' : ∀ i, |y i - x i| < 1 := fun i => (hy i).trans_le (by linarith)
  obtain ⟨k0, h0⟩ := key _ (hy' 0)
  obtain ⟨k1, h1⟩ := key _ (hy' 1)
  refine ⟨![k0, k1], fun i => ?_⟩
  fin_cases i
  · simpa [sub_sub] using h0
  · simpa [sub_sub] using h1

theorem Flow.Displacement.proof_of (h1 : Flow.Escape.Stmt) (h2 : Flow.Running.Stmt)
    (h3 : Flow.Anchor.Stmt) (h4 : Flow.Units.Stmt) : Flow.Displacement.Stmt := by
  obtain ⟨δ₀, C, c, hδ₀, hc, h1⟩ := h1
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C₁, P₁, h2⟩ := h2 μ Q hμ
  refine ⟨9 * |C|, c / 2, max P₁ 2, by positivity, fun Cst P hCst hP => ?_⟩
  have hP2 : 2 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨η₁, hη₁, h2⟩ := h2 Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, h3⟩ := h3 μ Q hμ Cst P hCst (by linarith)
  obtain ⟨η₃, hη₃, h5⟩ := exists_eta_of_eventually
    (((eventually_le one_pos).and
      (eventually_const_mul_rpow_le C₁ (a := 3 / 5) (ε := 1 / 2) (by norm_num) (by norm_num))).and
      ((eventually_const_mul_rpow_le 1 (a := 49 / 100) (ε := δ₀) (by norm_num) hδ₀).and
      (eventually_const_mul_rpow_le 1 (a := P - 1) (ε := δ₀) (by linarith) hδ₀))) hQ
  refine ⟨min η₁ (min η₂ η₃), by positivity, fun η hη R hR hI r hr n hn x => ?_⟩
  have hη0 : 0 < η := hη.1
  have hηa : η ≤ η₁ := hη.2.trans (min_le_left _ _)
  have hηb : η ≤ η₂ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ η₃ := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set s := min r R with hs
  have hs1 : 1 ≤ s := le_min hr.1 hR
  have hs0 : 0 < s := by linarith
  have hsR : s ≤ R := min_le_right _ _
  have hsr : s ≤ r := min_le_left _ _
  have hr2 : r ≤ 2 * s := by
    rcases min_cases r R with h | h
    · rw [hs, h.1]; linarith [hr.1]
    · rw [hs, h.1]; exact hr.2
  set K := r / s with hK
  have hK1 : 1 ≤ K := (one_le_div hs0).2 hsr
  have hK2 : K ≤ 2 := (div_le_iff₀ hs0).2 hr2
  have hKs : K * s = r := by rw [hK]; field_simp
  obtain ⟨⟨_, s2⟩, _⟩ := h5 η ⟨hη0, hηc⟩ 1
  obtain ⟨⟨t1, _⟩, t3, t4⟩ := h5 η ⟨hη0, hηc⟩ s
  obtain ⟨⟨u1, _⟩, _⟩ := h5 η ⟨hη0, hηc⟩ R
  rw [one_mul] at t3 t4
  have hσ : runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2 := by
    have hu : 1 ≤ coupling η Q R ^ (-(1 / 4) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (coupling_pos hη0 hQ R) u1 (by norm_num)
    have := (h2 η ⟨hη0, hηa⟩ R hR hI 1 s le_rfl hs1
      (hsR.trans (le_mul_of_one_le_left (by linarith) hu))).2.2.2
    have := abs_le.1 (this.trans s2)
    constructor <;> linarith
  obtain ⟨hprob, hfin, hgood, hexit, _⟩ := h4 μ Q hμ s hs1
  have hanch : IsAnchored (μ.map (Drift.dilate s)) (s * η) (runningDiffusivity μ η s) δ₀ δ₀ :=
    isAnchored_dilate hη0.le hs1 hgood
      (h3 η ⟨hη0, hηb⟩ R hI s ⟨hs1, hsR⟩) t3 t4
  have hnK : 1 ≤ n * K := one_le_mul_of_one_le_of_one_le hn hK1
  choose F hF1 hF2 hF3 hF4 using fun z : Plane => h1 (μ.map (Drift.dilate s)) (s * η)
    (runningDiffusivity μ η s) (by positivity) hσ hfin hanch K (n * K) z hK1 hnK
  let w : (Fin 2 → Fin 3) → Plane := fun k =>
    s⁻¹ • x + !₂[((k 0 : ℕ) : ℝ) / 2 - 1 / 2, ((k 1 : ℕ) : ℝ) / 2 - 1 / 2]
  have hD : Measurable (Drift.dilate s) := (Drift.continuous_dilate hs0.ne').measurable
  refine ⟨fun b => min 1 (∑ k, F (w k) (Drift.dilate s b)), ?_, fun b => min_le_left _ _,
    fun b y hy => le_min ?_ ?_, ?_⟩
  · exact measurable_const.min (Finset.measurable_sum _ fun k _ => (hF1 _).comp hD)
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      unfold exitProb
      linarith [measureReal_nonneg (μ := killedLaw (Metric.ball y (n * r)) η b r y) (s := univ)])
  · have hy1 : s⁻¹ • y ∈ openSquare (s⁻¹ • x) K := by
      intro i
      have := hy i
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs0), hK, inv_mul_eq_div,
        div_lt_iff₀ hs0]
      calc _ < r / 2 := this
        _ = _ := by field_simp
    obtain ⟨k, hk⟩ := openSquare_cover hK2 _ _ hy1
    have hball : (fun z : Plane => s • z) ⁻¹' Metric.ball y (n * r) =
        Metric.ball (s⁻¹ • y) (n * K) := by
      ext z
      simp only [mem_preimage, Metric.mem_ball]
      have e : dist (s • z) y = s * dist z (s⁻¹ • y) := by
        nth_rewrite 1 [← smul_inv_smul₀ hs0.ne' y]
        rw [dist_smul₀, Real.norm_of_nonneg hs0.le]
      rw [e, hK, ← lt_div_iff₀' hs0, mul_div_assoc]
    have e := hexit η K b (Metric.ball y (n * r)) (s⁻¹ • y) hη0.le (by linarith) Metric.isOpen_ball
    rw [hball, hKs, smul_inv_smul₀ hs0.ne'] at e
    rw [← e]
    exact (hF3 (w k) _ _ hk).trans (Finset.single_le_sum (f := fun k => F (w k) (Drift.dilate s b))
      (fun _ _ => zero_le) (Finset.mem_univ k))
  · calc _ ≤ ∫⁻ b, ∑ k, F (w k) (Drift.dilate s b) ∂μ := lintegral_mono fun b => min_le_right _ _
      _ = ∑ k, ∫⁻ b, F (w k) (Drift.dilate s b) ∂μ :=
          lintegral_finsetSum _ fun k _ => (hF1 _).comp hD
      _ = ∑ k, ∫⁻ b, F (w k) b ∂(μ.map (Drift.dilate s)) := by
          congr 1; ext1 k; rw [lintegral_map (hF1 _) hD]
      _ ≤ ∑ _k : Fin 2 → Fin 3, ENNReal.ofReal (|C| * Real.exp (-(c / 2 * n))) := by
          refine Finset.sum_le_sum fun k _ => (hF4 (w k)).trans (ENNReal.ofReal_le_ofReal ?_)
          have : c / 2 * n ≤ c * (n * K) / K ^ 2 := by
            rw [show c * (n * K) / K ^ 2 = c * n / K by field_simp, le_div_iff₀ (by linarith)]
            nlinarith [mul_pos hc (by linarith : 0 < n)]
          gcongr
          exact le_abs_self C
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_assoc 9, ENNReal.ofReal_mul (by norm_num)]
          norm_num

end PlanarDrift
