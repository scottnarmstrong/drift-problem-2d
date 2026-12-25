module

public import PlanarDrift.Proofs.Bg.FracNorms.DivergenceNorm
public import PlanarDrift.Proofs.Excess.Transfer.Harmonic

/-! The integrals of `∇·e'`, `curl e'`, `(χ-1)∇·e'` and `(χ-1) curl e'` over `I`, Step 3 of
Lemma 12.3, §12.3. The field `e'` is multiplied by a cutoff function; the pairing is of the
orders `1/9` and `-1/9`. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace PlanarDrift.TransferPf

open Norms

/-- A field of class `C¹` near a compact set is there equal to one of class `C¹` in the plane. -/
lemma exists_extension {K V : Set Plane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {G : Plane → Plane} (hG : ContDiffOn ℝ 1 G V) :
    ∃ G' : Plane → Plane, ContDiff ℝ 1 G' ∧ ∀ y ∈ K, G' =ᶠ[𝓝 y] G := by
  obtain ⟨θ, hθ, hθ1⟩ := Spaces.exists_isTest_one_nhds hK hV hKV
  refine ⟨fun y => θ y • G y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ tsupport θ
    · exact ((hθ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt).smul
        (hG.contDiffAt (hV.mem_nhds (hθ.support hy)))
    · have h0 : (fun y => θ y • G y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hy] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [hθ1 y hy] with w hw
    simp [hw]

lemma holderNorm_congr {α : ℝ} {z : Plane} {l : ℝ} {f g : Plane → Plane}
    (h : ∀ y ∈ openSquare z l, f y = g y) : holderNorm α z l f = holderNorm α z l g := by
  unfold holderNorm
  congr 1
  · exact iSup_congr fun y => iSup_congr fun hy => by rw [h y hy]
  · congr 1
    exact iSup_congr fun y => iSup_congr fun hy => iSup_congr fun w => iSup_congr fun hw => by
      rw [h y hy, h w hw]

/-- The averages of `∇·e'` and `curl e'`, alone and with the factor `χ - 1`. -/
lemma exists_divergence_bounds : ∃ C : ℝ, 0 < C ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ), 0 < ε →
      0 < s → s ≤ r → IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      |⨍ y in openSquare x s, (ρ' y - 1)| ≤ C * ε ∧ |⨍ y in openSquare x s, k' y| ≤ C * ε ∧
      |⨍ y in openSquare x s, (ρ y / ρ' y - 1) * (ρ' y - 1)| ≤ C * ε ^ 2 ∧
      |⨍ y in openSquare x s, (ρ y / ρ' y - 1) * k' y| ≤ C * ε ^ 2 := by
  obtain ⟨C₁, H₁⟩ := Bg.DivergenceNorm.proof (1 / 9) (9 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, h₂, H₂⟩ := TK.FunToPos.proof (1 / 10) (1 / 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨4 + |C₁| * 4 * C₂, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hs hsr h hc
  have hO := isOpen_openSquare x s
  have hO3 := isOpen_openSquare x (3 * s)
  have hsub := unit_subset (x := x) hs
  have hcl : closure (openSquare x s) ⊆ openSquare x (3 * s) :=
    closure_square_subset x (by linarith)
  obtain ⟨G, hG, hGe⟩ := exists_extension (Spaces.isBounded_openSquare x s).isCompact_closure hO3
      hcl
    h.short.contDiffOn
  -- the gauge in terms of `G`
  have g1 : ∀ y ∈ openSquare x s, ρ' y - 1 = s ^ 2 * divergence G y := fun y hy => by
    rw [← h.short.divergence_eq y (hsub hy), divergence, divergence,
      (hGe y (subset_closure hy)).fderiv_eq]
  have g2 : ∀ y ∈ openSquare x s, k' y = s ^ 2 * curl G y := fun y hy => by
    rw [← h.short.curl_eq y (hsub hy), curl, curl, (hGe y (subset_closure hy)).fderiv_eq]
  have hbd : ∀ y ∈ closure (openSquare x s), ‖G y‖ ≤ ε / s := fun y hy => by
    have := (short_bounds h hε.le hs).1 y (hcl hy)
    rw [norm_smul, Real.norm_of_nonneg hs.le] at this
    rw [(hGe y hy).eq_of_nhds, le_div_iff₀ hs]
    linarith
  obtain ⟨m1, m2⟩ := Bg.DivergenceMean.proof G x 0 s (ε / s) hG hs fun y hy => by
    rw [sub_zero]; exact hbd y (frontier_subset_closure hy)
  -- the Hölder norm
  have hH : holderNorm (9 / 10) x s G ≤ ENNReal.ofReal (4 * ε / s) := by
    have a1 := (residual_holder hs hsr hε.le h).2
    rw [FlowUnits.holderNorm_smul _ _ _ hs.le, ← holderNorm_congr (f := G) (g := e') fun y hy =>
      (hGe y (subset_closure hy)).eq_of_nhds] at a1
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (.inl (by simpa using hs))
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact a1
  obtain ⟨n1, n2⟩ := H₁ G x s hG hs
  have hn : ∀ {F : Plane → ℝ}, negNorm (1 / 9) x s F ≤ ENNReal.ofReal (C₁ / s) *
      holderNorm (9 / 10) x s G → negNorm (1 / 9) x s F ≤
        ENNReal.ofReal (|C₁| / s * (4 * ε / s)) := fun hF => by
    refine hF.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hH
    gcongr
    exact le_abs_self _
  obtain ⟨Dχ, -, c1, -, c3, -⟩ := close_data hs h hc
  have hp : posNorm (1 / 9) x s (fun y => ρ y / ρ' y - 1) ≤ ENNReal.ofReal (C₂ * ε) := by
    rw [ENNReal.ofReal_mul h₂.le]
    exact (H₂ x s hs _ _ c1).1.trans (by gcongr)
  have cong : ∀ {f g : Plane → ℝ}, (∀ y ∈ openSquare x s, f y = s ^ 2 * g y) →
      ⨍ y in openSquare x s, f y = s ^ 2 * ⨍ y in openSquare x s, g y := fun hfg => by
    rw [← Contraction.average_mul]
    exact FluxDefect.avg_congr ((ae_restrict_mem hO.measurableSet).mono hfg)
  have fin1 : ∀ {a : ℝ}, |a| ≤ 4 * (ε / s) / s → |s ^ 2 * a| ≤ (4 + |C₁| * 4 * C₂) * ε :=
    fun ha => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
      calc _ ≤ s ^ 2 * (4 * (ε / s) / s) := by gcongr
        _ = 4 * ε := by field_simp
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have fin2 : ∀ {F : Plane → ℝ}, negNorm (1 / 9) x s F ≤ ENNReal.ofReal (|C₁| / s * (4 * ε / s)) →
      |s ^ 2 * ⨍ y in openSquare x s, ⟪F y, ρ y / ρ' y - 1⟫| ≤ (4 + |C₁| * 4 * C₂) * ε ^ 2 :=
    fun hF => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
      calc _ ≤ s ^ 2 * (|C₁| / s * (4 * ε / s) * (C₂ * ε)) := by
            gcongr; exact pairing_abs hs (by positivity) (by positivity) hF hp
        _ = |C₁| * 4 * C₂ * ε ^ 2 := by field_simp
        _ ≤ _ := by gcongr; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cong g1]; exact fin1 m1
  · rw [cong g2]; exact fin1 m2
  · rw [cong (g := fun y => ⟪divergence G y, ρ y / ρ' y - 1⟫) fun y hy => by
      rw [g1 y hy]; simp; ring]
    exact fin2 (hn n1)
  · rw [cong (g := fun y => ⟪curl G y, ρ y / ρ' y - 1⟫) fun y hy => by
      rw [g2 y hy]; simp; ring]
    exact fin2 (hn n2)

end PlanarDrift.TransferPf
