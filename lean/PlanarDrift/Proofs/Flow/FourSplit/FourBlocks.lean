module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Proofs.Flow.Diffusivity.FourSecond
public import PlanarDrift.Proofs.Flow.FourSplit.BlocksValue

/-! `Flow.FourBlocks.Stmt`, §7.6: the pairing `AABB` changes by at most `Λ ε⁴ K⁻²` between
`K` and `K'`. -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le)

namespace PlanarDrift.FlowSplit

open FlowDiff

/-- The difference of two odd sources is odd. -/
theorem isOdd_sub {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {u v : SourceSpace} (hu : u.IsOdd) (hv : v.IsOdd) :
    (u - v).IsOdd := by
  obtain ⟨s, ρ, h⟩ := FlowBonds.exists_reflection Flow.SpaceMaps.proof hℓ
  rw [h.isOdd_iff Flow.SpaceBasic.proof] at hu hv ⊢
  rw [map_sub, hu, hv]
  abel

/-- The sum over the positions for the pairing `AABB` as a value of `longVal`. -/
theorem pairAABB_eq {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ}
    {D : Drift → Oper ℓ} {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ)) {Ψ : SourceSpace →L[ℝ] ℝ}
    {Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ} (hΨ : ∀ u, Ψ u = meanFunctional K Rm u)
    (hΨi : ∀ i u, Ψi i u = momentFunctional K Rm i u) (h1 : ∀ u, Summable fun x => Rm x u)
    (h2 : ∀ i, Summable fun z : Fin 2 → ℤ =>
      (z i : ℝ) • Rm z (momOp (pairOp μ D Rm) 1 (linearHat K Rm (∫ d, D d ∂μ) i))) :
    diffusivityPairing μ K Rm D pairAABB =
      longVal Ψ Ψi (momOp (pairOp μ D Rm) 1) (fun i => momOp (pairOp μ D Rm) fun y => (y i : ℝ))
        (fun u => ∑' x, Rm x u) (fun i u => ∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u)
        (squareHat K Rm (∫ d, D d ∂μ)) (linearHat K Rm (∫ d, D d ∂μ)) := by
  rw [diffusivityPairing_eq hc h, ← tsum_longTerm_eq Ψ Ψi h1 h2]
  exact tsum_aabb hc hΨ hΨi (summable_paired Flow.ClusterAll.proof hc h _)

end PlanarDrift.FlowSplit

namespace PlanarDrift

open FlowDiff FlowSplit in
/-- §7.6, `AABB`. -/
theorem Flow.FourBlocks.proof : Flow.FourBlocks.Stmt := by
  intro L
  have hMS : Flow.MeanSum.Stmt := Flow.MeanSum.proof_of Flow.FreeSum.proof
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof hMS L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := Flow.MeanBond.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := hMS L
  have b1 := LogBd.logs C₁
  obtain ⟨C, hC⟩ := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 61965)).mul (LogBd.logs C₃)).mul
    (b1.pow 12)).mul (((LogBd.const zero_le_two).mul (LogBd.logs L)).pow 4)
  refine ⟨C, min g₁ (min g₂ g₃), by positivity,
    fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  have hg1 := hg.trans (min_le_left _ _)
  have hg2 := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr := h.range
  have hgm := hr.g_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hc := Cor.of Flow.MeanCorrection.proof (Flow.Isolated.proof_of Flow.MeanCorrection.proof)
    hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have h' : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨h.range', h.range', le_rfl, by linarith [h.le], h.free', h.free'⟩
  have hl : Levels (logs C₁ g) (g ^ (49 / 100 : ℝ)) K K' ℓ (lawBond μ K R D) (lawBond μ K' R' D)
    (∫ d, D d ∂μ) := H1 g σ K K' A ℓ R R' _ hg1 h hT
  obtain ⟨s1, s2, -⟩ := H2 g σ K A ℓ R _ hg2 hr h.free hT
  obtain ⟨s1', s2', -⟩ := H2 g σ K' A ℓ R' _ hg2 h.range' h.free' hT
  obtain ⟨m1, -, m3, -⟩ := H3 g σ K K' A ℓ R R' _ _ _ hg3 h hT rfl rfl
  obtain ⟨n1, -, n3, -⟩ := H3 g σ K' K' A ℓ R' R' _ _ _ hg3 h' hT rfl rfl
  have o1 := isOdd_moment hμ hD hc hr h.free hT s1 s2 fun u => (m1 u).1
  have o1' := isOdd_moment hμ hD hc h.range' h.free' hT s1' s2' fun u => (n1 u).1
  obtain ⟨Ψ, hΨ⟩ := hl.fst.exists_psi
  obtain ⟨Ψ', hΨ'⟩ := hl.snd.exists_psi
  choose Ψi hΨi using hl.fst.exists_psi_moment
  choose Ψi' hΨi' using hl.snd.exists_psi_moment
  have p3 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hG0 : 0 ≤ logs C₁ g := by linarith [hl.fst.one_le]
  have hδ : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have e1 : logs C₁ g * g ^ (49 / 100 : ℝ) * (K ^ 2)⁻¹ ≤ logs C₁ g * (K ^ 2)⁻¹ := by
    gcongr
    exact mul_le_of_le_one_right hG0 hε1
  have hA := hc.two_nonneg
  have hside := hl.fst.one_le_side
  have ha1 : ∀ y ∈ box ℓ, |(1 : (Fin 2 → ℤ) → ℝ) y| ≤ ℓ := fun y _ => by simpa using hside
  have ha2 (i : Fin 2) : ∀ y ∈ box ℓ, |(y i : ℝ)| ≤ ℓ := fun y hy => by
    have := (norm_le_pi_norm y i).trans (mem_box.1 hy)
    rwa [Int.norm_eq_abs] at this
  rw [pairAABB_eq hc hl.fst hΨ hΨi (fun u => (m1 u).1) fun i => (m3 _ i (o1 i)).1,
    pairAABB_eq hc hl.snd hΨ' hΨi' (fun u => (n1 u).1) fun i => (n3 _ i (o1' i)).1]
  refine (abs_longVal_sub_le hG0 (by positivity : 0 ≤ 27 * logs C₁ g ^ 5 * (2 * A) ^ 2) p3 hδ
    (fun u => ?_) (fun u => ?_) (fun i u => ?_) (fun i u => ?_)
    (oscBd_momOp_pair hc hl.fst ha1) (oscBd_momOp_pair hc hl.snd ha1) (oscBd_momOp_sub hc hl ha1)
    (fun i => oscBd_momOp_pair hc hl.fst (ha2 i)) (fun i => oscBd_momOp_pair hc hl.snd (ha2 i))
    (fun i => oscBd_momOp_sub hc hl (ha2 i)) hl.snd.square (hl.square.trans e1) hl.snd.linear
    (fun i => (hl.linear i).trans e1) (fun u => (osc_le _ _).trans (n1 u).2.1)
    (fun u => ?_) (fun u v => ?_) (fun i u hu => (n3 u i hu).2.1) (fun i u hu => (m3 u i hu).2.2)
    (fun i u v hu hv => ?_) o1 o1').trans ?_
  · rw [hΨ]; exact hl.fst.psi u
  · rw [hΨ, hΨ']; exact (hl.psi u).trans (by gcongr)
  · rw [hΨi]; exact hl.fst.psi_moment i u
  · rw [hΨi, hΨi']; exact (hl.psi_moment i u).trans (by gcongr)
  · have a1 := (m1 u).2.2
    refine (osc_le _ (K' ^ 2 * meanFunctional K' (lawBond μ K' R' D) u -
      K ^ 2 * meanFunctional K (lawBond μ K R D) u)).trans (le_trans (le_of_eq ?_) a1)
    congr 1
    simp only [lawBond]
    module
  · have a1 := (osc_le _ _).trans (m1 (u - v)).2.1
    simp only [map_sub] at a1
    rwa [(m1 u).1.tsum_sub (m1 v).1] at a1
  · have huv : (u - v).IsOdd := isOdd_sub hr.three_le hu hv
    have a1 := (m3 _ i huv).2.1
    simp only [map_sub, smul_sub] at a1
    rwa [(m3 u i hu).1.tsum_sub (m3 v i hv).1] at a1
  · have hF := (hC g hgm).2
    have hA1 : 2 * A ≤ 2 * logs L g * g ^ (49 / 100 : ℝ) := by linarith [hr.size_le]
    set ε := g ^ (49 / 100 : ℝ)
    set G := logs C₁ g
    set G' := logs C₃ g
    calc _ = 61965 * G' * G ^ 12 * (2 * A) ^ 4 * (K ^ 2)⁻¹ := by ring
      _ ≤ 61965 * G' * G ^ 12 * (2 * logs L g * ε) ^ 4 * (K ^ 2)⁻¹ := by gcongr
      _ = 61965 * G' * G ^ 12 * (2 * logs L g) ^ 4 * ε ^ 4 * (K ^ 2)⁻¹ := by ring
      _ ≤ _ := by gcongr

end PlanarDrift
