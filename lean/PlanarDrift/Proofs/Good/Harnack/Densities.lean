module

public import PlanarDrift.Proofs.Good.Harnack.Chain
public import PlanarDrift.Proofs.Good.Harnack.Square
public import PlanarDrift.Statements.Model.Gauge
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Target `Good.Densities.Stmt`, Corollary 8.10, §8.4; Step 4 of the proof, §8.4. The
bounds in one small square are those of `GoodHarnack.exists_square_bounds`; the side `t` of the
squares of the chain is chosen after the bound `θ₀` for the mass. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodHarnack

/-- The quotient `ρ_{S'}/ρ` in the half of a gauged square: it is positive and continuous, and it
solves the equation of the quotient with the mass `S'⁻²` and the right side `S'⁻²`, §8.4. -/
theorem exists_density_quotient (hQ : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt)
    (hD : Gauge.Density.Stmt) {η σ r δ l S' : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ}
    {z : Plane} (hg : IsGaugedSquare η b ρ k e σ r δ z l) (hS' : 0 < S') :
    ContinuousOn (fun x => density η b S' x / ρ x) (openSquare z l) ∧
      (∀ x ∈ openSquare z l, 0 < density η b S' x / ρ x) ∧
      ∃ p, IsH1 (openSquare z (1 / 2 * l)) (fun x => density η b S' x / ρ x) p ∧
        IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e (S' ^ 2)⁻¹ 0 (fun _ => (S' ^ 2)⁻¹)
          (fun x => density η b S' x / ρ x) p := by
  have hl := hg.side_pos
  have hVo : IsOpen (openSquare z l) := Spaces.isOpen_openSquare _ _
  have := Spaces.isFiniteMeasure_openSquare z l
  obtain ⟨C, hC, hD⟩ := hD (η * S')
  obtain ⟨hc, hb, p, hp, hs⟩ := hD η S' b hg.eta_pos.le hS' le_rfl hg.measurable hg.norm_le
  have hρ : ∀ x ∈ openSquare z l, 0 < ρ x := fun x hx => hg.gauge.pos hVo hx
  have hpV : IsH1Loc (openSquare z l) (density η b S') p := fun z l _ => hp z l (subset_univ _)
  have hsV : IsWeakAdjointSol (openSquare z l) η b (S' ^ 2)⁻¹ (fun _ => (S' ^ 2)⁻¹)
      (density η b S') p := by
    intro φ hφ
    rw [setIntegral_test_mono MeasurableSet.univ (subset_univ _) hφ fun x h0 h1 => by
        simp [h0, h1],
      setIntegral_test_mono MeasurableSet.univ (subset_univ _) hφ fun x h0 _ => by simp [h0]]
    exact hs φ (IsTest.mono hφ (subset_univ _))
  obtain ⟨q, hq⟩ := ((hQ _ η b ρ k e r hVo hg.measurable hg.norm_le hg.length_pos hg.gauge _ p).2.2
    hpV hc.continuousOn).2
  have hqs := (hA _ η b ρ k e r hVo hg.measurable hg.norm_le hg.length_pos hg.gauge (S' ^ 2)⁻¹ _ _
    (fun _ => (S' ^ 2)⁻¹) p q hpV hq (by
      filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx
      rw [mul_div_cancel₀ _ (hρ x hx).ne']) (memLp_const _)).1 hsV
  exact ⟨hc.continuousOn.div (hg.gauge.continuousOn hVo) fun x hx => (hρ x hx).ne',
    fun x hx => div_pos ((inv_pos.2 (one_pos.trans_le hC)).trans_le (hb x).1) (hρ x hx), q,
    hq _ _ (closure_openSquare_subset _ (by linarith)),
    hqs.mono hVo.measurableSet (openSquare_mono z (by linarith))⟩

end GoodHarnack

/-- Corollary 8.10, §8.4. -/
theorem Good.Densities.proof_of (hG : Good.OfGood.Stmt) (hM : Good.HarnackMass.Stmt)
    (hP : Good.PotentialMass.Stmt) (hE : Good.PotentialExists.Stmt)
    (hC : Good.QuotientComparison.Stmt) (hQ : Good.GaugeProduct.Stmt)
    (hA : Good.GaugeAdjoint.Stmt) (hD : Gauge.Density.Stmt) : Good.Densities.Stmt := by
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨δ₁, θ₀, c, C, hδ₁, hθ₀, hc, hC, hB⟩ := GoodHarnack.exists_square_bounds hM hP hE hC
  obtain ⟨t, m, ht, htt, hchain⟩ := GoodHarnack.exists_chain (Spaces.isOpen_openSquare 0 1)
    (Basic.convex_openSquare 0 1).isPreconnected
    (Spaces.isBounded_openSquare 0 (1 / 4)).isCompact_closure
    (closure_openSquare_subset 0 (by norm_num)) (lt_min one_pos hθ₀)
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  refine ⟨δ₁ * t / C₁, c * t ^ 2, C ^ (m + 1), by positivity, by positivity, by positivity,
    fun η σ r δ b x S S' hg hδ hS => ?_⟩
  have hS0 : 0 < S := hg.length_pos.trans_le hg.length_le
  have hS' : 0 < S' := hS0.trans_le hS
  have hgG := hG η σ r δ b x S hg
  set ζ := fun y => density η b S' y / density η b r y with hζ
  have hmass : (S' ^ 2)⁻¹ * (t * S) ^ 2 = t ^ 2 * (S / S') ^ 2 := by field_simp
  have hmass' : (S' ^ 2)⁻¹ * (t * S) ^ 2 ≤ θ₀ := by
    have h1 : (S / S') ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hS').2 hS)
    rw [hmass]
    calc t ^ 2 * (S / S') ^ 2 ≤ t ^ 2 * 1 := by gcongr
      _ ≤ t := by nlinarith
      _ ≤ θ₀ := htt.trans (min_le_right _ _)
  -- one square
  have step : ∀ a : Plane, closure (openSquare a t) ⊆ openSquare 0 1 →
      ∀ u ∈ openSquare a (1 / 4 * t), c * t ^ 2 * (S / S') ^ 2 ≤ ζ (x + S • u) ∧
        ∀ v ∈ openSquare a (1 / 4 * t), ζ (x + S • u) ≤ C * ζ (x + S • v) := by
    intro a ha
    have hV : openSquare (x + S • a) (t * S) ⊆ openSquare x S := by
      rw [mul_comm, ← mul_one S]
      intro y hy
      obtain ⟨u, rfl⟩ : ∃ u, x + S • u = y := ⟨S⁻¹ • (y - x), by simp [smul_smul, hS0.ne']⟩
      rw [mul_one] at hy
      simpa using (mem_openSquare_affine (x := x) (z := 0) hS0).2
        (ha (subset_closure ((mem_openSquare_affine hS0).1 hy)))
    have hg' := Good.Smaller.proof η b _ _ _ σ r (C₁ * δ) x (x + S • a) S t hgG ⟨ht, ht1⟩ hV
    have hδ' : C₁ * δ / t ≤ δ₁ := by
      rw [le_div_iff₀ hC₁'] at hδ
      rw [div_le_iff₀ ht]
      linarith
    obtain ⟨hcont, hpos, p, hp, hps⟩ := GoodHarnack.exists_density_quotient hQ hA hD hg' hS'
    have hsub : openSquare (x + S • a) (1 / 2 * (t * S)) ⊆ openSquare (x + S • a) (t * S) :=
      openSquare_mono _ (by nlinarith [mul_pos ht hS0])
    have key := hB η b _ _ _ σ r (C₁ * δ / t) (x + S • a) (t * S) hg' hδ' (S' ^ 2)⁻¹
      (by positivity) hmass' _ p hp (hcont.mono hsub) (fun y hy => (hpos y (hsub hy)).le) hps
    have hmem : ∀ u ∈ openSquare a (1 / 4 * t),
        x + S • u ∈ openSquare (x + S • a) (1 / 4 * (t * S)) := by
      intro u hu
      rw [show 1 / 4 * (t * S) = S * (1 / 4 * t) by ring]
      exact (mem_openSquare_affine hS0).2 hu
    intro u hu
    refine ⟨?_, fun v hv => (key _ (hmem u hu)).2 _ (hmem v hv)⟩
    have := (key _ (hmem u hu)).1
    rwa [hmass, ← mul_assoc] at this
  -- the chain
  have hu : ∀ y ∈ openSquare x (1 / 4 * S), ∃ u ∈ closure (openSquare 0 (1 / 4)),
      x + S • u = y := by
    intro y hy
    rw [mul_comm, ← image_openSquare_unit x hS0] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨u, subset_closure hu, rfl⟩
  intro y hy
  obtain ⟨u, huK, rfl⟩ := hu y hy
  constructor
  · obtain ⟨a, hua, -, haD, -⟩ := hchain u huK u huK
    exact (step (a 0) (haD 0 (Nat.zero_le _)) u hua).1
  · intro y' hy'
    obtain ⟨v, hvK, rfl⟩ := hu y' hy'
    obtain ⟨a, hua, hva, haD, hai⟩ := hchain u huK v hvK
    have chain : ∀ i ≤ m, ∀ v ∈ openSquare (a i) (1 / 4 * t),
        ζ (x + S • u) ≤ C ^ (i + 1) * ζ (x + S • v) := by
      intro i
      induction i with
      | zero =>
        intro _ v hv
        simpa using (step (a 0) (haD 0 (Nat.zero_le _)) u hua).2 v hv
      | succ i ih =>
        intro hi v hv
        obtain ⟨w, hw, hw'⟩ := hai i hi
        calc ζ (x + S • u) ≤ C ^ (i + 1) * ζ (x + S • w) := ih (Nat.le_of_succ_le hi) w hw
          _ ≤ C ^ (i + 1) * (C * ζ (x + S • v)) := by
              gcongr
              exact (step (a (i + 1)) (haD _ hi) w hw').2 v hv
          _ = _ := by ring
    exact chain m le_rfl v hva

end PlanarDrift
