module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Flow.Main

/-! `Excess.TileFlow`, §12.5 with (12.29) and §12.5: the coupling and the diffusivity
between the length of a tile and `r`, from p.flow. -/

public section

open Filter Topology Set Real MeasureTheory

namespace PlanarDrift.TilesA

/-- `g_s ≤ 2 g_r` for `g_r^a r ≤ s ≤ r`, if `a log g_r⁻¹ ≤ g_r⁻¹/2`. -/
lemma coupling_le_two_mul {η Q r s a : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hs : 1 ≤ s) (hsr : s ≤ r)
    (ha : coupling η Q r ^ a * r ≤ s)
    (h : a * log (coupling η Q r)⁻¹ ≤ (coupling η Q r)⁻¹ / 2) :
    coupling η Q s ≤ 2 * coupling η Q r := by
  have hg := coupling_pos hη hQ r
  have hgs := coupling_pos hη hQ s
  have hr : 0 < r := by linarith
  have h1 := coupling_inv (η := η) (Q := Q) hs
  have h2 := coupling_inv (η := η) (Q := Q) (hs.trans hsr)
  have h3 : log (coupling η Q r ^ a * r) ≤ log s := log_le_log (by positivity) ha
  rw [log_mul (by positivity) hr.ne', log_rpow hg] at h3
  rw [log_inv] at h
  have h4 : (2 * coupling η Q r)⁻¹ ≤ (coupling η Q s)⁻¹ := by
    rw [mul_inv]; linarith
  exact (inv_le_inv₀ (by positivity) hgs).1 h4

/-- `a log g⁻¹ ≤ g⁻¹/2` for small `g`. -/
lemma eventually_log_le (a : ℝ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), a * log g⁻¹ ≤ g⁻¹ / 2 := by
  filter_upwards [eventually_log_pow_mul_rpow_le (2 * a) 1 (one_pos : (0 : ℝ) < 1),
    eventually_pos] with g h hg
  rw [pow_one, rpow_one, rpow_zero] at h
  have h1 : 2 * a * log g⁻¹ ≤ 1 / g := (le_div_iff₀ hg).2 h
  rw [one_div] at h1
  linarith

end TilesA

open TilesA

theorem Excess.TileFlow.proof_of (hF : Flow.Running.Stmt) : Excess.TileFlow.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨C, P₀, hF⟩ := hF μ Q hQ
  refine ⟨√(8 * π / Q), max 1 P₀, by positivity, le_max_left _ _, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst ((le_max_right _ _).trans hP)
  have h35 : (1 / 2 : ℝ) < 3 / 5 := by norm_num
  obtain ⟨η₂, hη₂, hst⟩ := exists_eta_of_eventually
    ((eventually_le (by norm_num : (0 : ℝ) < 1 / 16)).and
    ((eventually_const_mul_rpow_le |C| (by norm_num : (0 : ℝ) < 3 / 5)
      (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((eventually_const_mul_rpow_le_rpow (|C| * 2 ^ (3 / 5 : ℝ)) h35).and
    (eventually_log_le (P / 8))))) hQ0
  refine ⟨min 1 (min η₁ η₂), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr
  simp only [le_min_iff] at hη
  obtain ⟨hη1, k1, k2⟩ := hη
  have hR1 : 1 ≤ R := (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hg := coupling_pos hη0 hQ0 r
  obtain ⟨-, -, g3, g4⟩ := hst η ⟨hη0, k2⟩ r
  have hF := hF η ⟨hη0, k1⟩ R hR1 hS
  have hRR : 2 * R ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R := by
    have hgR := coupling_pos hη0 hQ0 R
    have h1 := (hst η ⟨hη0, k2⟩ R).1
    have h2 : (1 / 16 : ℝ) ^ (-(1 / 4) : ℝ) = 2 := by
      rw [show (1 / 16 : ℝ) = 2 ^ (-4 : ℝ) by norm_num [rpow_neg], ← rpow_mul (by norm_num)]
      norm_num
    have h3 := rpow_le_rpow_of_nonpos hgR h1 (by norm_num : (-(1 / 4) : ℝ) ≤ 0)
    rw [h2] at h3
    gcongr
  -- the change of the diffusivity
  have key : ∀ s, 1 ≤ s → s ≤ r → coupling η Q r ^ (P / 8) * r ≤ s →
      coupling η Q s ≤ 2 * coupling η Q r ∧
        C * coupling η Q s ^ (3 / 5 : ℝ) ≤ √(coupling η Q r) := fun s hs hsr hle => by
    have h1 := coupling_le_two_mul hη0 hQ0 hs hsr hle g4
    have hgs := coupling_pos hη0 hQ0 s
    refine ⟨h1, ?_⟩
    calc C * coupling η Q s ^ (3 / 5 : ℝ)
        ≤ |C| * (2 * coupling η Q r) ^ (3 / 5 : ℝ) := by
          gcongr
          exact le_abs_self C
      _ = |C| * 2 ^ (3 / 5 : ℝ) * coupling η Q r ^ (3 / 5 : ℝ) := by
          rw [mul_rpow (by norm_num) hg.le]; ring
      _ ≤ _ := g3
      _ = _ := (sqrt_eq_rpow _).symm
  refine ⟨fun s hs => ?_, fun s hs hle => ?_, fun hle => ?_⟩
  · have h1 := (hF s s hs.1 le_rfl (hs.2.trans hRR)).2.2.2
    have h2 := (hst η ⟨hη0, k2⟩ 1).2.1
    have h3 : C * coupling η Q 1 ^ (3 / 5 : ℝ) ≤ |C| * coupling η Q 1 ^ (3 / 5 : ℝ) := by
      have := coupling_pos hη0 hQ0 1
      gcongr
      exact le_abs_self C
    have h4 := abs_le.1 (h1.trans (h3.trans h2))
    constructor <;> linarith [h4.1, h4.2]
  · obtain ⟨h1, h2⟩ := key s hs.1 hs.2 hle
    refine ⟨coupling_anti hη0 hQ0 hs.2, h1, ?_⟩
    rw [abs_sub_comm]
    exact (hF s r hs.1 hs.2 (hr.2.trans hRR)).2.2.1.trans h2
  · obtain ⟨h1, h2⟩ := key 1 le_rfl hr1 hle
    refine ⟨?_, (hF 1 r le_rfl hr1 (hr.2.trans hRR)).2.2.2.trans h2⟩
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    have h3 : coupling η Q 1 = η ^ 2 * Q / (4 * π) := by
      rw [coupling_eq, max_self, log_one, add_zero, inv_inv]
    rw [h3, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hQ0]
    linarith

end PlanarDrift
