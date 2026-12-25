module

public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Statements.Flow.Square
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic

/-! The gauge at the length one for every field and every strength `a ≥ 0`, and squares of good
cells: smaller squares and larger `δ` (Section 7, §7.1). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowComparison

variable {a : ℝ} {b : Plane → Plane}

private lemma residual_zero (b : Plane → Plane) (r : ℝ) : residual 0 b r = fun _ => 0 := by
  ext1 x; simp [residual]

private lemma stream_zero (b : Plane → Plane) (r : ℝ) : stream 0 b r = fun _ => 0 := by
  ext1 x; simp [stream, residual_zero, curl]

private lemma density_zero (b : Plane → Plane) : density 0 b 1 = fun _ => 1 := by
  ext1 y
  obtain ⟨_, _, hi, h1, _⟩ := Bg.YukawaBasic.proof 1 one_pos
  have h2 : ∫⁻ x, ENNReal.ofReal (yukawa 1 (x - y)) = 1 := by
    rw [lintegral_sub_right_eq_self fun x => ENNReal.ofReal (yukawa 1 x),
      ← ofReal_integral_eq_lintegral_ofReal hi 
        (.of_forall fun x => Kernels.yukawa_nonneg 1 x), h1]
    simp
  simp [density, greenDensity_zero_left, h2]

/-- (7.1), §7.1: the gauge at the length one is a local gauge in every square, for
every strength `a ≥ 0`. -/
theorem isLocalGauge_one (hL : Excess.LocalGauge.Stmt) (ha : 0 ≤ a) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) {l : ℝ} (hl : 0 < l) :
    IsLocalGauge (openSquare z l) 1 (fun y => a • b y) (density a b 1) (stream a b 1)
      (residual a b 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [density_zero, stream_zero, residual_zero]
    refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos, by simp⟩,
      contDiffOn_const, fun x _ => by simp [divergence], fun x _ => by simp [curl], 0, 0,
      IsH1.const 1, IsH1.const 0, .of_forall fun x => ?_⟩
    ext i; fin_cases i <;> simp [rot]
  · have he := Drift.ofField_ae_eq hb.aestronglyMeasurable (.of_forall hb1)
    have h := hL a 1 (Drift.ofField b) ha one_pos z l hl
    rw [density_congr he, stream_congr he, residual_congr he] at h
    refine ⟨h.isCoeff, h.contDiffOn, h.divergence_eq, h.curl_eq, ?_⟩
    obtain ⟨p, q, hp, hq, hae⟩ := h.current
    refine ⟨p, q, hp, hq, ?_⟩
    filter_upwards [hae, ae_restrict_of_ae he] with x hx hx'
    rw [← hx']; exact hx

/-- The gauge at the length one is a coefficient field in every set. -/
theorem isCoeff_one (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (ha : 0 ≤ a)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (V : Set Plane) :
    IsCoeff V (density a b 1) (stream a b 1) := by
  obtain ⟨C, hC, h⟩ := hD a
  obtain ⟨C', h'⟩ := hR a
  obtain ⟨hc, hbd, _⟩ := h a 1 b ha one_pos (by simp) hb hb1
  obtain ⟨_, _, hc', hbd', _⟩ := h' a 1 b ha one_pos (by simp) hb hb1
  refine ⟨hc.aestronglyMeasurable, hc'.aestronglyMeasurable, max C (C' * (a * 1)),
    lt_max_of_lt_left (by linarith), .of_forall fun x => ⟨?_, ?_, ?_⟩⟩
  · exact (inv_anti₀ (by linarith) (le_max_left _ _)).trans (hbd x).1
  · exact (hbd x).2.trans (le_max_left _ _)
  · exact (hbd' x).trans (le_max_right _ _)

/-- Good cells are good for a larger `δ`. -/
theorem _root_.PlanarDrift.IsGoodCell.mono {σ δ δ' : ℝ} {z : Plane} (h : IsGoodCell a b σ δ z)
    (hδ : δ ≤ δ') : IsGoodCell a b σ δ' z :=
  ⟨h.residual.trans (ENNReal.ofReal_le_ofReal hδ),
    fun k hk => (h.excess k hk).trans (ENNReal.ofReal_le_ofReal hδ)⟩

/-- A square with side `m` whose cells are cells of the square with side `ℓ`; `c` is the position of
its corner. -/
theorem _root_.PlanarDrift.IsGoodCells.sub {σ δ : ℝ} {z y : Plane} {ℓ m : ℕ}
    (h : IsGoodCells a b σ δ z ℓ) (c : Fin 2 → ℕ) (hc : ∀ i, c i + m ≤ ℓ)
    (hy : ∀ i, y i - m / 2 = z i - ℓ / 2 + c i) : IsGoodCells a b σ δ y m := by
  intro k
  have hk : ∀ i, c i + k i < ℓ := fun i => by have := (k i).2; have := hc i; omega
  have h1 := h fun i => ⟨c i + k i, hk i⟩
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := (Nat.zero_le _).trans_lt (k 0).2
    positivity
  have hℓ : (ℓ : ℝ) ≠ 0 := by
    have : 0 < ℓ := (Nat.zero_le _).trans_lt (hk 0)
    positivity
  have e : subCentre z ℓ ℓ (fun i => ⟨c i + k i, hk i⟩) = subCentre y m m k := by
    ext i
    simp only [subCentre, div_self hm, div_self hℓ, hy i]
    push_cast
    ring
  rwa [e] at h1

theorem _root_.PlanarDrift.IsGoodCells.mono {σ δ δ' : ℝ} {z : Plane} {ℓ : ℕ}
    (h : IsGoodCells a b σ δ z ℓ) (hδ : δ ≤ δ') : IsGoodCells a b σ δ' z ℓ :=
  fun k => (h k).mono hδ

end PlanarDrift.FlowComparison

end
