module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Statements.Bg.Triadic
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for Lemma 12.2 (`Statements/Excess/Contraction.lean`, §12.2): algebra and
integrability of the flux, energies, linear combinations and restrictions of solutions, averages
over the cells of a square, and the defect and the excess of the cells. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.DirichletAux (integrable_inner)

namespace PlanarDrift.Contraction

open Spaces

variable {U V : Set Plane} {ρ k : Plane → ℝ} {p q : Plane → Plane} {z : Plane} {l σ : ℝ}

/-! ### Fields in `L²` -/

lemma memLp_bdd_smul {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {a : α → ℝ} {f : α → E} {M : ℝ} (ha : AEStronglyMeasurable a μ)
    (hM : ∀ᵐ x ∂μ, |a x| ≤ M) (hf : MemLp f 2 μ) : MemLp (fun x => a x • f x) 2 μ :=
  hf.of_le_mul (c := M) (ha.smul hf.aestronglyMeasurable) (hM.mono fun x hx => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-! ### Coefficients and fluxes -/

lemma coeff_const (U : Set Plane) {c : ℝ} (hc : 0 < c) : IsCoeff U (fun _ => c) 0 where
  aestronglyMeasurable_rho := aestronglyMeasurable_const
  aestronglyMeasurable_k := aestronglyMeasurable_const
  bounds := ⟨max c c⁻¹, lt_max_of_lt_left hc, .of_forall fun _ =>
    ⟨(inv_anti₀ (inv_pos.2 hc) (le_max_right _ _)).trans (inv_inv c).le, le_max_left _ _,
      by simpa using hc.le⟩⟩

lemma coeff_nonneg (hc : IsCoeff U ρ k) : ∀ᵐ x ∂volume.restrict U, 0 ≤ ρ x := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  exact hb.mono fun x hx => (inv_nonneg.2 hM.le).trans hx.1

lemma memLp_flux (hc : IsCoeff U ρ k) (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (flux ρ k p) 2 (volume.restrict U) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  refine (memLp_bdd_smul (M := M) hc.aestronglyMeasurable_rho (hb.mono fun x hx => ?_) hp).sub
    (memLp_bdd_smul (M := M) hc.aestronglyMeasurable_k (hb.mono fun x hx => hx.2.2)
      (memLp_rot hp))
  exact abs_le.2 ⟨by linarith [inv_pos.2 hM, hx.1], hx.2.1⟩

lemma flux_sub (ρ k : Plane → ℝ) (p q : Plane → Plane) (x : Plane) :
    flux ρ k (fun y => p y - q y) x = flux ρ k p x - flux ρ k q x := by
  simp only [flux, rot_sub, smul_sub]; abel

lemma flux_smul (ρ k : Plane → ℝ) (c : ℝ) (p : Plane → Plane) (x : Plane) :
    flux ρ k (c • p) x = c • flux ρ k p x := by
  simp only [flux, Pi.smul_apply, rot_smul, smul_sub, smul_comm c]

lemma integrable_energy (hc : IsCoeff U ρ k) (hp : MemLp p 2 (volume.restrict U)) :
    IntegrableOn (fun x => ρ x * ‖p x‖ ^ 2) U := by
  refine (integrable_inner (memLp_flux hc hp) hp).congr (.of_forall fun x => ?_)
  exact DirichletAux.inner_flux_self p x

lemma average_nonneg {f : Plane → ℝ} (hf : ∀ᵐ x ∂volume.restrict U, 0 ≤ f x) :
    0 ≤ ⨍ x in U, f x := by
  rw [setAverage_eq]
  exact smul_nonneg (by positivity) (integral_nonneg_of_ae hf)

lemma avgEnergy_sq (hc : IsCoeff U ρ k) (p : Plane → Plane) :
    avgEnergy U ρ p ^ 2 = ⨍ x in U, ρ x * ‖p x‖ ^ 2 :=
  Real.sq_sqrt (average_nonneg ((coeff_nonneg hc).mono fun x hx => by positivity))

lemma avgEnergy_nonneg (U : Set Plane) (ρ : Plane → ℝ) (p : Plane → Plane) :
    0 ≤ avgEnergy U ρ p := Real.sqrt_nonneg _

lemma avgEnergy_smul (U : Set Plane) (ρ : Plane → ℝ) {c : ℝ} (hc : 0 ≤ c) (p : Plane → Plane) :
    avgEnergy U ρ (c • p) = c * avgEnergy U ρ p := by
  have h : ∀ x, ρ x * ‖(c • p) x‖ ^ 2 = c ^ 2 * (ρ x * ‖p x‖ ^ 2) := fun x => by
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [avgEnergy, avgEnergy, setAverage_eq, setAverage_eq]
  simp_rw [h, integral_const_mul, smul_eq_mul]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-! ### Solutions of the homogeneous equation -/

lemma weakSol_iff : IsWeakSol U ρ k 0 0 p ↔
    ∀ φ, IsTest U φ → ∫ x in U, ⟪flux ρ k p x, ∇ φ x⟫ = 0 := by
  simp [IsWeakSol]

lemma weakSol_mono (hs : IsWeakSol U ρ k 0 0 p) (h : V ⊆ U) : IsWeakSol V ρ k 0 0 p := by
  rw [weakSol_iff] at hs ⊢
  intro φ hφ
  have h0 : ∀ x ∉ V, ⟪flux ρ k p x, ∇ φ x⟫ = 0 := fun x hx => by
    rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← hs φ (hφ.mono h),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun hV => hx (h hV)]

lemma weakSol_sub (hc : IsCoeff U ρ k) (hp : MemLp p 2 (volume.restrict U))
    (hq : MemLp q 2 (volume.restrict U)) (h1 : IsWeakSol U ρ k 0 0 p)
    (h2 : IsWeakSol U ρ k 0 0 q) : IsWeakSol U ρ k 0 0 fun x => p x - q x := by
  rw [weakSol_iff] at h1 h2 ⊢
  intro φ hφ
  simp only [flux_sub, inner_sub_left]
  rw [integral_sub (integrable_inner (memLp_flux hc hp) (hφ.memLp_gradient 2 _))
    (integrable_inner (memLp_flux hc hq) (hφ.memLp_gradient 2 _)), h1 φ hφ, h2 φ hφ, sub_zero]

lemma weakSol_smul (c : ℝ) (h : IsWeakSol U ρ k 0 0 p) : IsWeakSol U ρ k 0 0 (c • p) := by
  rw [weakSol_iff] at h ⊢
  intro φ hφ
  simp only [flux_smul, real_inner_smul_left, integral_const_mul, h φ hφ, mul_zero]

lemma integral_test (hW : Bg.WeakSolH10.Stmt) (hU : IsOpen U) (hc : IsCoeff U ρ k)
    (hp : MemLp p 2 (volume.restrict U)) (h : IsWeakSol U ρ k 0 0 p) {w : Plane → ℝ}
    {r : Plane → Plane} (hw : IsH10 U w r) : ∫ x in U, ⟪flux ρ k p x, r x⟫ = 0 := by
  simpa using hW U ρ k 0 p 0 hU hc MemLp.zero MemLp.zero hp h w r hw

/-! ### Squares -/

lemma energyNorm_eq (hl : 0 < l) (ρ : Plane → ℝ) (p : Plane → Plane) :
    energyNorm (openSquare z l) ρ p = l * avgEnergy (openSquare z l) ρ p := by
  rw [energyNorm, avgEnergy, setAverage_eq, Hoelder.volume_real_openSquare z hl.le, smul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hl.le, mul_inv_cancel_left₀ hl.ne']

lemma average_const (z : Plane) (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : ⨍ _x in openSquare z l, c = c :=
  setAverage_const (Spaces.volume_openSquare_ne_zero _ hl) (Spaces.volume_openSquare_ne_top z l) c

lemma average_mono {f g : Plane → ℝ} (hf : IntegrableOn f U) (hg : IntegrableOn g U)
    (h : ∀ᵐ x ∂volume.restrict U, f x ≤ g x) : ⨍ x in U, f x ≤ ⨍ x in U, g x := by
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_ae hf hg h) (by positivity)

lemma average_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Plane → E}
    (hf : IntegrableOn f U) (hg : IntegrableOn g U) :
    ⨍ x in U, (f x + g x) = (⨍ x in U, f x) + ⨍ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

lemma average_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Plane → E}
    (hf : IntegrableOn f U) (hg : IntegrableOn g U) :
    ⨍ x in U, (f x - g x) = (⨍ x in U, f x) - ⨍ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hf hg, smul_sub]

lemma average_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : Plane → E) :
    ⨍ x in U, c • f x = c • ⨍ x in U, f x := by
  rw [setAverage_eq, setAverage_eq, integral_smul, smul_comm]

lemma average_mul (c : ℝ) (f : Plane → ℝ) : ⨍ x in U, c * f x = c * ⨍ x in U, f x :=
  average_smul c f

/-! ### Cells -/

lemma cell_subset (hC : Bg.Cells.Stmt) (hl : 0 < l) (m : ℕ) (K : Fin 2 → Fin (3 ^ m)) :
    cell z l m K ⊆ openSquare z l := by
  have := (((hC z l hl).1 (3 ^ m) (by positivity)).2.1 K).1
  simpa [cell] using this

/-- The average over a square is the average of the averages over the cells. -/
lemma average_cells (hC : Bg.Cells.Stmt) (hl : 0 < l) (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Plane → E} (hf : IntegrableOn f (openSquare z l)) :
    ⨍ x in openSquare z l, f x = (9 ^ m : ℝ)⁻¹ • ∑ K, ⨍ x in cell z l m K, f x := by
  obtain ⟨h1, h2, h3⟩ := (hC z l hl).1 (3 ^ m) (by positivity)
  have hcell : ∀ K, openSquare (subCentre z l (3 ^ m) K) (l / (3 ^ m : ℕ)) = cell z l m K :=
    fun K => by simp [cell]
  simp only [hcell] at h1 h2 h3
  have hm : ∀ K : Fin 2 → Fin (3 ^ m), MeasurableSet (cell z l m K) := fun K =>
    (Norms.isOpen_openSquare _ _).measurableSet
  have hU : ∫ x in openSquare z l, f x = ∑ K, ∫ x in cell z l m K, f x := by
    rw [← integral_iUnion_fintype hm h1 fun K => hf.mono_set (h2 K).1]
    refine (setIntegral_congr_set ?_).symm
    refine (LE.le.eventuallySubset (iUnion_subset fun K => (h2 K).1)).antisymm ?_
    exact ae_le_set.2 h3
  rw [setAverage_eq, hU, Hoelder.volume_real_openSquare z hl.le, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [setAverage_eq, (h2 K).2, smul_smul]
  congr 1
  have : (9 : ℝ) ^ m = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  rw [this]
  field_simp

lemma defect_cell_le (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ : ℝ) (m : ℕ)
    (K : Fin 2 → Fin (3 ^ m)) :
    defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) / 96)) * excess z l ρ k σ := by
  have h : ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ) / 96)) * defect (cell z l m K) ρ k σ ≤
      excess z l ρ k σ := by
    rw [excess]
    exact le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
      ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ) m K
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
    neg_div, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

end PlanarDrift.Contraction
