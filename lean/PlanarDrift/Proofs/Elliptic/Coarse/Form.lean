module

public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Statements.Elliptic.Coarse

/-! The bilinear form of the minimum (3.9), §3.3, on pairs of fields `X = (F, G)`: the integral
of `ρ F · F' + ρ⁻¹ (G + kJF) · (G' + kJF')`. The admissible directions are the pairs in
`∇H¹₀(V) × (∇H¹(V))^⊥`. A pair is a minimizer if it is admissible and orthogonal to all directions;
the value at a minimizer is the infimum (`coarseForm_eq`). Used for all targets of
`Statements/Elliptic/Coarse.lean`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

/-- Pairs `(F, G)` of fields. -/
abbrev Pair : Type := (Plane → Plane) × (Plane → Plane)

/-- The directions of the minimum (3.9). -/
def Dir (V : Set Plane) (X : Pair) : Prop := (∃ φ, IsH10 V φ X.1) ∧ IsOrthGradients V X.2

/-- The density of the bilinear form of (3.9). -/
noncomputable def den (ρ k : Plane → ℝ) (X Y : Pair) (x : Plane) : ℝ :=
  ρ x * ⟪X.1 x, Y.1 x⟫ + (ρ x)⁻¹ * ⟪X.2 x + k x • rot (X.1 x), Y.2 x + k x • rot (Y.1 x)⟫

/-- The bilinear form of (3.9). -/
noncomputable def bil (V : Set Plane) (ρ k : Plane → ℝ) (X Y : Pair) : ℝ :=
  ∫ x in V, den ρ k X Y x

/-- Both fields are square integrable. -/
def Mem (V : Set Plane) (X : Pair) : Prop :=
  MemLp X.1 2 (volume.restrict V) ∧ MemLp X.2 2 (volume.restrict V)

/-- The constant pair. -/
def cst (v : Plane × Plane) : Pair := (fun _ => v.1, fun _ => v.2)

/-- `X` is the minimizer in (3.9) for the data `v = (p, q)`, in terms of the two variational
equations. -/
structure IsMin (V : Set Plane) (ρ k : Plane → ℝ) (v : Plane × Plane) (X : Pair) : Prop where
  dir : Dir V (X - cst v)
  eqs : ∀ Y, Dir V Y → bil V ρ k X Y = 0

variable {V : Set Plane} {ρ k : Plane → ℝ} {X X' Y Z : Pair} {z : Plane} {l : ℝ}

/-! ### Algebra -/

lemma Mem.add (h : Mem V X) (h' : Mem V Y) : Mem V (X + Y) := ⟨h.1.add h'.1, h.2.add h'.2⟩

lemma isOrth_add {G G' : Plane → Plane} (h : IsOrthGradients V G) (h' : IsOrthGradients V G') :
    IsOrthGradients V (G + G') := by
  refine ⟨h.1.add h'.1, fun v q hv => ?_⟩
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add (DirichletAux.integrable_inner h.1 hv.gradMemLp)
    (DirichletAux.integrable_inner h'.1 hv.gradMemLp), h.2 v q hv, h'.2 v q hv, add_zero]

lemma isOrth_smul {G : Plane → Plane} (h : IsOrthGradients V G) (c : ℝ) :
    IsOrthGradients V (c • G) := by
  refine ⟨h.1.const_smul c, fun v q hv => ?_⟩
  simp only [Pi.smul_apply, real_inner_smul_left]
  rw [integral_const_mul, h.2 v q hv, mul_zero]

lemma isOrth_zero : IsOrthGradients V 0 := ⟨MemLp.zero, by simp⟩

lemma Dir.mem (h : Dir V X) : Mem V X := ⟨h.1.choose_spec.gradMemLp, h.2.1⟩

lemma Dir.add (h : Dir V X) (h' : Dir V Y) : Dir V (X + Y) := by
  obtain ⟨⟨φ, hφ⟩, hG⟩ := h
  obtain ⟨⟨ψ, hψ⟩, hH⟩ := h'
  exact ⟨⟨_, hφ.add hψ⟩, isOrth_add hG hH⟩

lemma Dir.smul (h : Dir V X) (c : ℝ) : Dir V (c • X) := by
  obtain ⟨⟨φ, hφ⟩, hG⟩ := h
  exact ⟨⟨_, hφ.const_smul c⟩, isOrth_smul hG c⟩

lemma Dir.sub (h : Dir V X) (h' : Dir V Y) : Dir V (X - Y) := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

lemma dir_zero (V : Set Plane) : Dir V 0 := ⟨⟨0, IsH10.zero⟩, isOrth_zero⟩

lemma mem_cst (z : Plane) (l : ℝ) (v : Plane × Plane) : Mem (openSquare z l) (cst v) :=
  ⟨memLp_const _, memLp_const _⟩

lemma IsMin.mem {v : Plane × Plane} (h : IsMin (openSquare z l) ρ k v X) :
    Mem (openSquare z l) X := by
  have := h.dir.mem.add (mem_cst z l v)
  rwa [sub_add_cancel] at this

lemma den_symm (X Y : Pair) (x : Plane) : den ρ k X Y x = den ρ k Y X x := by
  simp only [den, real_inner_comm]

lemma bil_symm (X Y : Pair) : bil V ρ k X Y = bil V ρ k Y X := by
  simp only [bil, den_symm X Y]

lemma den_add (X X' Y : Pair) (x : Plane) :
    den ρ k (X + X') Y x = den ρ k X Y x + den ρ k X' Y x := by
  have : X.2 x + X'.2 x + k x • (rot (X.1 x) + rot (X'.1 x)) =
      (X.2 x + k x • rot (X.1 x)) + (X'.2 x + k x • rot (X'.1 x)) := by
    rw [smul_add]; abel
  simp only [den, Prod.fst_add, Prod.snd_add, Pi.add_apply, rot_add, this, inner_add_left]
  ring

lemma den_smul (c : ℝ) (X Y : Pair) (x : Plane) : den ρ k (c • X) Y x = c * den ρ k X Y x := by
  have : c • X.2 x + k x • c • rot (X.1 x) = c • (X.2 x + k x • rot (X.1 x)) := by
    rw [smul_add, smul_comm]
  simp only [den, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, rot_smul, this,
    real_inner_smul_left]
  ring

lemma den_self (X : Pair) (x : Plane) :
    den ρ k X X x = ρ x * ‖X.1 x‖ ^ 2 + (ρ x)⁻¹ * ‖X.2 x + k x • rot (X.1 x)‖ ^ 2 := by
  simp only [den, real_inner_self_eq_norm_sq]

/-! ### Integrability -/

lemma aesm_inv (hc : IsCoeff V ρ k) :
    AEStronglyMeasurable (fun x => (ρ x)⁻¹) (volume.restrict V) :=
  hc.aestronglyMeasurable_rho.aemeasurable.inv.aestronglyMeasurable

lemma memLp_curl (hc : IsCoeff V ρ k) (hX : Mem V X) :
    MemLp (fun x => X.2 x + k x • rot (X.1 x)) 2 (volume.restrict V) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  exact hX.2.add (memLp_mul_of_bound (M := M) hc.aestronglyMeasurable_k
    (hb.mono fun x hx => hx.2.2) (Spaces.memLp_rot hX.1))

lemma memLp_rho_smul (hc : IsCoeff V ρ k) {F : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict V)) :
    MemLp (fun x => ρ x • F x) 2 (volume.restrict V) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  exact memLp_mul_of_bound (M := M) hc.aestronglyMeasurable_rho
    (hb.mono fun x hx => abs_le.2 ⟨by linarith [inv_pos.2 hM], hx.2.1⟩) hF

lemma memLp_inv_smul (hc : IsCoeff V ρ k) {F : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict V)) :
    MemLp (fun x => (ρ x)⁻¹ • F x) 2 (volume.restrict V) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  refine memLp_mul_of_bound (M := M) (aesm_inv hc) (hb.mono fun x hx => ?_) hF
  have h0 : 0 < ρ x := (inv_pos.2 hM).trans_le hx.1
  rw [abs_of_pos (inv_pos.2 h0)]
  exact inv_le_of_inv_le₀ hM hx.1

lemma ae_pos (hc : IsCoeff V ρ k) : ∀ᵐ x ∂volume.restrict V, 0 < ρ x := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  exact hb.mono fun x hx => (inv_pos.2 hM).trans_le hx.1

lemma integrable_den (hc : IsCoeff V ρ k) (hX : Mem V X) (hY : Mem V Y) :
    Integrable (den ρ k X Y) (volume.restrict V) := by
  have h1 := DirichletAux.integrable_inner (memLp_rho_smul hc hX.1) hY.1
  have h2 := DirichletAux.integrable_inner (memLp_inv_smul hc (memLp_curl hc hX))
    (memLp_curl hc hY)
  simp only [real_inner_smul_left] at h1 h2
  exact h1.add h2

lemma bil_add (hc : IsCoeff V ρ k) (hX : Mem V X) (hX' : Mem V X') (hY : Mem V Y) :
    bil V ρ k (X + X') Y = bil V ρ k X Y + bil V ρ k X' Y := by
  simp only [bil, den_add]
  exact integral_add (integrable_den hc hX hY) (integrable_den hc hX' hY)

lemma bil_smul (c : ℝ) (X Y : Pair) : bil V ρ k (c • X) Y = c * bil V ρ k X Y := by
  simp only [bil, den_smul, integral_const_mul]

lemma bil_self_nonneg (hc : IsCoeff V ρ k) (X : Pair) : 0 ≤ bil V ρ k X X := by
  refine integral_nonneg_of_ae ((ae_pos hc).mono fun x hx => ?_)
  simp only [den_self, Pi.zero_apply]
  positivity

/-! ### Minimizers and the infimum -/

lemma IsMin.add {v v' : Plane × Plane} (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsMin (openSquare z l) ρ k v X) (h' : IsMin (openSquare z l) ρ k v' X') :
    IsMin (openSquare z l) ρ k (v + v') (X + X') where
  dir := by
    have e : X + X' - cst (v + v') = (X - cst v) + (X' - cst v') := by
      rw [show cst (v + v') = cst v + cst v' from rfl]; abel
    rw [e]
    exact h.dir.add h'.dir
  eqs Y hY := by rw [bil_add hc h.mem h'.mem hY.mem, h.eqs Y hY, h'.eqs Y hY, add_zero]

lemma IsMin.smul {v : Plane × Plane} (h : IsMin V ρ k v X) (c : ℝ) :
    IsMin V ρ k (c • v) (c • X) where
  dir := by
    rw [show cst (c • v) = c • cst v from rfl, ← smul_sub]
    exact h.dir.smul c
  eqs Y hY := by rw [bil_smul, h.eqs Y hY, mul_zero]

/-- Against a minimizer only the data count. -/
lemma IsMin.bil_congr {v w : Plane × Plane} (hc : IsCoeff (openSquare z l) ρ k)
    (hX' : Mem (openSquare z l) X')
    (h : Dir (openSquare z l) (X - cst v)) (h' : Dir (openSquare z l) (X' - cst v))
    (hZ : IsMin (openSquare z l) ρ k w Z) :
    bil (openSquare z l) ρ k X Z = bil (openSquare z l) ρ k X' Z := by
  have hd := h.sub h'
  rw [sub_sub_sub_cancel_right] at hd
  have e : X = X' + (X - X') := by abel
  rw [e, bil_add hc hX' hd.mem hZ.mem, bil_symm (X - X'), hZ.eqs _ hd, add_zero]

/-- The values of (3.9) in terms of the bilinear form. -/
lemma mem_coarseValues {p q : Plane} {m : ℝ} : m ∈ coarseValues V ρ k p q ↔
    ∃ X, Dir V (X - cst (p, q)) ∧ m = (volume.real V)⁻¹ * bil V ρ k X X := by
  constructor
  · rintro ⟨φ, r, G, h1, h2, rfl⟩
    refine ⟨cst (p, q) + (r, G), ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact ⟨⟨φ, h1⟩, h2⟩
    · rw [setAverage_eq, smul_eq_mul, bil]
      simp only [den_self]
      rfl
  · rintro ⟨X, ⟨⟨φ, h1⟩, h2⟩, rfl⟩
    refine ⟨φ, _, _, h1, h2, ?_⟩
    rw [setAverage_eq, smul_eq_mul, bil]
    simp only [den_self, cst, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, add_sub_cancel]

/-- The value of the form is the value at a minimizer. -/
theorem IsMin.coarseForm_eq {p q : Plane} (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsMin (openSquare z l) ρ k (p, q) X) :
    coarseForm (openSquare z l) ρ k p q =
      (volume.real (openSquare z l))⁻¹ * bil (openSquare z l) ρ k X X := by
  refine IsLeast.csInf_eq ⟨mem_coarseValues.2 ⟨X, h.dir, rfl⟩, ?_⟩
  intro m hm
  obtain ⟨Y, hY, rfl⟩ := mem_coarseValues.1 hm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hd := hY.sub h.dir
  rw [sub_sub_sub_cancel_right] at hd
  have e : Y = X + (Y - X) := by abel
  have h1 := bil_self_nonneg hc (Y - X)
  have h2 : bil (openSquare z l) ρ k Y Y = bil (openSquare z l) ρ k X X +
      bil (openSquare z l) ρ k (Y - X) (Y - X) := by
    conv_lhs => rw [e]
    rw [bil_add hc h.mem hd.mem (h.mem.add hd.mem), bil_symm X, bil_symm (Y - X),
      bil_add hc h.mem hd.mem h.mem, bil_add hc h.mem hd.mem hd.mem, bil_symm (Y - X) X,
      h.eqs _ hd]
    ring
  linarith

end PlanarDrift.CoarsePf
