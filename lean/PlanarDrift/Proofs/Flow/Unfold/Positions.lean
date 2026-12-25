module

public import PlanarDrift.Proofs.Flow.CouplingA.Terms

/-! For `Flow.Unfold.Stmt` (§7.6): the positions of the corrections in a chain and in a pair
of chains, their translations, and the sums of the weights over all chains and over all linked pairs
of chains, from `Flow.ClusterAll.Stmt`. -/

@[expose] public section

open Set

namespace PlanarDrift.FlowUnfold

open FlowCoup

/-- The points of `ℤ²`. -/
abbrev Pt := Fin 2 → ℤ

/-- The positions of a chain of any length. -/
abbrev Chains := Σ m : ℕ, Fin (m + 1) → Pt

/-- The positions of a pair of chains of any lengths; the first point is `0`. -/
abbrev Pairs := Σ q : ℕ × ℕ, Pos q.1 q.2

/-- A chain is a chain which starts at `0` and a translation. -/
def anchor (m : ℕ) : Pt × (Fin m → Pt) ≃ (Fin (m + 1) → Pt) where
  toFun q := fun i => (Fin.cons 0 q.2 : Fin (m + 1) → Pt) i + q.1
  invFun z := (z 0, fun i => z i.succ - z 0)
  left_inv q := by
    ext i
    · simp
    · simp
  right_inv z := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp

/-- A chain of any length and a translation. -/
def anchorAll : (Σ m : ℕ, Fin m → Pt) × Pt ≃ Chains where
  toFun q := ⟨q.1.1, fun i => (Fin.cons 0 q.1.2 : Fin (q.1.1 + 1) → Pt) i + q.2⟩
  invFun z := (⟨z.1, fun i => z.2 i.succ - z.2 0⟩, z.2 0)
  left_inv := by
    rintro ⟨⟨m, p⟩, w⟩
    simp
  right_inv := by
    rintro ⟨m, z⟩
    exact congrArg (Sigma.mk m) ((anchor m).right_inv z)

/-- The positions of the expansion of the sum over the cells `z`: a point `z` and two chains. They
are a pair of chains which starts at `0`, its translation `w`, and the difference `v` of `z` and the
first point of the second chain. -/
def pairsEquiv : Pairs × (Pt × Pt) ≃ Pt × (Chains × Chains) where
  toFun q := (q.2.2 + (q.1.2.2 0 + q.2.1), ⟨q.1.1.1, fun i => q.1.2.fst i + q.2.1⟩,
    ⟨q.1.1.2, fun i => q.1.2.2 i + q.2.1⟩)
  invFun z := (⟨(z.2.1.1, z.2.2.1), (fun i => z.2.1.2 i.succ - z.2.1.2 0,
    fun i => z.2.2.2 i - z.2.1.2 0)⟩, (z.2.1.2 0, z.1 - z.2.2.2 0))
  left_inv := by
    rintro ⟨⟨⟨m, m'⟩, ⟨p, p'⟩⟩, ⟨w, v⟩⟩
    simp [Pos.fst]
  right_inv := by
    rintro ⟨z, ⟨m, a⟩, ⟨m', a'⟩⟩
    have h := (anchor m).right_inv a
    refine Prod.ext (by simp) (Prod.ext (congrArg (Sigma.mk m) h) ?_)
    exact congrArg (Sigma.mk m') (funext fun i => by simp)

theorem bondProd_add {m : ℕ} (w : Pt → ℝ) (z : Fin (m + 1) → Pt) (x : Pt) :
    bondProd w (fun i => z i + x) = bondProd w z := by
  simp only [bondProd, add_sub_add_right_eq_sub]

theorem bondProd_nonneg {m : ℕ} {w : Pt → ℝ} (hw : ∀ x, 0 ≤ w x) (z : Fin (m + 1) → Pt) :
    0 ≤ bondProd w z := Finset.prod_nonneg fun _ _ => hw _

/-! ### The sums -/

/-- What is used of `Flow.ClusterAll.Stmt`: the number `q` bounds the sum for each additional
point. -/
structure SumBound (ℓ : ℕ) (w : Pt → ℝ) (q : ℝ) : Prop where
  weight : ∀ x, 0 ≤ w x
  one : ∀ m, AbsLe (fun p : Fin m → Pt => bondProd w (Fin.cons 0 p : Fin (m + 1) → Pt))
    (q ^ (m + 1))
  two : ∀ (m m' : ℕ) (a : ℝ) (F : Pos m m' → ℝ), 0 ≤ a → (∀ p, ¬IsLinked ℓ p.fst p.2 → F p = 0) →
    (∀ p, |F p| ≤ a * (bondProd w p.fst * bondProd w p.2)) → AbsLe F (a * q ^ (m + m' + 2))

theorem exists_sumBound (HA : Flow.ClusterAll.Stmt) : ∃ C : ℕ, ∀ (ℓ : ℕ) (K : ℝ), 1 ≤ K → 1 ≤ ℓ →
    SumBound ℓ (Bg.weight 1 (1 / 10) (K + ℓ)) (C * (ℓ : ℝ) ^ C * K) := by
  obtain ⟨C₁, h1⟩ := absLe_all HA (κ := 1 / 10) (by norm_num)
  obtain ⟨C₂, h2⟩ := HA (1 / 10) (by norm_num)
  refine ⟨C₁ + C₂, fun ℓ K hK hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hw := weight_nonneg 1 (1 / 10) (K + ℓ)
  have le {c : ℕ} (hc : c ≤ C₁ + C₂) :
      (c : ℝ) * (ℓ : ℝ) ^ c * K ≤ ((C₁ + C₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ (C₁ + C₂) * K := by
    gcongr
  refine ⟨hw, fun m => ?_, fun m m' a F ha h3 h4 => ?_⟩
  · have h3 := (h2 m 0 K ℓ hK hℓ).2
    refine (AbsLe.of_ennreal (B := (C₂ * (ℓ : ℝ) ^ C₂ * K) ^ (m + 1)) (by positivity)
      (le_trans ?_ h3)).mono (pow_le_pow_left₀ (by positivity) (le (by omega)) _)
    refine ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal ?_
    have h5 := bondProd_nonneg hw (Fin.cons 0 p : Fin (m + 1) → Pt)
    rw [abs_of_nonneg h5]
    exact le_mul_of_one_le_left h5 (le_add_of_nonneg_right (norm_nonneg _))
  · refine (h1 m m' ℓ K a F hK hℓ ha h3 h4).mono ?_
    have := le (c := C₁) (by omega)
    gcongr

/-- A family over a disjoint union of index sets, with sums which decay geometrically. -/
theorem summable_sigma_of_absLe {ι : Type*} {π : ι → Type*} {F : (Σ i, π i) → ℝ} {B : ι → ℝ}
    (h : ∀ i, AbsLe (fun p => F ⟨i, p⟩) (B i)) (hB : Summable B) : Summable F := by
  refine Summable.of_abs ((summable_sigma_of_nonneg fun _ => abs_nonneg _).2 ⟨fun i =>
    (h i).summable.abs, Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => abs_nonneg _)
      (fun i => (h i).tsum_abs_le) hB⟩)

variable {ℓ : ℕ} {w : Pt → ℝ} {q a b : ℝ}

/-- The sum over all chains, with a summable function of the first point. -/
theorem summable_chains (h : SumBound ℓ w q) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a * b * q ≤ 1 / 2) {φ : Pt → ℝ} (hφ : ∀ x, 0 ≤ φ x) (sφ : Summable φ) :
    Summable fun z : Chains => φ (z.2 0) * (a ^ (z.1 + 1) * b ^ z.1 * bondProd w z.2) := by
  have h0 : 0 ≤ a * b * q := by positivity
  have h1 : Summable fun z : (Σ m : ℕ, Fin m → Pt) =>
      a ^ (z.1 + 1) * b ^ z.1 * bondProd w (Fin.cons 0 z.2 : Fin (z.1 + 1) → Pt) := by
    refine summable_sigma_of_absLe (B := fun m => a * q * (a * b * q) ^ m) (fun m => ?_)
      ((summable_geometric_of_lt_one h0 (by linarith)).mul_left _)
    refine ((h.one m).const_mul (a ^ (m + 1) * b ^ m)).mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity)]
    ring
  refine anchorAll.summable_iff.1 ((h1.mul_of_nonneg sφ (fun z => mul_nonneg (by positivity)
    (bondProd_nonneg h.weight _)) hφ).congr fun z => ?_)
  simp only [Function.comp_apply, anchorAll, Equiv.coe_fn_mk, bondProd_add, Fin.cons_zero, zero_add]
  ring

/-- The sum over all linked pairs of chains. -/
theorem summable_pairs (h : SumBound ℓ w q) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a * b * q ≤ 1 / 2) {c : ℝ} (hc : 0 ≤ c) {F : Pairs → ℝ}
    (h0 : ∀ p : Pairs, ¬IsLinked ℓ p.2.fst p.2.2 → F p = 0)
    (h1 : ∀ p : Pairs, |F p| ≤ c * a ^ (p.1.1 + p.1.2 + 2) * b ^ (p.1.1 + p.1.2) *
      (bondProd w p.2.fst * bondProd w p.2.2)) : Summable F := by
  have h3 : 0 ≤ a * b * q := by positivity
  have h4 := summable_geometric_of_lt_one h3 (by linarith)
  refine summable_sigma_of_absLe
    (B := fun m => c * (a * q) ^ 2 * ((a * b * q) ^ m.1 * (a * b * q) ^ m.2)) (fun m => ?_)
    ((h4.mul_of_nonneg h4 (fun n => by positivity) fun n => by positivity).mul_left _)
  refine (h.two m.1 m.2 (c * a ^ (m.1 + m.2 + 2) * b ^ (m.1 + m.2)) _ (by positivity)
    (fun p => h0 ⟨m, p⟩) fun p => h1 ⟨m, p⟩).mono (le_of_eq ?_)
  ring

end PlanarDrift.FlowUnfold
