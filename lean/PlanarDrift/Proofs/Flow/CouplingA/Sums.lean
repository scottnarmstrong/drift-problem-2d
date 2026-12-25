module

public import PlanarDrift.Proofs.Flow.CouplingA.Expect

/-! Absolutely convergent sums with an explicit bound (`AbsLe`), and the difference of a multilinear
expression for two sets of arguments: the discrete form of "the derivative of a term is a sum of
terms in which one factor carries a dot" (§7.6). -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace PlanarDrift.FlowCoup

/-- The sum of `|F|` converges, and it is at most `B`. -/
def AbsLe {P : Type*} (F : P → ℝ) (B : ℝ) : Prop := ∀ s : Finset P, ∑ p ∈ s, |F p| ≤ B

namespace AbsLe

variable {P : Type*} {F G : P → ℝ} {A B : ℝ}

theorem mono (h : AbsLe F A) (hAB : A ≤ B) : AbsLe F B := fun s => (h s).trans hAB

theorem summable (h : AbsLe F B) : Summable F :=
  (summable_of_sum_le (fun _ => abs_nonneg _) h).of_abs

theorem tsum_abs_le (h : AbsLe F B) : ∑' p, |F p| ≤ B :=
  Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h

theorem abs_tsum_le (h : AbsLe F B) : |∑' p, F p| ≤ B := by
  have h1 : Summable fun p => ‖F p‖ := h.summable.abs
  have h2 := norm_tsum_le_tsum_norm h1
  exact h2.trans h.tsum_abs_le

theorem add (h : AbsLe F A) (h' : AbsLe G B) : AbsLe (fun p => F p + G p) (A + B) := fun s =>
  calc ∑ p ∈ s, |F p + G p| ≤ ∑ p ∈ s, (|F p| + |G p|) :=
        Finset.sum_le_sum fun _ _ => abs_add_le _ _
    _ ≤ A + B := by rw [Finset.sum_add_distrib]; exact add_le_add (h s) (h' s)

theorem finset_sum {ι : Type*} (t : Finset ι) {F : ι → P → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ t, AbsLe (F i) (B i)) : AbsLe (fun p => ∑ i ∈ t, F i p) (∑ i ∈ t, B i) := fun s =>
  calc ∑ p ∈ s, |∑ i ∈ t, F i p| ≤ ∑ p ∈ s, ∑ i ∈ t, |F i p| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ t, ∑ p ∈ s, |F i p| := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i hi => h i hi s

theorem const_mul (h : AbsLe F B) (a : ℝ) : AbsLe (fun p => a * F p) (|a| * B) := fun s => by
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) (abs_nonneg a)

theorem of_abs_le (h : AbsLe F B) (hG : ∀ p, |G p| ≤ |F p|) : AbsLe G B := fun s =>
  (Finset.sum_le_sum fun p _ => hG p).trans (h s)

theorem of_ennreal (hB : 0 ≤ B) (h : ∑' p, ENNReal.ofReal |F p| ≤ ENNReal.ofReal B) : AbsLe F B :=
  fun s => by
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_sum_of_nonneg fun p _ => abs_nonneg _]
    exact (ENNReal.sum_le_tsum s).trans h

/-- A function which vanishes outside a finite set. -/
theorem of_finite (t : Finset P) {b : ℝ} (hb : 0 ≤ b) (h0 : ∀ p ∉ t, F p = 0)
    (h1 : ∀ p ∈ t, |F p| ≤ b) : AbsLe F (t.card * b) := fun s => by
  classical
  calc ∑ p ∈ s, |F p| ≤ ∑ p ∈ s, if p ∈ t then b else 0 := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases h : p ∈ t
        · simpa [h] using h1 p h
        · simp [h, h0 p h]
    _ = ((s.filter (· ∈ t)).card : ℝ) * b := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact fun p hp => (Finset.mem_filter.1 hp).2

end AbsLe

/-- The difference of a function which is additive in each of its `m` arguments, for two constant
arguments. -/
theorem absLe_hybrid {P E : Type*} [AddGroup E] {m : ℕ} {F : (Fin m → E) → P → ℝ}
    (hF : ∀ f j a b p, F (update f j (a - b)) p = F (update f j a) p - F (update f j b) p)
    (a b : E) {S : ℝ} (hS : ∀ f j, (∀ i, i ≠ j → f i = a ∨ f i = b) →
      AbsLe (F (update f j (a - b))) S) :
    AbsLe (fun p => F (fun _ => a) p - F (fun _ => b) p) (m * S) := by
  set G : ℕ → Fin m → E := fun t i => if (i : ℕ) < t then a else b with hG
  have h1 : ∀ j : Fin m, ∀ p, F (G (j + 1)) p - F (G j) p = F (update (G j) j (a - b)) p := by
    intro j p
    rw [hF]
    congr 2
    · funext i
      by_cases h : i = j
      · subst h; simp [hG]
      · have h2 : ((i : ℕ) < j + 1) ↔ (i : ℕ) < j := by
          have : (i : ℕ) ≠ j := fun h3 => h (Fin.ext h3)
          omega
        simp [hG, update_of_ne h, h2]
    · funext i
      by_cases h : i = j
      · subst h; simp [hG]
      · simp [update_of_ne h]
  have h2 : (fun p => F (fun _ => a) p - F (fun _ => b) p) =
      fun p => ∑ j : Fin m, F (update (G j) j (a - b)) p := by
    funext p
    have h3 := Finset.sum_range_sub (fun t => F (G t) p) m
    have h4 : G m = fun _ => a := by funext i; simp [hG]
    have h5 : G 0 = fun _ => b := by funext i; simp [hG]
    rw [h4, h5] at h3
    rw [← h3, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => h1 j p
  rw [h2]
  have h3 := AbsLe.finset_sum (Finset.univ : Finset (Fin m)) (B := fun _ => S)
    fun j _ => hS (G j) j fun i _ => by
      by_cases h : (i : ℕ) < j
      · exact Or.inl (by simp [hG, h])
      · exact Or.inr (by simp [hG, h])
  simpa using h3

variable {ℓ m m' : ℕ} {P : Type*}

/-- An expression which is linear in the two functionals, the two data and every bond. -/
structure IsMulti (Q : Cfg ℓ m m' → P → ℝ) : Prop where
  ν : ∀ (k : Cfg ℓ m m') a b p, Q { k with ν := a - b } p =
    Q { k with ν := a } p - Q { k with ν := b } p
  h : ∀ (k : Cfg ℓ m m') a b p, Q { k with h := a - b } p =
    Q { k with h := a } p - Q { k with h := b } p
  ν' : ∀ (k : Cfg ℓ m m') a b p, Q { k with ν' := a - b } p =
    Q { k with ν' := a } p - Q { k with ν' := b } p
  h' : ∀ (k : Cfg ℓ m m') a b p, Q { k with h' := a - b } p =
    Q { k with h' := a } p - Q { k with h' := b } p
  β : ∀ (k : Cfg ℓ m m') f j a b p, Q { k with β := update f j (a - b) } p =
    Q { k with β := update f j a } p - Q { k with β := update f j b } p
  β' : ∀ (k : Cfg ℓ m m') f j a b p, Q { k with β' := update f j (a - b) } p =
    Q { k with β' := update f j a } p - Q { k with β' := update f j b } p

/-- The bound `B` for a bond at short distances. -/
def Short (β : Bond ℓ) (B : ℝ) : Prop :=
  ∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → (β x u).osc ≤ B * ‖u‖

/-- The bounds of a configuration. -/
structure CfgLe (k : Cfg ℓ m m') (N O N' O' : ℝ) (B : Fin m → ℝ) (B' : Fin m' → ℝ) : Prop where
  ν : ‖k.ν‖ ≤ N
  h : k.h.osc ≤ O
  ν' : ‖k.ν'‖ ≤ N'
  h' : k.h'.osc ≤ O'
  β : ∀ j, Short (k.β j) (B j)
  β' : ∀ j, Short (k.β' j) (B' j)

/-- The sum of `|Q|` is at most `M` times the product of the bounds of the arguments. -/
def SizeLe (Q : Cfg ℓ m m' → P → ℝ) (M : ℝ) : Prop :=
  ∀ (k : Cfg ℓ m m') (N O N' O' : ℝ) (B : Fin m → ℝ) (B' : Fin m' → ℝ), 0 < N → 0 < O → 0 < N' →
    0 < O' → (∀ j, 0 ≤ B j) → (∀ j, 0 ≤ B' j) → CfgLe k N O N' O' B B' →
    AbsLe (Q k) (M * ((∏ j, B j) * ∏ j, B' j) * (N * O * N' * O'))

theorem prod_weights {n : ℕ} (j : Fin n) (δ b : ℝ) :
    ∏ i : Fin n, (if i = j then δ else 1) * b = δ * b ^ n := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]
  simp

/-- The difference for two configurations with equal bonds in each, if every argument changes by at
most `δ` times its bound. -/
theorem absLe_diff {Q : Cfg ℓ m m' → P → ℝ} (hQ : IsMulti Q) {M : ℝ} (hM : SizeLe Q M)
    {N O N' O' b δ : ℝ} (hN : 0 < N) (hO : 0 < O) (hN' : 0 < N') (hO' : 0 < O') (hb : 0 ≤ b)
    (hδ : 0 < δ) {ν₁ ν₂ ν₁' ν₂' : SourceSpace →L[ℝ] ℝ} {R₁ R₂ : Bond ℓ}
    {h₁ h₂ h₁' h₂' : LocalSpace ℓ}
    (k₁ : CfgLe (m := m) (m' := m') ⟨ν₁, fun _ => R₁, h₁, ν₁', fun _ => R₁, h₁'⟩ N O N' O'
      (fun _ => b) fun _ => b)
    (k₂ : CfgLe (m := m) (m' := m') ⟨ν₂, fun _ => R₂, h₂, ν₂', fun _ => R₂, h₂'⟩ N O N' O'
      (fun _ => b) fun _ => b)
    (dν : ‖ν₂ - ν₁‖ ≤ δ * N) (dh : (h₂ - h₁).osc ≤ δ * O) (dν' : ‖ν₂' - ν₁'‖ ≤ δ * N')
    (dh' : (h₂' - h₁').osc ≤ δ * O') (dR : 0 < m + m' → Short (R₂ - R₁) (δ * b)) :
    AbsLe (fun p => Q ⟨ν₂, fun _ => R₂, h₂, ν₂', fun _ => R₂, h₂'⟩ p -
        Q ⟨ν₁, fun _ => R₁, h₁, ν₁', fun _ => R₁, h₁'⟩ p)
      ((4 + m + m') * (δ * (M * b ^ (m + m') * (N * O * N' * O')))) := by
  have hb' (n : ℕ) (j : Fin n) : 0 ≤ (fun _ => b : Fin n → ℝ) j := hb
  have hbj (n : ℕ) (i j : Fin n) : 0 ≤ (if i = j then δ else 1) * b := by
    split_ifs <;> positivity
  have pc (n : ℕ) : ∏ _j : Fin n, b = b ^ n := by simp
  have s1 := hM ⟨ν₂ - ν₁, fun _ => R₂, h₂, ν₂', fun _ => R₂, h₂'⟩ (δ * N) O N' O' _ _
    (by positivity) hO hN' hO' (hb' m) (hb' m') ⟨dν, k₂.h, k₂.ν', k₂.h', k₂.β, k₂.β'⟩
  have s2 := hM ⟨ν₁, fun _ => R₂, h₂ - h₁, ν₂', fun _ => R₂, h₂'⟩ N (δ * O) N' O' _ _
    hN (by positivity) hN' hO' (hb' m) (hb' m') ⟨k₁.ν, dh, k₂.ν', k₂.h', k₂.β, k₂.β'⟩
  have s3 := hM ⟨ν₁, fun _ => R₂, h₁, ν₂' - ν₁', fun _ => R₂, h₂'⟩ N O (δ * N') O' _ _
    hN hO (by positivity) hO' (hb' m) (hb' m') ⟨k₁.ν, k₁.h, dν', k₂.h', k₂.β, k₂.β'⟩
  have s4 := hM ⟨ν₁, fun _ => R₂, h₁, ν₁', fun _ => R₂, h₂' - h₁'⟩ N O N' (δ * O') _ _
    hN hO hN' (by positivity) (hb' m) (hb' m') ⟨k₁.ν, k₁.h, k₁.ν', dh', k₂.β, k₂.β'⟩
  have shortβ (n : ℕ) (hn : 0 < m + m') (k₁β : 0 < n → Short R₁ b) (k₂β : 0 < n → Short R₂ b)
      (f : Fin n → Bond ℓ) (j : Fin n) (hf : ∀ i, i ≠ j → f i = R₂ ∨ f i = R₁) (i : Fin n) :
      Short (update f j (R₂ - R₁) i) ((if i = j then δ else 1) * b) := by
    by_cases h : i = j
    · subst h
      simpa using dR hn
    · simp only [update_of_ne h, h, ite_false, one_mul]
      rcases hf i h with h | h
      · rw [h]; exact k₂β i.pos
      · rw [h]; exact k₁β i.pos
  have s5 := absLe_hybrid (m := m)
    (F := fun f p => Q ⟨ν₁, f, h₁, ν₁', fun _ => R₂, h₁'⟩ p)
    (fun f j a b p => hQ.β ⟨ν₁, f, h₁, ν₁', fun _ => R₂, h₁'⟩ f j a b p) R₂ R₁
    (S := δ * (M * b ^ (m + m') * (N * O * N' * O'))) fun f j hf => by
      have h := hM ⟨ν₁, update f j (R₂ - R₁), h₁, ν₁', fun _ => R₂, h₁'⟩ N O N' O'
        (fun i => (if i = j then δ else 1) * b) _ hN hO hN' hO' (fun i => hbj m i j) (hb' m')
        ⟨k₁.ν, k₁.h, k₁.ν', k₁.h', shortβ m (by have := j.pos; omega) (fun h => k₁.β ⟨0, h⟩)
          (fun h => k₂.β ⟨0, h⟩) f j hf, k₂.β'⟩
      refine h.mono (le_of_eq ?_)
      rw [prod_weights, pc, pow_add]
      ring
  have s6 := absLe_hybrid (m := m')
    (F := fun f p => Q ⟨ν₁, fun _ => R₁, h₁, ν₁', f, h₁'⟩ p)
    (fun f j a b p => hQ.β' ⟨ν₁, fun _ => R₁, h₁, ν₁', f, h₁'⟩ f j a b p) R₂ R₁
    (S := δ * (M * b ^ (m + m') * (N * O * N' * O'))) fun f j hf => by
      have h := hM ⟨ν₁, fun _ => R₁, h₁, ν₁', update f j (R₂ - R₁), h₁'⟩ N O N' O'
        _ (fun i => (if i = j then δ else 1) * b) hN hO hN' hO' (hb' m) (fun i => hbj m' i j)
        ⟨k₁.ν, k₁.h, k₁.ν', k₁.h', k₁.β, shortβ m' (by have := j.pos; omega)
          (fun h => k₁.β' ⟨0, h⟩) (fun h => k₂.β' ⟨0, h⟩) f j hf⟩
      refine h.mono (le_of_eq ?_)
      rw [prod_weights, pc, pow_add]
      ring
  refine ((((((s1.add s2).add s3).add s4).add s5).add s6).of_abs_le fun p => le_of_eq ?_).mono
    (le_of_eq ?_)
  · congr 1
    rw [hQ.ν ⟨ν₁, fun _ => R₂, h₂, ν₂', fun _ => R₂, h₂'⟩ ν₂ ν₁ p,
      hQ.h ⟨ν₁, fun _ => R₂, h₂, ν₂', fun _ => R₂, h₂'⟩ h₂ h₁ p,
      hQ.ν' ⟨ν₁, fun _ => R₂, h₁, ν₂', fun _ => R₂, h₂'⟩ ν₂' ν₁' p,
      hQ.h' ⟨ν₁, fun _ => R₂, h₁, ν₁', fun _ => R₂, h₂'⟩ h₂' h₁' p]
    ring
  · simp only [pc, pow_add]
    ring

end PlanarDrift.FlowCoup
