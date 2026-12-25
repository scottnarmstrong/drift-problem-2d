module

public import PlanarDrift.Statements.Residual.LocallyGood
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Residual.Tests.Completion

/-! `Residual.HaloNorm` (`u.CU.halonorm`, §11.2). In each closed square of the partition the
bounds hold by continuity. Two points at distance at most `s` are joined by a path parallel to the
axes; each of its two segments meets at most one line of the partition. For points at a larger
distance the increment is at most twice the supremum. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace ResidualTests

/-- From bounds at the points to the Hölder norm. -/
theorem holderNorm_le_of_bounds {E : Type*} [NormedAddCommGroup E] {α A B l : ℝ} (hα : 0 < α)
    (hl : 0 < l) (hB : 0 ≤ B) {z : Plane} {f : Plane → E} (h1 : ∀ x ∈ openSquare z l, ‖f x‖ ≤ A)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖f x - f y‖ ≤ B * ‖x - y‖ ^ α) :
    holderNorm α z l f ≤ ENNReal.ofReal (A + l ^ α * B) := by
  have hz : z ∈ openSquare z l := fun i => by simpa using hl
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 z hz)
  rw [ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul (by positivity)]
  unfold holderNorm
  gcongr
  · exact iSup₂_le fun x hx => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le,
      ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (h2 x hx y hy)

/-- The closed square with centre `c` and side `s`. -/
def closedSquare (c : Plane) (s : ℝ) : Set Plane := {p | ∀ i, |p i - c i| ≤ s / 2}

/-- Points of the open square which tend to a point of the closed square. -/
private noncomputable def approach (c p : Plane) (n : ℕ) : Plane :=
  p + (1 / ((n : ℝ) + 1)) • (c - p)

private theorem approach_mem {c p : Plane} {s : ℝ} (hs : 0 < s) (hp : p ∈ closedSquare c s)
    (n : ℕ) : approach c p n ∈ openSquare c s := by
  intro i
  have h1 : approach c p n i - c i = (1 - 1 / ((n : ℝ) + 1)) * (p i - c i) := by
    simp [approach]; ring
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h1, abs_mul, abs_of_nonneg (by linarith)]
  calc _ ≤ (1 - 1 / ((n : ℝ) + 1)) * (s / 2) := by gcongr; exact hp i
    _ < _ := by nlinarith

private theorem tendsto_approach (c p : Plane) : Tendsto (approach c p) atTop (𝓝 p) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (c - p)
  have h2 := h.const_add p
  rw [zero_smul, add_zero] at h2
  exact h2

private theorem norm_approach_sub (c p q : Plane) (n : ℕ) :
    ‖approach c p n - approach c q n‖ ≤ ‖p - q‖ := by
  have h1 : approach c p n - approach c q n = (1 - 1 / ((n : ℝ) + 1)) • (p - q) := by
    simp only [approach]; module
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- The bounds of a Hölder norm on the closed square, at points where `e` is continuous. -/
theorem closed_bounds {α s m : ℝ} (hα : 0 < α) (hs : 0 < s) (hm : 0 ≤ m) {c : Plane}
    {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : holderNorm α c s f ≤ ENNReal.ofReal m) {p : Plane} (hpU : p ∈ U)
    (hp : p ∈ closedSquare c s) :
    ‖f p‖ ≤ m ∧ ∀ q ∈ U, q ∈ closedSquare c s → ‖f p - f q‖ ≤ m * (‖p - q‖ / s) ^ α := by
  obtain ⟨h1, h2⟩ := Norms.holderNorm_bounds hs hm h
  have key : ∀ q ∈ U, Tendsto (fun n => f (approach c q n)) atTop (𝓝 (f q)) := fun q hq =>
    (hf.continuousAt (hU.mem_nhds hq)).tendsto.comp (tendsto_approach c q)
  refine ⟨le_of_tendsto (key p hpU).norm (.of_forall fun n => h1 _ (approach_mem hs hp n)),
    fun q hqU hq => le_of_tendsto ((key p hpU).sub (key q hqU)).norm (.of_forall fun n =>
      (h2 _ (approach_mem hs hp n) _ (approach_mem hs hq n)).trans ?_)⟩
  gcongr
  exact norm_approach_sub c p q n

/-- The cell of a number of the open interval of length `N s` around `a`. -/
private theorem exists_index {N : ℕ} {s a t : ℝ} (hs : 0 < s) (ht : |t - a| < N * s / 2) :
    ∃ k : Fin N, (k : ℝ) * s ≤ t - (a - N * s / 2) ∧ t - (a - N * s / 2) < (k + 1) * s := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h3 : 0 ≤ (t - (a - N * s / 2)) / s := div_nonneg (by linarith) hs.le
  have h4 : (t - (a - N * s / 2)) / s < N := by rw [div_lt_iff₀ hs]; linarith
  refine ⟨⟨⌊(t - (a - N * s / 2)) / s⌋₊, (Nat.floor_lt h3).2 h4⟩, ?_, ?_⟩
  · rw [← le_div_iff₀ hs]; exact Nat.floor_le h3
  · rw [← div_lt_iff₀ hs]; exact Nat.lt_floor_add_one _

/-- Two numbers at distance at most `s` are in one closed interval of the partition, or in two with
a common endpoint between them. -/
private theorem exists_middle {N : ℕ} {s a t t' : ℝ} (hs : 0 < s) (ht : |t - a| < N * s / 2)
    (ht' : |t' - a| < N * s / 2) (h : |t - t'| ≤ s) : ∃ (k k' : Fin N) (m : ℝ),
      |t - (a - N * s / 2 + s * (k + 1 / 2))| ≤ s / 2 ∧
      |m - (a - N * s / 2 + s * (k + 1 / 2))| ≤ s / 2 ∧
      |m - (a - N * s / 2 + s * (k' + 1 / 2))| ≤ s / 2 ∧
      |t' - (a - N * s / 2 + s * (k' + 1 / 2))| ≤ s / 2 ∧
      |m - a| < N * s / 2 ∧ |t - m| ≤ |t - t'| ∧ |m - t'| ≤ |t - t'| := by
  wlog hle : t ≤ t' generalizing t t'
  · obtain ⟨k, k', m, h1, h2, h3, h4, h5, h6, h7⟩ :=
      this ht' ht (by rwa [abs_sub_comm]) (le_of_not_ge hle)
    rw [abs_sub_comm t' t] at h6 h7
    exact ⟨k', k, m, h4, h3, h2, h1, h5, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩
  obtain ⟨k, hk1, hk2⟩ := exists_index hs ht
  obtain ⟨k', hk1', hk2'⟩ := exists_index hs ht'
  obtain ⟨b1, b2⟩ := abs_lt.1 ht
  obtain ⟨b1', b2'⟩ := abs_lt.1 ht'
  have h' : t' - t ≤ s := by rw [abs_sub_comm] at h; exact (le_abs_self _).trans h
  have hc1 : (k : ℕ) ≤ k' := by
    by_contra hc
    have h1 : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast not_le.1 hc
    nlinarith
  have hc2 : (k' : ℕ) ≤ k + 1 := by
    by_contra hc
    have h1 : ((k : ℕ) : ℝ) + 2 ≤ (k' : ℕ) := by exact_mod_cast not_le.1 hc
    nlinarith
  rcases Nat.eq_or_lt_of_le hc1 with he | hlt
  · have he' : ((k' : ℕ) : ℝ) = (k : ℕ) := by exact_mod_cast he.symm
    rw [he'] at hk1' hk2'
    refine ⟨k, k', t, ?_, ?_, ?_, ?_, ht, by simp, le_rfl⟩ <;> (try rw [he']) <;>
      rw [abs_le] <;> constructor <;> linarith
  · have he' : ((k' : ℕ) : ℝ) = (k : ℕ) + 1 := by exact_mod_cast le_antisymm hc2 hlt
    rw [he'] at hk1' hk2'
    have e : |t - t'| = t' - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    refine ⟨k, k', a - N * s / 2 + s * (k + 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try rw [he']) <;> (try rw [e]) <;> (first | rw [abs_le] | rw [abs_lt]) <;>
      constructor <;> linarith

end ResidualTests

open ResidualTests

theorem Residual.HaloNorm.proof : Residual.HaloNorm.Stmt := by
  refine ⟨5, by norm_num, fun N s x e hN hs he => ?_⟩
  set M := ⨆ K : Fin 2 → Fin N,
    holderNorm (99 / 100) (subCentre x (N * s) N K) s fun y => s • e y with hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases eq_or_ne M ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simp; positivity)]; exact le_top
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ M = ENNReal.ofReal m :=
    ⟨M.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hL : 0 < N * s := by positivity
  have hU := isOpen_halo N s x
  have hK : ∀ K : Fin 2 → Fin N, holderNorm (99 / 100) (subCentre x (N * s) N K) s
      (fun y => s • e y) ≤ ENNReal.ofReal m := fun K => hm ▸ le_iSup (fun K : Fin 2 → Fin N =>
    holderNorm (99 / 100) (subCentre x (N * s) N K) s fun y => s • e y) K
  have hc := fun (K : Fin 2 → Fin N) {p : Plane} (hp : p ∈ halo N s x) =>
    closed_bounds (α := 99 / 100) (by norm_num) hs hm0 hU (he.const_smul s) (hK K) hp
  have hsub : ∀ (K : Fin 2 → Fin N) (p : Plane), (∀ i, |p i - (x i - N * s / 2 +
      s * (K i + 1 / 2))| ≤ s / 2) → p ∈ closedSquare (subCentre x (N * s) N K) s := by
    intro K p h i
    have : N * s / N = s := by field_simp
    simpa [subCentre, this] using h i
  -- the supremum
  have hsup : ∀ p ∈ halo N s x, ‖s • e p‖ ≤ m := by
    intro p hp
    choose k hk1 hk2 using fun i => exists_index (N := N) hs (hp i)
    refine (hc k hp (hsub _ _ fun i => ?_)).1
    have h1 := hk1 i
    have h2 := hk2 i
    rw [abs_le]; constructor <;> linarith
  -- the increments
  have hinc : ∀ p ∈ halo N s x, ∀ q ∈ halo N s x,
      ‖s • e p - s • e q‖ ≤ 4 * m * (‖p - q‖ / s) ^ (99 / 100 : ℝ) := by
    intro p hp q hq
    rcases le_or_gt ‖p - q‖ s with hd | hd
    · have hcoord : ∀ i, |p i - q i| ≤ ‖p - q‖ := fun i => by
        simpa using PiLp.norm_apply_le (p - q) i
      obtain ⟨k0, k0', m0, a1, a2, a3, a4, a5, a6, a7⟩ :=
        exists_middle hs (hp 0) (hq 0) ((hcoord 0).trans hd)
      obtain ⟨k1, k1', m1, b1, b2, b3, b4, b5, b6, b7⟩ :=
        exists_middle hs (hp 1) (hq 1) ((hcoord 1).trans hd)
      have step : ∀ (K : Fin 2 → Fin N) (u v : Plane), u ∈ halo N s x → v ∈ halo N s x →
          (∀ i, |u i - (x i - N * s / 2 + s * (K i + 1 / 2))| ≤ s / 2) →
          (∀ i, |v i - (x i - N * s / 2 + s * (K i + 1 / 2))| ≤ s / 2) → ‖u - v‖ ≤ ‖p - q‖ →
          ‖s • e u - s • e v‖ ≤ m * (‖p - q‖ / s) ^ (99 / 100 : ℝ) := by
        intro K u v hu hv h1 h2 h3
        refine ((hc K hu (hsub _ _ h1)).2 v hv (hsub _ _ h2)).trans ?_
        gcongr
      have mem : ∀ a b : ℝ, |a - x 0| < N * s / 2 → |b - x 1| < N * s / 2 →
          !₂[a, b] ∈ halo N s x := by
        intro a b h1 h2 i
        fin_cases i
        · exact h1
        · exact h2
      have near : ∀ (K : Fin 2 → Fin N) (a b : ℝ),
          |a - (x 0 - N * s / 2 + s * (K 0 + 1 / 2))| ≤ s / 2 →
          |b - (x 1 - N * s / 2 + s * (K 1 + 1 / 2))| ≤ s / 2 →
          ∀ i, |!₂[a, b] i - (x i - N * s / 2 + s * (K i + 1 / 2))| ≤ s / 2 := by
        intro K a b h1 h2 i
        fin_cases i
        · exact h1
        · exact h2
      have n0 : ∀ a a' b : ℝ, ‖(!₂[a, b] : Plane) - !₂[a', b]‖ = |a - a'| := by
        intro a a' b
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
      have n1 : ∀ a b b' : ℝ, ‖(!₂[a, b] : Plane) - !₂[a, b']‖ = |b - b'| := by
        intro a b b'
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
      have ep : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> rfl
      have eq : q = !₂[q 0, q 1] := by ext i; fin_cases i <;> rfl
      have s1 := step ![k0, k1] !₂[p 0, p 1] !₂[m0, p 1] (mem _ _ (hp 0) (hp 1))
        (mem _ _ a5 (hp 1)) (near _ _ _ a1 b1) (near _ _ _ a2 b1)
        (by rw [n0]; exact a6.trans (hcoord 0))
      have s2 := step ![k0', k1] !₂[m0, p 1] !₂[q 0, p 1] (mem _ _ a5 (hp 1))
        (mem _ _ (hq 0) (hp 1)) (near _ _ _ a3 b1) (near _ _ _ a4 b1)
        (by rw [n0]; exact a7.trans (hcoord 0))
      have s3 := step ![k0', k1] !₂[q 0, p 1] !₂[q 0, m1] (mem _ _ (hq 0) (hp 1))
        (mem _ _ (hq 0) b5) (near _ _ _ a4 b1) (near _ _ _ a4 b2)
        (by rw [n1]; exact b6.trans (hcoord 1))
      have s4 := step ![k0', k1'] !₂[q 0, m1] !₂[q 0, q 1] (mem _ _ (hq 0) b5)
        (mem _ _ (hq 0) (hq 1)) (near _ _ _ a4 b3) (near _ _ _ a4 b4)
        (by rw [n1]; exact b7.trans (hcoord 1))
      rw [← ep] at s1
      rw [← eq] at s4
      have t1 := norm_sub_le_norm_sub_add_norm_sub (s • e p) (s • e !₂[m0, p 1]) (s • e q)
      have t2 := norm_sub_le_norm_sub_add_norm_sub (s • e !₂[m0, p 1]) (s • e !₂[q 0, p 1])
        (s • e q)
      have t3 := norm_sub_le_norm_sub_add_norm_sub (s • e !₂[q 0, p 1]) (s • e !₂[q 0, m1])
        (s • e q)
      linarith
    · have h1 : 1 ≤ (‖p - q‖ / s) ^ (99 / 100 : ℝ) :=
        Real.one_le_rpow ((one_le_div hs).2 hd.le) (by norm_num)
      have h2 := norm_sub_le (s • e p) (s • e q)
      have h3 := hsup p hp
      have h4 := hsup q hq
      nlinarith
  have hsn : ∀ v : Plane, ‖s • v‖ = s * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
  have main := holderNorm_le_of_bounds (α := 99 / 100) (A := m / s)
    (B := 4 * m / s / s ^ (99 / 100 : ℝ)) (z := x) (l := N * s) (f := e) (by norm_num) hL
    (by positivity)
    (fun p hp => by have := hsup p hp; rw [hsn] at this; rw [le_div_iff₀ hs]; linarith)
    fun p hp q hq => by
      have := hinc p hp q hq
      rw [← smul_sub, hsn, Real.div_rpow (norm_nonneg _) hs.le] at this
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h0 : 0 < s ^ (99 / 100 : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ h0] at this
      linarith
  rw [hm, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right main _).trans ?_
  rw [← ENNReal.ofReal_mul hL.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (N * s) ^ (99 / 100 : ℝ) = (N : ℝ) ^ (99 / 100 : ℝ) * s ^ (99 / 100 : ℝ) :=
    Real.mul_rpow hN0.le hs.le
  have h2 : (N : ℝ) ^ (99 / 100 : ℝ) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (99 / 100 : ℝ) ≤ 1)
  have h0 : 0 < s ^ (99 / 100 : ℝ) := by positivity
  have e1 : N * s * (m / s + (N * s) ^ (99 / 100 : ℝ) * (4 * m / s / s ^ (99 / 100 : ℝ))) =
      N * m * (1 + 4 * (N : ℝ) ^ (99 / 100 : ℝ)) := by
    rw [h1]; field_simp
  rw [e1]
  calc _ ≤ N * m * (N + 4 * N) := by gcongr
    _ = _ := by ring

end PlanarDrift
