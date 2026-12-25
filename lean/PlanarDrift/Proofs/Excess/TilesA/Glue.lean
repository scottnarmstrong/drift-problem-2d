module

public import PlanarDrift.Proofs.Bg.FracNorms.Divergence

/-! Increments of a continuous field in `3□` from its increments in the nine squares of side `r`,
§12.5: "if `y` and `z` belong to different squares, we divide the segment between them at the
boundaries". The lines are crossed one after the other, so the constant is `2⁴ = 16`. -/

public section

open Filter Topology Set

namespace PlanarDrift.TilesA

variable {e : Plane → Plane} {w : ℝ → ℝ}

/-- The increments of `e` in `S` are at most `A w(|y-z|)`. -/
@[expose] def IncrLE (e : Plane → Plane) (w : ℝ → ℝ) (A : ℝ) (S : Set Plane) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, ‖e y - e z‖ ≤ A * w ‖y - z‖

/-- The points of `S` whose coordinate `i` is at most, or at least, `c`. -/
lemma IncrLE.glue {A c : ℝ} {S : Set Plane} (i : Fin 2) (hw : Monotone w) (hw0 : ∀ t, 0 ≤ w t)
    (hA : 0 ≤ A) (hS : Convex ℝ S) (h1 : IncrLE e w A (S ∩ {y | y i ≤ c}))
    (h2 : IncrLE e w A (S ∩ {y | c ≤ y i})) : IncrLE e w (2 * A) S := by
  have main : ∀ y ∈ S, ∀ z ∈ S, y i ≤ c → c ≤ z i → ‖e y - e z‖ ≤ 2 * A * w ‖y - z‖ := by
    intro y hy z hz hyc hzc
    rcases hzc.eq_or_lt with h | h
    · have := h1 y ⟨hy, hyc⟩ z ⟨hz, h.ge⟩
      nlinarith [mul_nonneg hA (hw0 ‖y - z‖)]
    have hd : 0 < z i - y i := by linarith
    set t : ℝ := (c - y i) / (z i - y i) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    set p : Plane := y + t • (z - y) with hp
    have hpS : p ∈ S := hS.add_smul_sub_mem hy hz ⟨ht0, ht1⟩
    have hpi : p i = c := by
      simp only [hp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ht]
      field_simp
      ring
    have e1 : ‖y - p‖ ≤ ‖y - z‖ := by
      rw [hp, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have e2 : ‖p - z‖ ≤ ‖y - z‖ := by
      have : p - z = (1 - t) • (y - z) := by rw [hp]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have k1 := (h1 y ⟨hy, hyc⟩ p ⟨hpS, hpi.le⟩).trans (mul_le_mul_of_nonneg_left (hw e1) hA)
    have k2 := (h2 p ⟨hpS, hpi.ge⟩ z ⟨hz, h.le⟩).trans (mul_le_mul_of_nonneg_left (hw e2) hA)
    calc ‖e y - e z‖ ≤ ‖e y - e p‖ + ‖e p - e z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  intro y hy z hz
  have h0 := mul_nonneg hA (hw0 ‖y - z‖)
  rcases le_total (y i) c with hyc | hyc <;> rcases le_total (z i) c with hzc | hzc
  · linarith [h1 y ⟨hy, hyc⟩ z ⟨hz, hzc⟩]
  · exact main y hy z hz hyc hzc
  · rw [norm_sub_rev, norm_sub_rev y]
    exact main z hz y hy hzc hyc
  · linarith [h2 y ⟨hy, hyc⟩ z ⟨hz, hzc⟩]

lemma IncrLE.mono {A : ℝ} {S T : Set Plane} (h : IncrLE e w A T) (hST : S ⊆ T) :
    IncrLE e w A S := fun y hy z hz => h y (hST hy) z (hST hz)

/-- By continuity the bound holds in the closed square. -/
lemma IncrLE.closed {A : ℝ} {S : Set Plane} (h : IncrLE e w A S) (he : Continuous e)
    (hw : Continuous w) : IncrLE e w A (closure S) := by
  have hcl : IsClosed {p : Plane × Plane | ‖e p.1 - e p.2‖ ≤ A * w ‖p.1 - p.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : S ×ˢ S ⊆ {p : Plane × Plane | ‖e p.1 - e p.2‖ ≤ A * w ‖p.1 - p.2‖} :=
    fun q hq => h q.1 hq.1 q.2 hq.2
  have key := closure_minimal hsub hcl
  intro y hy z hz
  exact key (a := (y, z)) (by rw [closure_prod_eq]; exact ⟨hy, hz⟩)

lemma convex_strip (i : Fin 2) (m a : ℝ) : Convex ℝ {y : Plane | |y i - m| ≤ a} := by
  intro y hy z hz s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  have e : (s • y + (1 - s) • z) i - m = s * (y i - m) + (1 - s) * (z i - m) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [mem_ofPred_eq, e]
  calc _ ≤ |s * (y i - m)| + |(1 - s) * (z i - m)| := abs_add_le _ _
    _ = s * |y i - m| + (1 - s) * |z i - m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * a + (1 - s) * a := by gcongr; exacts [hy, hz]
    _ = a := by ring

variable {x : Plane} {r : ℝ}

/-- The three intervals of one coordinate. -/
private def seg (a r : ℝ) (k : Fin 3) : Set ℝ := {t | |t - (a + ((k : ℕ) - 1) * r)| ≤ r / 2}

private lemma glue_line {A a : ℝ} (i : Fin 2) (hw : Monotone w)
    (hw0 : ∀ t, 0 ≤ w t) (hA : 0 ≤ A) {T : Set Plane} (hT : Convex ℝ T)
    (h : ∀ k, IncrLE e w A (T ∩ {y | y i ∈ seg a r k})) :
    IncrLE e w (4 * A) (T ∩ {y | |y i - a| ≤ 3 * r / 2}) := by
  have hc := convex_strip i a (3 * r / 2)
  have hle : Convex ℝ {y : Plane | y i ≤ a + r / 2} := by
    intro y hy z hz s t hs ht hst
    have h1 : y i ≤ a + r / 2 := hy
    have h2 : z i ≤ a + r / 2 := hz
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc s * y i + t * z i ≤ s * (a + r / 2) + t * (a + r / 2) := by gcongr
      _ = _ := by rw [← add_mul, hst, one_mul]
  have e4 : 4 * A = 2 * (2 * A) := by ring
  rw [e4]
  refine IncrLE.glue (c := a + r / 2) i hw hw0 (by positivity) (hT.inter hc) ?_ ?_
  · refine IncrLE.glue (c := a - r / 2) i hw hw0 hA ((hT.inter hc).inter hle) ?_ ?_
    · refine (h 0).mono fun y hy => ⟨hy.1.1.1, ?_⟩
      have h1 := abs_le.1 (show |y i - a| ≤ 3 * r / 2 from hy.1.1.2)
      have h2 : y i ≤ a - r / 2 := hy.2
      simp only [mem_ofPred_eq, seg, abs_le]
      norm_num
      constructor <;> linarith [h1.1]
    · refine (h 1).mono fun y hy => ⟨hy.1.1.1, ?_⟩
      have h1 : y i ≤ a + r / 2 := hy.1.2
      have h2 : a - r / 2 ≤ y i := hy.2
      simp only [mem_ofPred_eq, seg, abs_le]
      norm_num
      constructor <;> linarith
  · intro y hy z hz
    have hh := (h 2).mono (S := (T ∩ {y | |y i - a| ≤ 3 * r / 2}) ∩ {y | a + r / 2 ≤ y i})
      fun y hy => ⟨hy.1.1, by
        have h1 := abs_le.1 (show |y i - a| ≤ 3 * r / 2 from hy.1.2)
        have h2 : a + r / 2 ≤ y i := hy.2
        simp only [mem_ofPred_eq, seg, abs_le]
        norm_num
        constructor <;> linarith [h1.2]⟩
    have := hh y hy z hz
    nlinarith [mul_nonneg hA (hw0 ‖y - z‖)]

/-- The nine squares of side `r` of the square `3□`. -/
theorem incr_of_nine {A : ℝ} (hr : 0 < r) (hw : Monotone w) (hwc : Continuous w)
    (hw0 : ∀ t, 0 ≤ w t) (hA : 0 ≤ A) (he : Continuous e)
    (h : ∀ K : Fin 2 → Fin 3, IncrLE e w A (openSquare (subCentre x (3 * r) 3 K) r)) :
    IncrLE e w (16 * A) (openSquare x (3 * r)) := by
  have hcl : ∀ k l : Fin 3, IncrLE e w A
      (({y : Plane | y 1 ∈ seg (x 1) r l}) ∩ {y | y 0 ∈ seg (x 0) r k}) := fun k l => by
    refine ((h ![k, l]).closed he hwc).mono fun y hy =>
      FracNorms.mem_closure_openSquare hr fun i => ?_
    have e1 : ∀ i, subCentre x (3 * r) 3 ![k, l] i =
        x i + (((![k, l] i : Fin 3) : ℕ) - 1 : ℝ) * r := fun i => by
      simp only [subCentre]; push_cast; ring
    rw [e1]
    fin_cases i
    · exact hy.2
    · exact hy.1
  have h1 := fun l => glue_line 0 hw hw0 hA (convex_strip 1 _ (r / 2) :
    Convex ℝ {y : Plane | y 1 ∈ seg (x 1) r l}) fun k => hcl k l
  have h2 := glue_line 1 hw hw0 (by positivity : 0 ≤ 4 * A) (convex_strip 0 _ _)
    fun l => (h1 l).mono fun y hy => ⟨hy.2, hy.1⟩
  rw [show 16 * A = 4 * (4 * A) by ring]
  exact h2.mono fun y hy => ⟨(hy 0).le, (hy 1).le⟩

end PlanarDrift.TilesA
