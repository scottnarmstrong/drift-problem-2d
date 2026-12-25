module

public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Poincaré's inequality in the shell between two squares, for the hole filling in the proof of
`Bg.InteriorHolder` (§6.4). Sixteen squares cover the shell, and neighbours have a square in
common. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Hoelder

/-- The centres of the squares of the ring, in units of half a side. -/
private def ringX : Fin 16 → ℤ := ![2, 2, 2, 2, 1, 0, -1, -2, -2, -2, -2, -2, -1, 0, 1, 2]

private def ringY : Fin 16 → ℤ := ![-1, 0, 1, 2, 2, 2, 2, 2, 1, 0, -1, -2, -2, -2, -2, -2]

private theorem ring_range :
    ∀ k, (|ringX k| ≤ 2 ∧ |ringY k| ≤ 2) ∧ (|ringX k| = 2 ∨ |ringY k| = 2) := by
  decide

private theorem ring_step : ∀ k : Fin 15, |ringX k.succ - ringX k.castSucc| ≤ 1 ∧
    |ringY k.succ - ringY k.castSucc| ≤ 1 := by
  decide

private theorem ring_all : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    (|a| = 2 ∨ |b| = 2) → ∃ k, ringX k = a ∧ ringY k = b := by
  decide

private noncomputable def ringCentre (y : Plane) (s : ℝ) (k : Fin 16) : Plane :=
  y + (s / 2) • WithLp.toLp 2 ![(ringX k : ℝ), (ringY k : ℝ)]

private theorem ringCentre_zero (y : Plane) (s : ℝ) (k : Fin 16) :
    ringCentre y s k 0 - y 0 = s / 2 * ringX k := by simp [ringCentre]

private theorem ringCentre_one (y : Plane) (s : ℝ) (k : Fin 16) :
    ringCentre y s k 1 - y 1 = s / 2 * ringY k := by simp [ringCentre]

/-- The squares of the ring lie in the shell. -/
private theorem ring_subset (y : Plane) {s : ℝ} (hs : 0 < s) (k : Fin 16) :
    openSquare (ringCentre y s k) s ⊆ openSquare y (3 * s) \ openSquare y s := by
  have h0 := ringCentre_zero y s k
  have h1 := ringCentre_one y s k
  obtain ⟨⟨a, b⟩, c⟩ := ring_range k
  have a' : |(ringX k : ℝ)| ≤ 2 := by exact_mod_cast a
  have b' : |(ringY k : ℝ)| ≤ 2 := by exact_mod_cast b
  refine subset_sdiff.2 ⟨openSquare_subset ?_, ?_⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [h0, abs_mul, abs_of_pos (half_pos hs)]; nlinarith
    · rw [h1, abs_mul, abs_of_pos (half_pos hs)]; nlinarith
  · rw [Set.disjoint_left]
    intro x hx hx'
    rcases c with c | c
    · have c' : |(ringX k : ℝ)| = 2 := by exact_mod_cast c
      have e : |ringCentre y s k 0 - y 0| = s := by
        rw [h0, abs_mul, abs_of_pos (half_pos hs), c']; ring
      have := abs_sub_le (ringCentre y s k 0) (x 0) (y 0)
      have := hx 0
      rw [abs_sub_comm] at this
      linarith [hx' 0]
    · have c' : |(ringY k : ℝ)| = 2 := by exact_mod_cast c
      have e : |ringCentre y s k 1 - y 1| = s := by
        rw [h1, abs_mul, abs_of_pos (half_pos hs), c']; ring
      have := abs_sub_le (ringCentre y s k 1) (x 1) (y 1)
      have := hx 1
      rw [abs_sub_comm] at this
      linarith [hx' 1]

private theorem exists_near {t : ℝ} (ht : |t| < 7 / 5) :
    ∃ a ∈ Finset.Icc (-2 : ℤ) 2, |t - a / 2| < 1 / 2 ∧ (3 / 5 ≤ |t| → |a| = 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rcases le_or_gt (3 / 5) |t| with h | h
  · rcases le_abs.1 h with h | h
    · refine ⟨2, by simp, ?_, fun _ => by simp⟩
      rw [abs_lt]; constructor <;> push_cast <;> linarith
    · refine ⟨-2, by simp, ?_, fun _ => by simp⟩
      rw [abs_lt]; constructor <;> push_cast <;> linarith
  · obtain ⟨h3, h4⟩ := abs_lt.1 h
    rcases le_or_gt t (-(1 / 4)) with h5 | h5
    · refine ⟨-1, by simp, ?_, fun h' => absurd h (not_lt.2 h')⟩
      rw [abs_lt]; constructor <;> push_cast <;> linarith
    rcases le_or_gt t (1 / 4) with h6 | h6
    · refine ⟨0, by simp, ?_, fun h' => absurd h (not_lt.2 h')⟩
      rw [abs_lt]; constructor <;> push_cast <;> linarith
    · refine ⟨1, by simp, ?_, fun h' => absurd h (not_lt.2 h')⟩
      rw [abs_lt]; constructor <;> push_cast <;> linarith

/-- They cover a smaller shell. -/
private theorem ring_cover (y : Plane) {s : ℝ} (hs : 0 < s) {x : Plane}
    (hx : x ∈ openSquare y (14 / 5 * s) \ openSquare y (6 / 5 * s)) :
    ∃ k, x ∈ openSquare (ringCentre y s k) s := by
  obtain ⟨hx1, hx2⟩ := hx
  have hd (i : Fin 2) : |(x i - y i) / s| = |x i - y i| / s := by rw [abs_div, abs_of_pos hs]
  have h (i : Fin 2) : |(x i - y i) / s| < 7 / 5 := by
    rw [hd, div_lt_iff₀ hs]; linarith [hx1 i]
  obtain ⟨a, ha, ha1, ha2⟩ := exists_near (h 0)
  obtain ⟨b, hb, hb1, hb2⟩ := exists_near (h 1)
  have hor : |a| = 2 ∨ |b| = 2 := by
    simp only [openSquare, Set.mem_ofPred_eq, not_forall, not_lt] at hx2
    obtain ⟨i, hi⟩ := hx2
    have hi' : 3 / 5 ≤ |(x i - y i) / s| := by rw [hd, le_div_iff₀ hs]; linarith
    fin_cases i
    · exact Or.inl (ha2 hi')
    · exact Or.inr (hb2 hi')
  obtain ⟨k, hk1, hk2⟩ := ring_all a ha b hb hor
  have key {t c d : ℝ} (e : c = s / 2 * d) (hh : |t / s - d / 2| < 1 / 2) : |t - c| < s / 2 := by
    have : t - c = s * (t / s - d / 2) := by rw [e]; field_simp
    rw [this, abs_mul, abs_of_pos hs]
    nlinarith
  refine ⟨k, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := key (ringCentre_zero y s k) (by rw [hk1]; exact ha1)
    rwa [sub_sub_sub_cancel_right] at this
  · have := key (ringCentre_one y s k) (by rw [hk2]; exact hb1)
    rwa [sub_sub_sub_cancel_right] at this

/-- Poincaré's inequality in the shell. -/
theorem exists_ring_poincare : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (s : ℝ) (u : Plane → ℝ)
    (p : Plane → Plane), 0 < s → IsH1 (openSquare y (3 * s)) u p → ∃ c : ℝ,
    ∫ x in openSquare y (14 / 5 * s) \ openSquare y (6 / 5 * s), (u x - c) ^ 2 ≤
      C * s ^ 2 * ∫ x in openSquare y (3 * s) \ openSquare y s, ‖p x‖ ^ 2 := by
  obtain ⟨C, hC, hmean⟩ := exists_mean_bound
  obtain ⟨CP, hCP, hP⟩ := Bg.Poincare.proof
  refine ⟨16 * (2 * CP + 2 * (60 * C) ^ 2), by positivity, fun y s u p hs hu => ?_⟩
  set V := openSquare y (3 * s) with hV
  set A := V \ openSquare y s with hA
  have hAm : MeasurableSet A := (Spaces.isOpen_openSquare _ _).measurableSet.diff
    (Spaces.isOpen_openSquare _ _).measurableSet
  have : IsFiniteMeasure (volume.restrict V) := Spaces.isFiniteMeasure_openSquare _ _
  set D := ∫ x in A, ‖p x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => by positivity
  let Q (k : Fin 16) := openSquare (ringCentre y s k) s
  have hQA k : Q k ⊆ A := ring_subset y hs k
  have hQV k : Q k ⊆ V := (hQA k).trans sdiff_subset
  have iD {S : Set Plane} (hS : S ⊆ V) : IntegrableOn (fun x => ‖p x‖ ^ 2) S :=
    (hu.gradMemLp.mono_measure (Measure.restrict_mono hS le_rfl)).norm.integrable_sq
  have hDk {k} {S : Set Plane} (hS : S ⊆ Q k) : ∫ x in S, ‖p x‖ ^ 2 ≤ D :=
    setIntegral_mono_set (iD sdiff_subset) (ae_of_all _ fun x => by positivity)
      (hS.trans (hQA k)).eventuallyLE
  have huk k : IsH1 (Q k) u p := hu.mono (Spaces.isOpen_openSquare _ _) (hQV k)
  let m (k : Fin 16) : ℝ := ⨍ x in Q k, u x
  -- neighbours
  have step (k : Fin 15) : |m k.succ - m k.castSucc| ≤ 4 * C * √D := by
    obtain ⟨h1, h2⟩ := ring_step k
    have h1' : |(ringX k.succ : ℝ) - ringX k.castSucc| ≤ 1 := by exact_mod_cast h1
    have h2' : |(ringY k.succ : ℝ) - ringY k.castSucc| ≤ 1 := by exact_mod_cast h2
    have a1 := ringCentre_zero y s k.succ
    have a2 := ringCentre_zero y s k.castSucc
    have b1 := ringCentre_one y s k.succ
    have b2 := ringCentre_one y s k.castSucc
    set v := ringCentre y s k.succ
    set w := ringCentre y s k.castSucc
    have d (i : Fin 2) : |v i - w i| ≤ s / 2 := by
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have : v 0 - w 0 = s / 2 * (ringX k.succ - ringX k.castSucc) := by linarith
        rw [this, abs_mul, abs_of_pos (half_pos hs)]; nlinarith
      · have : v 1 - w 1 = s / 2 * (ringY k.succ - ringY k.castSucc) := by linarith
        rw [this, abs_mul, abs_of_pos (half_pos hs)]; nlinarith
    set o : Plane := (1 / 2 : ℝ) • (v + w)
    have s1 : openSquare o (s / 2) ⊆ Q k.succ := openSquare_subset fun i => by
      have : o i - v i = -(1 / 2) * (v i - w i) := by simp [o]; ring
      rw [this, abs_mul]; norm_num; linarith [d i]
    have s2 : openSquare o (s / 2) ⊆ Q k.castSucc := openSquare_subset fun i => by
      have : o i - w i = (1 / 2) * (v i - w i) := by simp [o]; ring
      rw [this, abs_mul]; norm_num; linarith [d i]
    have e1 := hmean _ _ _ _ u p (half_pos hs) hs s1 (huk _)
    have e2 := hmean _ _ _ _ u p (half_pos hs) hs s2 (huk _)
    have r : s / (s / 2) = 2 := by field_simp
    rw [r] at e1 e2
    have f1 := Real.sqrt_le_sqrt (hDk (k := k.succ) subset_rfl)
    have f2 := Real.sqrt_le_sqrt (hDk (k := k.castSucc) subset_rfl)
    have g1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ C * 2)
    have g2 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ C * 2)
    rw [abs_sub_comm] at e1
    have := abs_sub_le (m k.succ) (⨍ x in openSquare o (s / 2), u x) (m k.castSucc)
    linarith
  have chain (n : ℕ) (hn : n < 16) : |m ⟨n, hn⟩ - m 0| ≤ n * (4 * C * √D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := step ⟨n, by omega⟩
      have h2 := ih (by omega)
      have h3 := abs_sub_le (m ⟨n + 1, hn⟩) (m ⟨n, by omega⟩) (m 0)
      push_cast
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h1
      linarith
  have far k : |m k - m 0| ≤ 60 * C * √D := by
    refine (chain k k.2).trans ?_
    have : (k : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    calc _ ≤ 15 * (4 * C * √D) := by gcongr
      _ = _ := by ring
  refine ⟨m 0, ?_⟩
  -- each square
  have each k : ∫ x in Q k, (u x - m 0) ^ 2 ≤ (2 * CP + 2 * (60 * C) ^ 2) * s ^ 2 * D := by
    have : IsFiniteMeasure (volume.restrict (Q k)) := Spaces.isFiniteMeasure_openSquare _ _
    have i1 : Integrable (fun x => (u x - m k) ^ 2) (volume.restrict (Q k)) :=
      ((huk k).memLp.sub (memLp_const (m k))).integrable_sq
    have h1 := (hP _ s hs u p).2 (huk k)
    calc _ ≤ ∫ x in Q k, (2 * (u x - m k) ^ 2 + 2 * (m k - m 0) ^ 2) := by
          refine integral_mono ((huk k).memLp.sub (memLp_const _)).integrable_sq
            ((i1.const_mul 2).add (integrable_const _)) fun x => ?_
          simp only
          nlinarith [sq_nonneg ((u x - m k) - (m k - m 0))]
      _ = 2 * (∫ x in Q k, (u x - m k) ^ 2) + s ^ 2 * (2 * (m k - m 0) ^ 2) := by
          rw [integral_add (i1.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, volume_real_openSquare _ hs.le, smul_eq_mul]
      _ ≤ 2 * (CP * s ^ 2 * D) + s ^ 2 * (2 * (60 * C * √D) ^ 2) := by
          have h2 := sq_le_sq' (abs_le.1 (far k)).1 (abs_le.1 (far k)).2
          have h3 := h1.trans (mul_le_mul_of_nonneg_left (hDk (k := k) subset_rfl)
            (by positivity))
          gcongr
      _ = _ := by rw [mul_pow (60 * C), Real.sq_sqrt hD0]; ring
  -- the sum
  set R := openSquare y (14 / 5 * s) \ openSquare y (6 / 5 * s)
  have hRm : MeasurableSet R := (Spaces.isOpen_openSquare _ _).measurableSet.diff
    (Spaces.isOpen_openSquare _ _).measurableSet
  have hRV : R ⊆ V := sdiff_subset.trans (openSquare_mono y (by linarith))
  have iu : IntegrableOn (fun x => (u x - m 0) ^ 2) V :=
    (hu.memLp.sub (memLp_const (m 0))).integrable_sq
  have hQm k : MeasurableSet (Q k) := (Spaces.isOpen_openSquare _ _).measurableSet
  have e {S : Set Plane} (hS : MeasurableSet S) (hSV : S ⊆ V) (f : Plane → ℝ) :
      ∫ x in S, f x = ∫ x in V, S.indicator f x := by
    rw [setIntegral_indicator hS, inter_eq_right.2 hSV]
  calc _ = ∫ x in V, R.indicator (fun x => (u x - m 0) ^ 2) x := e hRm hRV _
    _ ≤ ∫ x in V, ∑ k, (Q k).indicator (fun x => (u x - m 0) ^ 2) x := by
        refine integral_mono (iu.indicator hRm)
          (integrable_finsetSum _ fun k _ => iu.indicator (hQm k)) fun x => ?_
        have h0 k : 0 ≤ (Q k).indicator (fun x => (u x - m 0) ^ 2) x :=
          indicator_nonneg (fun x _ => sq_nonneg _) x
        by_cases hx : x ∈ R
        · obtain ⟨k, hk⟩ := ring_cover y hs hx
          rw [indicator_of_mem hx]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))
          rw [indicator_of_mem hk]
        · rw [indicator_of_notMem hx]
          exact Finset.sum_nonneg fun k _ => h0 k
    _ = ∑ k, ∫ x in Q k, (u x - m 0) ^ 2 := by
        rw [integral_finsetSum _ fun k _ => iu.indicator (hQm k)]
        exact Finset.sum_congr rfl fun k _ => (e (hQm k) (hQV k) _).symm
    _ ≤ ∑ _k : Fin 16, (2 * CP + 2 * (60 * C) ^ 2) * s ^ 2 * D :=
        Finset.sum_le_sum fun k _ => each k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end PlanarDrift.Hoelder
