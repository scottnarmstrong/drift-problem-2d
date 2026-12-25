module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.MeasureTheory.Integral.Average
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Local

/-! If the energy of `u ∈ H¹` in small squares decays like a power of the side, then the averages of
`u` over squares converge at each point, and the limit is Hölder continuous (Campanato, Morrey).
Tool for `Bg.InteriorHolder` (§6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Hoelder

/-- A function whose increments over dyadic intervals are bounded by a power has a limit at zero. -/
private theorem exists_limit {α : ℝ} (hα : 0 < α) : ∃ B : ℝ, 0 < B ∧ ∀ (m : ℝ → ℝ) (A l s₀ : ℝ),
    0 ≤ A → 0 < l → 0 < s₀ → (∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → t ≤ s₀ →
      |m s - m t| ≤ A * (t / l) ^ α) →
    ∃ v, Tendsto m (𝓝[>] 0) (𝓝 v) ∧ ∀ s, 0 < s → s ≤ s₀ → |m s - v| ≤ B * A * (s / l) ^ α := by
  set τ : ℝ := (1 / 2) ^ α with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have h1τ : 0 < 1 - τ := by linarith
  set B := (1 - τ)⁻¹ with hB
  have hB0 : 0 < B := by positivity
  have hBτ : 1 + B * τ = B := by rw [hB]; field_simp; ring
  refine ⟨B, hB0, fun m A l s₀ hA hl hs₀ h => ?_⟩
  have it (n : ℕ) : ∀ s t, 0 < s → s ≤ t → t ≤ 2 ^ n * s → t ≤ s₀ →
      |m s - m t| ≤ B * A * (t / l) ^ α := by
    induction n with
    | zero =>
      intro s t hs hst ht _
      rw [pow_zero, one_mul] at ht
      rw [le_antisymm ht hst, sub_self, abs_zero]
      positivity
    | succ n ih =>
      intro s t hs hst ht ht₀
      have ht0 : 0 < t := hs.trans_le hst
      rcases le_or_gt t (2 * s) with h2 | h2
      · refine (h s t hs hst h2 ht₀).trans ?_
        have : 0 ≤ B * τ * (A * (t / l) ^ α) := by positivity
        have e : B * A * (t / l) ^ α = (1 + B * τ) * (A * (t / l) ^ α) := by rw [hBτ]; ring
        rw [e]; linarith
      · have a := ih s (t / 2) hs (by linarith) (by rw [pow_succ] at ht; linarith) (by linarith)
        have b := h (t / 2) t (by positivity) (by linarith) (by linarith) ht₀
        have e : (t / 2 / l) ^ α = τ * (t / l) ^ α := by
          rw [hτ, ← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
        rw [e] at a
        have c := abs_sub_le (m s) (m (t / 2)) (m t)
        calc _ ≤ B * A * (τ * (t / l) ^ α) + A * (t / l) ^ α := by linarith
          _ = (1 + B * τ) * A * (t / l) ^ α := by ring
          _ = _ := by rw [hBτ]
  have all s t (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ s₀) :
      |m s - m t| ≤ B * A * (t / l) ^ α := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / s) (one_lt_two (α := ℝ))
    exact it n s t hs hst ((div_le_iff₀ hs).1 hn.le) ht
  have small : Tendsto (fun s : ℝ => B * A * (s / l) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => B * A * (s / l) ^ α) 0 := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα.le))
    have h := this.tendsto
    rw [zero_div, Real.zero_rpow hα.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have cauchy : Cauchy (map m (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨t, ht, ht0, ht1⟩ := (((small.eventually (gt_mem_nhds hε)).and
      (Ioc_mem_nhdsGT hs₀))).exists
    refine ⟨m '' Ioc 0 t, image_mem_map (Ioc_mem_nhdsGT ht0), ?_⟩
    have key s s' (hs : s ∈ Ioc 0 t) (hs' : s' ∈ Ioc 0 t) (hss : s ≤ s') : |m s - m s'| < ε := by
      refine (all s s' hs.1 hss (hs'.2.trans ht1)).trans_lt (lt_of_le_of_lt ?_ ht)
      have := hs'.1
      gcongr
      exact hs'.2
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rw [Real.dist_eq]
    rcases le_total s s' with hss | hss
    · exact key s s' hs hs' hss
    · rw [abs_sub_comm]; exact key s' s hs' hs hss
  obtain ⟨v, hv⟩ := CompleteSpace.complete cauchy
  refine ⟨v, hv, fun s hs hss => ?_⟩
  have t : Tendsto (fun r => |m s - m r|) (𝓝[>] 0) (𝓝 |m s - v|) :=
    (tendsto_const_nhds.sub hv).abs
  refine le_of_tendsto t ?_
  filter_upwards [Ioc_mem_nhdsGT hs] with r hr
  rw [abs_sub_comm]
  exact all r s hr.1 hr.2 hss

/-- Morrey's theorem in the form which is used for `Bg.InteriorHolder`. -/
theorem exists_holder_of_decay {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l M : ℝ) (u : Plane → ℝ) (p : Plane → Plane), 0 < l → 0 ≤ M →
      IsH1 (openSquare z l) u p → ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤ M ^ 2 →
      (∀ y ∈ openSquare z (l / 2), ∀ s, 0 < s → s ≤ l / 2 →
        ∫ x in openSquare y s, ‖p x‖ ^ 2 ≤ M ^ 2 * (s / l) ^ (2 * α)) →
      ∃ v : Plane → ℝ, (∀ y ∈ openSquare z (l / 2),
          Tendsto (fun s => ⨍ x in openSquare y s, u x) (𝓝[>] 0) (𝓝 (v y))) ∧
        ∀ x ∈ openSquare z (l / 2), ∀ y ∈ openSquare z (l / 2),
          |v x - v y| ≤ C * M * (‖x - y‖ / l) ^ α ∧
          |v x| ≤ C * (l⁻¹ * √(∫ x in openSquare z l, u x ^ 2) + M) := by
  obtain ⟨Cm, hCm, hmean⟩ := exists_mean_bound
  obtain ⟨B, hB, hlim⟩ := exists_limit hα
  refine ⟨24 * (B + 1) * Cm + 2, by positivity, fun z l M u p hl hM hu h0 hdec => ?_⟩
  set V := openSquare z l with hV
  let m (y : Plane) (s : ℝ) : ℝ := ⨍ x in openSquare y s, u x
  have sub {y : Plane} (hy : y ∈ openSquare z (l / 2)) {s : ℝ} (hs : s ≤ l / 2) :
      openSquare y s ⊆ V := openSquare_subset fun i => by linarith [hy i]
  have hroot {y : Plane} (hy : y ∈ openSquare z (l / 2)) {s : ℝ} (hs : 0 < s) (hsl : s ≤ l / 2) :
      √(∫ x in openSquare y s, ‖p x‖ ^ 2) ≤ M * (s / l) ^ α := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hdec y hy s hs hsl).trans (le_of_eq ?_)⟩
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    congr 2; push_cast; ring
  -- two squares, one in the other
  have two {y w : Plane} (hy : y ∈ openSquare z (l / 2)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
      (hsl : s ≤ l / 2) (hsub : openSquare w t ⊆ openSquare y s) :
      |m w t - m y s| ≤ Cm * (s / t) * (M * (s / l) ^ α) := by
    refine (hmean y w s t u p ht hs hsub (hu.mono (Spaces.isOpen_openSquare _ _) (sub hy
      hsl))).trans ?_
    gcongr
    exact hroot hy hs hsl
  have lim (y : Plane) (hy : y ∈ openSquare z (l / 2)) : ∃ v, Tendsto (m y) (𝓝[>] 0) (𝓝 v) ∧
      ∀ s, 0 < s → s ≤ l / 2 → |m y s - v| ≤ B * (2 * Cm * M) * (s / l) ^ α := by
    refine hlim (m y) (2 * Cm * M) l (l / 2) (by positivity) hl (by positivity)
      fun s t hs hst ht ht₀ => ?_
    have ht0 : 0 < t := hs.trans_le hst
    refine (two hy ht0 hs ht₀ (openSquare_mono y hst)).trans ?_
    have : t / s ≤ 2 := (div_le_iff₀ hs).2 ht
    calc _ ≤ Cm * 2 * (M * (t / l) ^ α) := by gcongr
      _ = _ := by ring
  choose! v hv hv' using lim
  refine ⟨v, hv, fun x hx y hy => ⟨?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ : ∃ d, d = ‖x - y‖ := ⟨_, rfl⟩
    rw [← hd]
    have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
    have hdi (i : Fin 2) : |y i - x i| ≤ d := by
      rw [abs_sub_comm, hd]; exact abs_apply_le_norm (x - y) i
    have goal (Z : ℝ) (hZ : Z ≤ 24 * (B + 1) * (Cm * M * (d / l) ^ α)) :
        Z ≤ (24 * (B + 1) * Cm + 2) * M * (d / l) ^ α := by
      have : 0 ≤ 2 * M * (d / l) ^ α := by positivity
      linarith
    refine goal _ ?_
    rcases hd0.eq_or_lt with h | hdpos
    · have : x = y := sub_eq_zero.1 (norm_eq_zero.1 (hd ▸ h.symm))
      rw [this, sub_self, abs_zero]; positivity
    set T := Cm * M * (d / l) ^ α with hT
    have hT0 : 0 ≤ T := by positivity
    rcases le_or_gt (3 * d) (l / 2) with h3 | h3
    · have e3 : (3 * d / l) ^ α ≤ 3 * (d / l) ^ α := by
        rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) hα1.le
      have a1 := hv' x hx (3 * d) (by positivity) h3
      have a2 := hv' y hy d hdpos (by linarith)
      have a3 := two (w := y) hx (by positivity : 0 < 3 * d) hdpos h3
        (openSquare_subset fun i => (hdi i).trans (by linarith))
      have r : 3 * d / d = 3 := by field_simp
      rw [r] at a3
      have b1 : B * (2 * Cm * M) * (3 * d / l) ^ α ≤ 6 * B * T := by
        calc _ ≤ B * (2 * Cm * M) * (3 * (d / l) ^ α) := by gcongr
          _ = _ := by rw [hT]; ring
      have b2 : B * (2 * Cm * M) * (d / l) ^ α = 2 * B * T := by rw [hT]; ring
      have b3 : Cm * 3 * (M * (3 * d / l) ^ α) ≤ 9 * T := by
        calc _ ≤ Cm * 3 * (M * (3 * (d / l) ^ α)) := by gcongr
          _ = _ := by rw [hT]; ring
      rw [abs_sub_comm] at a1 a3
      have c1 := abs_sub_le (v x) (m x (3 * d)) (v y)
      have c2 := abs_sub_le (m x (3 * d)) (m y d) (v y)
      have hBT : 0 ≤ B * T := by positivity
      linarith
    · have e6 : 1 ≤ 6 * (d / l) ^ α := by
        have h1 : 1 ≤ 6 * (d / l) := by rw [← mul_div_assoc, le_div_iff₀ hl]; linarith
        calc (1 : ℝ) ≤ (6 * (d / l)) ^ α := Real.one_le_rpow h1 hα.le
          _ = 6 ^ α * (d / l) ^ α := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le (x := 6) (by norm_num) hα1.le
      have big {w : Plane} (hw : w ∈ openSquare z (l / 2)) :
          |v w - m z l| ≤ (2 * B + 2) * (Cm * M) := by
        have a1 := hv' w hw (l / 2) (by positivity) le_rfl
        have a2 := hmean z w l (l / 2) u p (by positivity) hl (sub hw le_rfl) hu
        have r : l / (l / 2) = 2 := by field_simp
        have a3 : √(∫ x in V, ‖p x‖ ^ 2) ≤ M := Real.sqrt_le_iff.2 ⟨hM, h0⟩
        have a4 : (l / 2 / l) ^ α ≤ 1 :=
          Real.rpow_le_one (by positivity) (by rw [div_le_one hl]; linarith) hα.le
        rw [r] at a2
        have b1 : B * (2 * Cm * M) * (l / 2 / l) ^ α ≤ B * (2 * Cm * M) * 1 := by gcongr
        have b2 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ Cm * 2)
        have c1 := abs_sub_le (v w) (m w (l / 2)) (m z l)
        rw [abs_sub_comm] at a1
        linarith
      have a1 := big hx
      have a2 := big hy
      rw [abs_sub_comm] at a2
      have a3 := abs_sub_le (v x) (m z l) (v y)
      calc _ ≤ 4 * (B + 1) * (Cm * M) * 1 := by linarith
        _ ≤ 4 * (B + 1) * (Cm * M) * (6 * (d / l) ^ α) := by gcongr
        _ = _ := by rw [hT]; ring
  · have a1 := hv' x hx (l / 2) (by positivity) le_rfl
    have a4 : (l / 2 / l) ^ α ≤ 1 :=
      Real.rpow_le_one (by positivity) (by rw [div_le_one hl]; linarith) hα.le
    have b1 : B * (2 * Cm * M) * (l / 2 / l) ^ α ≤ B * (2 * Cm * M) * 1 := by gcongr
    have hvol : volume.real (openSquare x (l / 2)) = (l / 2) ^ 2 :=
      volume_real_openSquare x (by positivity)
    have a2 := sq_setAverage_sub_le (c := 0) (sub hx le_rfl)
      (Spaces.volume_openSquare_ne_top z l) (by rw [hvol]; positivity) hu.memLp
    simp only [sub_zero] at a2
    have hI : 0 ≤ ∫ x in V, u x ^ 2 := integral_nonneg fun x => by positivity
    have a3 : |m x (l / 2)| ≤ 2 * (l⁻¹ * √(∫ x in V, u x ^ 2)) := by
      refine abs_le_of_sq_le_sq (a2.trans (le_of_eq ?_)) (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hI, hvol]
      field_simp
    have c := abs_sub_abs_le_abs_sub (v x) (m x (l / 2))
    rw [abs_sub_comm] at a1
    have p1 : 0 ≤ Cm * M := by positivity
    have p2 : 0 ≤ B * (Cm * M) := by positivity
    have p3 : 0 ≤ l⁻¹ * √(∫ x in V, u x ^ 2) := by positivity
    have p4 : 0 ≤ 24 * (B + 1) * Cm * (l⁻¹ * √(∫ x in V, u x ^ 2)) := by positivity
    linarith

end PlanarDrift.Hoelder
