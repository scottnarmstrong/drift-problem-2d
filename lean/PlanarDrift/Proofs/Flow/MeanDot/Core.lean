module

public import PlanarDrift.Proofs.Flow.MeanDot.Conv
public import PlanarDrift.Proofs.Flow.MeanDot.Sums

/-! The estimates of `docs/mean-resolvent.md`, table, rows 2–5, for the difference of the
mean bonds at two lengths (Lemma 7.6, third bound; §7.3). All data are bounded by one
number `F`, a power of `log g⁻¹`; `a` is the size `Λε` of the mean correction, and `F⁵ a K` is
small. -/

public section

namespace PlanarDrift.FlowMeanDot

open FlowBonds
open PlanarDrift.LatticeBg (weightSum_nonneg)

variable {ℓ : ℝ}

/-- The data at the two lengths. `G` and `G + H` are `γ` times the free bonds `R` and `R'`, `P` and
`P'` are the mean bonds, `α` and `β` the slopes of `G` and `H`, `ρ` is the reflection. -/
structure Dot (F K M a : ℝ) (I : SourceSpace →L[ℝ] ℝ) (ρ : SourceSpace → SourceSpace)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (R R' G H P P' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (α β : Fin 2 → (Fin 2 → ℤ) → ℝ) : Prop where
  F_ge : 1 ≤ F
  K_ge : 1 ≤ K
  K_le : K ≤ M
  M_le : M ≤ F * K
  log_le : Real.log (2 * M) ≤ F
  sums : ∃ C ≤ F, SumConst C
  a_nonneg : 0 ≤ a
  small : 8 * F ^ 5 * (a * K) ≤ 1 / 2
  T_le : ∀ w, ‖T w‖ ≤ a * w.osc
  I_le : ∀ v, |I v| ≤ F * ‖v‖
  coord_le : ∀ j, (LocalSpace.coord ℓ j).osc ≤ F
  G_norm : ∀ z, ‖G z‖ ≤ F
  G_osc : ∀ z v, (G z v).osc ≤ F * Bg.weight 1 (1 / 4) M z * ‖v‖
  GH_osc : ∀ z v, ((G z + H z) v).osc ≤ F * Bg.weight 1 (1 / 4) M z * ‖v‖
  H_osc : ∀ z v, (H z v).osc ≤ F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) M z) * ‖v‖
  G_exp : ∀ z v, (G z v - I v • ∑ j, α j z • LocalSpace.coord ℓ j).osc ≤
    F * Bg.weight 2 (1 / 4) M z * ‖v‖
  H_exp : ∀ z v, (H z v - I v • ∑ j, β j z • LocalSpace.coord ℓ j).osc ≤
    F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) M z * ‖v‖
  α_odd : ∀ j z, α j (-z) = -α j z
  β_odd : ∀ j z, β j (-z) = -β j z
  α_bdd : ∃ A, ∀ j z, |α j z| ≤ A
  β_bdd : ∃ A, ∀ j z, |β j z| ≤ A
  α_sub : ∀ x j y, |α j (x - y) - α j (-y)| ≤ F * size x * ((size (x - y))⁻¹ * (size y)⁻¹)
  β_sub : ∀ x j y, |β j (x - y) - β j (-y)| ≤ F * (K ^ 2)⁻¹ * size x
  R_sub : ∀ z u, (R' z u - R z u).osc ≤
    F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * ‖u‖
  R_sub_odd : ∀ z u, ρ u = -u → (R' z u - R z u).osc ≤
    F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M z * ‖u‖
  R_odd : ∀ z u, ρ u = -u → (R' z u).osc ≤ F * Bg.weight 2 (1 / 10) M z * ‖u‖
  eq : ∀ x u, HasSum (fun y => G (x - y) (T (P y u))) (P x u - R x u)
  eq' : ∀ x u, HasSum (fun y => (G (x - y) + H (x - y)) (T (P' y u))) (P' x u - R' x u)
  P_osc : ∀ z u, (P z u).osc ≤ F * Bg.weight 1 (1 / 10) M z * ‖u‖
  P'_osc : ∀ z u, (P' z u).osc ≤ F * Bg.weight 1 (1 / 10) M z * ‖u‖
  even : ∀ u, ρ u = u → ∀ y, I (T (P (-y) u)) = I (T (P y u))
  even' : ∀ u, ρ u = u → ∀ y, I (T (P' (-y) u)) = I (T (P' y u))

namespace Dot

variable {F K M a : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {R R' G H P P' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {α β : Fin 2 → (Fin 2 → ℤ) → ℝ}
  (h : Dot F K M a I ρ T R R' G H P P' α β)
include h

theorem F_pos : 0 < F := by linarith [h.F_ge]

theorem K_pos : 0 < K := by linarith [h.K_ge]

theorem M_ge : 1 ≤ M := h.K_ge.trans h.K_le

theorem M_pos : 0 < M := by linarith [h.M_ge]

theorem aK_nonneg : 0 ≤ a * K := mul_nonneg h.a_nonneg h.K_pos.le

/-- Lower powers of `F`. -/
theorem F_pow {m n : ℕ} (hmn : m ≤ n) : F ^ m ≤ F ^ n := pow_le_pow_right₀ h.F_ge hmn

/-- The difference of the mean bonds, without that of the free bonds. -/
theorem split (x : Fin 2 → ℤ) (u : SourceSpace) : ∃ S₁ S₂,
    HasSum (fun y => H (x - y) (T (P' y u))) S₁ ∧
    HasSum (fun y => G (x - y) (T (P' y u - P y u))) S₂ ∧
    (P' x u - R' x u) - (P x u - R x u) = S₁ + S₂ := by
  obtain ⟨C, -, hC⟩ := h.sums
  have h1 : Summable fun y => G (x - y) (T (P' y u)) := by
    refine Summable.of_norm_bounded (((hC.conv.summable_one M 1 h.M_ge).mul_left
      (F * (a * F))).mul_right ‖u‖) fun y => ?_
    calc _ ≤ ‖G (x - y)‖ * ‖T (P' y u)‖ := (G (x - y)).le_opNorm _
      _ ≤ F * (a * (F * Bg.weight 1 (1 / 10) M y * ‖u‖)) := by
        refine mul_le_mul (h.G_norm _) ((h.T_le _).trans ?_) (norm_nonneg _) h.F_pos.le
        exact mul_le_mul_of_nonneg_left (h.P'_osc y u) h.a_nonneg
      _ = _ := by ring
  refine ⟨_, _, hasSum_congr' ((h.eq' x u).sub h1.hasSum) fun y => ?_,
    hasSum_congr' (h1.hasSum.sub (h.eq x u)) fun y => ?_, by abel⟩
  · simp
  · simp

/-- Second row of the table: the mean bond for an odd source. -/
theorem odd_bond (z : Fin 2 → ℤ) (u : SourceSpace) (hu : ρ u = -u) : (P' z u).osc ≤
    2 * F * (Bg.weight 2 (1 / 10) M z + K⁻¹ * Bg.weight 1 (1 / 10) M z) * ‖u‖ := by
  obtain ⟨C, hCF, hC⟩ := h.sums
  have hF := h.F_pos
  have hF1 := h.F_ge
  have hK := h.K_pos
  have ha := h.a_nonneg
  have hM := h.M_ge
  have hM0 := h.M_pos
  have w := weight_nonneg
  have h1 := absorb (ι := (Fin 2 → ℤ) × {u : SourceSpace // ρ u = -u})
    (f := fun i => (P' i.1 i.2).osc) (w := fun i => (Bg.weight 2 (1 / 10) M i.1 +
      K⁻¹ * Bg.weight 1 (1 / 10) M i.1) * ‖(i.2 : SourceSpace)‖) (a := F) (t₀ := F * K) hF.le
    (by positivity) (fun i => mul_nonneg (add_nonneg (w _ _ _ _)
      (mul_nonneg (by positivity) (w _ _ _ _))) (norm_nonneg _)) ?_ ?_ (z, ⟨u, hu⟩)
  · simpa only [mul_assoc] using h1
  · rintro ⟨x, u, hu⟩
    refine (h.P'_osc x u).trans ?_
    have h2 : F * K * (K⁻¹ * Bg.weight 1 (1 / 10) M x) = F * Bg.weight 1 (1 / 10) M x := by
      field_simp
    have h3 : 0 ≤ F * K * Bg.weight 2 (1 / 10) M x := mul_nonneg (by positivity) (w _ _ _ _)
    have h4 := norm_nonneg u
    simp only
    nlinarith
  · rintro t ht ih ⟨x, u, hu⟩
    have hn := norm_nonneg u
    have s1 := hC.conv.summable M x 1 2 hM (by norm_num) (by norm_num)
    have s2 := hC.conv.summable M x 1 1 hM (by norm_num) (by norm_num)
    have b1 := hC.conv.le M x 1 2 hM (by norm_num) (by norm_num)
    have b2 := hC.conv.le M x 1 1 hM (by norm_num) (by norm_num)
    have hw1 := w 1 (1 / 10) M x
    have h2 := osc_conv (Q := fun z => G z + H z) (ν := fun y => T (P' y u)) (c := F)
      (d := a * t * ‖u‖) (p := Bg.weight 1 (1 / 4) M)
      (n := fun y => Bg.weight 2 (1 / 10) M y + K⁻¹ * Bg.weight 1 (1 / 10) M y)
      (B := 2 * F ^ 2 * Bg.weight 1 (1 / 10) M x) (x := x) hF.le (by positivity) (w _ _ _)
      h.GH_osc (fun y => ?_) ?_ (h.eq' x u)
    · have h3 : (P' x u).osc ≤ (P' x u - R' x u).osc + (R' x u).osc := by
        simpa using osc_add_le (P' x u - R' x u) (R' x u)
      have h4 := h.R_odd x u hu
      have h5 : F * (a * t * ‖u‖) * (2 * F ^ 2 * Bg.weight 1 (1 / 10) M x) =
          2 * F ^ 3 * (a * K) * (t * (K⁻¹ * Bg.weight 1 (1 / 10) M x) * ‖u‖) := by
        field_simp
      have h6 : 2 * F ^ 3 * (a * K) ≤ 1 / 2 := by
        refine le_trans ?_ h.small
        have := h.F_pow (show 3 ≤ 5 by norm_num)
        have := h.aK_nonneg
        gcongr
        norm_num
      have h7 : 0 ≤ K⁻¹ * Bg.weight 1 (1 / 10) M x := by positivity
      have h8 := w 2 (1 / 10) M x
      have h9 : 0 ≤ t * (K⁻¹ * Bg.weight 1 (1 / 10) M x) * ‖u‖ := by positivity
      have h10 := mul_le_mul_of_nonneg_right h6 h9
      rw [h5] at h2
      have h11 : 0 ≤ t * Bg.weight 2 (1 / 10) M x * ‖u‖ := by positivity
      have h12 : 0 ≤ F * (K⁻¹ * Bg.weight 1 (1 / 10) M x) * ‖u‖ := by positivity
      simp only
      nlinarith
    · refine (h.T_le _).trans ((mul_le_mul_of_nonneg_left (ih (y, ⟨u, hu⟩)) ha).trans_eq ?_)
      ring
    · have e : (fun y => Bg.weight 1 (1 / 4) M (x - y) * (Bg.weight 2 (1 / 10) M y +
          K⁻¹ * Bg.weight 1 (1 / 10) M y)) = fun y =>
          Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 2 (1 / 10) M y +
          K⁻¹ * (Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y) := by
        ext y; ring
      rw [e]
      refine ⟨s1.add (s2.mul_left _), ?_⟩
      rw [s1.tsum_add (s2.mul_left _), tsum_mul_left]
      simp only [Nat.max_self, Nat.min_self, show max 1 2 = 2 from rfl, show min 1 2 = 1 from rfl,
        Bg.weightSum] at b1 b2
      have c0 := hC.one_le
      have hl : 0 ≤ Real.log (2 * M) := weightSum_nonneg hM 2
      have h3 : C * Real.log (2 * M) * Bg.weight 1 (1 / 10) M x ≤
          F * F * Bg.weight 1 (1 / 10) M x := by
        gcongr; exact h.log_le
      have h4 : K⁻¹ * (C * M * Bg.weight 1 (1 / 10) M x) ≤ F * F * Bg.weight 1 (1 / 10) M x := by
        calc _ ≤ K⁻¹ * (F * (F * K) * Bg.weight 1 (1 / 10) M x) := by
              gcongr; exact h.M_le
          _ = _ := by field_simp
      have h5 := mul_le_mul_of_nonneg_left b2 (inv_nonneg.2 hK.le)
      linarith

/-- Third row of the table: the difference for an odd source. -/
theorem odd_sub (z : Fin 2 → ℤ) (u : SourceSpace) (hu : ρ u = -u) :
    ((P' z u - R' z u) - (P z u - R z u)).osc ≤
      10 * F ^ 5 * (a * K) * ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M z * ‖u‖) := by
  obtain ⟨C, hCF, hC⟩ := h.sums
  have hF := h.F_pos
  have hF1 := h.F_ge
  have hK := h.K_pos
  have ha := h.a_nonneg
  have hM := h.M_ge
  have hM0 := h.M_pos
  have haK := h.aK_nonneg
  have c0 := hC.one_le
  have w := weight_nonneg
  have h1 := absorb (ι := (Fin 2 → ℤ) × {u : SourceSpace // ρ u = -u})
    (f := fun i => ((P' i.1 i.2 - R' i.1 i.2) - (P i.1 i.2 - R i.1 i.2)).osc)
    (w := fun i => (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M i.1 * ‖(i.2 : SourceSpace)‖)
    (a := 5 * F ^ 5 * (a * K)) (t₀ := 3 * F * K ^ 2) (by positivity)
    (by positivity) (fun i => mul_nonneg (mul_nonneg (by positivity) (w _ _ _ _))
      (norm_nonneg _)) ?_ ?_ (z, ⟨u, hu⟩)
  · refine h1.trans_eq ?_
    ring
  · rintro ⟨x, u, hu⟩
    have h2 := h.P'_osc x u
    have h3 := h.P_osc x u
    have h4 := h.R_sub_odd x u hu
    have h5 : Bg.weight 1 (1 / 10) M x ≤ Bg.weight 0 (1 / 10) M x :=
      weight_mono (by norm_num) (by norm_num) le_rfl hM0 le_rfl x
    have h6 : (P' x u - R' x u) - (P x u - R x u) = (P' x u - P x u) - (R' x u - R x u) := by abel
    have h7 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.K_ge)
    have hw0 := w 0 (1 / 10) M x
    have hn := norm_nonneg u
    simp only
    rw [h6]
    refine (osc_sub_le _ _).trans ((add_le_add_left (osc_sub_le _ _) _).trans ?_)
    have h8 : F * Bg.weight 1 (1 / 10) M x * ‖u‖ ≤ F * Bg.weight 0 (1 / 10) M x * ‖u‖ := by
      gcongr
    have h9 : F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖ ≤
        F * 1 * Bg.weight 0 (1 / 10) M x * ‖u‖ := by gcongr
    have h10 : 3 * F * K ^ 2 * ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖) =
        3 * (F * Bg.weight 0 (1 / 10) M x * ‖u‖) := by field_simp
    rw [h10]
    linarith
  · rintro t ht ih ⟨x, u, hu⟩
    have hn := norm_nonneg u
    have hw0 := w 0 (1 / 10) M x
    obtain ⟨S₁, S₂, hS₁, hS₂, e⟩ := h.split x u
    simp only
    rw [e]
    have g1 := hC.growth M x 2 hM le_rfl
    have g2 := hC.growth M x 1 hM (by norm_num)
    have k1 := osc_conv (Q := H) (ν := fun y => T (P' y u)) (c := F * (K ^ 2)⁻¹)
      (d := a * (2 * F) * ‖u‖) (p := fun z => size z * Bg.weight 0 (1 / 4) M z)
      (n := fun y => Bg.weight 2 (1 / 10) M y + K⁻¹ * Bg.weight 1 (1 / 10) M y)
      (B := 2 * F ^ 3 * K * Bg.weight 0 (1 / 10) M x) (x := x) (by positivity) (by positivity)
      (fun z => mul_nonneg (size_pos z).le (w _ _ _ _)) h.H_osc (fun y => ?_) ?_ hS₁
    · have s3 := hC.conv.summable M x 1 0 hM (by norm_num) (by norm_num)
      have b3 := hC.conv.le M x 1 0 hM (by norm_num) (by norm_num)
      simp only [show max 1 0 = 1 from rfl, show min 1 0 = 0 from rfl, Bg.weightSum] at b3
      have k2 := osc_conv (Q := G) (ν := fun y => T (P' y u - P y u)) (c := F)
        (d := a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) (p := Bg.weight 1 (1 / 4) M)
        (n := Bg.weight 0 (1 / 10) M) (B := F ^ 2 * K * Bg.weight 0 (1 / 10) M x)
        (x := x) hF.le (by positivity) (w _ _ _) h.G_osc (fun y => ?_) ⟨s3, b3.trans ?_⟩ hS₂
      · refine (osc_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
        have e1 : F * (K ^ 2)⁻¹ * (a * (2 * F) * ‖u‖) * (2 * F ^ 3 * K * Bg.weight 0 (1 / 10) M x) +
            F * (a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) * (F ^ 2 * K * Bg.weight 0 (1 / 10) M x) =
            (4 * F ^ 5 * (a * K) + F ^ 4 * (a * K) + F ^ 3 * (a * K) * t) *
              ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖) := by ring
        rw [e1]
        have e2 : F ^ 4 * (a * K) ≤ F ^ 5 * (a * K) :=
          mul_le_mul_of_nonneg_right (h.F_pow (by norm_num)) haK
        have e3 : F ^ 3 * (a * K) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right (h.F_pow (show 3 ≤ 5 by norm_num)) haK
          have := h.small
          have : 0 ≤ F ^ 5 * (a * K) := by positivity
          linarith
        have e4 := mul_le_mul_of_nonneg_right e3 ht
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · have q1 := ih (y, ⟨u, hu⟩)
        have q2 := h.R_sub_odd y u hu
        have q3 : P' y u - P y u = ((P' y u - R' y u) - (P y u - R y u)) +
          (R' y u - R y u) := by abel
        refine (h.T_le _).trans ?_
        rw [q3]
        refine (mul_le_mul_of_nonneg_left ((osc_add_le _ _).trans (add_le_add q1 q2))
          ha).trans_eq ?_
        ring
      · calc _ ≤ F * (F * K) * Bg.weight 0 (1 / 10) M x := by gcongr; exact h.M_le
          _ = _ := by ring
    · refine (h.T_le _).trans ((mul_le_mul_of_nonneg_left (h.odd_bond y u hu) ha).trans_eq ?_)
      ring
    · have e : (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
          (Bg.weight 2 (1 / 10) M y + K⁻¹ * Bg.weight 1 (1 / 10) M y)) = fun y =>
          size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 2 (1 / 10) M y +
          K⁻¹ * (size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y) := by
        ext y; ring
      rw [e]
      refine ⟨g1.1.add (g2.1.mul_left _), ?_⟩
      rw [g1.1.tsum_add (g2.1.mul_left _), tsum_mul_left]
      have b1 := g1.2
      have b2 := mul_le_mul_of_nonneg_left g2.2 (inv_nonneg.2 hK.le)
      simp only [Bg.weightSum] at b1 b2
      have hl : 0 ≤ Real.log (2 * M) := weightSum_nonneg hM 2
      have h3 : C * M * Real.log (2 * M) * Bg.weight 0 (1 / 10) M x ≤
          F * (F * K) * F * Bg.weight 0 (1 / 10) M x := by
        gcongr
        · exact h.M_le
        · exact h.log_le
      have h4 : K⁻¹ * (C * M * M * Bg.weight 0 (1 / 10) M x) ≤
          F * (F * K) * F * Bg.weight 0 (1 / 10) M x := by
        calc _ ≤ K⁻¹ * (F * (F * K) * (F * K) * Bg.weight 0 (1 / 10) M x) := by
              gcongr <;> exact h.M_le
          _ = _ := by field_simp
      linarith

end Dot

end PlanarDrift.FlowMeanDot
