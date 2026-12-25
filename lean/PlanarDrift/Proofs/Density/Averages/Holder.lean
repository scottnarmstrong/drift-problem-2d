module

public import PlanarDrift.Proofs.Bg.Hoelder.FieldHolder
public import PlanarDrift.Statements.Density.Averages
public import PlanarDrift.Proofs.Closing.Excess1

/-! `Density.ResidualHolder`, §10.4: the Hölder norm of `r 𝐞_r` in a square, from the norms in
`L^q` of `r 𝐞_r`, of its divergence and of its curl in the square of twice the side. The field is
cut off and `Bg.FieldHolder` is applied. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.DensAv

/-- The product rule for the divergence and the curl, as a bound. -/
lemma abs_divergence_smul_le {θ : Plane → ℝ} {G : Plane → Plane} {x : Plane}
    (hθ : DifferentiableAt ℝ θ x) (hG : DifferentiableAt ℝ G x) (h1 : |θ x| ≤ 1) {K : ℝ}
    (hK : ‖fderiv ℝ θ x‖ ≤ K) :
    |divergence (fun y => θ y • G y) x| ≤ |divergence G x| + 2 * K * ‖G x‖ ∧
      |curl (fun y => θ y • G y) x| ≤ |curl G x| + 2 * K * ‖G x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hf : ∀ v i, fderiv ℝ (fun y => θ y • G y) x v i =
      θ x * fderiv ℝ G x v i + fderiv ℝ θ x v * G x i := fun v i => by
    rw [fderiv_fun_smul hθ hG]
    simp
  have hd : ∀ i j : Fin 2, |fderiv ℝ θ x (EuclideanSpace.single i 1) * G x j| ≤ K * ‖G x‖ :=
    fun i j => by
      rw [abs_mul]
      have a1 := (fderiv ℝ θ x).le_opNorm (EuclideanSpace.single i 1)
      rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at a1
      have a2 := PiLp.norm_apply_le (G x) j
      rw [Real.norm_eq_abs] at a2
      gcongr
      exact a1.trans hK
  constructor
  · have e : divergence (fun y => θ y • G y) x = θ x * divergence G x +
        (fderiv ℝ θ x (EuclideanSpace.single 0 1) * G x 0 +
          fderiv ℝ θ x (EuclideanSpace.single 1 1) * G x 1) := by
      simp only [divergence, hf]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    · linarith [hd 0 0, hd 1 1]
  · have e : curl (fun y => θ y • G y) x = θ x * curl G x +
        (fderiv ℝ θ x (EuclideanSpace.single 0 1) * G x 1 -
          fderiv ℝ θ x (EuclideanSpace.single 1 1) * G x 0) := by
      simp only [curl, hf]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans ?_))
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    · linarith [hd 0 1, hd 1 0]

lemma holderNorm_le_of_bounds {α K : ℝ} {z : Plane} {r : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) {f : Plane → Plane} (h1 : ∀ x ∈ openSquare z r, ‖f x‖ ≤ K)
    (h2 : ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r, ‖f x - f y‖ ≤ K * (‖x - y‖ / r) ^ α) :
    holderNorm α z r f ≤ ENNReal.ofReal (2 * K) := by
  rw [two_mul, ENNReal.ofReal_add hK hK, holderNorm]
  refine add_le_add (iSup₂_le fun x hx => ?_) ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · have hle : ⨆ x ∈ openSquare z r, ⨆ y ∈ openSquare z r, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α ≤
        ENNReal.ofReal (K * (r ^ α)⁻¹) := by
      refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
      rcases eq_or_ne x y with rfl | hxy
      · simp
      have hp : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hp.le hα.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((h2 x hx y hy).trans (le_of_eq ?_))
      rw [Real.div_rpow hp.le hr.le, div_eq_mul_inv]; ring
    calc _ ≤ ENNReal.ofReal (r ^ α) * ENNReal.ofReal (K * (r ^ α)⁻¹) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : 0 < r ^ α := by positivity
        field_simp

/-- The norm in a square and the normalized norm. -/
lemma eLpNorm_restrict_eq {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (z : Plane) (f : Plane → ℝ) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (openSquare z l)) =
      ENNReal.ofReal (l ^ (2 / q)) * avgNorm (ENNReal.ofReal q) z l f := by
  have e : volume.restrict (openSquare z l) = volume (openSquare z l) • squareMeasure z l := by
    rw [squareMeasure, smul_smul, ENNReal.mul_inv_cancel (Spaces.volume_openSquare_ne_zero _ hl)
      (Spaces.volume_openSquare_ne_top z l), one_smul]
  rw [e, eLpNorm_smul_measure_of_ne_zero (Spaces.volume_openSquare_ne_zero _ hl), smul_eq_mul,
      avgNorm]
  congr 1
  rw [Norms.volume_openSquare z hl.le, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hl.le]
  congr 2

/-- The estimate for one local gauge, §10.4, in real numbers. -/
lemma residual_bounds {q C₀ C₁ : ℝ} (hq : 200 ≤ q) (hC₀ : 0 ≤ C₀)
    (hH : ∀ F : Plane → Plane, ContDiff ℝ 1 F → HasCompactSupport F → ∀ x x',
      ‖F x - F x'‖ ≤ C₀ * ‖x - x'‖ ^ (1 - 2 / q) *
        ((eLpNorm (divergence F) (ENNReal.ofReal q) volume).toReal +
          (eLpNorm (curl F) (ENNReal.ofReal q) volume).toReal))
    {r N : ℝ} (hr : 0 < r) {z : Plane} {θ : Plane → ℝ} (hθ : IsTest (openSquare z (2 * r)) θ)
    (hθ1 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hθr : ∀ x ∈ openSquare z r, θ x = 1)
    (hθd : ∀ x, ‖fderiv ℝ θ x‖ ≤ C₁ / r) {e : Plane → Plane} {g : Plane → ℝ} (he : ContDiff ℝ 1 e)
    (hg : ∀ x ∈ openSquare z (2 * r), |divergence (fun y => r • e y) x| + 2 * (C₁ / r) * ‖r • e x‖ ≤
      r⁻¹ * g x ∧ |curl (fun y => r • e y) x| + 2 * (C₁ / r) * ‖r • e x‖ ≤ r⁻¹ * g x)
    (hN : 0 ≤ N) (hgN : avgNorm (ENNReal.ofReal q) z (2 * r) g ≤ ENNReal.ofReal N) :
    holderNorm (99 / 100) z r (fun y => r • e y) ≤ ENNReal.ofReal (24 * C₀ * N) := by
  have hq0 : 0 < q := by linarith
  have h2q : 2 / q ≤ 1 / 100 := by rw [div_le_iff₀ hq0]; linarith
  have h2q0 : 0 < 2 / q := by positivity
  have hG : ContDiff ℝ 1 fun y => r • e y := he.const_smul r
  have hθ' : ContDiff ℝ 1 θ := hθ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  set F : Plane → Plane := fun y => θ y • r • e y with hF
  have hF1 : ContDiff ℝ 1 F := hθ'.smul hG
  have hFc : HasCompactSupport F := hθ.compact.smul_right
  have hFz : ∀ x ∉ openSquare z (2 * r), F =ᶠ[𝓝 x] 0 := fun x hx => by
    have h1 : x ∉ tsupport θ := fun h => hx (hθ.support h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
    simp [hF, hy]
  have hQ := (Norms.isOpen_openSquare z (2 * r)).measurableSet
  -- the norms of the divergence and of the curl
  have key : ∀ D : Plane → ℝ, Continuous D → (∀ x ∉ openSquare z (2 * r), D x = 0) →
      (∀ x ∈ openSquare z (2 * r), |D x| ≤ r⁻¹ * g x) →
      (eLpNorm D (ENNReal.ofReal q) volume).toReal ≤ r⁻¹ * ((2 * r) ^ (2 / q) * N) := by
    intro D hD h0 h1
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← eLpNorm_restrict_eq_of_support_subset (s := openSquare z (2 * r)) hD.aestronglyMeasurable
      fun x hx => by by_contra h; exact hx (h0 x h)]
    calc _ ≤ eLpNorm (r⁻¹ • g) (ENNReal.ofReal q) (volume.restrict (openSquare z (2 * r))) := by
          refine eLpNorm_mono_ae hD.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hQ] with x hx
          rw [Real.norm_eq_abs]
          exact (h1 x hx).trans (le_abs_self _)
      _ ≤ ‖r⁻¹‖ₑ * eLpNorm g (ENNReal.ofReal q) (volume.restrict (openSquare z (2 * r))) :=
          eLpNorm_const_smul_le
      _ ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal ((2 * r) ^ (2 / q)) * ENNReal.ofReal N) := by
          rw [eLpNorm_restrict_eq hq0 (by positivity), Real.enorm_eq_ofReal (by positivity)]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hpt : ∀ x, |divergence F x| ≤ |divergence (fun y => r • e y) x| +
      2 * (C₁ / r) * ‖r • e x‖ ∧ |curl F x| ≤ |curl (fun y => r • e y) x| +
      2 * (C₁ / r) * ‖r • e x‖ := fun x =>
    abs_divergence_smul_le (hθ'.differentiable one_ne_zero x) (hG.differentiable one_ne_zero x)
      (abs_le.2 ⟨by linarith [(hθ1 x).1], (hθ1 x).2⟩) (hθd x)
  have hdc : ∀ i j : Fin 2, Continuous fun x => fderiv ℝ F x (EuclideanSpace.single i 1) j :=
    fun i j => (by fun_prop : Continuous fun v : Plane => v j).comp
      ((hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hd := key (divergence F) ((hdc 0 0).add (hdc 1 1)) (fun x hx => by
      simp [divergence, (hFz x hx).fderiv_eq]) fun x hx => (hpt x).1.trans (hg x hx).1
  have hc := key (curl F) ((hdc 0 1).sub (hdc 1 0)) (fun x hx => by
      simp [curl, (hFz x hx).fderiv_eq]) fun x hx => (hpt x).2.trans (hg x hx).2
  -- the increments of the field
  have hinc : ∀ x x', ‖F x - F x'‖ ≤ 4 * C₀ * N * (‖x - x'‖ / r) ^ (1 - 2 / q) := fun x x' => by
    refine (hH F hF1 hFc x x').trans ?_
    have h2 : (2 : ℝ) ^ (2 / q) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / q) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc _ ≤ C₀ * ‖x - x'‖ ^ (1 - 2 / q) * (r⁻¹ * ((2 * r) ^ (2 / q) * N) +
          r⁻¹ * ((2 * r) ^ (2 / q) * N)) := by gcongr
      _ = 2 * 2 ^ (2 / q) * (C₀ * N * ‖x - x'‖ ^ (1 - 2 / q)) * (r⁻¹ * r ^ (2 / q)) := by
          rw [Real.mul_rpow (by norm_num) hr.le]; ring
      _ = 2 * 2 ^ (2 / q) * (C₀ * N * ‖x - x'‖ ^ (1 - 2 / q)) * (r ^ (1 - 2 / q))⁻¹ := by
          congr 1
          rw [← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr]
          congr 1; ring
      _ ≤ 2 * 2 * (C₀ * N * ‖x - x'‖ ^ (1 - 2 / q)) * (r ^ (1 - 2 / q))⁻¹ := by gcongr
      _ = _ := by rw [Real.div_rpow (norm_nonneg _) hr.le]; ring
  have hFe : ∀ x ∈ openSquare z r, F x = r • e x := fun x hx => by simp [hF, hθr x hx]
  have hle : ∀ v : Plane, (∀ i, |v i| ≤ 3 / 2 * r) → ‖v‖ ≤ 3 * r := fun v hv => by
    have e : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) := by
      ext i; fin_cases i <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    linarith [hv 0, hv 1]
  have hexp : 0 ≤ 1 - 2 / q := by linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t ≤ 3 → t ^ (1 - 2 / q) ≤ 3 * t ^ (99 / 100 : ℝ) := fun t ht ht3 => by
    rcases ht.eq_or_lt with rfl | ht0
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]; norm_num
    calc t ^ (1 - 2 / q) = t ^ (1 - 2 / q - 99 / 100) * t ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
      _ ≤ 3 * t ^ (99 / 100 : ℝ) := by
          gcongr
          calc _ ≤ (3 : ℝ) ^ (1 - 2 / q - 99 / 100) :=
                Real.rpow_le_rpow ht ht3 (by linarith)
            _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := Real.rpow_one 3
  have hK : 0 ≤ 12 * C₀ * N := by positivity
  refine (holderNorm_le_of_bounds hr (by norm_num) hK (fun x hx => ?_) fun x hx y hy => ?_).trans
    (le_of_eq (by congr 1; ring))
  · -- a point at which the cut-off field vanishes
    set x' : Plane := z + EuclideanSpace.single 0 r with hx'
    have hx'0 : F x' = 0 := (hFz x' fun h => by
      have := h 0
      simp [hx', abs_of_pos hr] at this).eq_of_nhds
    have h1 := hinc x x'
    rw [hx'0, sub_zero, hFe x hx] at h1
    have h4 : ‖x - x'‖ / r ≤ 3 := by
      rw [div_le_iff₀ hr]
      refine hle _ fun i => ?_
      have h5 := hx i
      have h6 : |(EuclideanSpace.single (0 : Fin 2) r : Plane) i| ≤ r := by
        fin_cases i <;> simp [abs_of_pos hr, hr.le]
      have e : (x - x') i = (x i - z i) - (EuclideanSpace.single (0 : Fin 2) r : Plane) i := by
        simp [hx']; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    calc _ ≤ 4 * C₀ * N * 3 := by
          refine h1.trans ?_
          gcongr
          calc _ ≤ (3 : ℝ) ^ (1 - 2 / q) := Real.rpow_le_rpow (by positivity) h4 hexp
            _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := Real.rpow_one 3
      _ = _ := by ring
  · have h1 := hinc x y
    rw [hFe x hx, hFe y hy] at h1
    have h4 : ‖x - y‖ / r ≤ 3 := by
      rw [div_le_iff₀ hr]
      refine hle _ fun i => ?_
      have h5 := abs_sub_le (x i) (z i) (y i)
      have h6 := hx i
      have h7 := hy i
      rw [abs_sub_comm] at h7
      rw [PiLp.sub_apply]
      linarith
    calc _ ≤ 4 * C₀ * N * (3 * (‖x - y‖ / r) ^ (99 / 100 : ℝ)) := by
          refine h1.trans ?_
          gcongr
          exact h3 _ (by positivity) h4
      _ = _ := by ring

end DensAv

open DensAv

/-- `u.s910.hoelder`, §10.4. -/
theorem Density.ResidualHolder.proof : Density.ResidualHolder.Stmt := by
  have hL := Excess.LocalGauge.proof
  intro q hq
  have hq0 : 0 < q := by linarith
  obtain ⟨C₀', hH'⟩ := Bg.FieldHolder.proof q (by linarith)
  obtain ⟨C₀, hC₀, hH⟩ : ∃ C₀, 0 < C₀ ∧ ∀ F : Plane → Plane, ContDiff ℝ 1 F →
      HasCompactSupport F → ∀ x x', ‖F x - F x'‖ ≤ C₀ * ‖x - x'‖ ^ (1 - 2 / q) *
        ((eLpNorm (divergence F) (ENNReal.ofReal q) volume).toReal +
          (eLpNorm (curl F) (ENNReal.ofReal q) volume).toReal) :=
    ⟨|C₀'| + 1, by positivity, fun F h1 h2 x x' => (hH' F h1 h2 x x').trans (by
      gcongr; linarith [le_abs_self C₀'])⟩
  obtain ⟨Cn, hcut⟩ := Bg.Cutoff.proof
  set C₁ := |Cn 1| with hC₁
  have hC₁0 : 0 ≤ C₁ := abs_nonneg _
  refine ⟨24 * C₀ * (1 + 2 * C₁), fun η r b z hη hr => ?_⟩
  set ρ := density η b r
  set k := stream η b r
  set f : Plane → Plane := fun y => r • residual η b r y with hf
  set S := avgNorm (ENNReal.ofReal q) z (2 * r) f +
    avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => ρ y - 1) +
    avgNorm (ENNReal.ofReal q) z (2 * r) k with hS
  have hc : 0 < 24 * C₀ * (1 + 2 * C₁) := by positivity
  rcases eq_or_ne S ∞ with hStop | hStop
  · rw [hStop, ENNReal.mul_top (by simpa using hc)]; exact le_top
  have he : ContDiff ℝ 1 (residual η b r) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    have hx : x ∈ openSquare x 1 := fun i => by simp
    exact (hL η r b hη hr x 1 one_pos).contDiffOn.contDiffAt
      ((Norms.isOpen_openSquare x 1).mem_nhds hx)
  have g := hL η r b hη hr z (2 * r) (by positivity)
  obtain ⟨θ, hθ, hθ1, hθr, hθd⟩ := hcut z r (2 * r) hr.le (by linarith)
  have hρm := (g.isCoeff.aestronglyMeasurable_rho.sub
    (aestronglyMeasurable_const (b := (1 : ℝ)))).smul_measure (volume (openSquare z (2 * r)))⁻¹
  have hkm := g.isCoeff.aestronglyMeasurable_k.smul_measure (volume (openSquare z (2 * r)))⁻¹
  have hfc : Continuous f := he.continuous.const_smul r
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hr2 : 0 < r ^ 2 := by positivity
  have hgN : avgNorm (ENNReal.ofReal q) z (2 * r)
      (fun x => |ρ x - 1| + |k x| + 2 * C₁ * ‖f x‖) ≤ ENNReal.ofReal ((1 + 2 * C₁) * S.toReal) := by
    calc _ ≤ avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => |ρ x - 1|) +
          avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => |k x|) +
          avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => 2 * C₁ * ‖f x‖) :=
          (eLpNorm_add_le hq1).trans (add_le_add_left (eLpNorm_add_le hq1) _)
      _ = avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => ρ x - 1) +
          avgNorm (ENNReal.ofReal q) z (2 * r) k +
          ENNReal.ofReal (2 * C₁) * avgNorm (ENNReal.ofReal q) z (2 * r) f := by
          have a1 : avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => |ρ x - 1|) =
              avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => ρ x - 1) := eLpNorm_norm _ hρm
          have a2 : avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => |k x|) =
              avgNorm (ENNReal.ofReal q) z (2 * r) k := eLpNorm_norm _ hkm
          have a3 : avgNorm (ENNReal.ofReal q) z (2 * r) (fun x => ‖f x‖) =
              avgNorm (ENNReal.ofReal q) z (2 * r) f := eLpNorm_norm _ hfc.aestronglyMeasurable
          have a4 := Norms.avgNorm_const_smul (z := z) (l := 2 * r) (ENNReal.ofReal q) (2 * C₁)
            fun x => ‖f x‖
          simp only [smul_eq_mul] at a4
          rw [a1, a2, a4, a3, Real.enorm_eq_ofReal (by positivity)]
      _ ≤ S + ENNReal.ofReal (2 * C₁) * S := by
          refine add_le_add (by rw [hS, add_assoc]; exact le_add_self) ?_
          gcongr
          rw [hS, add_assoc]; exact le_self_add
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := 1 + 2 * C₁) (by positivity), ENNReal.ofReal_toReal hStop,
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  have hcs : ∀ x, fderiv ℝ f x = r • fderiv ℝ (residual η b r) x := fun x =>
    ((he.differentiable one_ne_zero x).hasFDerivAt.const_smul r).fderiv
  have hmain := residual_bounds (C₁ := C₁) hq hC₀.le hH hr hθ hθ1
    (fun x hx => hθr x fun i => (hx i).le)
    (fun x => ?_) he (g := fun x => |ρ x - 1| + |k x| + 2 * C₁ * ‖f x‖) (fun x hx => ?_)
    (N := (1 + 2 * C₁) * S.toReal) (by positivity) hgN
  · refine hmain.trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hStop]
  · have h1 := hθd 1 x
    rw [norm_iteratedFDeriv_one, pow_one, show 2 * r - r = r by ring] at h1
    exact h1.trans (by gcongr; exact le_abs_self _)
  · have h1 : divergence f x = r⁻¹ * (ρ x - 1) := by
      rw [← g.divergence_eq x hx]
      simp only [divergence, hcs, smul_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    have h2 : curl f x = r⁻¹ * k x := by
      have e2 : r ^ 2 * curl (residual η b r) x = k x := g.curl_eq x hx
      rw [← e2]
      simp only [curl, hcs, smul_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    change |divergence f x| + 2 * (C₁ / r) * ‖f x‖ ≤ _ ∧ |curl f x| + 2 * (C₁ / r) * ‖f x‖ ≤ _
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos hr']
    have h3 := mul_nonneg hr'.le (abs_nonneg (ρ x - 1))
    have h4 := mul_nonneg hr'.le (abs_nonneg (k x))
    have h5 : 2 * (C₁ / r) * ‖f x‖ = r⁻¹ * (2 * C₁ * ‖f x‖) := by ring
    rw [h5]
    constructor <;> nlinarith

end PlanarDrift
