module

public import PlanarDrift.Proofs.Elliptic.Interior.Cutoff
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `TK.CaccioppoliStep` (`u.TK.caccioppoli`), Step 2 of Proposition 6.7, §6.4. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace InteriorAux

open Norms

/-- The product rule and duality, §6.4, with bounds `Y` and `X` of the two pairs of norms. -/
theorem exists_energy_le (hP : TK.Product.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L s t : ℝ)
    (ρ k : Plane → ℝ), 0 < L → 2 ≤ s → s < t → t < 3 → IsCoeff (openSquare z (t * L)) ρ k →
    ∀ (f : Plane → ℝ) (p : Plane → Plane) (X Y : ℝ), 0 ≤ X → 0 ≤ Y →
      IsH1 (openSquare z (t * L)) f p →
      funNorm (1 / 10) z (t * L) f p + ENNReal.ofReal (t * L) *
        negNorm (1 / 10) z (t * L) (flux ρ k p) ≤ ENNReal.ofReal X →
      divNorm (1 / 10) z (t * L) (flux ρ k p) + posNorm (1 / 10) z (t * L) f ≤ ENNReal.ofReal Y →
      energyNorm (openSquare z (s * L)) ρ p ^ 2 ≤ C / (t - s) ^ 2 * (X * Y) := by
  obtain ⟨C₁, hC₁, hP⟩ := exists_products hP (s := 1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hcut⟩ := exists_cutoff
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨1 + C₁ * C₂ + C₂ + C₁ * C₂, by positivity, ?_⟩
  intro z L s t ρ k hL hs hst ht hc f p X Y hX hY hf hbX hbY
  obtain ⟨ζ, hζ, hζ01, hζ1, hζg, hζh, hζh'⟩ := hcut z L s t hL hs hst ht
  have hτ : 0 < t - s := by linarith
  have hτ1 : t - s ≤ 1 := by linarith
  have hl : 0 < t * L := by have : 0 < t := by linarith
                            positivity
  have hsub : openSquare z (s * L) ⊆ openSquare z (t * L) := Hoelder.openSquare_mono z (by gcongr)
  set l := t * L
  set V := openSquare z l
  set F := flux ρ k p
  have hp := hf.gradMemLp
  have hFm : MemLp F 2 (volume.restrict V) := hc.memLp_flux hp
  have hw := hf.mul_cutoff (isOpen_openSquare z l) hζ
  have m1 : MemLp (fun x => ζ x • p x) 2 (volume.restrict V) := by
    refine hp.of_le (hζ.continuous.aestronglyMeasurable.smul hp.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζ01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ01 x).2
  have m2 : MemLp (fun x => f x • ∇ ζ x) 2 (volume.restrict V) := by
    refine hf.memLp.of_le_mul (c := C₂ / ((t - s) * l))
      (hf.memLp.aestronglyMeasurable.smul hζ.continuous_gradient.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hζg x) (norm_nonneg _)
  have hXf : avgNorm 2 z l f ≤ ENNReal.ofReal X := (le_self_add.trans le_self_add).trans hbX
  have hXp : ENNReal.ofReal l * negNorm (1 / 10) z l p ≤ ENNReal.ofReal X :=
    (le_add_self.trans le_self_add).trans hbX
  have hXF : ENNReal.ofReal l * negNorm (1 / 10) z l F ≤ ENNReal.ofReal X :=
    le_add_self.trans hbX
  have hYf : posNorm (1 / 10) z l f ≤ ENNReal.ofReal Y := le_add_self.trans hbY
  -- the test function
  have hfun : (funNorm (1 / 10) z l (fun x => ζ x * f x)
      (fun x => ζ x • p x + f x • ∇ ζ x)).toReal ≤ (1 + C₁ * C₂ + C₂) / (t - s) * X := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have a1 : avgNorm 2 z l (fun x => ζ x * f x) ≤ ENNReal.ofReal X := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := squareMeasure z l) (p := 2) (c := 1)
        (f := fun x => ζ x * f x) (g := f)
        (hw.memLp.aestronglyMeasurable.smul_measure _) (.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hζ01 x).1]
          exact mul_le_mul_of_nonneg_right (hζ01 x).2 (norm_nonneg _))
      rw [ENNReal.ofReal_one, one_mul] at h
      exact h.trans hXf
    have a2 : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => ζ x • p x) ≤
        ENNReal.ofReal (C₁ * (C₂ / (t - s)) * X) := by
      refine (mul_le_mul_right ((hP z l _ hl).2.2 ζ p hζh) _).trans ?_
      rw [mul_left_comm, ENNReal.ofReal_mul (by positivity) (q := X)]
      exact mul_le_mul_right hXp _
    have a3 : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => f x • ∇ ζ x) ≤
        ENNReal.ofReal (C₂ / (t - s) * X) := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := squareMeasure z l) (p := 2)
        (c := C₂ / ((t - s) * l)) (f := fun x => f x • ∇ ζ x) (g := f)
        (m2.aestronglyMeasurable.smul_measure _) (.of_forall fun x => by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hζg x) (norm_nonneg _))
      refine (mul_le_mul_right ((negNorm_le_avgNorm hl _ m2).trans h) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul (by positivity) (q := X)]
      refine mul_le_mul' (le_of_eq ?_) hXf
      congr 1; field_simp
    refine (add_le_add a1 ((mul_le_mul_right (negNorm_add_le _ m1 m2) _).trans
      ((mul_add _ _ _).trans_le (add_le_add a2 a3)))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hX (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 1 ≤ 1 / (t - s) := (one_le_div hτ).2 hτ1
    have e2 : X ≤ 1 / (t - s) * X := le_mul_of_one_le_left hX e1
    calc _ ≤ 1 / (t - s) * X + (C₁ * (C₂ / (t - s)) * X + C₂ / (t - s) * X) := by gcongr
      _ = _ := by ring
  have b1 := le_of_divNorm_le hl hY (le_self_add.trans hbY) hw
  -- the commutator
  have b2 : |∫ x in V, ⟪F x, f x • ∇ ζ x⟫| ≤ C₁ * C₂ / (t - s) ^ 2 * (X * Y) := by
    have h1 := (hP z l _ hl).1 (∇ ζ) f hζh'
    have htop : posNorm (1 / 10) z l (fun x => f x • ∇ ζ x) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hYf)) h1
    have h2 := DualAux.abs_pairing_le hl (1 / 10) (G := F) htop
    have e : ∫ x in V, ⟪F x, f x • ∇ ζ x⟫ = l ^ 2 * ⨍ x in V, ⟪F x, f x • ∇ ζ x⟫ := by
      rw [setAverage_eq_integral, NormsGrid.integral_squareMeasure z hl, smul_eq_mul,
        mul_inv_cancel_left₀ (by positivity)]
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal (l ^ 2) * (negNorm (1 / 10) z l F *
          (ENNReal.ofReal (C₁ * (C₂ / ((t - s) ^ 2 * l))) * ENNReal.ofReal Y)) :=
          mul_le_mul_right (h2.trans (mul_le_mul_right (h1.trans (mul_le_mul_right hYf _)) _)) _
      _ = (ENNReal.ofReal l * negNorm (1 / 10) z l F) *
          (ENNReal.ofReal (l * (C₁ * (C₂ / ((t - s) ^ 2 * l)))) * ENNReal.ofReal Y) := by
          rw [pow_two l, ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hl.le]; ring
      _ ≤ ENNReal.ofReal X *
          (ENNReal.ofReal (l * (C₁ * (C₂ / ((t - s) ^ 2 * l)))) * ENNReal.ofReal Y) :=
          mul_le_mul_left hXF _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hX]
          congr 1; field_simp
  -- the energy
  have hρ := DualAux.ae_rho_nonneg hc
  have hint : Integrable (fun x => ⟪F x, ζ x • p x⟫) (volume.restrict V) := integrable_inner hFm m1
  have heq : ∀ x, ⟪F x, ζ x • p x⟫ = ζ x * (ρ x * ‖p x‖ ^ 2) := fun x => by
    rw [real_inner_smul_right, DirichletAux.inner_flux_self]
  have b0 : energyNorm (openSquare z (s * L)) ρ p ^ 2 ≤ ∫ x in V, ⟪F x, ζ x • p x⟫ := by
    rw [energyNorm_sq (hc.mono hsub)]
    have hm := (isOpen_openSquare z (s * L)).measurableSet
    calc _ = ∫ x in openSquare z (s * L), ⟪F x, ζ x • p x⟫ := by
          refine setIntegral_congr_fun hm fun x hx => ?_
          simp only [hζ1 x hx, one_smul]; rfl
      _ ≤ _ := by
          refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
          filter_upwards [hρ] with x hx
          rw [heq]
          exact mul_nonneg (hζ01 x).1 (by positivity)
  have hsplit : ∫ x in V, ⟪F x, ζ x • p x + f x • ∇ ζ x⟫ =
      (∫ x in V, ⟪F x, ζ x • p x⟫) + ∫ x in V, ⟪F x, f x • ∇ ζ x⟫ := by
    rw [← integral_add hint (integrable_inner hFm m2)]
    simp only [inner_add_right]
  rw [hsplit] at b1
  have b3 := mul_le_mul_of_nonneg_left hfun hY
  have e1 : 1 / (t - s) ≤ 1 / (t - s) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hτ 2) (pow_le_of_le_one hτ.le hτ1 two_ne_zero)
  have e2 : Y * ((1 + C₁ * C₂ + C₂) / (t - s) * X) ≤
      (1 + C₁ * C₂ + C₂) / (t - s) ^ 2 * (X * Y) := by
    have : 0 ≤ (1 + C₁ * C₂ + C₂) * (X * Y) := by positivity
    calc _ = (1 + C₁ * C₂ + C₂) * (X * Y) * (1 / (t - s)) := by ring
      _ ≤ (1 + C₁ * C₂ + C₂) * (X * Y) * (1 / (t - s) ^ 2) := by gcongr
      _ = _ := by ring
  have b4 := (neg_abs_le (∫ x in V, ⟪F x, f x • ∇ ζ x⟫))
  calc _ ≤ (1 + C₁ * C₂ + C₂) / (t - s) ^ 2 * (X * Y) + C₁ * C₂ / (t - s) ^ 2 * (X * Y) := by
        linarith
    _ = _ := by ring

/-- The choice of `ε` as a multiple of `τ²`, §6.4. -/
lemma caccioppoli_numeric {A C D Z M τ : ℝ} (hA : 0 < A) (hC : 0 < C) (hD : D = 1 + 8 * A * C)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    A / τ ^ 2 * (C * (Z + M) * (τ ^ 2 / D * Z + C * (τ ^ 2 / D) ^ (-C) * M)) ≤
      1 / 2 * Z ^ 2 + (1 + 4 * (A * C ^ 2 * D ^ C) ^ 2 + A * C ^ 2 * D ^ C) *
        τ ^ (-(4 + 4 * C)) * M ^ 2 := by
  have hD0 : 0 < D := by rw [hD]; positivity
  set W := A * C ^ 2 * D ^ C with hW
  have hW0 : 0 ≤ W := by positivity
  set T := τ ^ (-(2 + 2 * C)) with hT
  have hT1 : 1 ≤ T := one_le_rpow_neg hτ hτ1 (by positivity)
  have e1 : (τ ^ 2 / D) ^ (-C) = D ^ C * τ ^ (-(2 * C)) := by
    rw [Real.div_rpow (by positivity) hD0.le, Real.rpow_neg hD0.le, div_inv_eq_mul, mul_comm,
      ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 2; push_cast; ring
  have e2 : τ ^ (-(2 * C)) = T * τ ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_add hτ]
    congr 1; push_cast; ring
  have e3 : τ ^ (-(4 + 4 * C)) = T ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1; push_cast; ring
  have e4 : A * C / D ≤ 1 / 8 := by
    rw [div_le_iff₀ hD0, hD]; linarith only [mul_pos hA hC]
  have e5 : A / τ ^ 2 * (C * (Z + M) * (τ ^ 2 / D * Z + C * (τ ^ 2 / D) ^ (-C) * M)) =
      A * C / D * ((Z + M) * Z) + W * T * ((Z + M) * M) := by
    rw [e1, e2, hW]; field_simp
  have e6 : A * C / D * ((Z + M) * Z) ≤ 1 / 8 * ((Z + M) * Z) :=
    mul_le_mul_of_nonneg_right e4 (by positivity)
  have hWT : W * T ≤ W * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hT1 two_ne_zero) hW0
  have e7 : W * T * M ^ 2 ≤ W * T ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hWT (sq_nonneg M)
  have e8 : M ^ 2 ≤ T ^ 2 * M ^ 2 := le_mul_of_one_le_left (sq_nonneg M) (one_le_pow₀ hT1)
  rw [e5, e3]
  linarith only [e6, e7, e8, sq_nonneg (Z - M), sq_nonneg (Z / 4 - 2 * (W * T * M)),
    sq_nonneg Z, sq_nonneg M]

end InteriorAux

open Norms InteriorAux

/-- `u.TK.caccioppoli`, Step 2 of Proposition 6.7, §6.4. -/
theorem TK.CaccioppoliStep.proof_of (hS : TK.SquaresCover.Stmt)
    (hA : TK.Absorbed.Stmt) : TK.CaccioppoliStep.Stmt := by
  intro K₀
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKK : ENNReal.ofReal K₀ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨Cs, hCs, hS⟩ := restrict_excess hS
  obtain ⟨Cr, hCr, hR⟩ := restrict_norms TK.GridChange.proof (s := 1 / 10) (m := 2) (by norm_num)
    (by norm_num) one_le_two
  obtain ⟨C, hC, hA⟩ := hA ((Cs + 3) * K)
  obtain ⟨A, hA0, hen⟩ := exists_energy_le TK.Product.proof
  set D := 1 + 8 * A * C with hD
  have hD0 : 0 < D := by positivity
  set c := (1 + 4 * (A * C ^ 2 * D ^ C) ^ 2 + A * C ^ 2 * D ^ C) * (3 * Cr) ^ 2
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + (4 + 4 * C), by positivity, ?_⟩
  intro z L σ ρ k e hL hc hσ hex he c₁ c₂ c₃ h1 h2 h3 g f p M hM hf hsol hfg s t hs hst ht
  have ht0 : 0 < t := by linarith
  have hl : 0 < t * L := by positivity
  have hll : t * L ≤ 3 * L := mul_le_mul_of_nonneg_right ht.le hL.le
  have h32 : 3 * L ≤ 2 * (t * L) := by
    linarith only [mul_le_mul_of_nonneg_right (hs.trans hst.le) hL.le, hL]
  have hsub : openSquare z (t * L) ⊆ openSquare z (3 * L) := Hoelder.openSquare_mono z hll
  have hτ : 0 < t - s := by linarith
  have hτ1 : t - s ≤ 1 := by linarith
  have hexW : excess z (t * L) ρ k σ ≤ ENNReal.ofReal ((Cs + 3) * K) :=
    (hS z z (3 * L) (t * L) σ K ρ k hl h32 (by linarith only [hσ.1]) hK hsub (by positivity)
      hc (hex.trans hKK)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith only) hK))
  have heW : ENNReal.ofReal (t * L) * holderNorm (1 / 8) z (t * L) e ≤
      ENNReal.ofReal ((Cs + 3) * K) := by
    calc _ ≤ ENNReal.ofReal (3 * L) * holderNorm (1 / 8) z (3 * L) e :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hll)
            (holderNorm_restrict (by norm_num) hl.le hll hsub e)
      _ = ENNReal.ofReal 3 * (ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal K := mul_le_mul_right (he.trans hKK) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by linarith only [hCs]) hK)
  have hfgW : avgNorm 2 z (t * L) f + ENNReal.ofReal (t * L) * posNorm (1 / 10) z (t * L) g ≤
      ENNReal.ofReal (3 * Cr * M) := by
    have a1 : avgNorm 2 z (t * L) f ≤ ENNReal.ofReal (3 * Cr) * avgNorm 2 z (3 * L) f := by
      refine (avgNorm_restrict (by positivity) hl hsub f).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal ?_) _)
      rw [mul_div_mul_right _ _ hL.ne', div_le_iff₀ ht0]
      have : 1 ≤ Cr * t :=
        one_le_mul_of_one_le_of_one_le (one_le_two.trans hCr) (by linarith only [hs, hst])
      linarith only [this]
    have a2 : ENNReal.ofReal (t * L) * posNorm (1 / 10) z (t * L) g ≤
        ENNReal.ofReal (3 * Cr) * (ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g) := by
      calc _ ≤ ENNReal.ofReal (3 * L) * (ENNReal.ofReal Cr * posNorm (1 / 10) z (3 * L) g) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hll)
              (hR Plane z z (3 * L) (t * L) hl hll h32 hsub g).1
        _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]; ring
    refine (add_le_add a1 a2).trans ?_
    rw [← mul_add, ENNReal.ofReal_mul (by positivity) (q := M)]
    exact mul_le_mul_right hfg _
  have hfW : IsH1 (openSquare z (t * L)) f p := hf z _ (closure_square_subset z (by gcongr))
  have hM' : 0 ≤ 3 * Cr * M := by positivity
  have h3W : |c₃| * (t * L) ^ 2 ≤ 90 :=
    calc |c₃| * (t * L) ^ 2 = t ^ 2 * (|c₃| * L ^ 2) := by ring
      _ ≤ 3 ^ 2 * 10 := mul_le_mul (pow_le_pow_left₀ ht0.le ht.le 2) h3
          (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      _ = 90 := by norm_num
  obtain ⟨b1, b2⟩ := hA z (t * L) σ ρ k e hl (hc.mono hsub) hσ hexW heW c₁ c₂ c₃ h1 h2 h3W
    g f p _ hM' hfW (weakSol_restrict hll hsol) hfgW
  have hq : 0 < (t - s) ^ 2 / D := by positivity
  have hq1 : (t - s) ^ 2 / D ≤ 1 := by
    rw [div_le_one hD0]
    have : 0 ≤ 8 * A * C := by positivity
    exact (pow_le_one₀ hτ.le hτ1).trans (by linarith only [hD, this])
  have b2 := b2 _ hq hq1
  have hZ := energyNorm_nonneg (openSquare z (t * L)) ρ p
  refine (hen z L s t ρ k hL hs hst ht (hc.mono hsub) f p _ _ (by positivity) (by positivity) hfW
    b1 b2).trans ((caccioppoli_numeric hA0 hC hD hZ hM' hτ hτ1).trans ?_)
  refine add_le_add le_rfl ?_
  have hpow : (t - s) ^ (-(4 + 4 * C)) ≤ (t - s) ^ (-(c + (4 + 4 * C))) :=
    rpow_neg_mono hτ hτ1 (by linarith)
  calc _ = c * (t - s) ^ (-(4 + 4 * C)) * M ^ 2 := by simp only [c]; ring
    _ ≤ (c + (4 + 4 * C)) * (t - s) ^ (-(c + (4 + 4 * C))) * M ^ 2 := by gcongr; linarith

end PlanarDrift
