module

public import PlanarDrift.Proofs.Bg.FracNorms.Cells
public import PlanarDrift.Proofs.Elliptic.Norms.Interpolation
public import PlanarDrift.Proofs.Flow.Space.Basic

/-! `Flow.SpaceBasic.Stmt` (`b.s7.localspace`, §7.1): an element of the completion of `H¹`
for the norm of `H^{9/10}` is determined by its function.

If `f_n → 0` in `L²` and `f_n` is a Cauchy sequence for the norm of `H^{9/10}`, then `∇f_n → 0` in
the norm of order `-1/9`, by interpolation. A test field `Ψ` of order `1/10` is replaced by its
averages `Ψ_i`, whose norm is not larger and whose norm of order `1/9` is finite. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowSpace

variable {z : Plane} {l : ℝ}

/-- The averages over cells do not increase the norm of positive order. -/
theorem posNorm_cellMean_le_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hl : 0 < l) (s : ℝ) {Ψ : Plane → E}
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    posNorm s z l (cellMean z l i Ψ) ≤ posNorm s z l Ψ := by
  have hM := Bg.CellMean.proof
  obtain ⟨-, h2, h3, h4, -, -⟩ := hM E z l Ψ Ψ hl hΨ hΨ
  refine ENNReal.rpow_le_rpow (add_le_add ?_ ?_) (by norm_num)
  · gcongr
    exact FracNorms.avgNorm_cellMean_le hM hl hΨ i
  · refine ENNReal.tsum_le_tsum fun j => ?_
    gcongr
    rcases le_total i j with hij | hij
    · have h : (fun x => cellMean z l i Ψ x - cellMean z l j (cellMean z l i Ψ) x) =ᵐ[volume]
          fun _ => (0 : E) := by
        filter_upwards [h4 i j hij] with x hx
        rw [hx, sub_self]
      rw [FracNorms.avgNorm_congr h]
      simp [avgNorm]
    · have h : (fun x => cellMean z l i Ψ x - cellMean z l j (cellMean z l i Ψ) x) =ᵐ[volume]
          cellMean z l i (fun x => Ψ x - cellMean z l j Ψ x) := by
        rw [FracNorms.cellMean_sub Bg.Cells.proof hl i hΨ (h2 j).1, h3 j i hij]
        filter_upwards [h4 j i hij] with x hx
        rw [hx]
      rw [FracNorms.avgNorm_congr h]
      exact FracNorms.avgNorm_cellMean_le hM hl (hΨ.sub (h2 j).1) i

/-- The pairing is at most the product of the norms of `L²`. -/
theorem ofReal_pairing_le (hl : 0 < l) {G Ψ : Plane → Plane}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) ≤ avgNorm 2 z l G * avgNorm 2 z l Ψ := by
  have h1 := (Norms.memLp_squareMeasure_iff hl).2 hG
  have h2 := (Norms.memLp_squareMeasure_iff hl).2 hΨ
  rw [Norms.setAverage_eq_integral]
  have e : ∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l = ⟪h1.toLp G, h2.toLp Ψ⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x a b
    rw [a, b]
  rw [e]
  refine (ENNReal.ofReal_le_ofReal (real_inner_le_norm _ _)).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), Lp.norm_toLp, Lp.norm_toLp,
    ENNReal.ofReal_toReal h1.eLpNorm_ne_top, ENNReal.ofReal_toReal h2.eLpNorm_ne_top]
  exact le_rfl

theorem ofReal_average_add_le {G H Ψ : Plane → Plane}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hH : MemLp H 2 (volume.restrict (openSquare z l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x + H x, Ψ x⟫) ≤
      ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) +
        ENNReal.ofReal (⨍ x in openSquare z l, ⟪H x, Ψ x⟫) := by
  simp only [inner_add_left]
  rw [Norms.average_add' (Norms.integrable_inner hG hΨ) (Norms.integrable_inner hH hΨ)]
  exact ENNReal.ofReal_add_le

private theorem exists_small {X : ℝ≥0∞} (hX : X ≠ ∞) {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ENNReal.ofReal t * X ≤ ENNReal.ofReal d := by
  lift X to NNReal using hX
  refine ⟨min 1 (d / (X + 1)), by positivity, min_le_left _ _, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc min 1 (d / ((X : ℝ) + 1)) * X ≤ d / ((X : ℝ) + 1) * (X + 1) := by
        gcongr
        · exact min_le_right _ _
        · linarith
    _ = d := by field_simp

/-- The key step: a function in `H¹` which is close in the norm of `H^{9/10}` to functions with
arbitrarily small norms in `L²` has a small norm. -/
theorem negNorm_le_of_approx (hl : 0 < l) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) f p) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (H : ∀ ρ : ℝ, 0 < ρ → ∃ (f' : Plane → ℝ) (p' : Plane → Plane), IsH1 (openSquare z l) f' p' ∧
      ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => p x - p' x) ≤ ε ∧
      avgNorm 2 z l f' ≤ ENNReal.ofReal ρ) :
    ENNReal.ofReal l * negNorm (1 / 10) z l p ≤ ε := by
  obtain ⟨C, hC, hI⟩ := TK.Interpolation.proof (1 / 10) (1 / 9) (by norm_num) (by norm_num)
    (by norm_num)
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hpn := Norms.negNorm_ne_top hl (1 / 10) h.gradMemLp
  set M : ℝ≥0∞ := ENNReal.ofReal l * negNorm (1 / 10) z l p + ε with hM
  have hMt : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpn, hε⟩
  rw [negNorm, ENNReal.mul_iSup]
  refine iSup_le fun Ψ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hΨ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hΨ1 => ?_
  obtain ⟨-, h2, -, -, -, h6⟩ := Bg.CellMean.proof Plane z l Ψ Ψ hl hΨ hΨ
  -- the bound for the averages
  have key : ∀ i, ENNReal.ofReal l * ENNReal.ofReal (⨍ x in openSquare z l,
      ⟪p x, cellMean z l i Ψ x⟫) ≤ ε := by
    intro i
    have hΨi := (h2 i).1
    have hP1 : posNorm (1 / 10) z l (cellMean z l i Ψ) ≤ 1 :=
      (posNorm_cellMean_le_self hl _ hΨ i).trans hΨ1
    have hP2 : posNorm (1 / 9) z l (cellMean z l i Ψ) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((Norms.memLp_squareMeasure_iff hl).2 hΨi).eLpNorm_ne_top)
        (FracNorms.posNorm_cellMean_le Bg.CellMean.proof hl (by norm_num) hΨ i)
    set P := posNorm (1 / 9) z l (cellMean z l i Ψ) with hP
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    -- choice of the parameters
    have hMP : M * P ≠ ∞ := ENNReal.mul_ne_top hMt hP2
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        ENNReal.ofReal t * (M * P) ≤ ENNReal.ofReal (δ / 2) := by
      exact exists_small hMP (by positivity)
    obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧
        ENNReal.ofReal (C * t ^ (-C)) * ENNReal.ofReal ρ * P ≤ ENNReal.ofReal (δ / 2) := by
      obtain ⟨ρ, h1, -, h2⟩ := exists_small (X := ENNReal.ofReal (C * t ^ (-C)) * P)
        (d := δ / 2) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP2) (by positivity)
      refine ⟨ρ, h1, le_trans (le_of_eq ?_) h2⟩
      ring
    obtain ⟨f', p', h', hε', hρ'⟩ := H ρ hρ0
    have hd := h.gradMemLp.sub h'.gradMemLp
    have hp' : ENNReal.ofReal l * negNorm (1 / 10) z l p' ≤ M := by
      have e : p' = fun x => p x - (p x - p' x) := by funext x; abel
      rw [e, hM]
      refine (mul_le_mul_right (Norms.negNorm_sub_le _ h.gradMemLp hd) _).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl hε'
    have h7 := hI z l hl f' p' h' t ht0 ht1
    calc ENNReal.ofReal l * ENNReal.ofReal (⨍ x in openSquare z l, ⟪p x, cellMean z l i Ψ x⟫)
        ≤ ENNReal.ofReal l * (ENNReal.ofReal (⨍ x in openSquare z l,
            ⟪p x - p' x, cellMean z l i Ψ x⟫) +
            ENNReal.ofReal (⨍ x in openSquare z l, ⟪p' x, cellMean z l i Ψ x⟫)) := by
          gcongr
          have := ofReal_average_add_le hd h'.gradMemLp hΨi
          simpa only [Pi.sub_apply, sub_add_cancel] using this
      _ ≤ ENNReal.ofReal l * (negNorm (1 / 10) z l (fun x => p x - p' x) * 1 +
            negNorm (1 / 9) z l p' * P) := by
          gcongr
          · exact (Norms.pairing_le hl _ (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)).trans
              (mul_le_mul_right hP1 _)
          · exact Norms.pairing_le hl _ hP2
      _ = ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => p x - p' x) +
            ENNReal.ofReal l * negNorm (1 / 9) z l p' * P := by ring
      _ ≤ ε + (ENNReal.ofReal t * M + ENNReal.ofReal (C * t ^ (-C)) * ENNReal.ofReal ρ) * P := by
          gcongr
          exact h7.trans (by gcongr)
      _ = ε + (ENNReal.ofReal t * (M * P) +
            ENNReal.ofReal (C * t ^ (-C)) * ENNReal.ofReal ρ * P) := by ring
      _ ≤ ε + (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2)) := by gcongr
      _ = ε + δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_coe_nnreal]
  -- the limit
  have hlim : Tendsto (fun i => ε + ENNReal.ofReal l * (avgNorm 2 z l p *
      avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x))) atTop (𝓝 (ε + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hpt := ((Norms.memLp_squareMeasure_iff hl).2 h.gradMemLp).eLpNorm_ne_top
    have h8 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l * avgNorm 2 z l p) h6
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpt))
    simpa only [mul_zero, mul_assoc] using h8
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun i => ?_
  have hd := hΨ.sub (h2 i).1
  have e : ∀ x, ⟪p x, Ψ x⟫ = ⟪cellMean z l i Ψ x + (Ψ x - cellMean z l i Ψ x), p x⟫ := fun x => by
    rw [add_sub_cancel, real_inner_comm]
  have h9 := ofReal_average_add_le (h2 i).1 hd h.gradMemLp
  simp only [Pi.sub_apply, ← e] at h9
  calc _ ≤ ENNReal.ofReal l * (_ + _) := mul_le_mul_right h9 _
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ ?_
      · simpa only [real_inner_comm] using key i
      · gcongr
        exact (ofReal_pairing_le hl hd h.gradMemLp).trans_eq (mul_comm _ _)

/-- `H^{9/10}(U)` is a space of functions. -/
theorem eq_zero_of_toLp (hl : 0 < l) {w : LocalSpace l} (h : LocalSpace.toLp l w = 0) : w = 0 := by
  have hd (r : ℝ) (hr : 0 < r) : ∃ v : H1Data l, ‖w - v‖ < r := by
    have h1 := UniformSpace.Completion.denseRange_coe (α := H1Data l) w
    obtain ⟨_, h2, v, rfl⟩ := mem_closure_iff_nhds.1 h1 _ (Metric.ball_mem_nhds w hr)
    exact ⟨v, by rwa [← dist_eq_norm, dist_comm]⟩
  have hnorm (v : H1Data l) : funNorm (1 / 10) 0 l v.1.1 v.1.2 = ENNReal.ofReal ‖v‖ :=
    (ENNReal.ofReal_toReal (LocalSpace.funNorm_ne_top v.2)).symm
  have hsmall (v : H1Data l) : avgNorm 2 0 l v.1.1 ≤ ENNReal.ofReal ‖w - v‖ := by
    have h1 : ‖LocalSpace.toLp l (v : LocalSpace l)‖ = (avgNorm 2 0 l v.1.1).toReal :=
      (congrArg norm (LocalSpace.toLp_ofH1 v.2)).trans (Lp.norm_toLp _ _)
    have h2 := LocalSpace.norm_toLp_le (w - (v : LocalSpace l))
    rw [map_sub, h, zero_sub, norm_neg, h1] at h2
    exact (ENNReal.ofReal_toReal
      (LocalSpace.memLp_squareMeasure v.2.memLp).eLpNorm_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal h2)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => ?_)
  obtain ⟨v, hv⟩ := hd (r / 5) (by positivity)
  have hN : ENNReal.ofReal l * negNorm (1 / 10) 0 l v.1.2 ≤ ENNReal.ofReal (2 * (r / 5)) := by
    refine negNorm_le_of_approx hl v.2 ENNReal.ofReal_ne_top fun ρ hρ => ?_
    obtain ⟨v', hv'⟩ := hd (min ρ (r / 5)) (by positivity)
    refine ⟨v'.1.1, v'.1.2, v'.2, ?_, (hsmall v').trans (ENNReal.ofReal_le_ofReal
      (hv'.le.trans (min_le_left _ _)))⟩
    have h1 : ‖v - v'‖ ≤ 2 * (r / 5) := by
      rw [← UniformSpace.Completion.norm_coe (v - v'), UniformSpace.Completion.coe_sub]
      calc _ = ‖(w - (v' : LocalSpace l)) - (w - v)‖ := by congr 1; abel
        _ ≤ ‖w - (v' : LocalSpace l)‖ + ‖w - v‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hv'.le.trans (min_le_right _ _)]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
    rw [← hnorm]
    exact le_add_self
  have h3 : ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (r / 5 + 2 * (r / 5)) := by
    rw [← hnorm, funNorm, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((hsmall v).trans (ENNReal.ofReal_le_ofReal hv.le)) hN
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
    rw [← UniformSpace.Completion.norm_coe v]
    simpa using norm_add_le (w - v) (v : LocalSpace l)
  linarith

theorem eq_of_fn (hl : 0 < l) {w w' : LocalSpace l}
    (h : w.fn =ᵐ[volume.restrict (openSquare 0 l)] w'.fn) : w = w' := by
  refine sub_eq_zero.1 (eq_zero_of_toLp hl ?_)
  rw [map_sub, (toLp_ae_iff hl w w').1 h, sub_self]

theorem source_ext {u u' : SourceSpace} (h : u.fn =ᵐ[volume] u'.fn) : u = u' :=
  Subtype.ext (eq_of_fn (by norm_num) (ae_restrict_of_ae
    ((source_fn_ae u).symm.trans (h.trans (source_fn_ae u')))))

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
theorem Flow.SpaceBasic.proof : Flow.SpaceBasic.Stmt := by
  refine ⟨fun ℓ hℓ => ⟨fun w w' h => eq_of_fn hℓ h, fun f p h => fn_ofH1 hℓ h, fun w r hr => ?_⟩,
    fun _ _ h => source_ext h⟩
  · have h1 := UniformSpace.Completion.denseRange_coe (α := H1Data ℓ) w
    obtain ⟨_, h2, v, rfl⟩ := mem_closure_iff_nhds.1 h1 _ (Metric.ball_mem_nhds w hr)
    refine ⟨v.1.1, v.1.2, v.2, ?_⟩
    have h3 : dist (v : LocalSpace ℓ) w < r := h2
    rwa [dist_comm, dist_eq_norm] at h3

end PlanarDrift
