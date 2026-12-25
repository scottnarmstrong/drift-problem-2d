module

public import PlanarDrift.Statements.Sharp.TestFlux
public import PlanarDrift.Proofs.Bg.Basic.Square
public import PlanarDrift.Proofs.Elliptic.Coarse.Energy
public import PlanarDrift.Proofs.Elliptic.Coarse.Flux
public import PlanarDrift.Proofs.Elliptic.Coarse.Pairs
public import PlanarDrift.Proofs.Elliptic.Coarse.Square
public import PlanarDrift.Proofs.Elliptic.Coarse.Weak
public import PlanarDrift.Proofs.Elliptic.Dual.OneScale
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Excess.Contraction.Cutoff
public import PlanarDrift.Proofs.Excess.FluxDefect.Pair
public import PlanarDrift.Proofs.Excess.Transfer.Pairing
public import PlanarDrift.Proofs.Excess.Transfer.Tools

/-! Target `Sharp.Test.TileOne`, §13.1 in one tile.

With `A = ⨍Φ` and `g = (𝐚-σ)q` the difference is `⨍ g·(Φ - A) + A·⨍(𝐚-σ)(q - ∇u_I)`. The first
term is a pairing of the orders `-1/10` (`TK.WeakNorm`) and `1/10` (`TK.PosOfDecay`), the second is
bounded by `TK.FluxGradient`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.TileOne

open FluxDefect

variable {z : Plane} {h B : ℝ} {Φ : Plane → Plane}

/-- The increments of `Φ`. -/
lemma sub_le (hΦ : ContDiff ℝ 1 Φ) (hB : ∀ x, ‖fderiv ℝ Φ x‖ ≤ B) (x y : Plane) :
    ‖Φ x - Φ y‖ ≤ B * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w _ => (hΦ.differentiable one_ne_zero) w) (fun w _ => hB w) (mem_univ y) (mem_univ x)

lemma memLp_field (hΦ : ContDiff ℝ 1 Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    MemLp Φ 2 (volume.restrict (openSquare z h)) :=
  haveI := Spaces.isFiniteMeasure_openSquare z h
  MemLp.of_bound hΦ.continuous.aestronglyMeasurable B (.of_forall hB)

/-- An average belongs to every closed ball that contains the values. -/
lemma average_mem_ball (hh : 0 < h) (hΦ : Integrable Φ (volume.restrict (openSquare z h)))
    {c : Plane} {R : ℝ} (hR : ∀ x ∈ openSquare z h, ‖Φ x - c‖ ≤ R) :
    ‖(⨍ x in openSquare z h, Φ x) - c‖ ≤ R := by
  rw [← dist_eq_norm, ← Metric.mem_closedBall]
  refine (convex_closedBall c R).set_average_mem Metric.isClosed_closedBall
    (Spaces.volume_openSquare_ne_zero z hh) (Spaces.volume_openSquare_ne_top z h) ?_ hΦ
  refine (ae_restrict_mem (Norms.isOpen_openSquare z h).measurableSet).mono fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hR x hx

/-- The Hölder norm of order `1` of `Φ - ⨍Φ`. -/
lemma holder_le (hh : 0 < h) (hB : 0 ≤ B) (hΦ : ContDiff ℝ 1 Φ)
    (hb : ∀ x, ‖Φ x‖ ≤ B ∧ ‖fderiv ℝ Φ x‖ ≤ B) :
    holderNorm 1 z h (fun x => Φ x - ⨍ y in openSquare z h, Φ y) ≤
      ENNReal.ofReal (2 * (B * (2 * h))) := by
  have hs := sub_le hΦ fun x => (hb x).2
  refine TransferPf.holder_of_bounds one_pos hh (by positivity) (fun x hx => ?_)
    fun x _ y _ => ?_
  · rw [norm_sub_rev]
    refine average_mem_ball hh (integrable_sq (memLp_field hΦ fun x => (hb x).1)) fun y hy => ?_
    exact (hs y x).trans (mul_le_mul_of_nonneg_left (Basic.norm_sub_le_two_mul_side hy hx) hB)
  · rw [sub_sub_sub_cancel_right, Real.rpow_one]
    refine (hs x y).trans ?_
    have e : B * (2 * h) * (‖x - y‖ / h) = 2 * (B * ‖x - y‖) := by field_simp
    rw [e]
    linarith [mul_nonneg hB (norm_nonneg (x - y))]

/-- (3.12) with real bounds, in units of the side. -/
lemma negNorm_le {C₁ σ E : ℝ} {ρ k : Plane → ℝ} {q : Plane → Plane} (h₁ : 0 < C₁) (hh : 0 < h)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : 0 ≤ E) (hex : excess z h ρ k σ ≤ ENNReal.ofReal E)
    (H : ENNReal.ofReal h * negNorm (1 / 10) z h (fun x => flux ρ k q x - σ • q x) ≤
      ENNReal.ofReal (C₁ * √σ) * excess z h ρ k σ *
        ENNReal.ofReal (energyNorm (openSquare z h) ρ q)) :
    negNorm (1 / 10) z h (fun x => flux ρ k q x - σ • q x) ≤
      ENNReal.ofReal (C₁ * 2 * E * avgEnergy (openSquare z h) ρ q) := by
  have hsq : √σ ≤ 2 := (sqrt_le_two hσ).trans (by norm_num)
  refine Contraction.cancel_side hh (H.trans ?_)
  rw [Contraction.energyNorm_eq hh]
  calc _ ≤ ENNReal.ofReal (C₁ * 2) * ENNReal.ofReal E *
        ENNReal.ofReal (h * avgEnergy (openSquare z h) ρ q) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- The splitting of the average. -/
lemma average_split {A : Plane} {g g' : Plane → Plane}
    (hΦ : MemLp Φ 2 (volume.restrict (openSquare z h)))
    (hg : MemLp g 2 (volume.restrict (openSquare z h)))
    (hg' : MemLp g' 2 (volume.restrict (openSquare z h))) :
    (⨍ x in openSquare z h, ⟪Φ x, g x⟫) - ⟪A, ⨍ x in openSquare z h, g' x⟫ =
      (⨍ x in openSquare z h, ⟪g x, Φ x - A⟫) +
        ⟪A, ⨍ x in openSquare z h, (g x - g' x)⟫ := by
  have i1 := DirichletAux.integrable_inner hΦ hg
  have i2 := DirichletAux.integrable_inner (memLp_const_sq (z := z) (l := h) A) hg
  have e : ∀ x, ⟪g x, Φ x - A⟫ = ⟪Φ x, g x⟫ - ⟪A, g x⟫ := fun x => by
    rw [inner_sub_right, real_inner_comm, real_inner_comm A]
  simp only [e]
  rw [avg_sub i1 i2, avg_inner A (integrable_sq hg), avg_sub (integrable_sq hg)
    (integrable_sq hg'), inner_sub_right]
  ring

end PlanarDrift.TileOne

namespace PlanarDrift

open TileOne FluxDefect

/-- §13.1 in one tile. -/
theorem Sharp.Test.TileOne.proof : Sharp.Test.TileOne.Stmt := by
  obtain ⟨C₁, h₁, H₁⟩ := TK.WeakNorm.proof
  obtain ⟨C₂, h₂, H₂⟩ := TK.PosOfDecay.proof (1 / 10) 1 (by norm_num) (by norm_num) le_rfl
  refine ⟨8 * C₁ * C₂ + 2, by positivity, ?_⟩
  intro z h σ E B ρ k Φ hh hσ hE hc hex hΦ hb w q hw hs u v ψ Du Dv Dψ hP
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hE0 := hE.1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb z).1
  have hd := (DualAux.defect_le_excess z h ρ k σ).trans hex
  have hu := hP.isH1_left
  have mΦ := memLp_field (z := z) (h := h) hΦ fun x => (hb x).1
  have mg : ∀ {p : Plane → Plane}, MemLp p 2 (volume.restrict (openSquare z h)) →
      MemLp (fun x => flux ρ k p x - σ • p x) 2 (volume.restrict (openSquare z h)) :=
    fun hp => (Contraction.memLp_flux hc hp).sub (hp.const_smul σ)
  have hZ := Contraction.avgEnergy_nonneg (openSquare z h) ρ q
  have hZ' := Contraction.avgEnergy_nonneg (openSquare z h) ρ fun x => q x - Du x
  rw [((Excess.FluxDefectPair.proof_of CG.Quadratic.proof TK.PairExists.proof
    TK.PairIdentities.proof TK.FluxGradient.proof z h hh ρ k σ E hc hσ hE0 hd).2
    unitX u v ψ Du Dv Dψ hP).1, average_split mΦ (mg hw.gradMemLp) (mg hu.gradMemLp)]
  set A := ⨍ x in openSquare z h, Φ x with hA
  have hAB : ‖A‖ ≤ B := by
    have := average_mem_ball (z := z) hh (integrable_sq mΦ) (c := 0) (R := B)
      fun x _ => by simpa using (hb x).1
    simpa using this
  have b1 := TransferPf.pairing_abs hh (by positivity) (by positivity)
    (negNorm_le h₁ hh hσ hE0 hex (H₁ z h σ ρ k hh hσ0 hc w q hw hs))
    (((H₂ Plane z h hh _).2.trans (mul_le_mul_right (holder_le hh hB hΦ hb) _)).trans_eq
      (ENNReal.ofReal_mul h₂.le).symm)
  have e : ∀ x, flux ρ k q x - σ • q x - (flux ρ k Du x - σ • Du x) =
      flux ρ k (fun x => q x - Du x) x - σ • (q x - Du x) := fun x => by
    rw [Contraction.flux_sub, smul_sub]; abel
  have b2 := flux_le TK.FluxGradient.proof hh hσ0 hE0 hc hd (hw.sub hu)
    (isWeakSol_sub hc hw.gradMemLp hu.gradMemLp hs hP.harmonic_left)
  simp only [e]
  have b3 := (abs_real_inner_le_norm A _).trans (mul_le_mul hAB b2 (norm_nonneg _) hB)
  have hsq : √σ ≤ 2 := (sqrt_le_two hσ).trans (by norm_num)
  set Z := avgEnergy (openSquare z h) ρ q
  set Z' := avgEnergy (openSquare z h) ρ fun x => q x - Du x
  have c1 : B * (√σ * E * Z') ≤ B * (2 * E * Z') := by gcongr
  have c2 : 0 ≤ C₁ * C₂ * (B * E * Z') := by positivity
  have c3 : 0 ≤ B * E * (h * Z) := by positivity
  refine (abs_add_le _ _).trans ((add_le_add b1 (b3.trans c1)).trans ?_)
  linarith

end PlanarDrift
