module

public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Elliptic.Norms.Dual
public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Elliptic.Dual

/-! `TK.OneScale` (`u.TK.onescale`), Step 2 of Proposition 6.4, (6.18) and (6.19),
§6.3, from the statements on pairs, (3.12) and (6.15). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DualAux

open Norms

variable {z : Plane} {l σ E : ℝ} {ρ k : Plane → ℝ}

lemma defect_le_excess (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ : ℝ) :
    defect (openSquare z l) ρ k σ ≤ excess z l ρ k σ := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ) 0 0)
  rw [NormsGrid.cell_zero]
  simp

/-- The energies of a pair, (6.11) and §6.3. -/
theorem pair_energy_le (hI : TK.PairIdentities.Stmt) (hl : 0 < l)
    (hc : IsCoeff (openSquare z l) ρ k) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : 0 ≤ E)
    (hex : excess z l ρ k σ ≤ ENNReal.ofReal E) {P : Plane} (hP : ‖P‖ = 1) {u w φ : Plane → ℝ}
    {Du Dw Dφ : Plane → Plane} (h : IsPair (openSquare z l) ρ k σ P u w φ Du Dw Dφ) :
    avgEnergy (openSquare z l) ρ Dw ≤ E ∧ avgEnergy (openSquare z l) ρ Du ≤ 2 * (1 + E) := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  obtain ⟨-, h1, -, h2⟩ := hI z l σ ρ k hl hσ0 hc P u w φ Du Dw Dφ h
  have e1 := avgEnergy_sq hc Dw
  have e2 := avgEnergy_sq hc Du
  have a1 := avgEnergy_nonneg (openSquare z l) ρ Dw
  have a2 := avgEnergy_nonneg (openSquare z l) ρ Du
  rw [← e1, hP] at h2
  rw [← e1, ← e2, hP] at h1
  have h3 := h2.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le
    ((defect_le_excess z l ρ k σ).trans hex) 2) _)
  rw [← ENNReal.ofReal_pow hE, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : avgEnergy (openSquare z l) ρ Dw ≤ E := by
    refine le_of_sq_le_sq ?_ hE
    nlinarith [mul_le_mul_of_nonneg_right hσ.2 (sq_nonneg E)]
  refine ⟨h4, le_of_sq_le_sq ?_ (by positivity)⟩
  nlinarith [hσ.2, pow_le_pow_left₀ a1 h4 2]

/-- The function `φ` of a pair is small, §6.3. -/
theorem exists_pair_phi_le (hI : TK.PairIdentities.Stmt) (hW : TK.WeakNorm.Stmt)
    (hN : TK.NormsDual.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E : ℝ) (ρ k : Plane → ℝ), 0 < l →
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E →
      excess z l ρ k σ ≤ ENNReal.ofReal E → ∀ P : Plane, ‖P‖ = 1 →
      ∀ u w φ Du Dw Dφ, IsPair (openSquare z l) ρ k σ P u w φ Du Dw Dφ →
      funNorm (1 / 10) z l φ Dφ ≤ ENNReal.ofReal (l * (C * E * (1 + E))) := by
  obtain ⟨C₁, hC₁, hW⟩ := hW
  obtain ⟨C₂, hC₂, hN⟩ := hN (1 / 10) (by norm_num) (by norm_num)
  refine ⟨C₂ * (C₁ * 2 * 3), by positivity, ?_⟩
  intro z l σ E ρ k hl hc hσ hE hex P hP u w φ Du Dw Dφ h
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hs : √σ ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith [hσ.2])
  obtain ⟨b1, b2⟩ := pair_energy_le hI hl hc hσ hE hex hP h
  have hDu := h.isH1_left.gradMemLp
  have hDw := h.isH1_right.gradMemLp
  have hcn := hc.neg
  -- (3.12) for the two solutions
  have w1 : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k Du x - σ • Du x) ≤
      ENNReal.ofReal (C₁ * 2 * E * (l * (2 * (1 + E)))) := by
    refine (hW z l σ ρ k hl hσ0 hc u Du h.isH1_left h.harmonic_left).trans ?_
    rw [energyNorm_eq hl, ENNReal.ofReal_mul (by positivity) (p := C₁ * 2 * E),
      ENNReal.ofReal_mul (by positivity) (p := C₁ * 2)]
    gcongr
  have w2 : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ (-k) Dw x - σ • Dw x) ≤
      ENNReal.ofReal (C₁ * 2 * E * (l * E)) := by
    refine (hW z l σ ρ (-k) hl hσ0 hcn w Dw h.isH1_right h.harmonic_right).trans ?_
    rw [energyNorm_eq hl, ENNReal.ofReal_mul (by positivity) (p := C₁ * 2 * E),
      ENNReal.ofReal_mul (by positivity) (p := C₁ * 2), Coarse.excess_neg]
    gcongr
  have m1 : MemLp (fun x => flux ρ k Du x - σ • Du x) 2 (volume.restrict (openSquare z l)) :=
    (hc.memLp_flux hDu).sub (hDu.const_smul σ)
  have m2 : MemLp (fun x => flux ρ (-k) Dw x - σ • Dw x) 2 (volume.restrict (openSquare z l)) :=
    (hcn.memLp_flux hDw).sub (hDw.const_smul σ)
  -- the equation of `φ`
  have hφ : IsWeakSol (openSquare z l) (fun _ => σ) 0
      (fun x => (flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x))
      (fun x => (0 : ℝ) - 0 * φ x) Dφ := fun ψ hψ => by
    have hψ' := hψ.memLp_gradient 2 (volume.restrict (openSquare z l))
    have i1 := h.harmonic_left ψ hψ
    have i2 := h.harmonic_right ψ hψ
    have i3 := (hψ.isH10).integral_grad (Spaces.isBounded_openSquare z l)
    have i4 : ∫ x in openSquare z l, ⟪P, ∇ ψ x⟫ = 0 := by
      rw [integral_inner (hψ'.integrable one_le_two), i3, inner_zero_right]
    simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at i1 i2
    have j1 := integrable_inner (hc.memLp_flux hDu) hψ'
    have j2 := integrable_inner (hcn.memLp_flux hDw) hψ'
    have j3 : Integrable (fun x => ⟪P, ∇ ψ x⟫) (volume.restrict (openSquare z l)) :=
      integrable_inner (memLp_const P) hψ'
    have e : ∫ x in openSquare z l, (⟪flux (fun _ => σ) 0 Dφ x, ∇ ψ x⟫ -
        ((0 - 0 * φ x) * ψ x - ⟪(flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x),
          ∇ ψ x⟫)) = ∫ x in openSquare z l, (⟪flux ρ k Du x, ∇ ψ x⟫ +
            ⟪flux ρ (-k) Dw x, ∇ ψ x⟫ - σ * ⟪P, ∇ ψ x⟫) := by
      refine integral_congr_ae (h.sum_grad.mono fun x hx => ?_)
      have hx' : Dφ x = Du x + Dw x - P := by rw [hx]; abel
      have e0 : flux (fun _ => σ) 0 Dφ x = σ • Dφ x := by simp [flux]
      simp only [e0, hx']
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    have hDφ := h.isH10.gradMemLp
    have j4 : Integrable (fun x => ⟪flux (fun _ => σ) 0 Dφ x, ∇ ψ x⟫)
        (volume.restrict (openSquare z l)) := by
      have e0 : flux (fun _ => σ) 0 Dφ = σ • Dφ := by ext1 x; simp [flux]
      rw [e0]
      exact integrable_inner (hDφ.const_smul σ) hψ'
    have j5 : Integrable (fun x => (0 - 0 * φ x) * ψ x -
        ⟪(flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x), ∇ ψ x⟫)
        (volume.restrict (openSquare z l)) := by
      simp only [zero_mul, sub_zero, zero_sub]
      exact (integrable_inner (m1.add m2) hψ').neg
    rw [integral_sub j4 j5,
      integral_sub (f := fun x => ⟪flux ρ k Du x, ∇ ψ x⟫ + ⟪flux ρ (-k) Dw x, ∇ ψ x⟫)
      (j1.add j2) (j3.const_mul σ), integral_add j1 j2, i1, i2, integral_const_mul, i4] at e
    linarith
  have key := hN z l σ 0 hl hσ le_rfl _ (fun _ => 0) φ Dφ (m1.add m2) MemLp.zero h.isH10 hφ
  rw [negNorm_zero, mul_zero, add_zero, ENNReal.ofReal_mul hC₂.le, mul_assoc] at key
  refine key.trans ?_
  have hadd := (mul_le_mul_right (negNorm_add_le (1 / 10) m1 m2) (ENNReal.ofReal l)).trans
    ((mul_add _ _ _).trans_le (add_le_add w1 w2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
  refine (mul_le_mul_right hadd _).trans ?_
  rw [← ENNReal.ofReal_mul hC₂.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ C₂ * (C₁ * 2 * E * l) := by positivity
  nlinarith

/-- (6.20), §6.3. -/
theorem forcing_le (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {B : ℝ} (hB : 0 ≤ B)
    {p g : Plane → Plane} (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l)))
    (hsol : IsWeakSol (openSquare z l) ρ k g 0 p) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r)
    (hB' : funNorm (1 / 10) z l φ r ≤ ENNReal.ofReal (l * B)) :
    ENNReal.ofReal |⨍ x in openSquare z l, ⟪flux ρ k p x, r x⟫| ≤
      ENNReal.ofReal (2 * B) * fracSemi (1 / 10) z l g := by
  have hr := hφ.gradMemLp
  rcases hB.eq_or_lt with rfl | hB0
  · -- then `φ = 0`
    have h0 : avgNorm 2 z l φ = 0 := by
      refine le_antisymm (le_self_add.trans (hB'.trans (by simp))) zero_le
    have h1 : φ =ᵐ[volume.restrict (openSquare z l)] 0 := by
      have h2 := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
      refine (Measure.absolutelyContinuous_of_le_smul (c := volume (openSquare z l)) ?_).ae_le h2
      rw [squareMeasure, smul_smul, ENNReal.mul_inv_cancel (Spaces.volume_openSquare_ne_zero _ hl)
        (Spaces.volume_openSquare_ne_top z l), one_smul]
    have h2 : r =ᵐ[volume.restrict (openSquare z l)] 0 :=
      Bg.WeakGradUnique.proof _ (isOpen_openSquare z l) φ r 0 hφ.toIsH1
        (IsH1.zero.congr_ae h1.symm EventuallyEq.rfl)
    have : ⨍ x in openSquare z l, ⟪flux ρ k p x, r x⟫ = 0 := by
      rw [setAverage_eq, integral_eq_zero_of_ae, smul_zero]
      exact h2.mono fun x hx => by simp [hx]
    simp [this]
  rcases eq_or_ne (fracSemi (1 / 10) z l g) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using hB0)]; exact le_top
  have e : ⨍ x in openSquare z l, ⟪flux ρ k p x, r x⟫ =
      -⨍ x in openSquare z l, ⟪r x, g x - ⨍ y in openSquare z l, g y⟫ := by
    have h1 := Bg.WeakSolH10.proof _ ρ k g p 0 (isOpen_openSquare z l) hc hg MemLp.zero hp hsol
      φ r hφ
    have h2 := hφ.integral_grad (Spaces.isBounded_openSquare z l)
    have h3 : ∫ x in openSquare z l, ⟪r x, g x - ⨍ y in openSquare z l, g y⟫ =
        ∫ x in openSquare z l, ⟪g x, r x⟫ := by
      have h4 : ∫ x in openSquare z l, ⟪⨍ y in openSquare z l, g y, r x⟫ = 0 := by
        rw [integral_inner (hr.integrable one_le_two), h2, inner_zero_right]
      rw [← sub_zero (∫ x in openSquare z l, ⟪g x, r x⟫), ← h4,
        ← integral_sub (integrable_inner hg hr) (integrable_inner (memLp_const _) hr)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change ⟪r x, g x - _⟫ = ⟪g x, r x⟫ - ⟪_, r x⟫
      rw [inner_sub_right, real_inner_comm (r x), real_inner_comm (r x)]
    rw [setAverage_eq, setAverage_eq, h1, h3]
    simp [integral_neg]
  have hP := posNorm_sub_average_le hl (1 / 10) hg
  have hP' := (hP.trans_lt (ENNReal.mul_lt_top (by simp) htop.lt_top)).ne
  rw [e, abs_neg]
  refine (abs_pairing_le hl (1 / 10) hP').trans ?_
  have hN : negNorm (1 / 10) z l r ≤ ENNReal.ofReal B := by
    have := le_add_self.trans hB'
    rw [ENNReal.ofReal_mul hl.le] at this
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hl) ENNReal.ofReal_ne_top).1 this
  refine (mul_le_mul' hN hP).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-- One estimate of Step 2, from the products with unit vectors. -/
lemma one_scale_aux (hl : 0 < l) {b : ℝ} {N : ℝ≥0∞} {x : Plane}
    (h : ∀ P : Plane, ‖P‖ = 1 → ∃ s t, |⟪P, x⟫| ≤ s + t ∧ l * s ≤ b ∧ ENNReal.ofReal t ≤ N) :
    ENNReal.ofReal (l * ‖x‖) ≤ ENNReal.ofReal b + ENNReal.ofReal l * N := by
  refine ofReal_mul_norm_le x fun P hP => ?_
  obtain ⟨s, t, h1, h2, h3⟩ := h P hP
  calc ENNReal.ofReal (l * |⟪P, x⟫|) ≤ ENNReal.ofReal (b + l * t) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ ENNReal.ofReal b + ENNReal.ofReal (l * t) := ENNReal.ofReal_add_le
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hl.le]
        exact add_le_add le_rfl (mul_le_mul_right h3 _)

end DualAux

open Norms DualAux

/-- `u.TK.onescale`, Step 2 of Proposition 6.4, §6.3. -/
theorem TK.OneScale.proof_of (hEx : TK.PairExists.Stmt) (hI : TK.PairIdentities.Stmt)
    (hW : TK.WeakNorm.Stmt) : TK.OneScale.Stmt := by
  obtain ⟨C₀, hC₀, hφ⟩ := exists_pair_phi_le hI hW TK.NormsDual.proof
  refine ⟨6 + 4 * C₀, by positivity, ?_⟩
  intro z l σ E ρ k hl hc hσ hE hex v p g hv hg hsol
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hp := hv.gradMemLp
  have hcn := hc.neg
  have hexn : excess z l ρ (-k) σ ≤ ENNReal.ofReal E := by rwa [Coarse.excess_neg]
  set A := avgEnergy (openSquare z l) ρ p
  have hA : 0 ≤ A := avgEnergy_nonneg _ _ _
  have hZ : energyNorm (openSquare z l) ρ p = l * A := energyNorm_eq hl p
  set G := fracSemi (1 / 10) z l g
  set B := C₀ * E * (1 + E)
  have hB : 0 ≤ B := by positivity
  -- the pair of `(ρ, -k)`
  have h1 : ∀ P : Plane, ‖P‖ = 1 → ∃ a t : ℝ,
      ⟪P, ⨍ x in openSquare z l, (flux ρ k p x - σ • p x)⟫ = 2 * a - t ∧ |a| ≤ A * E ∧
        ENNReal.ofReal |t| ≤ ENNReal.ofReal (2 * B) * G := fun P hP => by
    obtain ⟨u, w, φ, Du, Dw, Dφ, hpair⟩ := hEx z l σ ρ (-k) hl hσ0 hcn P
    have hid := ((hI z l σ ρ (-k) hl hσ0 hcn P u w φ Du Dw Dφ hpair).1 v p hv).1
    rw [neg_neg] at hid
    refine ⟨_, _, hid, ?_, ?_⟩
    · refine (abs_average_rho_inner_le hc hp hpair.isH1_right.gradMemLp).trans ?_
      exact mul_le_mul_of_nonneg_left (pair_energy_le hI hl hcn hσ hE hexn hP hpair).1 hA
    · exact forcing_le hl hc hB hp hg hsol hpair.isH10
        (hφ z l σ E ρ (-k) hl hcn hσ hE hexn P hP u w φ Du Dw Dφ hpair)
  -- the pair of `(ρ, k)`
  have h2 : ∀ P : Plane, ‖P‖ = 1 → ∃ a t : ℝ,
      ⟪P, ⨍ x in openSquare z l, (flux ρ k p x + σ • p x)⟫ = 2 * a - t ∧
        |a| ≤ A * (2 * (1 + E)) ∧ ENNReal.ofReal |t| ≤ ENNReal.ofReal (2 * B) * G := fun P hP => by
    obtain ⟨u, w, φ, Du, Dw, Dφ, hpair⟩ := hEx z l σ ρ k hl hσ0 hc P
    have hid := ((hI z l σ ρ k hl hσ0 hc P u w φ Du Dw Dφ hpair).1 v p hv).2
    refine ⟨_, _, hid, ?_, ?_⟩
    · refine (abs_average_rho_inner_le hc hp hpair.isH1_left.gradMemLp).trans ?_
      exact mul_le_mul_of_nonneg_left (pair_energy_le hI hl hc hσ hE hex hP hpair).2 hA
    · exact forcing_le hl hc hB hp hg hsol hpair.isH10
        (hφ z l σ E ρ k hl hc hσ hE hex P hP u w φ Du Dw Dφ hpair)
  have hlA : 0 ≤ l * A := by positivity
  have hmono : ∀ c : ℝ, 0 ≤ c → c ≤ 4 → ENNReal.ofReal l * (ENNReal.ofReal (c * B) * G) ≤
      ENNReal.ofReal ((6 + 4 * C₀) * E * (1 + E) * l) * G := fun c hc0 hc4 => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : 0 ≤ E * (1 + E) * l := by positivity
    have e2 : c * C₀ ≤ 6 + 4 * C₀ := by nlinarith
    calc l * (c * B) = c * C₀ * (E * (1 + E) * l) := by simp only [B]; ring
      _ ≤ (6 + 4 * C₀) * (E * (1 + E) * l) := mul_le_mul_of_nonneg_right e2 e1
      _ = _ := by ring
  rw [hZ]
  constructor
  · refine (one_scale_aux (N := ENNReal.ofReal (2 * B) * G)
      (b := (6 + 4 * C₀) * E * (l * A)) hl fun P hP => ?_).trans
      (add_le_add le_rfl (hmono 2 (by norm_num) (by norm_num)))
    obtain ⟨a, t, e, ha, ht⟩ := h1 P hP
    refine ⟨2 * |a|, |t|, ?_, ?_, ht⟩
    · rw [e]
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_two]
    · have e1 : 0 ≤ E * (l * A) := by positivity
      have e2 := mul_le_mul_of_nonneg_left ha hl.le
      nlinarith [mul_nonneg hC₀.le e1]
  · refine (one_scale_aux (N := ENNReal.ofReal (4 * B) * G)
      (b := (6 + 4 * C₀) * (1 + E) * (l * A)) hl fun P hP => ?_).trans
      (add_le_add le_rfl (hmono 4 (by norm_num) le_rfl))
    obtain ⟨a, t, e, ha, ht⟩ := h1 P hP
    obtain ⟨a', t', e', ha', ht'⟩ := h2 P hP
    refine ⟨2 * |a| + 2 * |a'|, |t| + |t'|, ?_, ?_, ?_⟩
    · have hF := (hc.memLp_flux hp).integrable one_le_two
      have hσp := (hp.const_smul σ).integrable one_le_two
      have e3 : 2 * σ * ⟪P, ⨍ x in openSquare z l, p x⟫ = 2 * a' - t' - (2 * a - t) := by
        rw [← e, ← e', ← inner_sub_right, setAverage_eq, setAverage_eq, setAverage_eq, ← smul_sub]
        have : ∫ x in openSquare z l, (flux ρ k p x + σ • p x) =
            (∫ x in openSquare z l, flux ρ k p x) + ∫ x in openSquare z l, σ • p x :=
          integral_add hF hσp
        have h' : ∫ x in openSquare z l, (flux ρ k p x - σ • p x) =
            (∫ x in openSquare z l, flux ρ k p x) - ∫ x in openSquare z l, σ • p x :=
          integral_sub hF hσp
        rw [this, h', integral_smul]
        simp only [real_inner_smul_right, inner_sub_right, inner_add_right]
        ring
      have e4 : |⟪P, ⨍ x in openSquare z l, p x⟫| ≤
          |2 * σ * ⟪P, ⨍ x in openSquare z l, p x⟫| := by
        rw [abs_mul]
        refine le_mul_of_one_le_left (abs_nonneg _) ?_
        rw [abs_of_pos (by positivity)]; linarith [hσ.1]
      refine e4.trans ?_
      rw [e3, abs_le]
      constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le a', le_abs_self a',
        neg_abs_le t, le_abs_self t, neg_abs_le t', le_abs_self t']
    · have e1 : 0 ≤ (1 + E) * (l * A) := by positivity
      have e2 := mul_le_mul_of_nonneg_left ha hl.le
      have e3 := mul_le_mul_of_nonneg_left ha' hl.le
      nlinarith [mul_nonneg hC₀.le e1]
    · refine ENNReal.ofReal_add_le.trans ((add_le_add ht ht').trans (le_of_eq ?_))
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring

end PlanarDrift
