module

public import PlanarDrift.Proofs.Excess.Transfer.Pairing
public import PlanarDrift.Proofs.Excess.Mean.Equation
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.PhiLocal`: Step 3 of the proof of Lemma 12.4 for one realization, §12.4
(`u.s12.D` and the geometric part of `u.s12.Phiu`). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-! ### Elementary facts on a square -/

section Square

variable {z : Plane} {l : ℝ}

/-- The normalized `L²` norm as a real number. -/
noncomputable def nrm {E : Type*} [NormedAddCommGroup E] (z : Plane) (l : ℝ) (f : Plane → E) : ℝ :=
  (avgNorm 2 z l f).toReal

lemma nrm_nonneg {E : Type*} [NormedAddCommGroup E] (f : Plane → E) : 0 ≤ nrm z l f :=
  ENNReal.toReal_nonneg

lemma nrm_sq {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    nrm z l f ^ 2 = ⨍ x in openSquare z l, ‖f x‖ ^ 2 :=
  NormsPf.toReal_avgNorm_sq hl hf

lemma ofReal_nrm {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal (nrm z l f) = avgNorm 2 z l f :=
  ENNReal.ofReal_toReal ((Norms.memLp_squareMeasure_iff hl).2 hf).eLpNorm_ne_top

lemma abs_average_mul_le (hl : 0 < l) {f g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    |⨍ x in openSquare z l, f x * g x| ≤ nrm z l f * nrm z l g := by
  have h := NormsPf.average_inner_le hl hg hf
  have e : (fun x => ⟪g x, f x⟫) = fun x => f x * g x :=
    funext fun x => by rw [RCLike.inner_apply, conj_trivial]
  rw [e, mul_comm (avgNorm 2 z l g).toReal] at h
  exact h

lemma nrm_le_of_bound (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {M : ℝ}
    (hM : 0 ≤ M) (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : ∀ x ∈ openSquare z l, ‖f x‖ ≤ M) : nrm z l f ≤ M := by
  have h1 := TransferPf.avgNorm_le_sup hl 2 hf h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hM] at h2

lemma average_const_mul_add {f g : Plane → Plane} (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, (f x + c • g x) =
      (⨍ x in openSquare z l, f x) + c • ⨍ x in openSquare z l, g x := by
  have := Spaces.isFiniteMeasure_openSquare z l
  have hfi : Integrable f (volume.restrict (openSquare z l)) := hf.integrable one_le_two
  have hgi : Integrable g (volume.restrict (openSquare z l)) := hg.integrable one_le_two
  have hcg : Integrable (fun x => c • g x) (volume.restrict (openSquare z l)) := hgi.smul c
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hfi hcg, integral_smul,
    smul_add, smul_comm c]

lemma average_sub_const_mul {f g : Plane → Plane} (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, (f x - c • g x) =
      (⨍ x in openSquare z l, f x) - c • ⨍ x in openSquare z l, g x := by
  have h := average_const_mul_add (-c) hf hg
  simpa only [neg_smul, ← sub_eq_add_neg] using h

lemma isH1_add {u v : Plane → ℝ} {p q : Plane → Plane} (hu : IsH1 (openSquare z l) u p)
    (hv : IsH1 (openSquare z l) v q) :
    IsH1 (openSquare z l) (fun x => u x + v x) (fun x => p x + q x) := by
  have := Spaces.isFiniteMeasure_openSquare z l
  refine ⟨hu.memLp.add hv.memLp, hu.gradMemLp.add hv.gradMemLp, fun φ hφ i => ?_⟩
  have hφ2 : MemLp φ 2 (volume.restrict (openSquare z l)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _
  have hd : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict (openSquare z l)) :=
    (((hφ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (hφ.compact.fderiv_apply ℝ _)).restrict _
  have hc : ∀ {w : Plane → Plane}, MemLp w 2 (volume.restrict (openSquare z l)) →
      MemLp (fun x => w x i) 2 (volume.restrict (openSquare z l)) := fun hw =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).comp_memLp' hw
  have a1 : Integrable (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict (openSquare z l)) := hu.memLp.integrable_mul hd
  have a2 : Integrable (fun x => v x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict (openSquare z l)) := hv.memLp.integrable_mul hd
  have b1 : Integrable (fun x => p x i * φ x) (volume.restrict (openSquare z l)) :=
    (hc hu.gradMemLp).integrable_mul hφ2
  have b2 : Integrable (fun x => q x i * φ x) (volume.restrict (openSquare z l)) :=
    (hc hv.gradMemLp).integrable_mul hφ2
  simp only [add_mul, PiLp.add_apply]
  rw [integral_add a1 a2, integral_add b1 b2, hu.weakGrad φ hφ i, hv.weakGrad φ hφ i, neg_add]

lemma isH1_const_mul {u : Plane → ℝ} {p : Plane → Plane} (c : ℝ) (hu : IsH1 (openSquare z l) u p) :
    IsH1 (openSquare z l) (fun x => c * u x) (fun x => c • p x) := by
  refine ⟨hu.memLp.const_mul c, hu.gradMemLp.const_smul c, fun φ hφ i => ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, hu.weakGrad φ hφ i, mul_neg]

end Square

/-! ### The absorption arithmetic -/

/-- The bound of the order `9/10` of `ξ`, after absorption. -/
lemma absorb {P N a n ε CF CD CP : ℝ} (hCF : 0 < CF) (hCD : 0 < CD)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hP : 0 ≤ P)
    (hsmall : 2 * CF * CD * CP * ε ^ 2 ≤ 1 / 2)
    (h1 : P ≤ CF * (√a + N + 1))
    (h2 : N ≤ CD * (1 + ε) * (√n + ε * (√a + ε + CP * ε * P))) :
    P ≤ 2 * CF * (1 + 2 * CD) * (√a + √n + 1) := by
  have hsa := Real.sqrt_nonneg a
  have hsn := Real.sqrt_nonneg n
  have hY : 0 ≤ √n + ε * (√a + ε + CP * ε * P) → N ≤ 2 * CD * (√n + ε * (√a + ε + CP * ε * P)) :=
    fun h => h2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hε1 hCD.le]) h)
  have hN : N ≤ 2 * CD * (√n + √a + 1) + 2 * CD * CP * ε ^ 2 * P ∨ N ≤ 0 := by
    by_cases h : 0 ≤ √n + ε * (√a + ε + CP * ε * P)
    · left
      have h3 := hY h
      have h4 : ε * √a ≤ √a := mul_le_of_le_one_left hsa hε1
      have h5 : ε * ε ≤ 1 := (mul_le_of_le_one_left hε0 hε1).trans hε1
      have h6 : √n + ε * (√a + ε + CP * ε * P) ≤ √n + √a + 1 + CP * ε ^ 2 * P := by
        have : ε * (√a + ε + CP * ε * P) = ε * √a + ε * ε + CP * ε ^ 2 * P := by ring
        linarith only [this, h4, h5]
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * CD)
      linarith only [h3, h7]
    · right
      exact h2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 h).le)
  have h8 : CF * (2 * CD * CP * ε ^ 2 * P) ≤ P / 2 := by
    have := mul_le_mul_of_nonneg_right hsmall hP
    linarith only [this]
  have h9 : 0 ≤ CF * CD * (√n + √a + 1) := by positivity
  have h10 : 0 ≤ CF * √n := by positivity
  rcases hN with hN | hN
  · have h11 := h1.trans (mul_le_mul_of_nonneg_left
      (show √a + N + 1 ≤ √a + (2 * CD * (√n + √a + 1) + 2 * CD * CP * ε ^ 2 * P) + 1 by
        linarith only [hN]) hCF.le)
    linarith only [h11, h8, h9, h10]
  · have h11 := h1.trans (mul_le_mul_of_nonneg_left
      (show √a + N + 1 ≤ √a + 1 by linarith only [hN]) hCF.le)
    have h12 : 0 ≤ CF * √a := by positivity
    linarith only [h11, h9, h10, h12, hCF]

/-- `Y₀² ≤ 4 K² (a + ε²(1+n))` and the bound of `ε Y₀`. -/
lemma absorb_two {Y a n ε K Cφ : ℝ} (hε0 : 0 ≤ ε) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hK : 0 ≤ K) (hC : 0 ≤ Cφ) (hY0 : 0 ≤ Y) (hY : Y ≤ K * (√a + ε * (1 + √n))) :
    Y ^ 2 ≤ 4 * K ^ 2 * (a + ε ^ 2 * (1 + n)) ∧
      Cφ * ε * Y ≤ a / 4 + ((Cφ * K) ^ 2 + 2 * (Cφ * K)) * (ε ^ 2 * (1 + n)) := by
  have hsa := Real.sqrt_nonneg a
  have hsn := Real.sqrt_nonneg n
  have ea : √a ^ 2 = a := Real.sq_sqrt ha
  have en : √n ^ 2 = n := Real.sq_sqrt hn
  have h2s : 2 * √n ≤ n + 1 := by linarith only [sq_nonneg (√n - 1), en]
  have hsn2 : √n ≤ 1 + n := by linarith only [h2s, hsn]
  constructor
  · have h1 := pow_le_pow_left₀ hY0 hY 2
    have h2 : (√a + ε * (1 + √n)) ^ 2 ≤ 4 * (a + ε ^ 2 * (1 + n)) := by
      have h3 := add_sq_le (a := √a) (b := ε * (1 + √n))
      have h4 : (1 + √n) ^ 2 ≤ 2 * (1 + n) := by linarith only [h2s, en]
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ε)
      rw [mul_pow, ea] at h3
      linarith only [h3, h5, ha]
    rw [mul_pow] at h1
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    linarith only [h1, h6]
  · have h1 := mul_le_mul_of_nonneg_left hY (mul_nonneg hC hε0)
    have h2 : Cφ * K * ε * √a ≤ a / 4 + (Cφ * K) ^ 2 * ε ^ 2 := by
      linarith only [sq_nonneg (√a / 2 - Cφ * K * ε), ea]
    have h3 : ε ^ 2 * (1 + √n) ≤ 2 * (ε ^ 2 * (1 + n)) := by
      have := mul_le_mul_of_nonneg_left
        (show 1 + √n ≤ 2 * (1 + n) by linarith only [hsn2, hn]) (sq_nonneg ε)
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hK)
    have h5 : ε ^ 2 ≤ ε ^ 2 * (1 + n) :=
      le_mul_of_one_le_right (sq_nonneg ε) (le_add_of_nonneg_right hn)
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (Cφ * K))
    linarith only [h1, h2, h4, h6]

/-! ### The pair of the square -/

section Pair

variable {z : Plane} {r : ℝ} {ρ : Plane → ℝ}

lemma avg_weight_nonneg {k : Plane → ℝ} (hco : IsCoeff (openSquare z r) ρ k)
    (q : Plane → Plane) : 0 ≤ ⨍ x in openSquare z r, ρ x * ‖q x‖ ^ 2 := by
  have hρ0 : ∀ᵐ x ∂volume.restrict (openSquare z r), 0 ≤ ρ x := by
    obtain ⟨Mc, hMc, h⟩ := hco.bounds
    exact h.mono fun x hx => (inv_nonneg.2 hMc.le).trans hx.1
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg_of_ae (hρ0.mono fun x hx => mul_nonneg hx (sq_nonneg _)))

/-- A solution tested with a function of `H¹₀`. -/
lemma harmonic_test {κ : Plane → ℝ} (hκ : IsCoeff (openSquare z r) ρ κ) {D : Plane → Plane}
    (hD : MemLp D 2 (volume.restrict (openSquare z r)))
    (hs : IsWeakSol (openSquare z r) ρ κ 0 0 D) (ψ : Plane → ℝ) (rψ : Plane → Plane)
    (hψ : IsH10 (openSquare z r) ψ rψ) :
    ∫ x in openSquare z r, ⟪flux ρ κ D x, rψ x⟫ = 0 := by
  have h := Bg.WeakSolH10.proof (openSquare z r) ρ κ 0 D 0 (Spaces.isOpen_openSquare z r) hκ
    MemLp.zero MemLp.zero hD hs ψ rψ hψ
  simpa using h

/-- The negative norm of `𝐚∇f - σ∇f` for a solution `f`, from p.TK.dual. -/
lemma neg_flux_harmonic : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (r σ ε Aε : ℝ) (ρ κ : Plane → ℝ),
    0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ ε → 0 ≤ Aε → IsCoeff (openSquare z r) ρ κ →
    excess z r ρ κ σ ≤ ENNReal.ofReal ε → ∀ (f : Plane → ℝ) (D : Plane → Plane),
    IsH1 (openSquare z r) f D → IsWeakSol (openSquare z r) ρ κ 0 0 D →
    avgEnergy (openSquare z r) ρ D ≤ Aε →
    negNorm (1 / 10) z r (fun x => flux ρ κ D x - σ • D x) ≤ ENNReal.ofReal (C * ε * Aε) := by
  obtain ⟨CD, hCD, hDual⟩ := TK.Dual.proof
  refine ⟨CD, hCD, fun z r σ ε Aε ρ κ hr hσ hε hAε hκ hκe f D hD hs hle => ?_⟩
  have hdiv : divNorm (1 / 10) z r (flux ρ κ D) ≤ ENNReal.ofReal 0 := by
    refine iSup_le fun ψ => iSup_le fun rψ => iSup_le fun hψ => iSup_le fun _ => ?_
    exact ENNReal.ofReal_le_ofReal (harmonic_test hκ hD.gradMemLp hs ψ rψ hψ).le
  have h := (hDual z r σ ε 0 ρ κ hr hκ hσ hε le_rfl hκe f D hD hdiv).1
  rw [Contraction.energyNorm_eq hr, mul_zero, add_zero] at h
  have h2 : ENNReal.ofReal (CD * ε * (r * avgEnergy (openSquare z r) ρ D)) ≤
      ENNReal.ofReal r * ENNReal.ofReal (CD * ε * Aε) := by
    rw [← ENNReal.ofReal_mul hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ CD * ε * r)
    linarith
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top).1 (h.trans h2)

/-- The equation `-σΔφ = ∇·((𝐚∇u - σ∇u) + (𝐚ᵗ∇w - σ∇w))` of the pair. -/
lemma pair_equation {k : Plane → ℝ} {σ : ℝ} (hco : IsCoeff (openSquare z r) ρ k)
    {p : Plane} {u w φ : Plane → ℝ} {Du Dw Dφ : Plane → Plane}
    (hpr : IsPair (openSquare z r) ρ k σ p u w φ Du Dw Dφ) :
    IsWeakSol (openSquare z r) (fun _ => σ) 0
      (fun x => (flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x))
      (fun x => (0 : ℝ) - 0 * φ x) Dφ := by
  intro ψ hψ
  have := Spaces.isFiniteMeasure_openSquare z r
  set U := openSquare z r with hU
  set H : Plane → Plane := fun x =>
    (flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x) with hHd
  have hp0 : MemLp (fun _ : Plane => p) 2 (volume.restrict U) := memLp_const p
  have hDu := hpr.isH1_left.gradMemLp
  have hDw := hpr.isH1_right.gradMemLp
  have hDφ := hpr.isH10.gradMemLp
  have hFu := hco.memLp_flux hDu
  have hFw := hco.neg.memLp_flux hDw
  have hHL : MemLp H 2 (volume.restrict U) :=
    (hFu.sub (hDu.const_smul σ)).add (hFw.sub (hDw.const_smul σ))
  have hψ10 : IsH10 U ψ (∇ ψ) :=
    isH10_of_contDiff (hψ.contDiff.of_le (by exact_mod_cast le_top)) hψ.compact hψ.support
  have hgψ := hψ10.gradMemLp
  have horth := hpr.flux.2 ψ (∇ ψ) hψ10.toIsH1
  have hu0 := harmonic_test hco hDu hpr.harmonic_left ψ (∇ ψ) hψ10
  have hw0 := harmonic_test hco.neg hDw hpr.harmonic_right ψ (∇ ψ) hψ10
  have i1 := Norms.integrable_inner hFu hgψ
  have i2 := Norms.integrable_inner hFw hgψ
  have i3 : Integrable (fun x => ⟪σ • p, ∇ ψ x⟫) (volume.restrict U) :=
    Norms.integrable_inner (hp0.const_smul σ) hgψ
  have i4 : Integrable (fun x => ⟪σ • Dφ x, ∇ ψ x⟫) (volume.restrict U) :=
    Norms.integrable_inner (hDφ.const_smul σ) hgψ
  have i5 := Norms.integrable_inner hHL hgψ
  have i12 : Integrable (fun x => ⟪flux ρ k Du x, ∇ ψ x⟫ - ⟪flux ρ (-k) Dw x, ∇ ψ x⟫)
      (volume.restrict U) := i1.sub i2
  have i12' : Integrable (fun x => ⟪flux ρ k Du x, ∇ ψ x⟫ + ⟪flux ρ (-k) Dw x, ∇ ψ x⟫)
      (volume.restrict U) := i1.add i2
  have hp1 : ∫ x in U, ⟪σ • p, ∇ ψ x⟫ = 0 := by
    simp only [inner_sub_left] at horth
    rw [integral_sub i12 i3, integral_sub i1 i2, hu0, hw0, sub_zero, zero_sub, neg_eq_zero]
      at horth
    exact horth
  have hflux : ∀ x, flux (fun _ => σ) 0 Dφ x = σ • Dφ x := fun x => by simp [flux]
  have hae : ∀ᵐ x ∂volume.restrict U, ⟪σ • Dφ x, ∇ ψ x⟫ + ⟪H x, ∇ ψ x⟫ =
      (⟪flux ρ k Du x, ∇ ψ x⟫ + ⟪flux ρ (-k) Dw x, ∇ ψ x⟫) - ⟪σ • p, ∇ ψ x⟫ := by
    filter_upwards [hpr.sum_grad] with x hx
    have e1 : σ • Dφ x + H x = flux ρ k Du x + flux ρ (-k) Dw x - σ • p := by
      have e2 : Dφ x = Du x + Dw x - p := by rw [hx]; abel
      rw [hHd, e2]
      dsimp only
      module
    rw [← inner_add_left, e1, inner_sub_left, inner_add_left]
  have h := integral_congr_ae hae
  rw [integral_add i4 i5, integral_sub i12' i3, integral_add i1 i2, hu0, hw0, hp1] at h
  have e4 : ∀ x, ((0 : ℝ) - 0 * φ x) * ψ x - ⟪H x, ∇ ψ x⟫ = -⟪H x, ∇ ψ x⟫ := fun x => by ring
  simp only [e4, integral_neg, hflux]
  linarith

end Pair

/-- The facts on the pair `(u, w)` of the square and `p` which are used. -/
lemma pair_facts : ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ (z : Plane) (r σ ε : ℝ) (ρ k : Plane → ℝ), 0 < r →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ ε → ε ≤ 1 → IsCoeff (openSquare z r) ρ k →
    excess z r ρ k σ ≤ ENNReal.ofReal ε → ∀ (p : Plane), ‖p‖ = 1 →
    ∀ (u w φ : Plane → ℝ) (Du Dw Dφ : Plane → Plane),
      IsPair (openSquare z r) ρ k σ p u w φ Du Dw Dφ →
      matVec (fluxDefect (openSquare z r) ρ k σ) p =
          ⨍ x in openSquare z r, (flux ρ k Du x - σ • Du x) ∧
        ⨍ x in openSquare z r, ρ x * ‖Dw x‖ ^ 2 ≤ ε ^ 2 / 2 ∧
        nrm z r φ ≤ Cφ * ε * r ∧ negNorm (1 / 10) z r Dφ ≤ ENNReal.ofReal (Cφ * ε) := by
  obtain ⟨CD, hCD, hneg⟩ := neg_flux_harmonic
  obtain ⟨CN, hCN, hNDual⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨3 * CN * CD, by positivity, ?_⟩
  intro z r σ ε ρ k hr hσ hε0 hε1 hco hexc p hp u w φ Du Dw Dφ hpr
  have := Spaces.isFiniteMeasure_openSquare z r
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ.1
  have hdef : defect (openSquare z r) ρ k σ ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ hexc
    have h := le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
      ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z r i K) ρ k σ) 0 (fun _ => 0)
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul] at h
    rwa [NormsGrid.cell_zero] at h
  obtain ⟨hmat, hW, hUu⟩ := (Excess.FluxDefectPair.proof z r hr ρ k σ ε hco hσ hε0 hdef).2
    p u w φ Du Dw Dφ hpr
  rw [hp, mul_one] at hW
  rw [hp, one_pow, mul_one] at hUu
  have hsq2 : √σ / 2 * ε ≤ 1 := by
    have h1 : √σ ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith only [hσ.2]
    have h2 : √σ / 2 ≤ 1 := by linarith only [h1]
    exact (mul_le_of_le_one_left hε0 h2).trans hε1
  have hAu : avgEnergy (openSquare z r) ρ Du ≤ 2 := by
    have h0 : 0 ≤ avgEnergy (openSquare z r) ρ Du := Real.sqrt_nonneg _
    have h1 : avgEnergy (openSquare z r) ρ Du ^ 2 ≤ 2 ^ 2 := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
      linarith
    exact (sq_le_sq₀ h0 (by norm_num)).1 h1
  have hAw : avgEnergy (openSquare z r) ρ Dw ≤ 1 := hW.trans hsq2
  have hW2 : ⨍ x in openSquare z r, ρ x * ‖Dw x‖ ^ 2 ≤ ε ^ 2 / 2 := by
    have h1 : avgEnergy (openSquare z r) ρ Dw ^ 2 = ⨍ x in openSquare z r, ρ x * ‖Dw x‖ ^ 2 :=
      Real.sq_sqrt (avg_weight_nonneg hco Dw)
    have h2 := pow_le_pow_left₀ (show 0 ≤ avgEnergy (openSquare z r) ρ Dw from
      Real.sqrt_nonneg _) hW 2
    rw [h1, mul_pow, div_pow, Real.sq_sqrt hσ0.le] at h2
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right (show σ / 2 ^ 2 ≤ 1 / 2 by linarith only [hσ.2])
      (sq_nonneg ε)
    linarith only [this]
  have hexcneg : excess z r ρ (-k) σ ≤ ENNReal.ofReal ε := by
    rw [Coarse.excess_neg]; exact hexc
  have hNu := hneg z r σ ε 2 ρ k hr hσ hε0 (by norm_num) hco hexc u Du hpr.isH1_left
    hpr.harmonic_left hAu
  have hNw := hneg z r σ ε 1 ρ (-k) hr hσ hε0 zero_le_one hco.neg hexcneg w Dw hpr.isH1_right
    hpr.harmonic_right hAw
  have hDu := hpr.isH1_left.gradMemLp
  have hDw := hpr.isH1_right.gradMemLp
  have hGu : MemLp (fun x => flux ρ k Du x - σ • Du x) 2 (volume.restrict (openSquare z r)) :=
    (hco.memLp_flux hDu).sub (hDu.const_smul σ)
  have hGw : MemLp (fun x => flux ρ (-k) Dw x - σ • Dw x) 2
      (volume.restrict (openSquare z r)) := (hco.neg.memLp_flux hDw).sub (hDw.const_smul σ)
  set H : Plane → Plane := fun x =>
    (flux ρ k Du x - σ • Du x) + (flux ρ (-k) Dw x - σ • Dw x) with hHd
  have hHL : MemLp H 2 (volume.restrict (openSquare z r)) := hGu.add hGw
  have hHneg : negNorm (1 / 10) z r H ≤ ENNReal.ofReal (3 * CD * ε) := by
    refine (Norms.negNorm_add_le _ hGu hGw).trans ((add_le_add hNu hNw).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hφnorm : funNorm (1 / 10) z r φ Dφ ≤ ENNReal.ofReal (3 * CN * CD * ε * r) := by
    have h := hNDual z r σ 0 hr hσ le_rfl H (fun _ => 0) φ Dφ hHL MemLp.zero hpr.isH10
      (pair_equation hco hpr)
    rw [Norms.negNorm_zero, mul_zero, add_zero] at h
    refine h.trans ((mul_le_mul_right hHneg _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨hmat, hW2, ?_, ?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_self_add.trans hφnorm)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h : ENNReal.ofReal r * negNorm (1 / 10) z r Dφ ≤
        ENNReal.ofReal r * ENNReal.ofReal (3 * CN * CD * ε) := by
      refine (le_add_self.trans hφnorm).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hr.le, mul_comm r]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top).1 h

/-! ### The equation of `Φ`, tested -/

/-- The pairing of `𝐚∇Φ` with the gradient of a function of `H¹₀`, by (12.23) and
(6.12). -/
lemma source_pair : ∃ CP : ℝ, 0 < CP ∧ ∀ (z : Plane) (r ε : ℝ) (ρ k : Plane → ℝ)
    (e : Plane → Plane), 0 < r → 0 ≤ ε → IsCoeff (openSquare z r) ρ k →
    ContinuousOn e (openSquare z r) →
    holderNorm (9 / 10) z r (fun x => r • e x) ≤ ENNReal.ofReal ε →
    ∀ (p : Plane) (ξ : Plane → ℝ) (Dξ : Plane → Plane), ‖p‖ = 1 → IsH1 (openSquare z r) ξ Dξ →
    IsWeakSol (openSquare z r) ρ k (fun x => -(ξ x • e x)) (fun x => -(ξ x / r ^ 2 + ⟪e x, p⟫))
      (fun x => p + Dξ x) →
    posNorm (1 / 10) z r (fun x => ξ x / r) ≠ ∞ ∧
    ∀ (ψ : Plane → ℝ) (rψ : Plane → Plane), IsH10 (openSquare z r) ψ rψ →
      ∀ N₁ N₂ : ℝ, 0 ≤ N₂ → nrm z r ψ ≤ N₁ →
      negNorm (1 / 10) z r rψ ≤ ENNReal.ofReal N₂ →
      |⨍ x in openSquare z r, ⟪flux ρ k (fun y => p + Dξ y) x, rψ x⟫| ≤
        r⁻¹ * ((nrm z r (fun x => ξ x / r) + ε) * N₁) +
          N₂ * (CP * ε * (posNorm (1 / 10) z r (fun x => ξ x / r)).toReal) := by
  obtain ⟨CF, hCF, hFun⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨CP, hCP, hProd⟩ := TransferPf.exists_product (s := 1 / 10) (α := 9 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨CP, hCP, fun z r ε ρ k e hr hε0 hco hec hhol p ξ Dξ hp hξ hsol => ?_⟩
  set U := openSquare z r with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare z r
  have hUm : MeasurableSet U := hUo.measurableSet
  have := Spaces.isFiniteMeasure_openSquare z r
  have hre : ∀ x ∈ U, ‖r • e x‖ ≤ ε := (Norms.holderNorm_bounds hr hε0 hhol).1
  have hrem : AEStronglyMeasurable (fun x => r • e x) (volume.restrict U) :=
    (hec.aestronglyMeasurable hUm).const_smul r
  have hem : AEStronglyMeasurable e (volume.restrict U) := hec.aestronglyMeasurable hUm
  have he : ∀ x ∈ U, ‖e x‖ ≤ ε / r := fun x hx => by
    have h := hre x hx
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h
    rw [le_div_iff₀ hr, mul_comm]
    exact h
  have heae : ∀ᵐ x ∂volume.restrict U, ‖e x‖ ≤ ε / r := (ae_restrict_mem hUm).mono he
  set v : Plane → ℝ := fun x => ξ x / r with hvd
  have hv : IsH1 U v (fun x => r⁻¹ • Dξ x) := by
    have e1 : v = fun x => r⁻¹ * ξ x := funext fun x => by
      simp only [hvd, div_eq_inv_mul]
    rw [e1]
    exact isH1_const_mul r⁻¹ hξ
  set DΦ : Plane → Plane := fun x => p + Dξ x with hDΦd
  have hp0 : MemLp (fun _ : Plane => p) 2 (volume.restrict U) := memLp_const p
  have hDΦ : MemLp DΦ 2 (volume.restrict U) := hp0.add hξ.gradMemLp
  have hξe : MemLp (fun x => ξ x • e x) 2 (volume.restrict U) := by
    refine hξ.memLp.of_le_mul (c := ε / r) (hξ.memLp.aestronglyMeasurable.smul hem)
      (heae.mono fun x hx => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  set h₁ : Plane → ℝ := fun x => ⟪r • e x, p⟫ with hh1
  have hh1b : ∀ x ∈ U, ‖h₁ x‖ ≤ ε := fun x hx => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hp, mul_one]
    exact hre x hx
  have hh1m : AEStronglyMeasurable h₁ (volume.restrict U) :=
    hrem.inner aestronglyMeasurable_const
  have hh1L : MemLp h₁ 2 (volume.restrict U) :=
    MemLp.of_bound hh1m ε ((ae_restrict_mem hUm).mono hh1b)
  set qq : Plane → ℝ := fun x => -(ξ x / r ^ 2 + ⟪e x, p⟫) with hqq
  have hqqe : qq = fun x => (-r⁻¹) * (v x + h₁ x) := by
    funext x
    simp only [hqq, hvd, hh1, real_inner_smul_left]
    field_simp
  have hqqL : MemLp qq 2 (volume.restrict U) := by
    rw [hqqe]; exact (hv.memLp.add hh1L).const_mul _
  have hgL : MemLp (fun x => -(ξ x • e x)) 2 (volume.restrict U) := hξe.neg
  -- the equation of `Φ`, averaged
  have hkey : ∀ ψ rψ, IsH10 U ψ rψ → ⨍ x in U, ⟪flux ρ k DΦ x, rψ x⟫ =
      -(r⁻¹ * ((⨍ x in U, v x * ψ x) + ⨍ x in U, h₁ x * ψ x)) +
        ⨍ x in U, ⟪rψ x, ξ x • e x⟫ := by
    intro ψ rψ hψ
    have i1 : Integrable (fun x => v x * ψ x) (volume.restrict U) :=
      hv.memLp.integrable_mul hψ.memLp
    have i2 : Integrable (fun x => h₁ x * ψ x) (volume.restrict U) :=
      hh1L.integrable_mul hψ.memLp
    have i3 : Integrable (fun x => ⟪rψ x, ξ x • e x⟫) (volume.restrict U) :=
      Norms.integrable_inner hψ.gradMemLp hξe
    have hw := Bg.WeakSolH10.proof U ρ k _ _ _ hUo hco hgL hqqL hDΦ hsol ψ rψ hψ
    have e1 : ∀ x, qq x * ψ x - ⟪-(ξ x • e x), rψ x⟫ =
        (-r⁻¹) * (v x * ψ x + h₁ x * ψ x) + ⟪rψ x, ξ x • e x⟫ := by
      intro x
      rw [hqqe, inner_neg_left, real_inner_comm]
      ring
    have i12 : Integrable (fun x => (-r⁻¹) * (v x * ψ x + h₁ x * ψ x)) (volume.restrict U) :=
      (i1.add i2).const_mul _
    rw [setAverage_eq, setAverage_eq, setAverage_eq, setAverage_eq, hw]
    simp only [e1]
    rw [integral_add i12 i3, integral_const_mul, integral_add i1 i2]
    simp only [smul_eq_mul]
    ring
  have hPfin : posNorm (1 / 10) z r v ≠ ∞ := by
    have h := (hFun z r hr v _ hv).2.2
    refine ne_top_of_le_ne_top ?_ h
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact ((Norms.memLp_squareMeasure_iff hr).2 hv.memLp).eLpNorm_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((Norms.memLp_squareMeasure_iff hr).2 hv.gradMemLp).eLpNorm_ne_top
  refine ⟨hPfin, fun ψ rψ hψ N₁ N₂ hN2 h1 h2 => ?_⟩
  set P := (posNorm (1 / 10) z r v).toReal with hPd
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPof : posNorm (1 / 10) z r v = ENNReal.ofReal P := (ENNReal.ofReal_toReal hPfin).symm
  have hξeP : posNorm (1 / 10) z r (fun x => ξ x • e x) ≤ ENNReal.ofReal (CP * ε * P) := by
    have h := (hProd z r ε hr).2 (fun x => r • e x) hhol v
    have e1 : (fun x => v x • r • e x) = fun x => ξ x • e x := funext fun x => by
      rw [smul_smul, hvd]
      field_simp
    rw [e1, hPof, ← ENNReal.ofReal_mul (by positivity)] at h
    exact h
  rw [hkey ψ rψ hψ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 hr)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hr).le
    have b1 := abs_average_mul_le hr hv.memLp hψ.memLp
    have b2 := abs_average_mul_le hr hh1L hψ.memLp
    have b3 : nrm z r h₁ ≤ ε := nrm_le_of_bound hr hε0 hh1m hh1b
    have b4 := mul_le_mul_of_nonneg_left h1 (nrm_nonneg (z := z) (l := r) v)
    have b5 := mul_le_mul b3 h1 (nrm_nonneg _) hε0
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (b1.trans b4) (b2.trans b5)
  · exact TransferPf.pairing_abs hr hN2 (mul_nonneg (mul_nonneg hCP.le hε0) hP0) h2 hξeP

/-! ### The bound of the order `9/10` of `ξ` -/

lemma order_bound {CP : ℝ} (hCP : 0 < CP) : ∃ K ε₁ : ℝ, 0 < K ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧
    ∀ (z : Plane) (r σ ε : ℝ) (ρ k : Plane → ℝ), 0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ ε →
    ε ≤ ε₁ → IsCoeff (openSquare z r) ρ k → excess z r ρ k σ ≤ ENNReal.ofReal ε →
    ∀ (p : Plane) (ξ : Plane → ℝ) (Dξ : Plane → Plane), ‖p‖ = 1 → IsH1 (openSquare z r) ξ Dξ →
    posNorm (1 / 10) z r (fun x => ξ x / r) ≠ ∞ →
    ∀ Y : ℝ, Y = nrm z r (fun x => ξ x / r) + ε +
        CP * ε * (posNorm (1 / 10) z r (fun x => ξ x / r)).toReal →
    divNorm (1 / 10) z r (flux ρ k (fun y => p + Dξ y)) ≤ ENNReal.ofReal (r * Y) →
    Y ≤ K * (nrm z r (fun x => ξ x / r) +
      ε * (1 + √(⨍ x in openSquare z r, ρ x * ‖p + Dξ x‖ ^ 2))) := by
  obtain ⟨CD, hCD, hDual⟩ := TK.Dual.proof
  obtain ⟨CF, hCF, hFun⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set K₁ := 2 * CF * (1 + 2 * CD) with hK1d
  have hK1 : 0 < K₁ := by positivity
  have hsm0 : 0 < 4 * CF * CD * CP + 1 := by positivity
  refine ⟨1 + CP * K₁, min 1 (4 * CF * CD * CP + 1)⁻¹, by positivity,
    lt_min one_pos (inv_pos.2 hsm0), min_le_left _ _, ?_⟩
  intro z r σ ε ρ k hr hσ hε0 hε hco hexc p ξ Dξ hp hξ hPfin Y hYd hdivΦ
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hsmall : 2 * CF * CD * CP * ε ^ 2 ≤ 1 / 2 := by
    have h1 : ε ^ 2 ≤ ε := by
      rw [sq]; exact mul_le_of_le_one_left hε0 hε1
    have h2 : ε * (4 * CF * CD * CP + 1) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (hε.trans (min_le_right _ _)) hsm0.le
      rwa [inv_mul_cancel₀ hsm0.ne'] at h
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * CF * CD * CP)
    linarith only [h2, h3, hε0]
  set U := openSquare z r with hU
  have := Spaces.isFiniteMeasure_openSquare z r
  set v : Plane → ℝ := fun x => ξ x / r with hvd
  set Dv : Plane → Plane := fun x => r⁻¹ • Dξ x with hDvd
  have hv : IsH1 U v Dv := by
    have e1 : v = fun x => r⁻¹ * ξ x := funext fun x => by
      simp only [hvd, div_eq_inv_mul]
    rw [e1]
    exact isH1_const_mul r⁻¹ hξ
  set DΦ : Plane → Plane := fun x => p + Dξ x with hDΦd
  have hp0 : MemLp (fun _ : Plane => p) 2 (volume.restrict U) := memLp_const p
  have hDΦ : MemLp DΦ 2 (volume.restrict U) := hp0.add hξ.gradMemLp
  have hΦ : IsH1 U (fun x => ⟪p, x⟫ + ξ x) DΦ := isH1_add (FluxDefect.isH1_affine z r p) hξ
  set n := ⨍ x in U, ρ x * ‖DΦ x‖ ^ 2 with hn
  set sa := nrm z r v with hsa
  have hsa0 : 0 ≤ sa := nrm_nonneg _
  set P := (posNorm (1 / 10) z r v).toReal with hPd
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPof : posNorm (1 / 10) z r v = ENNReal.ofReal P := (ENNReal.ofReal_toReal hPfin).symm
  have hY0 : 0 ≤ Y := hYd ▸ add_nonneg (add_nonneg hsa0 hε0)
    (mul_nonneg (mul_nonneg hCP.le hε0) hP0)
  have hdualΦ := hDual z r σ ε (r * Y) ρ k hr hco hσ hε0 (by positivity) hexc
    (fun x => ⟪p, x⟫ + ξ x) DΦ hΦ hdivΦ
  have hsn : energyNorm U ρ DΦ = r * √n := Contraction.energyNorm_eq hr ρ DΦ
  have hNfin : negNorm (1 / 10) z r DΦ ≠ ∞ := Norms.negNorm_ne_top hr _ hDΦ
  set N := (negNorm (1 / 10) z r DΦ).toReal with hNd
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNof : negNorm (1 / 10) z r DΦ = ENNReal.ofReal N := (ENNReal.ofReal_toReal hNfin).symm
  have hN : N ≤ CD * (1 + ε) * (√n + ε * Y) := by
    have h := hdualΦ.2
    have h' : ENNReal.ofReal r * negNorm (1 / 10) z r DΦ ≤
        ENNReal.ofReal r * ENNReal.ofReal (CD * (1 + ε) * (√n + ε * Y)) := by
      have h1 : ENNReal.ofReal r * negNorm (1 / 10) z r DΦ ≤
          funNorm (1 / 10) z r (fun x => ⟪p, x⟫ + ξ x - ⨍ y in U, (⟪p, y⟫ + ξ y)) DΦ :=
        le_add_self
      refine h1.trans ((le_add_right le_rfl).trans (h.trans (le_of_eq ?_)))
      rw [← ENNReal.ofReal_mul hr.le, hsn]
      congr 1
      ring
    have h'' := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top).1 h'
    rw [hNof] at h''
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCD.le
      (by linarith only [hε0])) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε0 hY0)))).1 h''
  have hPN : P ≤ CF * (sa + N + 1) := by
    have h := (hFun z r hr v Dv hv).1
    have h1 : negNorm (1 / 10) z r (fun _ : Plane => p) ≤ ENNReal.ofReal 1 := by
      refine (Norms.negNorm_le_posNorm hr _ (1 / 10) hp0).trans ?_
      exact (TransferPf.posNorm_const_le hr _ p).trans_eq (by rw [hp])
    have h2 : negNorm (1 / 10) z r Dv ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (N + 1) := by
      have e1 : Dv = fun x => r⁻¹ • (DΦ x - p) := funext fun x => by
        simp only [hDvd, hDΦd, add_sub_cancel_left]
      rw [e1]
      refine (Norms.negNorm_const_smul_le hr _ _ _).trans ?_
      rw [Real.enorm_eq_ofReal (inv_nonneg.2 hr.le)]
      refine mul_le_mul_right ?_ _
      refine (Norms.negNorm_sub_le _ hDΦ hp0).trans ?_
      rw [ENNReal.ofReal_add hN0 zero_le_one, hNof]
      exact add_le_add le_rfl h1
    have h3 : funNorm (1 / 10) z r v Dv ≤ ENNReal.ofReal (sa + N + 1) := by
      rw [funNorm, ← ofReal_nrm hr hv.memLp, ← hsa]
      have h4 := mul_le_mul_right h2 (ENNReal.ofReal r)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one,
        one_mul] at h4
      rw [add_assoc, ENNReal.ofReal_add hsa0 (by positivity)]
      exact add_le_add le_rfl h4
    have h5 := h.trans (mul_le_mul_right h3 _)
    rw [hPof, ← ENNReal.ofReal_mul hCF.le] at h5
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCF.le (by linarith only [hsa0, hN0]))).1 h5
  have hsq : √(sa ^ 2) = sa := Real.sqrt_sq hsa0
  have hPK : P ≤ K₁ * (sa + √n + 1) := by
    have h := absorb (P := P) (N := N) (a := sa ^ 2) (n := n) (ε := ε) (CF := CF) (CD := CD)
      (CP := CP) hCF hCD hε0 hε1 hP0 hsmall (by rw [hsq]; exact hPN)
      (by rw [hsq, ← hYd]; exact hN)
    rwa [hsq] at h
  have h1 := mul_le_mul_of_nonneg_left hPK (by positivity : 0 ≤ CP * ε)
  have h2 : ε * sa ≤ sa := mul_le_of_le_one_left hsa0 hε1
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ CP * K₁)
  have h4 : 0 ≤ ε * √n := mul_nonneg hε0 (Real.sqrt_nonneg _)
  rw [hYd]
  linarith only [h1, h3, h4]

/-! ### The flux of `Φ - u` -/

/-- `|⨍(𝐚∇ζ - σ∇ζ)| ≤ C ε (Z(ζ) + 2 Y)` for `ζ = ∇(Φ - u)`. -/
lemma flux_diff : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (r σ ε Y : ℝ) (ρ k : Plane → ℝ), 0 < r →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ ε → ε ≤ 1 → 0 ≤ Y → IsCoeff (openSquare z r) ρ k →
    excess z r ρ k σ ≤ ENNReal.ofReal ε → ∀ (f u : Plane → ℝ) (D Du : Plane → Plane),
    IsH1 (openSquare z r) f D → IsH1 (openSquare z r) u Du →
    IsWeakSol (openSquare z r) ρ k 0 0 Du →
    divNorm (1 / 10) z r (flux ρ k D) ≤ ENNReal.ofReal (r * Y) →
    ‖(⨍ x in openSquare z r, (flux ρ k D x - σ • D x)) -
        ⨍ x in openSquare z r, (flux ρ k Du x - σ • Du x)‖ ≤
      C * ε * (√(⨍ x in openSquare z r, ρ x * ‖D x - Du x‖ ^ 2) + 2 * Y) := by
  obtain ⟨CD, hCD, hDual⟩ := TK.Dual.proof
  refine ⟨CD, hCD, ?_⟩
  intro z r σ ε Y ρ k hr hσ hε0 hε1 hY0 hco hexc f u D Du hf hu hsol hdiv
  set U := openSquare z r with hU
  have := Spaces.isFiniteMeasure_openSquare z r
  set Z2 := ⨍ x in U, ρ x * ‖D x - Du x‖ ^ 2 with hZ2
  set ζ : Plane → Plane := fun x => D x - Du x with hζd
  have hD := hf.gradMemLp
  have hDu := hu.gradMemLp
  have hζL : MemLp ζ 2 (volume.restrict U) := hD.sub hDu
  have hζ : IsH1 U (fun x => f x + (-1) * u x) ζ := by
    have h := isH1_add hf (isH1_const_mul (-1) hu)
    have e1 : (fun x => D x + (-1 : ℝ) • Du x) = ζ := funext fun x => by
      rw [neg_one_smul, ← sub_eq_add_neg]
    rwa [e1] at h
  have hFD := hco.memLp_flux hD
  have hFu := hco.memLp_flux hDu
  have hFζ := hco.memLp_flux hζL
  have hflux : ∀ x, flux ρ k ζ x = flux ρ k D x - flux ρ k Du x := by
    intro x
    simp only [flux, hζd, Spaces.rot_sub]
    module
  have hdivζ : divNorm (1 / 10) z r (flux ρ k ζ) ≤ ENNReal.ofReal (r * Y) := by
    refine iSup_le fun ψ => iSup_le fun rψ => iSup_le fun hψ => iSup_le fun hfn => ?_
    have i1 := Norms.integrable_inner hFD hψ.gradMemLp
    have i2 := Norms.integrable_inner hFu hψ.gradMemLp
    have e1 : ∫ x in U, ⟪flux ρ k ζ x, rψ x⟫ = ∫ x in U, ⟪flux ρ k D x, rψ x⟫ := by
      simp only [hflux, inner_sub_left]
      rw [integral_sub i1 i2, harmonic_test hco hDu hsol ψ rψ hψ, sub_zero]
    refine (congrArg ENNReal.ofReal e1).le.trans (le_trans ?_ hdiv)
    unfold divNorm sourceNorm
    exact le_iSup_of_le ψ (le_iSup_of_le rψ (le_iSup_of_le hψ (le_iSup_of_le hfn le_rfl)))
  have hdualζ := (hDual z r σ ε (r * Y) ρ k hr hco hσ hε0 (by positivity) hexc _ ζ hζ
    hdivζ).1
  have hZζ : energyNorm U ρ ζ = r * √Z2 := Contraction.energyNorm_eq hr ρ ζ
  have hGζ : MemLp (fun x => flux ρ k ζ x - σ • ζ x) 2 (volume.restrict U) :=
    hFζ.sub (hζL.const_smul σ)
  have hnegζ : negNorm (1 / 10) z r (fun x => flux ρ k ζ x - σ • ζ x) ≤
      ENNReal.ofReal (CD * ε * (√Z2 + 2 * Y)) := by
    have h2 : ENNReal.ofReal (CD * ε * (energyNorm U ρ ζ + (1 + ε) * (r * Y))) ≤
        ENNReal.ofReal r * ENNReal.ofReal (CD * ε * (√Z2 + 2 * Y)) := by
      rw [← ENNReal.ofReal_mul hr.le, hZζ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (1 + ε) * (r * Y) ≤ 2 * (r * Y) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ CD * ε)
      linarith
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top).1 (hdualζ.trans h2)
  have havgζ := TransferPf.norm_average_le hr (by positivity) hGζ hnegζ
  have e2 : ⨍ x in U, (flux ρ k ζ x - σ • ζ x) =
      (⨍ x in U, (flux ρ k D x - σ • D x)) - ⨍ x in U, (flux ρ k Du x - σ • Du x) := by
    have e3 : (fun x => flux ρ k ζ x - σ • ζ x) =
        fun x => (flux ρ k D x - σ • D x) - (flux ρ k Du x - σ • Du x) := funext fun x => by
      rw [hflux, hζd]
      module
    have hGD : MemLp (fun x => flux ρ k D x - σ • D x) 2 (volume.restrict U) :=
      hFD.sub (hD.const_smul σ)
    have hGu : MemLp (fun x => flux ρ k Du x - σ • Du x) 2 (volume.restrict U) :=
      hFu.sub (hDu.const_smul σ)
    have h := average_sub_const_mul (z := z) (l := r) 1 hGD hGu
    simp only [one_smul] at h
    rw [e3, h]
  rwa [e2] at havgζ

/-- The square of the last estimate. -/
lemma square_end {x Y Z2 S T M C CD ε : ℝ} (hx : 0 ≤ x) (hZ : 0 ≤ Z2) (hT : 0 ≤ T)
    (h : x ≤ CD * ε * (√Z2 + 2 * Y)) (h5 : Z2 + 4 * Y ^ 2 ≤ S + M * T) (hM : M ≤ C)
    (hC : 2 * CD ^ 2 ≤ C) : x ^ 2 ≤ C * ε ^ 2 * (S + C * T) := by
  have h1 := pow_le_pow_left₀ hx h 2
  have h2 : (CD * ε * (√Z2 + 2 * Y)) ^ 2 ≤ 2 * CD ^ 2 * ε ^ 2 * (Z2 + 4 * Y ^ 2) := by
    have h3 := add_sq_le (a := √Z2) (b := 2 * Y)
    rw [Real.sq_sqrt hZ] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (CD * ε))
    linarith only [h4]
  have h7 : 0 ≤ S + M * T := le_trans (by positivity) h5
  have h8 : S + M * T ≤ S + C * T := by
    have := mul_le_mul_of_nonneg_right hM hT
    linarith only [this]
  have h9 : 2 * CD ^ 2 * ε ^ 2 ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg ε)
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  refine h1.trans (h2.trans ?_)
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
  exact mul_le_mul h9 h8 h7 (mul_nonneg hC0 (sq_nonneg ε))

/-- `|⨍ξ𝐞| ≤ a/8 + 2ε²`. -/
lemma source_average {z : Plane} {r ε : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) {e : Plane → Plane}
    {ξ : Plane → ℝ} (hξ : MemLp ξ 2 (volume.restrict (openSquare z r)))
    (hhol : holderNorm (9 / 10) z r (fun x => r • e x) ≤ ENNReal.ofReal ε) :
    ‖⨍ x in openSquare z r, ξ x • e x‖ ≤
      (⨍ x in openSquare z r, (ξ x / r) ^ 2) / 8 + 2 * ε ^ 2 := by
  set U := openSquare z r with hU
  have := Spaces.isFiniteMeasure_openSquare z r
  have hUm : MeasurableSet U := (Spaces.isOpen_openSquare z r).measurableSet
  have hre : ∀ x ∈ U, ‖r • e x‖ ≤ ε := (Norms.holderNorm_bounds hr hε0 hhol).1
  set v : Plane → ℝ := fun x => ξ x / r with hvd
  have hvL : MemLp v 2 (volume.restrict U) := by
    have e1 : v = fun x => r⁻¹ * ξ x := funext fun x => by
      simp only [hvd, div_eq_inv_mul]
    rw [e1]
    exact hξ.const_mul _
  have hb : ∀ x ∈ U, ‖ξ x • e x‖ ≤ (v x) ^ 2 / 8 + 2 * ε ^ 2 := by
    intro x hx
    have e1 : ‖ξ x • e x‖ = |v x| * ‖r • e x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hvd, abs_div,
        abs_of_pos hr]
      field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (hre x hx) (abs_nonneg _)).trans ?_
    linarith only [sq_nonneg (|v x| - 4 * ε), sq_abs (v x)]
  have hv2 : Integrable (fun x => (v x) ^ 2) (volume.restrict U) := hvL.integrable_sq
  have hbi : Integrable (fun x => (v x) ^ 2 / 8 + 2 * ε ^ 2) (volume.restrict U) :=
    (hv2.div_const _).add (integrable_const _)
  have h1 : ‖∫ x in U, ξ x • e x‖ ≤ ∫ x in U, ((v x) ^ 2 / 8 + 2 * ε ^ 2) :=
    norm_integral_le_of_norm_le hbi ((ae_restrict_mem hUm).mono hb)
  have h2 : ⨍ x in U, ((v x) ^ 2 / 8 + 2 * ε ^ 2) =
      (⨍ x in U, (v x) ^ 2) / 8 + 2 * ε ^ 2 := by
    have hr2 : volume.real U = r ^ 2 := Hoelder.volume_real_openSquare z hr.le
    rw [setAverage_eq, setAverage_eq, integral_add (hv2.div_const _) (integrable_const _),
      integral_div, setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, hr2]
    field_simp
  change _ ≤ (⨍ x in U, (v x) ^ 2) / 8 + 2 * ε ^ 2
  rw [← h2, setAverage_eq, setAverage_eq, norm_smul, smul_eq_mul, Real.norm_of_nonneg
    (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 measureReal_nonneg)

end ExcMean

open ExcMean

theorem Excess.PhiLocal.proof : Excess.PhiLocal.Stmt := by
  obtain ⟨Cφ, hCφ, hpair⟩ := pair_facts
  obtain ⟨CP, hCP, hsrc⟩ := source_pair
  obtain ⟨K₂, ε₁, hK2, hε1p, hε11, horder⟩ := order_bound hCP
  obtain ⟨CD, hCD, hfd⟩ := flux_diff
  set K₃ := (Cφ * K₂) ^ 2 + 2 * (Cφ * K₂) with hK3d
  have hK3 : 0 < K₃ := by positivity
  set M := K₃ + 2 + 16 * K₂ ^ 2 with hMd
  have hM0 : 0 < M := by positivity
  set C := 2 * CD ^ 2 + M + 1 with hCd
  have hC0 : 0 < C := by positivity
  refine ⟨C, ε₁, hC0, hε1p, ?_⟩
  intro z r σ ε ρ k e hr hσ hε hco hexc hec hhol p ξ Dξ hp hξ hsol a n A B S
  have hε0 : 0 ≤ ε := hε.1.le
  have hε1 : ε ≤ 1 := hε.2.trans hε11
  have := Spaces.isFiniteMeasure_openSquare z r
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ.1
  set DΦ : Plane → Plane := fun x => p + Dξ x with hDΦd
  have hp0 : MemLp (fun _ : Plane => p) 2 (volume.restrict (openSquare z r)) := memLp_const p
  have hDΦ : MemLp DΦ 2 (volume.restrict (openSquare z r)) := hp0.add hξ.gradMemLp
  have hΦ : IsH1 (openSquare z r) (fun x => ⟪p, x⟫ + ξ x) DΦ :=
    isH1_add (FluxDefect.isH1_affine z r p) hξ
  set v : Plane → ℝ := fun x => ξ x / r with hvd
  have hvL : MemLp v 2 (volume.restrict (openSquare z r)) := by
    have e1 : v = fun x => r⁻¹ * ξ x := funext fun x => by
      simp only [hvd, div_eq_inv_mul]
    rw [e1]
    exact hξ.memLp.const_mul _
  have ha : nrm z r v ^ 2 = a := by
    rw [nrm_sq hr hvL]
    simp only [hvd, Real.norm_eq_abs, sq_abs]
    rfl
  have ha0 : 0 ≤ a := ha ▸ sq_nonneg _
  have hsa : nrm z r v = √a := by rw [← ha, Real.sqrt_sq (nrm_nonneg _)]
  have hn0 : 0 ≤ n := avg_weight_nonneg hco DΦ
  obtain ⟨hPfin, hsp⟩ := hsrc z r ε ρ k e hr hε0 hco hec hhol p ξ Dξ hp hξ hsol
  set P := (posNorm (1 / 10) z r v).toReal with hPd
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  set Y := nrm z r v + ε + CP * ε * P with hYd
  have hY0 : 0 ≤ Y :=
    add_nonneg (add_nonneg (nrm_nonneg _) hε0) (mul_nonneg (mul_nonneg hCP.le hε0) hP0)
  -- the pair
  obtain ⟨u, w, φ, Du, Dw, Dφ, hpr⟩ := TK.PairExists.proof z r σ ρ k hr hσ0 hco p
  obtain ⟨hmat, hW1, hφ1, hφ2⟩ :=
    hpair z r σ ε ρ k hr hσ hε0 hε1 hco hexc p hp u w φ Du Dw Dφ hpr
  have hDu := hpr.isH1_left.gradMemLp
  -- the term `J`
  set J := ⨍ x in openSquare z r, ⟪flux ρ k DΦ x, Dφ x⟫ with hJd
  have hJ : |J| ≤ Cφ * ε * Y := by
    refine (hsp φ Dφ hpr.isH10 (Cφ * ε * r) (Cφ * ε) (by positivity) hφ1 hφ2).trans
      (le_of_eq ?_)
    rw [hYd]
    field_simp
    rfl
  -- the divergence of the flux of `Φ`
  have hdivΦ : divNorm (1 / 10) z r (flux ρ k DΦ) ≤ ENNReal.ofReal (r * Y) := by
    refine iSup_le fun ψ => iSup_le fun rψ => iSup_le fun hψ => iSup_le fun hf => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : nrm z r ψ ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (le_self_add.trans hf)
      rwa [ENNReal.toReal_one] at h
    have h2 : negNorm (1 / 10) z r rψ ≤ ENNReal.ofReal r⁻¹ := by
      have h : ENNReal.ofReal r * negNorm (1 / 10) z r rψ ≤
          ENNReal.ofReal r * ENNReal.ofReal r⁻¹ := by
        refine (le_add_self.trans hf).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hr).ne'
        ENNReal.ofReal_ne_top).1 h
    have h := (le_abs_self _).trans (hsp ψ rψ hψ 1 r⁻¹ (by positivity) h1 h2)
    change ∫ x in openSquare z r, ⟪flux ρ k DΦ x, rψ x⟫ ≤ r * Y
    rw [Hoelder.setIntegral_eq_sq_mul hr]
    have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    refine h3.trans (le_of_eq ?_)
    rw [hYd]
    field_simp
    rfl
  have hYK : Y ≤ K₂ * (√a + ε * (1 + √n)) := by
    have h := horder z r σ ε ρ k hr hσ hε0 hε.2 hco hexc p ξ Dξ hp hξ hPfin Y hYd hdivΦ
    rwa [← hvd, hsa] at h
  obtain ⟨hY2, hJ2⟩ := absorb_two hε0 ha0 hn0 hK2.le hCφ.le hY0 hYK
  have hJ3 : |J| ≤ a / 4 + K₃ * (ε ^ 2 * (1 + n)) := hJ.trans hJ2
  -- the identity of the pair
  have hPE := Excess.PairEnergy.proof z r hr ρ k σ hco p u w φ Du Dw Dφ hpr _ DΦ hΦ
  have hAB : ⨍ x in openSquare z r, (flux ρ k DΦ x + σ • DΦ x) = A + σ • B :=
    average_const_mul_add σ (hco.memLp_flux hDΦ) hDΦ
  set W2 := ⨍ x in openSquare z r, ρ x * ‖Dw x‖ ^ 2 with hW2
  set Z2 := ⨍ x in openSquare z r, ρ x * ‖DΦ x - Du x‖ ^ 2 with hZ2
  have hZ0 : 0 ≤ Z2 := avg_weight_nonneg hco fun x => DΦ x - Du x
  have hW0 : 0 ≤ W2 := avg_weight_nonneg hco Dw
  have hZS : Z2 = S - J + W2 := by
    rw [hPE, hAB, hp]
    simp only [one_pow, mul_one, S]
    ring
  clear_value J W2
  have h1n : 1 ≤ 1 + n := le_add_of_nonneg_right hn0
  have hε2n : 0 ≤ ε ^ 2 * (1 + n) := mul_nonneg (sq_nonneg ε) (zero_le_one.trans h1n)
  have hε2n' : ε ^ 2 ≤ ε ^ 2 * (1 + n) := le_mul_of_one_le_right (sq_nonneg ε) h1n
  set T := a + ε ^ 2 * (1 + n) with hTd
  have hT0 : 0 ≤ T := add_nonneg ha0 hε2n
  have hZle : Z2 ≤ S + a / 4 + (K₃ + 1) * (ε ^ 2 * (1 + n)) := by
    have := (neg_le_abs J).trans hJ3
    linarith only [hZS, hW1, this, hε2n', sq_nonneg ε]
  have hMC : M ≤ C := by rw [hCd]; linarith only [sq_nonneg CD]
  have hDC : 2 * CD ^ 2 ≤ C := by rw [hCd]; linarith only [hM0]
  refine ⟨?_, ?_, source_average hr hε0 hξ.memLp hhol⟩
  · have h1 : (K₃ + 1) * (ε ^ 2 * (1 + n)) ≤ C * ε ^ 2 * (1 + n) := by
      rw [mul_assoc C]
      refine mul_le_mul_of_nonneg_right ?_ hε2n
      linarith only [hMC, hMd, sq_nonneg K₂]
    linarith only [hZ0, hZle, h1]
  · have h := hfd z r σ ε Y ρ k hr hσ hε0 hε1 hY0 hco hexc _ u DΦ Du hΦ hpr.isH1_left
      hpr.harmonic_left hdivΦ
    have e1 : (⨍ x in openSquare z r, (flux ρ k DΦ x - σ • DΦ x)) -
        (⨍ x in openSquare z r, (flux ρ k Du x - σ • Du x)) =
          A - σ • B - matVec (fluxDefect (openSquare z r) ρ k σ) p := by
      rw [← hmat, average_sub_const_mul σ (hco.memLp_flux hDΦ) hDΦ]
    rw [e1] at h
    have h5 : Z2 + 4 * Y ^ 2 ≤ S + M * T := by
      have h6 : a / 4 + (K₃ + 1) * (ε ^ 2 * (1 + n)) ≤ (K₃ + 2) * T := by
        have h7 : 0 ≤ K₃ * a := mul_nonneg hK3.le ha0
        rw [hTd]
        linarith only [h7, ha0, hε2n]
      rw [hMd]
      linarith only [hZle, h6, hY2]
    exact square_end (norm_nonneg _) hZ0 hT0 h h5 hMC hDC

end PlanarDrift
