module

public import PlanarDrift.Proofs.Flow.Square.PatchNorms
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! Lemma 7.1, §7.1, for the equations: the solution with the field `𝐚` and the
solution with the matrix `σ I` differ by a small multiple of the right side. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

/-- §7.1: the energy estimate and the bound of the divergence of the flux. -/
theorem exists_energy : ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (z : Plane) (l σ E K : ℝ) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (u f : Plane → ℝ) (p pf : Plane → Plane), 1 ≤ l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → E ≤ 1 → 0 ≤ K →
    Q * l ^ 3 * K ≤ 1 → excess z l ρ k σ ≤ ENNReal.ofReal E →
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K → IsH10 (openSquare z l) u p →
    IsH1 (openSquare z l) f pf →
    IsWeakSol (openSquare z l) ρ k (fun x => (f x - u x) • e x)
      (fun x => (f x - u x) - ⟪e x, pf x⟫) p →
    (avgNorm 2 z l u).toReal ≤ 2 * (funNorm (1 / 10) z l f pf).toReal ∧
    ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x) ≤
      ENNReal.ofReal (Q * E * l ^ 2 * (funNorm (1 / 10) z l f pf).toReal) := by
  obtain ⟨Cp, hCp, hpair⟩ := exists_pair_drift
  obtain ⟨Cz, hCz, hzero⟩ := TK.DualZero.proof
  obtain ⟨Cd, hCd, hdual⟩ := TK.Dual.proof
  set C := 4 * Cz + 1 with hC
  have hC1 : 1 ≤ C := by linarith
  have h2Cz : 0 ≤ 2 * Cz + 2 := by linarith only [hCz]
  have hQ1 : 0 ≤ 64 * C ^ 2 * Cp := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) hCp.le
  have hQ2 : 0 ≤ Cd * (2 * Cz + 2) * (6 * C) :=
    mul_nonneg (mul_nonneg hCd.le h2Cz) (by linarith only [hC1])
  refine ⟨64 * C ^ 2 * Cp + Cd * (2 * Cz + 2) * (6 * C) + 1, by linarith only [hQ1, hQ2], ?_⟩
  intro z l σ E K ρ k e u f p pf hl hc hσ hE hE1 hK hsmall hex he hu hf hsol
  have hl0 : 0 < l := by linarith
  set F := (funNorm (1 / 10) z l f pf).toReal
  set X := (funNorm (1 / 10) z l u p).toReal
  set a := (avgNorm 2 z l u).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hu1 := hu.toIsH1
  have hg : IsH1 (openSquare z l) (fun x => f x - u x) fun x => pf x - p x := hf.sub hu1
  have hG : (funNorm (1 / 10) z l (fun x => f x - u x) fun x => pf x - p x).toReal ≤ F + X :=
    funNorm_sub_toReal_le hl0 hf hu1
  have hGa : (avgNorm 2 z l fun x => f x - u x).toReal ≤ F + a := by
    have h1 := NormsGrid.avgNorm_ne_top hl0 hf.memLp
    have h2 := NormsGrid.avgNorm_ne_top hl0 hu1.memLp
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
      (NormsGrid.avgNorm_sub_le (z := z) (l := l) f u)
    rw [ENNReal.toReal_add h1 h2] at h3
    exact h3.trans (add_le_add_left (avgNorm_toReal_le hl0 hf) _)
  set κ := Cp * l * K with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg hCp.le hl0.le) hK
  have hge := (memLp_smul_field hl0 hK he hg.memLp).1
  have hep := memLp_inner_field hl0 hK he hf.gradMemLp
  have hq : MemLp (fun x => (f x - u x) - ⟪e x, pf x⟫) 2 (volume.restrict (openSquare z l)) :=
    hg.memLp.sub hep
  have hfl := hc.memLp_flux hu1.gradMemLp
  have key := Bg.WeakSolH10.proof (openSquare z l) ρ k _ p _ (Norms.isOpen_openSquare z l) hc hge
    hq hu1.gradMemLp hsol
  -- the equation, tested with an element of `H¹₀`
  have key' : ∀ φ r, IsH10 (openSquare z l) φ r →
      ∫ x in openSquare z l, ⟪flux ρ k p x, r x⟫ =
        (∫ x in openSquare z l, (f x - u x) * φ x) - (∫ x in openSquare z l, φ x * ⟪e x, pf x⟫) -
          ∫ x in openSquare z l, (f x - u x) * ⟪e x, r x⟫ := by
    intro φ r hφ
    have j1 : Integrable (fun x => (f x - u x) * φ x) (volume.restrict (openSquare z l)) :=
      hg.memLp.integrable_mul hφ.memLp
    have j2 : Integrable (fun x => φ x * ⟪e x, pf x⟫) (volume.restrict (openSquare z l)) :=
      hφ.memLp.integrable_mul hep
    have j3 : Integrable (fun x => (f x - u x) * ⟪e x, r x⟫) (volume.restrict (openSquare z l)) :=
      hg.memLp.integrable_mul (memLp_inner_field hl0 hK he hφ.gradMemLp)
    have j12 : Integrable (fun x => (f x - u x) * φ x - φ x * ⟪e x, pf x⟫)
      (volume.restrict (openSquare z l)) := j1.sub j2
    rw [key φ r hφ, ← integral_sub j1 j2, ← integral_sub j12 j3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_smul_left]
    ring
  have d1 : ∀ φ r, IsH10 (openSquare z l) φ r → |∫ x in openSquare z l, φ x * ⟪e x, pf x⟫| ≤
      κ * (F * (funNorm (1 / 10) z l φ r).toReal) := fun φ r hφ =>
    hpair z l K hl0 hK e he φ f r pf hφ.toIsH1 hf
  have d2 : ∀ φ r, IsH10 (openSquare z l) φ r →
      |∫ x in openSquare z l, (f x - u x) * ⟪e x, r x⟫| ≤
        κ * ((funNorm (1 / 10) z l φ r).toReal * (F + X)) := fun φ r hφ =>
    (hpair z l K hl0 hK e he _ φ _ r hg hφ.toIsH1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG ENNReal.toReal_nonneg) hκ0)
  -- the test with `u`
  have h1 : l ^ 2 * a ^ 2 ≤ l ^ 2 * (F * a) + κ * (2 * (F * X) + X ^ 2) := by
    have e0 := key' u p hu
    rw [← Norms.energyNorm_sq hc] at e0
    have e1 := sq_nonneg (energyNorm (openSquare z l) ρ p)
    have e2 : ∫ x in openSquare z l, (f x - u x) * u x =
        (∫ x in openSquare z l, f x * u x) - l ^ 2 * a ^ 2 := by
      have i1 : Integrable (fun x => f x * u x) (volume.restrict (openSquare z l)) :=
        hf.memLp.integrable_mul hu1.memLp
      rw [← setIntegral_sq_eq hl0 hu1.memLp, ← integral_sub i1 hu1.memLp.integrable_sq]
      refine integral_congr_ae (.of_forall fun x => ?_)
      ring
    have e3 := (le_abs_self _).trans (abs_setIntegral_mul_le hl0 hf.memLp hu1.memLp)
    have e4 : l ^ 2 * ((avgNorm 2 z l f).toReal * a) ≤ l ^ 2 * (F * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (avgNorm_toReal_le hl0 hf) ha)
        (sq_nonneg l)
    have e5 := (neg_le_abs _).trans (d1 u p hu)
    have e6 := (neg_le_abs _).trans (d2 u p hu)
    change _ ≤ κ * (F * X) at e5
    change _ ≤ κ * (X * (F + X)) at e6
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  -- the divergence of the flux
  set Y := l ^ 2 * (F + a) + κ * (2 * F + X) with hY
  have hY0 : 0 ≤ Y := add_nonneg (mul_nonneg (sq_nonneg l) (add_nonneg hF ha))
    (mul_nonneg hκ0 (by linarith only [hF, hX]))
  have h2 : divNorm (1 / 10) z l (flux ρ k p) ≤ ENNReal.ofReal Y := by
    refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun h1 =>
      ENNReal.ofReal_le_ofReal ?_
    have hN : (funNorm (1 / 10) z l φ r).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hN' : (avgNorm 2 z l φ).toReal ≤ 1 := (avgNorm_toReal_le hl0 hφ.toIsH1).trans hN
    have e3 := (le_abs_self _).trans (abs_setIntegral_mul_le hl0 hg.memLp hφ.memLp)
    have e4 : l ^ 2 * ((avgNorm 2 z l fun x => f x - u x).toReal * (avgNorm 2 z l φ).toReal) ≤
        l ^ 2 * ((F + a) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hGa hN' ENNReal.toReal_nonneg (add_nonneg hF ha))
        (sq_nonneg l)
    have e5 := (neg_le_abs _).trans (d1 φ r hφ)
    have e6 := (neg_le_abs _).trans (d2 φ r hφ)
    have e7 : κ * (F * (funNorm (1 / 10) z l φ r).toReal) ≤ κ * (F * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hF) hκ0
    have e8 : κ * ((funNorm (1 / 10) z l φ r).toReal * (F + X)) ≤ κ * (1 * (F + X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (add_nonneg hF hX)) hκ0
    change ∫ x in openSquare z l, ⟪flux ρ k p x, r x⟫ ≤ Y
    rw [key' φ r hφ]
    linarith only [e3, e4, e5, e6, e7, e8, hY]
  obtain ⟨z1, z2⟩ := hzero z l σ E Y ρ k hl0 hc hσ hE hY0 hex u p hu h2
  have h3 : X ≤ C * Y := by
    have e1 := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hCz.le (sq_nonneg (1 + E))) hY0) z2
    have e2 : (1 + E) ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (add_nonneg zero_le_one hE) (by linarith only [hE1] : 1 + E ≤ 2) 2).trans_eq
        (by norm_num)
    exact e1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left e2 hCz.le).trans (by linarith only [hC])) hY0)
  have hκ1 : 64 * C ^ 2 * l ^ 2 * κ ≤ 1 := by
    refine le_trans ?_ hsmall
    have e1 : 0 ≤ (Cd * (2 * Cz + 2) * (6 * C) + 1) * l ^ 3 * K :=
      mul_nonneg (mul_nonneg (add_nonneg hQ2 zero_le_one) (pow_nonneg hl0.le 3)) hK
    rw [hκ]
    linarith only [e1]
  obtain ⟨r1, r2⟩ := absorb hC1 (one_le_pow₀ hl) hF hX ha hκ0 hκ1 h1 h3 hY
  refine ⟨r1, ((hdual z l σ E Y ρ k hl0 hc hσ hE hY0 hex u p hu1 h2).1).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have e1 : energyNorm (openSquare z l) ρ p + (1 + E) * Y ≤ (2 * Cz + 2) * Y := by
    have e4 : 1 + E ≤ 2 := by linarith only [hE1]
    have e2 : Cz * (1 + E) * Y ≤ Cz * 2 * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hCz.le) hY0
    have e3 : (1 + E) * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right e4 hY0
    linarith only [z1, e2, e3]
  have hEF : 0 ≤ E * l ^ 2 * F := mul_nonneg (mul_nonneg hE (sq_nonneg l)) hF
  calc _ ≤ Cd * E * ((2 * Cz + 2) * (6 * C * l ^ 2 * F)) :=
        mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left r2 h2Cz))
          (mul_nonneg hCd.le hE)
    _ = Cd * (2 * Cz + 2) * (6 * C) * (E * l ^ 2 * F) := by ring
    _ ≤ (64 * C ^ 2 * Cp + Cd * (2 * Cz + 2) * (6 * C) + 1) * (E * l ^ 2 * F) :=
        mul_le_mul_of_nonneg_right (by linarith only [hQ1]) hEF
    _ = _ := by ring

/-- §7.1: the difference of the two solutions. -/
theorem exists_difference : ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (z : Plane) (l σ E K : ℝ) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (u v f : Plane → ℝ) (p q pf : Plane → Plane), 1 ≤ l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → E ≤ 1 → 0 ≤ K →
    Q * l ^ 3 * K ≤ 1 → excess z l ρ k σ ≤ ENNReal.ofReal E →
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K → IsH10 (openSquare z l) u p →
    IsH10 (openSquare z l) v q → IsH1 (openSquare z l) f pf →
    IsWeakSol (openSquare z l) ρ k (fun x => (f x - u x) • e x)
      (fun x => (f x - u x) - ⟪e x, pf x⟫) p →
    IsWeakSol (openSquare z l) (fun _ => σ) 0 0 (fun x => f x - v x) q →
    funNorm (1 / 10) z l (fun x => u x - v x) (fun x => p x - q x) ≤
      ENNReal.ofReal (Q * (E * l ^ 2 + l * K)) * funNorm (1 / 10) z l f pf := by
  obtain ⟨Q, hQ, hen⟩ := exists_energy
  obtain ⟨Ce, hCe, hprod⟩ := InteriorAux.exists_products TK.Product.proof (s := 1 / 10)
    (by norm_num) (by norm_num)
  obtain ⟨Cn, hCn, hnd⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  have hQ3 : 0 ≤ Cn * (Q + 3 + Ce) := mul_nonneg hCn.le (by linarith only [hQ, hCe])
  refine ⟨Q + Cn * (Q + 3 + Ce), by linarith only [hQ, hQ3], ?_⟩
  intro z l σ E K ρ k e u v f p q pf hl hc hσ hE hE1 hK hsmall hex he hu hv hf hsol hsol'
  have hl0 : 0 < l := by linarith
  have hsm : Q * l ^ 3 * K ≤ 1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hQ3) (pow_nonneg hl0.le 3)) hK).trans hsmall
  obtain ⟨h1, h2⟩ := hen z l σ E K ρ k e u f p pf hl hc hσ hE hE1 hK hsm hex he hu hf hsol
  have hu1 := hu.toIsH1
  have hFt := Norms.funNorm_ne_top hl0 (1 / 10) hf
  set F := (funNorm (1 / 10) z l f pf).toReal with hFdef
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hg : MemLp (fun x => f x - u x) 2 (volume.restrict (openSquare z l)) :=
    hf.memLp.sub hu1.memLp
  obtain ⟨hge, hgn⟩ := memLp_smul_field hl0 hK he hg
  have hep := memLp_inner_field hl0 hK he hf.gradMemLp
  have hσp : MemLp (fun x => flux ρ k p x - σ • p x) 2 (volume.restrict (openSquare z l)) :=
    (hc.memLp_flux hu1.gradMemLp).sub (hu1.gradMemLp.const_smul σ)
  have hG : MemLp (fun x => (f x - u x) • e x + (flux ρ k p x - σ • p x)) 2
    (volume.restrict (openSquare z l)) := hge.add hσp
  have hw : IsH10 (openSquare z l) (fun x => u x - v x) fun x => p x - q x := hu.sub hv
  have heq : IsWeakSol (openSquare z l) (fun _ => σ) 0
      (fun x => (f x - u x) • e x + (flux ρ k p x - σ • p x))
      (fun x => -⟪e x, pf x⟫ - 1 * (u x - v x)) fun x => p x - q x := by
    intro φ hφ
    have a1 := hsol φ hφ
    have a2 := hsol' φ hφ
    have m1 := hφ.memLp 2 (volume.restrict (openSquare z l))
    have m2 := hφ.memLp_gradient 2 (volume.restrict (openSquare z l))
    have i1 : Integrable (fun x => ⟪flux ρ k p x, ∇ φ x⟫) (volume.restrict (openSquare z l)) :=
      Norms.integrable_inner (hc.memLp_flux hu1.gradMemLp) m2
    have i2 : Integrable (fun x => ((f x - u x) - ⟪e x, pf x⟫) * φ x - ⟪(f x - u x) • e x, ∇ φ x⟫)
        (volume.restrict (openSquare z l)) :=
      ((hg.sub hep).integrable_mul m1).sub (Norms.integrable_inner hge m2)
    have i3 : Integrable (fun x => ⟪q x, ∇ φ x⟫) (volume.restrict (openSquare z l)) :=
      Norms.integrable_inner hv.gradMemLp m2
    have i4 : Integrable (fun x => (f x - v x) * φ x) (volume.restrict (openSquare z l)) :=
      (hf.memLp.sub hv.memLp).integrable_mul m1
    have i5 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict (openSquare z l)) :=
      Norms.integrable_inner hu1.gradMemLp m2
    have hfc (w : Plane → Plane) (x : Plane) : flux (fun _ => σ) 0 w x = σ • w x := by
      rw [flux, Pi.zero_apply, zero_smul, sub_zero]
    have b2 : σ * ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ =
        ∫ x in openSquare z l, (f x - v x) * φ x := by
      rw [← integral_const_mul]
      simp only [hfc, real_inner_smul_left, Pi.zero_apply, inner_zero_left, sub_zero] at a2
      exact a2
    have b1 : ∫ x in openSquare z l, ⟪flux (fun _ => σ) 0 (fun x => p x - q x) x, ∇ φ x⟫ =
        σ * (∫ x in openSquare z l, ⟪p x, ∇ φ x⟫) - σ * ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ := by
      rw [← mul_sub, ← integral_sub i5 i3, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hfc, real_inner_smul_left, inner_sub_left]
    have b3 : ∫ x in openSquare z l, ((-⟪e x, pf x⟫ - 1 * (u x - v x)) * φ x -
        ⟪(f x - u x) • e x + (flux ρ k p x - σ • p x), ∇ φ x⟫) =
        (∫ x in openSquare z l, (((f x - u x) - ⟪e x, pf x⟫) * φ x -
          ⟪(f x - u x) • e x, ∇ φ x⟫)) - (∫ x in openSquare z l, (f x - v x) * φ x) -
          (∫ x in openSquare z l, ⟪flux ρ k p x, ∇ φ x⟫) +
          σ * ∫ x in openSquare z l, ⟪p x, ∇ φ x⟫ := by
      have i24 : Integrable (fun x => ((f x - u x) - ⟪e x, pf x⟫) * φ x -
        ⟪(f x - u x) • e x, ∇ φ x⟫ - (f x - v x) * φ x) (volume.restrict (openSquare z l)) :=
        i2.sub i4
      have i241 : Integrable (fun x => ((f x - u x) - ⟪e x, pf x⟫) * φ x -
        ⟪(f x - u x) • e x, ∇ φ x⟫ - (f x - v x) * φ x - ⟪flux ρ k p x, ∇ φ x⟫)
        (volume.restrict (openSquare z l)) := i24.sub i1
      rw [← integral_const_mul, ← integral_sub i2 i4, ← integral_sub i24 i1,
        ← integral_add i241 (i5.const_mul σ)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    rw [b1, b2, b3, a1]
    ring
  have hepn : MemLp (fun x => -⟪e x, pf x⟫) 2 (volume.restrict (openSquare z l)) := hep.neg
  refine (hnd z l σ 1 hl0 hσ zero_le_one _ _ _ _ hG hepn hw heq).trans ?_
  have hGa : avgNorm 2 z l (fun x => f x - u x) ≤ ENNReal.ofReal (3 * F) := by
    have t1 := NormsGrid.avgNorm_ne_top hl0 hf.memLp
    have t2 := NormsGrid.avgNorm_ne_top hl0 hu1.memLp
    refine (NormsGrid.avgNorm_sub_le f u).trans ?_
    rw [← ENNReal.ofReal_toReal t1, ← ENNReal.ofReal_toReal t2, ← ENNReal.ofReal_add
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have := avgNorm_toReal_le hl0 hf
    linarith only [this, h1]
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hlK : 0 ≤ l * K := mul_nonneg hl0.le hK
  have hl3 : 0 ≤ l * K * (3 * F) := mul_nonneg hlK (mul_nonneg zero_le_three hF)
  have hQE : 0 ≤ Q * E * l ^ 2 * F :=
    mul_nonneg (mul_nonneg (mul_nonneg hQ0 hE) (sq_nonneg l)) hF
  have hCeK : 0 ≤ Ce * K := mul_nonneg hCe.le hK
  have n1 : ENNReal.ofReal l * negNorm (1 / 10) z l
      (fun x => (f x - u x) • e x + (flux ρ k p x - σ • p x)) ≤
        ENNReal.ofReal (l * K * (3 * F) + Q * E * l ^ 2 * F) := by
    rw [ENNReal.ofReal_add hl3 hQE]
    calc _ ≤ ENNReal.ofReal l * ((negNorm (1 / 10) z l fun x => (f x - u x) • e x) +
          negNorm (1 / 10) z l fun x => flux ρ k p x - σ • p x) := by
          exact mul_le_mul_right (Norms.negNorm_add_le _ hge hσp) _
      _ ≤ _ := by
          rw [mul_add]
          refine add_le_add ?_ h2
          rw [ENNReal.ofReal_mul hlK, ENNReal.ofReal_mul hl0.le, mul_assoc]
          exact mul_le_mul_right (hgn.trans (mul_le_mul_right hGa _)) _
  have n2 : ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => -⟪e x, pf x⟫) ≤
      ENNReal.ofReal (Ce * K * F) := by
    rw [Norms.negNorm_neg, ENNReal.ofReal_mul hCeK]
    calc _ ≤ ENNReal.ofReal l * (ENNReal.ofReal (Ce * K) * negNorm (1 / 10) z l pf) := by
          exact mul_le_mul_right ((hprod z l K hl0).2.1 e pf he) _
      _ = ENNReal.ofReal (Ce * K) * (ENNReal.ofReal l * negNorm (1 / 10) z l pf) := by ring
      _ ≤ _ := by
          rw [hFdef, ENNReal.ofReal_toReal hFt]
          exact mul_le_mul_right le_add_self _
  have hQ4 : 0 ≤ (Q + Cn * (Q + 3 + Ce)) * (E * l ^ 2 + l * K) :=
    mul_nonneg (add_nonneg hQ0 hQ3) (add_nonneg (mul_nonneg hE (sq_nonneg l)) hlK)
  rw [← ENNReal.ofReal_toReal hFt, ← hFdef, ← ENNReal.ofReal_mul hQ4]
  calc _ = ENNReal.ofReal Cn * (ENNReal.ofReal l * negNorm (1 / 10) z l
          (fun x => (f x - u x) • e x + (flux ρ k p x - σ • p x))) +
        ENNReal.ofReal (Cn * l) * (ENNReal.ofReal l *
          negNorm (1 / 10) z l (fun x => -⟪e x, pf x⟫)) := by
        have q1 : ENNReal.ofReal (Cn * l) = ENNReal.ofReal Cn * ENNReal.ofReal l :=
          ENNReal.ofReal_mul hCn.le
        have q2 : ENNReal.ofReal (Cn * l ^ 2) = ENNReal.ofReal (Cn * l) * ENNReal.ofReal l := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hCn.le hl0.le)]; congr 1; ring
        rw [q2, mul_assoc (ENNReal.ofReal (Cn * l)), q1]
        simp only [mul_assoc]
    _ ≤ ENNReal.ofReal Cn * ENNReal.ofReal (l * K * (3 * F) + Q * E * l ^ 2 * F) +
        ENNReal.ofReal (Cn * l) * ENNReal.ofReal (Ce * K * F) :=
      add_le_add (mul_le_mul_right n1 _) (mul_le_mul_right n2 _)
    _ = ENNReal.ofReal (Cn * (l * K * (3 * F) + Q * E * l ^ 2 * F) + Cn * l * (Ce * K * F)) := by
        have t1 : 0 ≤ Cn * l := mul_nonneg hCn.le hl0.le
        have t2 := add_nonneg hl3 hQE
        rw [← ENNReal.ofReal_mul hCn.le, ← ENNReal.ofReal_mul t1,
          ← ENNReal.ofReal_add (mul_nonneg hCn.le t2) (mul_nonneg t1 (mul_nonneg hCeK hF))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have s1 : 0 ≤ E * l ^ 2 * F := mul_nonneg (mul_nonneg hE (sq_nonneg l)) hF
        have s2 : 0 ≤ l * K * F := mul_nonneg hlK hF
        have s3 := mul_nonneg hQ0 s1
        have s4 := mul_nonneg hQ0 s2
        have s5 := mul_nonneg hCn.le s4
        have s6 := mul_nonneg hCn.le s1
        have s7 := mul_nonneg hCn.le (mul_nonneg hCe.le s1)
        linarith only [s1, s2, s3, s4, s5, s6, s7]

end PlanarDrift.FlowSquare

end
