module

public import PlanarDrift.Proofs.Flow.CouplingB.KitBond
public import PlanarDrift.Proofs.Flow.CouplingB.KitTerm

/-! For `Flow.FourLong.Stmt` (`u.s7.count`, §7.6): the four pairings `AB|AB`, `AB|BA`,
`A|BAB`, `ABA|B` as functions of the positions `0`, `r` of the letters `A` and `s`, `s+w` of the
letters `B`, their leading parts, and the pairings of `Flow.FourLong.Stmt` as sums over `s`, `r`,
`w`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.CouplingB

variable {ℓ : ℕ}

/-! ### The four functions -/

/-- `AB|AB`. -/
@[expose] def termOne (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (ψ : SourceSpace →L[ℝ] ℝ)
    (h : LocalSpace ℓ) : TermFun ℓ := fun s r w A A' B B' =>
  ψ (A (β (0 - s) (B h))) * ψ (A' (β (r - (s + w)) (B' h)))

/-- `AB|BA`. -/
@[expose] def termTwo (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (ψ : SourceSpace →L[ℝ] ℝ)
    (h : LocalSpace ℓ) : TermFun ℓ := fun s r w A A' B B' =>
  ψ (A (β (0 - s) (B h))) * ψ (B' (β (s + w - r) (A' h)))

/-- `A|BAB`. -/
@[expose] def termThree (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (ψ : SourceSpace →L[ℝ] ℝ) (h : LocalSpace ℓ) : TermFun ℓ := fun s r w A A' B B' =>
  ψ (A h) * ψ (B (β (s - r) (A' (β (r - (s + w)) (B' h)))))

/-- `ABA|B`. -/
@[expose] def termFour (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (ψ : SourceSpace →L[ℝ] ℝ) (h : LocalSpace ℓ) : TermFun ℓ := fun s r _ A A' B B' =>
  ψ (A (β (0 - s) (B (β (s - r) (A' h))))) * ψ (B' h)

theorem abs_apply_le {ψ : SourceSpace →L[ℝ] ℝ} {A : Op ℓ} {a : ℝ} (hA : ‖A‖ ≤ a) {v : LocalSpace ℓ}
    {t : ℝ} (hv : ‖v‖ ≤ t) : |ψ (A v)| ≤ ‖ψ‖ * (a * t) := by
  rw [← Real.norm_eq_abs]
  refine (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ψ))
  exact (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) ((norm_nonneg A).trans hA))

theorem norm_step_le {X : SourceSpace →L[ℝ] LocalSpace ℓ} {A : Op ℓ} {a : ℝ} (hA : ‖A‖ ≤ a)
    {v : LocalSpace ℓ} {t : ℝ} (hv : ‖v‖ ≤ t) : ‖X (A v)‖ ≤ ‖X‖ * (a * t) := by
  refine (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg X))
  exact (A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) ((norm_nonneg A).trans hA))

theorem abs_mul_le_mul' {x y s t : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ t) : |x * y| ≤ s * t := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

section isTerm

variable (a : ℝ) (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (ψ : SourceSpace →L[ℝ] ℝ)
  (h : LocalSpace ℓ)

theorem isTerm_one : IsTerm a (termOne β ψ h) where
  cont s r w := by unfold termOne; fun_prop
  linA s r w A B B' := ⟨ψ (A (β (0 - s) (B h))) • ψ, β (r - (s + w)) (B' h), fun _ => rfl⟩
  linB s r w A A' B := ⟨ψ (A (β (0 - s) (B h))) • ψ.comp (A'.comp (β (r - (s + w)))), h,
    fun _ => rfl⟩
  bdd s r w := ⟨_, fun _ _ _ _ h1 h2 h3 h4 =>
    abs_mul_le_mul' (abs_apply_le h1 (norm_step_le h3 le_rfl))
      (abs_apply_le h2 (norm_step_le h4 le_rfl))⟩

theorem isTerm_two : IsTerm a (termTwo β ψ h) where
  cont s r w := by unfold termTwo; fun_prop
  linA s r w A B B' := ⟨ψ (A (β (0 - s) (B h))) • ψ.comp (B'.comp (β (s + w - r))), h, fun _ => rfl⟩
  linB s r w A A' B := ⟨ψ (A (β (0 - s) (B h))) • ψ, β (s + w - r) (A' h), fun _ => rfl⟩
  bdd s r w := ⟨_, fun _ _ _ _ h1 h2 h3 h4 =>
    abs_mul_le_mul' (abs_apply_le h1 (norm_step_le h3 le_rfl))
      (abs_apply_le h4 (norm_step_le h2 le_rfl))⟩

theorem isTerm_three : IsTerm a (termThree β ψ h) where
  cont s r w := by unfold termThree; fun_prop
  linA s r w A B B' := ⟨ψ (A h) • ψ.comp (B.comp (β (s - r))), β (r - (s + w)) (B' h), fun _ => rfl⟩
  linB s r w A A' B := ⟨ψ (A h) • ψ.comp (B.comp ((β (s - r)).comp (A'.comp (β (r - (s + w)))))), h,
    fun _ => rfl⟩
  bdd s r w := ⟨_, fun _ _ _ _ h1 h2 h3 h4 => abs_mul_le_mul' (abs_apply_le h1 le_rfl)
    (abs_apply_le h3 (norm_step_le h2 (norm_step_le h4 le_rfl)))⟩

theorem isTerm_four : IsTerm a (termFour β ψ h) where
  cont s r w := by unfold termFour; fun_prop
  linA s r w A B B' := ⟨ψ (B' h) • ψ.comp (A.comp ((β (0 - s)).comp (B.comp (β (s - r))))), h,
    fun _ => mul_comm _ _⟩
  linB s r w A A' B := ⟨ψ (A (β (0 - s) (B (β (s - r) (A' h))))) • ψ, h, fun _ => rfl⟩
  bdd s r w := ⟨_, fun _ _ _ _ h1 h2 h3 h4 => abs_mul_le_mul'
    (abs_apply_le h1 (norm_step_le h3 (norm_step_le h2 le_rfl))) (abs_apply_le h4 le_rfl)⟩

end isTerm

/-! ### The leading parts -/

/-- A slope bond after an operator, before an operator. -/
theorem lead_step (I : SourceSpace →L[ℝ] ℝ) (A : Op ℓ) (t : Fin 2 → ℝ) (u : SourceSpace) :
    I (A (slopeBond ℓ I t u)) = I u * ∑ j, t j * I (A (LocalSpace.coord ℓ j)) := by
  simp only [slopeBond_apply, map_smul, map_sum, smul_eq_mul]

/-- The indices of the coordinates in the leading parts. -/
@[expose] def idxOne : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2 := fun j k => (j, k, 0, 0)
@[expose] def idxTwo : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2 := fun j k => (j, 0, 0, k)
@[expose] def idxThree : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2 := fun j k => (0, k, j, 0)
@[expose] def idxFour : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2 := fun j k => (j, 0, k, 0)

variable {a p w δ ρ : ℝ} {ψ ψ' I : SourceSpace →L[ℝ] ℝ} {h h' m : LocalSpace ℓ}

/-- A bond between two operators. -/
theorem approx_step (hp : 0 ≤ p) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    {X X' Y Y' : SourceSpace →L[ℝ] LocalSpace ℓ} (hX : OscApprox (p * w) δ ρ X X' Y Y') {A : Op ℓ}
    (hA : ‖A‖ ≤ a) (h1 : A (LocalSpace.one ℓ) = 0) {u u' v v' : SourceSpace} {S : ℝ}
    (hu : Approx S δ ρ u u' v v') :
    Approx (4 * ((a * (p * w)) * S)) δ ρ (A (X u)) (A (X' u')) (A (Y v)) (A (Y' v')) :=
  (hX.comp (mul_nonneg hp hw) hδ hρ hA h1).apply hu hδ hρ

theorem approx_op {A : Op ℓ} (hA : ‖A‖ ≤ a) (hh : Approx p δ ρ h h' m m) :
    Approx (a * p) δ ρ (A h) (A h') (A m) (A m) :=
  hh.map A (fun x => (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x)))
    ((norm_nonneg A).trans hA)

/-- The bonds in the four functions, close to `± s`. -/
theorem approx_terms {β β' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hψ : Approx p δ ρ ψ ψ' I I)
    (hh : Approx p δ ρ h h' (LocalSpace.coord ℓ 0) (LocalSpace.coord ℓ 0)) {s : Fin 2 → ℤ}
    {t t' : Fin 2 → ℝ}
    (hβ : ∀ (x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (p * w) δ ρ (β x) (β' x) (slopeBond ℓ I fun j => c * t j)
        (slopeBond ℓ I fun j => c * t' j)) {r v : Fin 2 → ℤ} (hr : ‖r‖ ≤ ℓ) (hv : ‖v‖ ≤ ℓ)
    {A A' B B' : Op ℓ} (n1 : ‖A‖ ≤ a) (n2 : ‖A'‖ ≤ a) (n3 : ‖B‖ ≤ a) (n4 : ‖B'‖ ≤ a)
    (o1 : A (LocalSpace.one ℓ) = 0) (o2 : A' (LocalSpace.one ℓ) = 0)
    (o3 : B (LocalSpace.one ℓ) = 0) (o4 : B' (LocalSpace.one ℓ) = 0) :
    Approx (1024 * a ^ 4 * p ^ 6 * w ^ 2) δ ρ (termOne β ψ h s r v A A' B B')
      (termOne β' ψ' h' s r v A A' B B') (lead I 1 idxOne t A A' B B')
      (lead I 1 idxOne t' A A' B B') ∧
    Approx (1024 * a ^ 4 * p ^ 6 * w ^ 2) δ ρ (termTwo β ψ h s r v A A' B B')
      (termTwo β' ψ' h' s r v A A' B B') (lead I (-1) idxTwo t A A' B B')
      (lead I (-1) idxTwo t' A A' B B') ∧
    Approx (1024 * a ^ 4 * p ^ 6 * w ^ 2) δ ρ (termThree β ψ h s r v A A' B B')
      (termThree β' ψ' h' s r v A A' B B') (lead I (-1) idxThree t A A' B B')
      (lead I (-1) idxThree t' A A' B B') ∧
    Approx (1024 * a ^ 4 * p ^ 6 * w ^ 2) δ ρ (termFour β ψ h s r v A A' B B')
      (termFour β' ψ' h' s r v A A' B B') (lead I (-1) idxFour t A A' B B')
      (lead I (-1) idxFour t' A A' B B') := by
  have b1 := hβ (0 - s) (-1) (.inr ⟨rfl, by simp⟩)
  have b2 := hβ (r - (s + v)) (-1) (.inr ⟨rfl, by
    rw [show r - (s + v) + s = r - v by abel]
    linarith [norm_sub_le r v]⟩)
  have b3 := hβ (s + v - r) 1 (.inl ⟨rfl, by
    rw [show s + v - r - s = v - r by abel]
    linarith [norm_sub_le v r]⟩)
  have b4 := hβ (s - r) 1 (.inl ⟨rfl, by
    rw [show s - r - s = -r by abel, norm_neg]
    linarith [norm_nonneg r]⟩)
  have st := fun {X X' Y Y' : SourceSpace →L[ℝ] LocalSpace ℓ} {A : Op ℓ} {u u' v v' : SourceSpace}
    {S : ℝ} (hX : OscApprox (p * w) δ ρ X X' Y Y') (hA : ‖A‖ ≤ a) (h1 : A (LocalSpace.one ℓ) = 0)
    (hu : Approx S δ ρ u u' v v') => approx_step hp hw hδ hρ hX hA h1 hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k := (hψ.apply (st b1 n1 o1 (approx_op n3 hh)) hδ hρ).mul
      (hψ.apply (st b2 n2 o2 (approx_op n4 hh)) hδ hρ) hδ hρ
    convert k using 1
    all_goals first | (simp only [lead, idxOne, lead_step, Fin.sum_univ_two]; ring1) | ring1 | rfl
  · have k := (hψ.apply (st b1 n1 o1 (approx_op n3 hh)) hδ hρ).mul
      (hψ.apply (st b3 n4 o4 (approx_op n2 hh)) hδ hρ) hδ hρ
    convert k using 1
    all_goals first | (simp only [lead, idxTwo, lead_step, Fin.sum_univ_two]; ring1) | ring1 | rfl
  · have k := (hψ.apply (approx_op n1 hh) hδ hρ).mul
      (hψ.apply (st b4 n3 o3 (st b2 n2 o2 (approx_op n4 hh))) hδ hρ) hδ hρ
    convert k using 1
    all_goals first | (simp only [lead, idxThree, lead_step, Fin.sum_univ_two]; ring1) | ring1 | rfl
  · have k := (hψ.apply (st b1 n1 o1 (st b4 n3 o3 (approx_op n2 hh))) hδ hρ).mul
      (hψ.apply (approx_op n4 hh) hδ hρ) hδ hρ
    convert k using 1
    all_goals first | (simp only [lead, idxFour, lead_step, Fin.sum_univ_two]; ring1) | ring1 | rfl

/-- The sum of the four quadratic forms. -/
theorem leadForm_sum (Z : ℝ) (t : Fin 2 → ℝ) :
    leadForm Z 1 idxOne t + leadForm Z (-1) idxTwo t + leadForm Z (-1) idxThree t +
      leadForm Z (-1) idxFour t = Z ^ 2 * (t 1 ^ 2 - 2 * t 0 ^ 2) := by
  simp only [leadForm, idxOne, idxTwo, idxThree, idxFour, Fin.sum_univ_two]
  norm_num
  ring

/-! ### The pairings -/

/-- The letters of the four pairings. -/
@[expose] def letOne : Fin 2 ⊕ Fin 2 → Bool := Sum.elim ![false, true] ![false, true]
@[expose] def letTwo : Fin 2 ⊕ Fin 2 → Bool := Sum.elim ![false, true] ![true, false]
@[expose] def letThree : Fin 1 ⊕ Fin 3 → Bool := Sum.elim ![false] ![true, false, true]
@[expose] def letFour : Fin 3 ⊕ Fin 1 → Bool := Sum.elim ![false, true, false] ![true]

theorem isLongPairing_two (c : Fin 2 ⊕ Fin 2 → Bool) :
    IsLongPairing (m := 1) (m' := 1) c ↔ c = letOne ∨ c = letTwo := by
  revert c
  unfold IsLongPairing IsPairing
  decide

theorem isLongPairing_three (c : Fin 1 ⊕ Fin 3 → Bool) :
    IsLongPairing (m := 0) (m' := 2) c ↔ c = letThree := by
  revert c
  unfold IsLongPairing IsPairing
  decide

theorem isLongPairing_four (c : Fin 3 ⊕ Fin 1 → Bool) :
    IsLongPairing (m := 2) (m' := 0) c ↔ c = letFour := by
  revert c
  unfold IsLongPairing IsPairing
  decide

section pairings

variable (μ : Measure Drift) (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
  (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)

theorem pairing_one (hψ : ∀ u, ψ u = meanFunctional K R u) :
    pairingTerm (m := 1) (m' := 1) μ K R D letOne = ∑' p, expect μ (centredAt μ D)
      (termOne R ψ (linearHat K R (∫ d, D d ∂μ) 0)) p := by
  let E : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃
      (Fin 1 → Fin 2 → ℤ) × (Fin 2 → Fin 2 → ℤ) :=
    ⟨fun p => (![p.1], ![p.2.1, p.1 + p.2.2]), fun q => (q.1 0, q.2 0, q.2 1 - q.1 0),
      fun p => by simp, fun q => by
        ext i j <;> fin_cases i <;> simp⟩
  rw [pairingTerm, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [← hψ]
  rfl

theorem pairing_two (hψ : ∀ u, ψ u = meanFunctional K R u) :
    pairingTerm (m := 1) (m' := 1) μ K R D letTwo = ∑' p, expect μ (centredAt μ D)
      (termTwo R ψ (linearHat K R (∫ d, D d ∂μ) 0)) p := by
  let E : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃
      (Fin 1 → Fin 2 → ℤ) × (Fin 2 → Fin 2 → ℤ) :=
    ⟨fun p => (![p.1], ![p.1 + p.2.2, p.2.1]), fun q => (q.1 0, q.2 1, q.2 0 - q.1 0),
      fun p => by simp, fun q => by
        ext i j <;> fin_cases i <;> simp⟩
  rw [pairingTerm, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [← hψ]
  rfl

theorem pairing_three (hψ : ∀ u, ψ u = meanFunctional K R u) :
    pairingTerm (m := 0) (m' := 2) μ K R D letThree = ∑' p, expect μ (centredAt μ D)
      (termThree R ψ (linearHat K R (∫ d, D d ∂μ) 0)) p := by
  let E : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃
      (Fin 0 → Fin 2 → ℤ) × (Fin 3 → Fin 2 → ℤ) :=
    ⟨fun p => (![], ![p.1, p.2.1, p.1 + p.2.2]), fun q => (q.2 0, q.2 1, q.2 2 - q.2 0),
      fun p => by simp, fun q => by
        ext i j <;> fin_cases i <;> simp⟩
  rw [pairingTerm, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [← hψ]
  rfl

theorem pairing_four (hψ : ∀ u, ψ u = meanFunctional K R u) :
    pairingTerm (m := 2) (m' := 0) μ K R D letFour = ∑' p, expect μ (centredAt μ D)
      (termFour R ψ (linearHat K R (∫ d, D d ∂μ) 0)) p := by
  let E : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃
      (Fin 2 → Fin 2 → ℤ) × (Fin 1 → Fin 2 → ℤ) :=
    ⟨fun p => (![p.1, p.2.1], ![p.1 + p.2.2]), fun q => (q.1 0, q.1 1, q.2 0 - q.1 0),
      fun p => by simp, fun q => by
        ext i j <;> fin_cases i <;> simp⟩
  rw [pairingTerm, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [← hψ]
  rfl

end pairings

theorem finsum_long_two (f : (Fin 2 ⊕ Fin 2 → Bool) → ℝ) :
    ∑ᶠ (c : Fin 2 ⊕ Fin 2 → Bool) (_ : IsLongPairing (m := 1) (m' := 1) c), f c =
      f letOne + f letTwo := by
  simp only [isLongPairing_two]
  exact finsum_mem_pair (f := f) (show letOne ≠ letTwo by decide)

theorem finsum_long_three (f : (Fin 1 ⊕ Fin 3 → Bool) → ℝ) :
    ∑ᶠ (c : Fin 1 ⊕ Fin 3 → Bool) (_ : IsLongPairing (m := 0) (m' := 2) c), f c = f letThree := by
  simp only [isLongPairing_three]
  exact finsum_mem_singleton

theorem finsum_long_four (f : (Fin 3 ⊕ Fin 1 → Bool) → ℝ) :
    ∑ᶠ (c : Fin 3 ⊕ Fin 1 → Bool) (_ : IsLongPairing (m := 2) (m' := 0) c), f c = f letFour := by
  simp only [isLongPairing_four]
  exact finsum_mem_singleton

end PlanarDrift.CouplingB
