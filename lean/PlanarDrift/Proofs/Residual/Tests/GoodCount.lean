module

public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Model.SetupIndep
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Statements.Residual.LocallyGood

/-! `Residual.GoodCount`, Lemma 11.4 (ii), §11.2: of more than `C m N²` squares which are not
locally good one can choose `m + 1`, one after the other, whose halos have mutual distances at least
`s ≥ 1`; independence and a union bound over the choices. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace ResidualTests

/-- Choice of `m + 1` elements which are pairwise not near, one after the other. -/
theorem exists_separated {ι : Type*} [DecidableEq ι] (near : ι → ι → Prop) [DecidableRel near]
    (hrefl : ∀ a, near a a) (hsymm : ∀ a b, near a b → near b a) (D : ℕ) (T : Finset ι)
    (hD : ∀ a, (T.filter (near a)).card ≤ D) (m : ℕ) (hm : m * D < T.card) :
    ∃ F ⊆ T, F.card = m + 1 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬near a b := by
  induction m with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
    exact ⟨{a}, by simpa using ha, by simp, fun b hb c hc h => by
      simp only [Finset.mem_singleton] at hb hc; exact absurd (hb.trans hc.symm) h⟩
  | succ m ih =>
    obtain ⟨F, hFT, hF, hfar⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) hm)
    have h1 : (F.biUnion fun a => T.filter (near a)).card ≤ (m + 1) * D := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a _ => hD a).trans ?_)
      rw [Finset.sum_const, hF, smul_eq_mul]
    obtain ⟨c, hcT, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (h1.trans_lt hm)
    have hc' : ∀ a ∈ F, ¬near a c := fun a ha h =>
      hc (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨hcT, h⟩⟩)
    have hcF : c ∉ F := fun h => hc' c h (hrefl c)
    refine ⟨insert c F, Finset.insert_subset hcT hFT, by rw [Finset.card_insert_of_notMem hcF, hF],
      fun a ha b hb hab => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact fun h => hc' b hb' (hsymm _ _ h)
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact hc' a ha'
      · exact hfar a ha' b hb' hab

/-- The union bound over the choices of `m + 1` squares. -/
theorem measure_many_bad_le {μ : Measure Drift} {ι : Type}
    [DecidableEq ι] (near : ι → ι → Prop) [DecidableRel near] (hrefl : ∀ a, near a a)
    (hsymm : ∀ a b, near a b → near b a) (bad : ι → Set Drift) {p : ℝ} (hp : 0 ≤ p)
    (hbad : ∀ k, μ (bad k) ≤ ENNReal.ofReal p) (S : Finset ι) (D m : ℕ)
    (hD : ∀ T ⊆ S, ∀ a, (T.filter (near a)).card ≤ D)
    (hind : ∀ F ⊆ S, (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬near a b) →
      μ (⋂ k : F, bad k) = ∏ k : F, μ (bad k)) :
    μ {b | m * D < {k | k ∈ S ∧ b ∈ bad k}.ncard} ≤ ENNReal.ofReal ((S.card * p) ^ (m + 1)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset ι), ∀ F, F ∈ A ↔ F ∈ S.powersetCard (m + 1) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬near a b :=
    ⟨(S.powersetCard (m + 1)).filter fun F => ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬near a b,
      fun F => Finset.mem_filter⟩
  have hsub : {b | m * D < {k | k ∈ S ∧ b ∈ bad k}.ncard} ⊆ ⋃ F ∈ A, ⋂ k : F, bad k := by
    intro b hb
    have e : {k | k ∈ S ∧ b ∈ bad k} = ↑(S.filter fun k => b ∈ bad k) := by ext; simp
    rw [mem_ofPred_eq, e, ncard_coe_finset] at hb
    have hTS := Finset.filter_subset (fun k => b ∈ bad k) S
    obtain ⟨F, h1, h2, h3⟩ := exists_separated near hrefl hsymm D _ (hD _ hTS) m hb
    refine mem_iUnion₂.2 ⟨F, (hA F).2 ⟨Finset.mem_powersetCard.2 ⟨h1.trans hTS, h2⟩, h3⟩,
      mem_iInter.2 fun k => (Finset.mem_filter.1 (h1 k.2)).2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h1 : ∀ F ∈ A, μ (⋂ k : F, bad k) ≤ ENNReal.ofReal (p ^ (m + 1)) := by
    intro F hF
    obtain ⟨h2, h3⟩ := (hA F).1 hF
    obtain ⟨h4, h5⟩ := Finset.mem_powersetCard.1 h2
    rw [hind F h4 h3]
    refine (Finset.prod_le_prod fun (k : F) _ => hbad k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, h5, ENNReal.ofReal_pow hp]
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 : A.card ≤ S.card ^ (m + 1) := by
    refine (Finset.card_le_card fun F hF => ((hA F).1 hF).1).trans ?_
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_pow _ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  exact_mod_cast h2

/-- Two squares are near if the distance of their centres in the maximum norm is less than
`(N+1) s`; the centres are `x₀ + (s/4) k`. -/
def NearIndex (N : ℕ) (k k' : Fin 2 → ℤ) : Prop := ∀ i, |k i - k' i| < 4 * (N + 1)

instance (N : ℕ) : DecidableRel (NearIndex N) := fun k k' =>
  inferInstanceAs (Decidable (∀ i, |k i - k' i| < 4 * (N + 1)))

theorem card_near_le (N : ℕ) (hN : 1 ≤ N) (T : Finset (Fin 2 → ℤ)) (a : Fin 2 → ℤ) :
    (T.filter (NearIndex N a)).card ≤ 256 * N ^ 2 := by
  have h1 : T.filter (NearIndex N a) ⊆
      Fintype.piFinset fun i => Finset.Ioo (a i - 4 * (N + 1)) (a i + 4 * (N + 1)) := by
    intro k hk
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
    have := abs_lt.1 ((Finset.mem_filter.1 hk).2 i)
    constructor <;> linarith [this.1, this.2]
  refine (Finset.card_le_card h1).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ioo, Int.card_Ioo]
  have h2 : ∀ i, (a i + 4 * (N + 1) - (a i - 4 * (N + 1)) - 1).toNat ≤ 16 * N := fun i => by
    omega
  calc _ ≤ (16 * N) * (16 * N) := Nat.mul_le_mul (h2 0) (h2 1)
    _ = _ := by ring

/-- The halos of two squares which are not near have distance at least `s`. -/
theorem halo_separated {N : ℕ} {s : ℝ} (hs : 1 ≤ s) (x₀ : Plane) {k k' : Fin 2 → ℤ}
    (h : ¬NearIndex N k k') : ∀ x ∈ halo N s (x₀ + (s / 4) • latticePoint k),
      ∀ y ∈ halo N s (x₀ + (s / 4) • latticePoint k'), 1 ≤ dist x y := by
  intro x hx y hy
  simp only [NearIndex, not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have h1 : (4 * (N + 1) : ℝ) ≤ |(k i : ℝ) - k' i| := by exact_mod_cast hi
  have h2 := hx i
  have h3 := hy i
  have h4 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) i
  simp only [latticePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2 h3
  refine le_trans ?_ h4
  rw [abs_lt] at h2 h3
  rcases le_abs.1 h1 with h5 | h5
  · refine le_trans ?_ (le_abs_self _)
    nlinarith [h2.1, h3.2]
  · refine le_trans ?_ (neg_le_abs _)
    nlinarith [h2.2, h3.1]

end ResidualTests

open ResidualTests

theorem Residual.GoodCount.proof_of (hP : Residual.GoodProb.Stmt)
    (hG : Residual.GoodMeasurable.Stmt) : Residual.GoodCount.Stmt := by
  classical
  obtain ⟨C, hC, h⟩ := hP
  refine ⟨C + 256, by positivity, fun μ _ Q hμ => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨P₀, h⟩ := h μ Q hμ
  refine ⟨P₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, h⟩ := h Cst P hCst hP
  obtain ⟨η₂, hη₂, hsm⟩ := exists_eta_of_eventually (eventually_le one_pos) hQ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη R hR hI s hs N δ hodd hN hNg hδ x₀ m S => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs.1
  have hg := coupling_pos hη.1 hQ s
  have hg1 := hsm η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ s
  have hL : 0 ≤ Real.log (coupling η Q s)⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg1)
  have hδ' : C * Cst * N ^ 2 * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹ ≤ δ := by
    refine le_trans ?_ hδ
    gcongr
    linarith
  set c : (Fin 2 → ℤ) → Plane := fun k => x₀ + (s / 4) • latticePoint k with hc
  have h1 := fun k => (h η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hI s hs N δ hodd hN hNg hδ'
    (c k)).2
  have h2 := measure_many_bad_le (μ := μ) (NearIndex N) (fun a i => by simp)
    (fun a b hab i => by rw [abs_sub_comm]; exact hab i)
    (fun k => {b | ¬IsLocallyGood μ Q η P N δ s (c k) b}) (by positivity) h1 S (256 * N ^ 2) m
    (fun T _ a => card_near_le N (by omega) T a) fun F _ hF => by
      refine ((Drift.Independent.proof_of Bg.SeparatedIndep.proof μ Q hμ F
        (fun k => halo N s (c k)) (fun k => isOpen_halo _ _ _) fun a b hab => ?_).1).meas_iInter
          fun k => ?_
      · exact halo_separated hs.1 x₀ (hF a a.2 b b.2 fun h => hab (Subtype.ext h))
      · exact (hG μ Q η P δ s N (c k) hη.1 hs0).2.compl
  refine (measure_mono fun b hb => ?_).trans h2
  have h3 : ((256 : ℝ) * m * N ^ 2) ≤ (C + 256) * m * N ^ 2 := by gcongr; linarith
  have h4 := h3.trans_lt hb
  rw [mem_ofPred_eq]
  have h5 : ((m * (256 * N ^ 2) : ℕ) : ℝ) = 256 * m * N ^ 2 := by push_cast; ring
  rw [← h5] at h4
  exact_mod_cast h4

end PlanarDrift
