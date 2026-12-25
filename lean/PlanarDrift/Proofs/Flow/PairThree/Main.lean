module

public import PlanarDrift.Statements.Flow.ThreeShort
public import PlanarDrift.Proofs.Flow.PairThree.Split
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.PairThree.Stmt` (§7.6), from `Flow.ShortBond.Stmt` and `Flow.MeanShort.Stmt`: after
the combination of three lengths the term with two corrections changes by at most
`Λ (ε² K⁻⁴ + ε³ K⁻² + ε⁵ K)` between `K` and `K'`. The sum over the position of the second
correction is over at most `Cℓ⁴` points, and each of them is `abs_three_config_le`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowPairThree

open FlowDiff

/-- The final estimate of the constants. -/
theorem config_const_le {G H M P Q R l ε K A η : ℝ} (hG : 1 ≤ G) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hK : 0 < K) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hAl : A ≤ l * ε) (hP : 0 ≤ P)
    (hηP : η ≤ P * (K ^ 4)⁻¹) (hη : 0 ≤ η)
    (hQ : Q = 4 * l ^ 2 * (200 * G ^ 2 * P + 25600 * G ^ 2 * M + 16000 * G ^ 4 * (1 + H)))
    (hR : R = ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 5 * K) :
    200 * G ^ 2 * (2 * A) ^ 2 * η +
        25600 * G ^ 2 * M * (2 * A) ^ 2 * ((ε + (ε * K) ^ 3) * (K ^ 2)⁻¹) +
        16000 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * (K ^ 2)⁻¹ ≤ Q * R := by
  have hG0 : 0 ≤ G := by linarith only [hG]
  have hA2 : (2 * A) ^ 2 ≤ 4 * l ^ 2 * ε ^ 2 := by
    have h1 : 2 * A ≤ 2 * (l * ε) := by linarith only [hAl]
    exact (pow_le_pow_left₀ (mul_nonneg zero_le_two hA) h1 2).trans_eq (by ring)
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := inv_nonneg.2 (sq_nonneg K)
  have e4 : (K ^ 4)⁻¹ = δ ^ 2 := by rw [hδ, inv_pow, ← pow_mul]
  have e5 : K ^ 3 * δ = K := by
    rw [hδ]
    field_simp
  have key : ε ^ 2 * ((ε + (ε * K) ^ 3) * δ) = ε ^ 3 * δ + ε ^ 5 * K := by
    calc _ = ε ^ 3 * δ + ε ^ 5 * (K ^ 3 * δ) := by ring
      _ = _ := by rw [e5]
  rw [e4] at hηP hR
  have m1 : 0 ≤ ε ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have m2 : 0 ≤ ε ^ 3 * δ := mul_nonneg (pow_nonneg hε 3) hδ0
  have m3 : 0 ≤ ε ^ 5 * K := mul_nonneg (pow_nonneg hε 5) hK.le
  have r1 : ε ^ 2 * δ ^ 2 ≤ R := by linarith only [hR, m2, m3]
  have r2 : ε ^ 2 * ((ε + (ε * K) ^ 3) * δ) ≤ R := by linarith only [key, hR, m1]
  have r3 : ε ^ 3 * δ ≤ R := by linarith only [hR, m1, m3]
  have hA20 : 0 ≤ (2 * A) ^ 2 := sq_nonneg _
  have c1 : 0 ≤ 200 * G ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have c2 : 0 ≤ 25600 * G ^ 2 * M := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hM
  have c3 : 0 ≤ 16000 * G ^ 4 * (1 + H) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG0 4)) (add_nonneg zero_le_one hH)
  have hl2 : 0 ≤ 4 * l ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hl2ε : 0 ≤ 4 * l ^ 2 * ε ^ 2 := mul_nonneg hl2 (sq_nonneg _)
  have t1 : 200 * G ^ 2 * (2 * A) ^ 2 * η ≤ 4 * l ^ 2 * (200 * G ^ 2 * P) * R := by
    calc _ ≤ 200 * G ^ 2 * (4 * l ^ 2 * ε ^ 2) * (P * δ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA2 c1) hηP hη (mul_nonneg c1 hl2ε)
      _ = 4 * l ^ 2 * (200 * G ^ 2 * P) * (ε ^ 2 * δ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r1 (mul_nonneg hl2 (mul_nonneg c1 hP))
  have t2 : 25600 * G ^ 2 * M * (2 * A) ^ 2 * ((ε + (ε * K) ^ 3) * δ) ≤
      4 * l ^ 2 * (25600 * G ^ 2 * M) * R := by
    have m4 : 0 ≤ (ε + (ε * K) ^ 3) * δ :=
      mul_nonneg (add_nonneg hε (pow_nonneg (mul_nonneg hε hK.le) 3)) hδ0
    calc _ ≤ 25600 * G ^ 2 * M * (4 * l ^ 2 * ε ^ 2) * ((ε + (ε * K) ^ 3) * δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 c2) m4
      _ = 4 * l ^ 2 * (25600 * G ^ 2 * M) * (ε ^ 2 * ((ε + (ε * K) ^ 3) * δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r2 (mul_nonneg hl2 c2)
  have t3 : 16000 * G ^ 4 * (1 + H) * ε * (2 * A) ^ 2 * δ ≤
      4 * l ^ 2 * (16000 * G ^ 4 * (1 + H)) * R := by
    calc _ ≤ 16000 * G ^ 4 * (1 + H) * ε * (4 * l ^ 2 * ε ^ 2) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (mul_nonneg c3 hε)) hδ0
      _ = 4 * l ^ 2 * (16000 * G ^ 4 * (1 + H)) * (ε ^ 3 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r3 (mul_nonneg hl2 c3)
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  rw [hQ]
  ring

end PlanarDrift.FlowPairThree

namespace PlanarDrift

open FlowDiff FlowPairThree in
theorem Flow.PairThree.proof_of (h1 : Flow.ShortBond.Stmt) (h2 : Flow.MeanShort.Stmt) :
    Flow.PairThree.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof
    Flow.MeanSum.proof L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := exists_close Flow.MeanSum.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := h2 L
  obtain ⟨C₄, H4⟩ := h1
  obtain ⟨B, hB, N⟩ := exists_near_sum
  have b1 := LogBd.logs C₁
  have bl := LogBd.logs L
  have bP : LogBd fun g => (C₄ : ℝ) * logs L g ^ C₄ * (7 * logs 1 g) :=
    ((LogBd.const (Nat.cast_nonneg C₄)).mul (bl.pow C₄)).mul
      ((LogBd.const (by norm_num : (0 : ℝ) ≤ 7)).mul (.logs 1))
  obtain ⟨C, hC⟩ : LogBd fun g => B * logs L g ^ 4 * (4 * logs L g ^ 2 *
      (200 * logs C₁ g ^ 2 * ((C₄ : ℝ) * logs L g ^ C₄ * (7 * logs 1 g)) +
        25600 * logs C₁ g ^ 2 * logs C₃ g + 16000 * logs C₁ g ^ 4 * (1 + logs C₂ g))) :=
    ((LogBd.const hB).mul (bl.pow 4)).mul
      (((LogBd.const (by norm_num : (0 : ℝ) ≤ 4)).mul (bl.pow 2)).mul
        (((((LogBd.const (by norm_num : (0 : ℝ) ≤ 200)).mul (b1.pow 2)).mul bP).add
          (((LogBd.const (by norm_num : (0 : ℝ) ≤ 25600)).mul (b1.pow 2)).mul (.logs C₃))).add
          (((LogBd.const (by norm_num : (0 : ℝ) ≤ 16000)).mul (b1.pow 4)).mul
            ((LogBd.const zero_le_one).add (.logs C₂)))))
  refine ⟨C, min g₁ (min g₂ g₃), lt_min hg₁ (lt_min hg₂ hg₃),
    fun g σ K K' A ℓ R D μ _ Q hg h hμ hD => ?_⟩
  have hg1 := hg.trans (min_le_left _ _)
  have hg2 := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := Nat.le_trans (by norm_num) h.range.three_le
  have hc := Cor.of Flow.MeanCorrection.proof Flow.Isolated.proof hμ hℓ hD
  have hT := (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have h4K := h.four_le
  have hle := h.le
  -- the lengths
  have rng (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') : IsRange L g σ k ℓ A :=
    { h.range with length_mem := ⟨hk, hk'.trans h.range'.length_mem.2⟩ }
  have two (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbK : b ≤ K') :
      IsTwoLengths L g σ a b ℓ A (R a) (R b) :=
    ⟨rng a ha (hab.trans hbK), rng b (ha.trans hab) hbK, hab, hb, h.free a ha,
      h.free b (ha.trans hab)⟩
  set T := ∫ b, D b ∂μ with hTdef
  set Rm : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ :=
    fun k => meanBond (1 - (k ^ 2)⁻¹) (R k) T with hRm
  have lv (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbK : b ≤ K') :
      Levels (logs C₁ g) (g ^ (49 / 100 : ℝ)) a b ℓ (Rm a) (Rm b) T :=
    H1 g σ a b A ℓ (R a) (R b) T hg1 (two a b ha hab hb hbK) hT
  have cl (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') :
      Close (logs C₂ g) (g ^ (49 / 100 : ℝ)) k ℓ (Rm k) T :=
    H2 g σ k A ℓ (R k) T hg2 (rng k hk hk') (h.free k hk) hT
  have ms (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbK : b ≤ K')
      (x : Fin 2 → ℤ) (u : SourceSpace) (hx : ‖x‖ ≤ ℓ) :
      ((Rm b x u - R b x u) - (Rm a x u - R a x u)).osc ≤
        logs C₃ g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ) * a) ^ 3) * (a ^ 2)⁻¹ * ‖u‖ :=
    H3 g σ a b A ℓ (R a) (R b) T hg3 (two a b ha hab hb hbK) hT x u hx
  have hK1 : 1 ≤ K := by linarith only [h4K]
  have hK2 : 1 ≤ K / 2 := by linarith only [h4K]
  have hK4 : 1 ≤ K / 4 := by linarith only [h4K]
  have hle2 : K / 2 ≤ K' := by linarith only [h4K, hle]
  have hle4 : K / 4 ≤ K' := by linarith only [h4K, hle]
  have h4K' : 4 ≤ K' := h4K.trans hle
  have hK1' : 1 ≤ K' := by linarith only [h4K']
  have hK2' : 1 ≤ K' / 2 := by linarith only [h4K']
  have hK4' : 1 ≤ K' / 4 := by linarith only [h4K']
  have hle2' : K' / 2 ≤ K' := by linarith only [h4K']
  have hle4' : K' / 4 ≤ K' := by linarith only [h4K']
  have hlev := lv K K hK1 le_rfl (le_mul_of_one_le_left (zero_le_one.trans hK1) one_le_two) hle
  have hF := (hC g hgm).2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hAl := h.range.size_le
  have hℓl := h.range.side_le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have p3 : 0 ≤ logs C₂ g := logs_nonneg hgm.1 hgm.2.le
  have p4 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  have hG := hlev.fst.one_le
  have hA := hc.nonneg
  -- the logarithm of the length
  have hlog : 1 + Real.log K ≤ 7 * logs 1 g := by
    have e : logs 1 g = 1 + Real.log g⁻¹ := by simp [logs]
    have hgi : 1 ≤ g⁻¹ := (one_le_inv₀ hgm.1).2 hgm.2.le
    have h3 : g ^ (-(1 / 3) : ℝ) ≤ g⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hgm.1 hgm.2.le (by norm_num)
    have h4 := log_two_mul_le hgm hK1 (F := 3) (by norm_num)
      (h.range.length_mem.2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    have h5 : Real.log K ≤ Real.log (2 * K) :=
      Real.log_le_log (zero_lt_one.trans_le hK1)
        (le_mul_of_one_le_left (zero_le_one.trans hK1) one_le_two)
    have h6 := one_le_logvar hgm
    rw [e]
    linarith only [h4, h5, h6]
  set ε := g ^ (49 / 100 : ℝ) with hεdef
  set l := logs L g with hl
  set G := logs C₁ g with hGdef
  set H := logs C₂ g with hHdef
  set M := logs C₃ g with hMdef
  set Λ := logs C g with hΛ
  set P := (C₄ : ℝ) * l ^ C₄ * (7 * logs 1 g) with hPdef
  have hC4 : (0 : ℝ) ≤ C₄ := Nat.cast_nonneg C₄
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg hC4 (pow_nonneg p2 _))
      (mul_nonneg (by norm_num) (logs_nonneg hgm.1 hgm.2.le))
  set η := (C₄ : ℝ) * (ℓ : ℝ) ^ C₄ * (1 + Real.log K) * (K ^ 4)⁻¹ with hηdef
  have hlogK : 0 ≤ 1 + Real.log K := add_nonneg zero_le_one (Real.log_nonneg hK1)
  have hK4inv : 0 ≤ (K ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg (zero_le_one.trans hK1) 4)
  have hℓC : (0 : ℝ) ≤ (ℓ : ℝ) ^ C₄ := pow_nonneg (Nat.cast_nonneg ℓ) _
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg (mul_nonneg hC4 hℓC) hlogK) hK4inv
  have hηP : η ≤ P * (K ^ 4)⁻¹ := by
    have h1 : (ℓ : ℝ) ^ C₄ ≤ l ^ C₄ := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓl _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC4) hlog hlogK
        (mul_nonneg hC4 (pow_nonneg p2 _))) hK4inv
  set QQ := 4 * l ^ 2 * (200 * G ^ 2 * P + 25600 * G ^ 2 * M + 16000 * G ^ 4 * (1 + H))
    with hQQ
  set RR := ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 5 * K with hRR
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hQ0 : 0 ≤ QQ :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hP)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) p4))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG0 4)) (add_nonneg zero_le_one p3)))
  have hR0 : 0 ≤ RR :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hK4inv)
      (mul_nonneg (pow_nonneg hε.le 3) (inv_nonneg.2 (sq_nonneg K))))
      (mul_nonneg (pow_nonneg hε.le 5) hK0)
  -- the summands
  set f : ℝ → (Fin 1 → Fin 2 → ℤ) → ℝ := fun k p => (1 - (k ^ 2)⁻¹) *
    secondMoment k (Rm k) T (meanChain μ D (Rm k) p)
      ((Fin.cons 0 p : Fin 2 → Fin 2 → ℤ) (Fin.last 1)) with hf
  obtain ⟨Ca, HA⟩ := exists_term_all Flow.ClusterAll.proof
  have level (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') : Level G k ℓ (Rm k) T :=
    (lv k k hk le_rfl (le_mul_of_one_le_left (zero_le_one.trans hk) one_le_two) hk').fst
  have sf (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') : Summable (f k) :=
    ((HA hc (level k hk hk') 1).1).mul_left _
  have F (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') :
      (1 - (k ^ 2)⁻¹) * diffusivityTerm μ k (lawBond μ k (R k) D) D 1 = ∑' p, f k p := by
    have e : lawBond μ k (R k) D = Rm k := rfl
    rw [e, diffusivityTerm_eq hc (level k hk hk'), ← tsum_mul_left]
  have s0 := sf K hK1 hle
  have s1 := sf (K / 2) hK2 hle2
  have s2 := sf (K / 4) hK4 hle4
  have s0' := sf K' hK1' le_rfl
  have s1' := sf (K' / 2) hK2' hle2'
  have s2' := sf (K' / 4) hK4' hle4'
  have e3 (t : ℝ) (t0 : Summable (f t)) (t1 : Summable (f (t / 2)))
      (t2 : Summable (f (t / 4))) : Summable (fun p => three (fun k => f k p) t) ∧
      three (fun k => ∑' p, f k p) t = ∑' p, three (fun k => f k p) t := by
    have u1 := t1.const_smul (1 / 2 : ℝ)
    have u2 := t2.const_smul (1 / 16 : ℝ)
    refine ⟨(t0.sub u1).add u2, ?_⟩
    unfold three
    rw [(t0.sub u1).tsum_add u2, t0.tsum_sub u1, t1.tsum_const_smul, t2.tsum_const_smul]
  obtain ⟨v1, w1⟩ := e3 K s0 s1 s2
  obtain ⟨v2, w2⟩ := e3 K' s0' s1' s2'
  have total (t : ℝ) (h1 : 1 ≤ t) (h1' : t ≤ K') (h2 : 1 ≤ t / 2) (h2' : t / 2 ≤ K')
      (h4 : 1 ≤ t / 4) (h4' : t / 4 ≤ K') :
      three (fun k => (1 - (k ^ 2)⁻¹) * diffusivityTerm μ k (lawBond μ k (R k) D) D 1) t =
        three (fun k => ∑' p, f k p) t := by
    unfold three
    dsimp only
    rw [F t h1 h1', F (t / 2) h2 h2', F (t / 4) h4 h4']
  rw [total K hK1 hle hK2 hle2 hK4 hle4, total K' hK1' le_rfl hK2' hle2' hK4' hle4', w1, w2,
    ← v2.tsum_sub v1]
  -- one position
  have zero (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ K') (p : Fin 1 → Fin 2 → ℤ) (hp : ¬‖p 0‖ ≤ ℓ) :
      f k p = 0 := by
    have hn : ¬NoIsolated ℓ (Fin.cons 0 p : Fin 2 → Fin 2 → ℤ) := fun hn => by
      obtain ⟨j, hj, hd⟩ := hn 0
      have h1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      subst h1
      rw [norm_sub_rev] at hd
      exact hp (by simpa using hd)
    obtain ⟨Φ, hΦ⟩ := (level k hk hk').exists_second
      ((Fin.cons 0 p : Fin 2 → Fin 2 → ℤ) (Fin.last 1))
    simp only [hf]
    rw [meanChain_eq_zero hc hn, ← hΦ, map_zero, mul_zero]
  have one (p : Fin 1 → Fin 2 → ℤ) (hp : ‖p 0‖ ≤ ℓ) :
      |three (fun k => f k p) K' - three (fun k => f k p) K| ≤ QQ * RR := by
    have e : (fun k => f k p) = fun k => (1 - (k ^ 2)⁻¹) *
        secondMoment k (Rm k) T (pairOp μ D (p 0) (Rm k (-(p 0)))) (p 0) := by
      funext k
      have e1 : (Fin.cons 0 p : Fin 2 → Fin 2 → ℤ) (Fin.last 1) = p 0 := rfl
      simp only [hf, meanChain_one, e1]
    rw [e]
    have hx : ‖-(p 0)‖ ≤ ℓ := by rwa [norm_neg]
    have sb (u : SourceSpace) := H4 σ K K' ℓ R h.range.sigma_mem h4K hle h.le_two
      h.range.three_le h.free (-(p 0)) u hx
    refine (abs_three_config_le hc (R := R) (η := η) h4K hle h.le_two hG h.range.three_le
      hlev.fst.side p3 p4 hε.le hη lv cl ms hp hx sb).trans ?_
    exact config_const_le hG p3 p4 (zero_lt_one.trans_le hK1) hε.le hA hAl hP hηP hη hQQ hRR
  have big (p : Fin 1 → Fin 2 → ℤ) (hp : ¬∀ j, ‖p j‖ ≤ 2 * ℓ) : ¬‖p 0‖ ≤ ℓ := fun h0 =>
    hp fun j => by
      rw [Subsingleton.elim j 0]
      exact h0.trans (le_mul_of_one_le_left (Nat.cast_nonneg ℓ) one_le_two)
  have van (p : Fin 1 → Fin 2 → ℤ) (hp : ¬‖p 0‖ ≤ ℓ) :
      three (fun k => f k p) K' - three (fun k => f k p) K = 0 := by
    have z (t : ℝ) (h1 : 1 ≤ t) (h1' : t ≤ K') (h2 : 1 ≤ t / 2) (h2' : t / 2 ≤ K')
        (h4 : 1 ≤ t / 4) (h4' : t / 4 ≤ K') : three (fun k => f k p) t = 0 := by
      unfold three
      dsimp only
      rw [zero t h1 h1' p hp, zero (t / 2) h2 h2' p hp, zero (t / 4) h4 h4' p hp, smul_zero,
        smul_zero, sub_zero, add_zero]
    rw [z K hK1 hle hK2 hle2 hK4 hle4, z K' hK1' le_rfl hK2' hle2' hK4' hle4', sub_zero]
  obtain ⟨-, hs⟩ := N 1 ℓ (fun p => three (fun k => f k p) K' - three (fun k => f k p) K)
    (QQ * RR) (by norm_num) hℓ (mul_nonneg hQ0 hR0)
    (fun p _ => by
      by_cases hp : ‖p 0‖ ≤ ℓ
      · exact one p hp
      · rw [van p hp, abs_zero]
        exact mul_nonneg hQ0 hR0)
    fun p hp => van p (big p hp)
  refine hs.trans ?_
  have hℓ4 : (ℓ : ℝ) ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓl 4
  calc _ ≤ B * l ^ 4 * (QQ * RR) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ4 hB) (mul_nonneg hQ0 hR0)
    _ = (B * l ^ 4 * QQ) * RR := (mul_assoc _ _ _).symm
    _ ≤ Λ * RR := mul_le_mul_of_nonneg_right hF hR0

end PlanarDrift
