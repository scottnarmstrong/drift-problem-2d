module

public import PlanarDrift.Proofs.Residual.LeadingB.BlockVar
public import PlanarDrift.Proofs.Bg.Sums.Bernstein

/-! Proof of `u.CU.bernstein`, (11.12), §11.4, from the mean, the variance of a block,
(P2) and Bernstein's inequality for the four classes of blocks. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

namespace LeadingB

variable {S : Scales} {C K : ℝ} {ω : Plane → ℝ} {φ : Plane → Plane}

/-- The powers of `g` as powers of `w = g^{1/200}`. -/
structure Powers (S : Scales) (K w : ℝ) : Prop where
  pos : 0 < w
  le_one : w ≤ 1
  h_ge : w ^ 20 / 2 ≤ S.h
  h_le : S.h ≤ w ^ 20
  n_le : (S.n : ℝ) ≤ 2 / w ^ 2
  δ_le : K * S.δ ≤ √S.g / w
  t_eq : S.g ^ (1 / 40 : ℝ) = w ^ 5
  exp_eq : S.g ^ (-(1 / 20) : ℝ) = (w ^ 10)⁻¹

lemma Numbers.powers (N : Numbers S K) (hK : 1 ≤ K) : Powers S K (S.g ^ (1 / 200 : ℝ)) := by
  have hg := N.g_pos
  have hg1 := N.g_le_one hK
  have e (k : ℕ) (a : ℝ) (h : (1 / 200 : ℝ) * k = a) : (S.g ^ (1 / 200 : ℝ)) ^ k = S.g ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, h]
  have e20 := e 20 (1 / 10) (by norm_num)
  have e2 := e 2 (1 / 100) (by norm_num)
  have e5 := e 5 (1 / 40) (by norm_num)
  have e10 := e 10 (1 / 20) (by norm_num)
  refine ⟨Real.rpow_pos_of_pos hg _, Real.rpow_le_one hg.le hg1 (by norm_num), ?_, ?_, ?_, ?_,
    e5.symm, ?_⟩
  · rw [e20]; exact N.h_ge
  · rw [e20]; exact N.h_le
  · rw [e2, div_eq_mul_inv, ← Real.rpow_neg hg.le]; exact N.n_le hK
  · rw [div_eq_inv_mul, ← Real.rpow_neg hg.le]; exact N.δ_le
  · rw [e10, ← Real.rpow_neg hg.le]

/-- The size of the variable of one block, §11.4. -/
private lemma arith_size {h n δ C Kω w s : ℝ} (hw : 0 < w) (hC : 0 < C)
    (hKω : 1 ≤ Kω) (hn0 : 0 ≤ n) (hδ : 0 ≤ δ) (h1 : h ≤ w ^ 20) (hn : n ≤ 2 / w ^ 2)
    (hd : 16 * C * Kω * δ ≤ s / w) : h * (n ^ 2 * (C * δ * (4 * (Kω * 1)))) ≤ w ^ 15 * s := by
  calc h * (n ^ 2 * (C * δ * (4 * (Kω * 1)))) = h * n ^ 2 * (16 * C * Kω * δ) / 4 := by ring
    _ ≤ w ^ 20 * (2 / w ^ 2) ^ 2 * (s / w) / 4 := by gcongr
    _ = _ := by field_simp; ring

/-- The sum of the variances, §11.4. -/
private lemma arith_var {h n δ C Kω w g t Cv q : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hC : 0 < C) (hKω : 1 ≤ Kω) (hg : 0 < g) (hn0 : 1 ≤ n) (hδ : 0 ≤ δ) (h1 : h ≤ w ^ 20)
    (hn : n ≤ 2 / w ^ 2) (hd : 16 * C * Kω * δ ≤ √g / w) (ht : w ^ 5 ≤ t) (hCv : 0 ≤ Cv)
    (hq : q ≤ (2 * ((2 * t / h + 1) / n + 1) + 1) ^ 2) :
    q * (h ^ 2 * (2 * (n ^ 2 * (C * δ * (4 * (Kω * (4 * n * (h / t)))))) ^ 2 +
      2 * (Cv * n ^ 2 * g))) ≤ 196 * (32 + 2 * Cv) * t ^ 2 * g := by
  have hn1 : 0 < n := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have b1 : h * n ≤ 2 * t := by
    calc h * n ≤ w ^ 20 * (2 / w ^ 2) := by gcongr
      _ = 2 * w ^ 5 * w ^ 13 := by field_simp
      _ ≤ 2 * w ^ 5 * 1 := by gcongr; exact pow_le_one₀ hw.le hw1
      _ ≤ _ := by linarith
  have b2 : 2 * ((2 * t / h + 1) / n + 1) + 1 ≤ 14 * t / (h * n) := by
    rw [show 2 * ((2 * t / h + 1) / n + 1) + 1 = (4 * t + 2 * h + 3 * (h * n)) / (h * n) by
      field_simp; ring]
    gcongr
    nlinarith
  have b3 : q ≤ 196 * t ^ 2 / (h * n) ^ 2 := by
    refine hq.trans ((pow_le_pow_left₀ (by positivity) b2 2).trans_eq ?_)
    rw [div_pow]; ring
  have b4 : n ^ 2 * h * (16 * C * Kω * δ) ≤ 4 * (t * √g) := by
    calc _ ≤ (2 / w ^ 2) ^ 2 * w ^ 20 * (√g / w) := by gcongr
      _ = 4 * (w ^ 5 * √g) * w ^ 10 := by field_simp; ring
      _ ≤ 4 * (w ^ 5 * √g) * 1 := by gcongr; exact pow_le_one₀ hw.le hw1
      _ ≤ _ := by rw [mul_one]; gcongr
  have b5 : (n ^ 2 * h * (16 * C * Kω * δ)) ^ 2 ≤ 16 * (t ^ 2 * g) := by
    calc _ ≤ (4 * (t * √g)) ^ 2 := by gcongr
      _ = 16 * (t ^ 2 * √g ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt hg.le]
  calc _ ≤ 196 * t ^ 2 / (h * n) ^ 2 * (h ^ 2 * (2 * (n ^ 2 * (C * δ *
        (4 * (Kω * (4 * n * (h / t)))))) ^ 2 + 2 * (Cv * n ^ 2 * g))) := by gcongr
    _ = 196 * (2 * (n ^ 2 * h * (16 * C * Kω * δ)) ^ 2 + 2 * Cv * (t ^ 2 * g)) := by
        field_simp; ring
    _ ≤ 196 * (2 * (16 * (t ^ 2 * g)) + 2 * Cv * (t ^ 2 * g)) := by gcongr
    _ = _ := by ring

/-- The exponents in Bernstein's inequality. -/
private lemma arith_exp {l s t w Cv g : ℝ} (hw : 0 < w) (hs : 0 < s) (hsg : s ^ 2 = g)
    (ht : w ^ 5 ≤ t) (hl : 1 ≤ l) (hCv : 0 ≤ Cv) :
    (256 * 196 * (32 + 2 * Cv))⁻¹ * min (l ^ 2) ((w ^ 10)⁻¹ * l) ≤
      min ((l * s * t / 2) ^ 2 / (4 * 4 ^ 2 * (196 * (32 + 2 * Cv) * t ^ 2 * g)))
        ((l * s * t / 2) / (4 * 4 * (w ^ 15 * s))) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine le_min ?_ ?_
  · calc _ ≤ (256 * 196 * (32 + 2 * Cv))⁻¹ * l ^ 2 := by gcongr; exact min_le_left _ _
      _ = _ := by rw [← hsg]; field_simp; ring
  · calc _ ≤ (32 : ℝ)⁻¹ * ((w ^ 10)⁻¹ * l) := by
          gcongr
          · nlinarith
          · exact min_le_right _ _
      _ = l * s * w ^ 5 / 2 / (4 * 4 * (w ^ 15 * s)) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The leading field as the sum over the blocks. -/
lemma leading_eq_blocks (hω : IsLatticeProfile ω) (hh : 0 < S.h) (hn : 0 < S.n) {t : ℝ} {x : Plane}
    (hφ : tsupport φ ⊆ Metric.ball x (2 * t)) (b : Drift) :
    S.leading ω b φ =
      ∑ k ∈ (near (S.h⁻¹ • x) (2 * t / S.h + 1)).image (blockOf S), blockInt S ω φ k b := by
  have hs0 : ∀ z ∉ near (S.h⁻¹ • x) (2 * t / S.h + 1), cellFun S ω φ z = fun _ => 0 :=
    fun z hz => cellFun_eq_zero hω hh hφ hz
  rw [leading_eq_sum hs0, sum_blocks hn fun z hz => by rw [hs0 z hz]; exact localInt_zero S z b,
    Finset.mul_sum]
  rfl

lemma blockInt_eq_zero (hω : IsLatticeProfile ω) (hh : 0 < S.h) (hn : 0 < S.n) {t : ℝ} {x : Plane}
    (hφ : tsupport φ ⊆ Metric.ball x (2 * t)) {k : Fin 2 → ℤ}
    (hk : k ∉ (near (S.h⁻¹ • x) (2 * t / S.h + 1)).image (blockOf S)) (b : Drift) :
    blockInt S ω φ k b = 0 := by
  rw [blockInt, Finset.sum_eq_zero fun z hz => ?_, mul_zero]
  rw [cellFun_eq_zero hω hh hφ fun hz' => hk ?_]
  · exact localInt_zero S z b
  · rw [← (mem_block_iff hn).1 hz]
    exact Finset.mem_image_of_mem _ hz'

/-- (11.12) for the data `S`. -/
lemma measure_leading_le (hω : IsLatticeProfile ω) {Kω Cv : ℝ} (hKω : 1 ≤ Kω)
    (hKb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω) (hC : 0 < C) (hCv : 0 ≤ Cv)
    (N : Numbers S (1 + 16 * C * Kω)) (F : LocalFacts S C) (hμ : IsDriftLaw S.μ S.Q)
    (hvar : ∀ (a : Fin 2 → ℤ) (p : Plane), ‖p‖ = 1 →
      Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] ≤ Cv * S.n ^ 2 * S.g)
    {t : ℝ} {x : Plane} (ht : S.g ^ (1 / 40 : ℝ) ≤ t)
    (hφ : IsCkTest 4 t (Metric.ball x (2 * t)) 1 φ)
    (hmean : |∫ b, S.leading ω b φ ∂S.μ| ≤ √S.g * t / 2) {l : ℝ} (hl : 1 ≤ l) :
    S.μ {b | l * √S.g * t < |S.leading ω b φ|} ≤ ENNReal.ofReal (8 * Real.exp
      (-((256 * 196 * (32 + 2 * Cv))⁻¹ * min (l ^ 2) (S.g ^ (-(1 / 20) : ℝ) * l)))) := by
  have hK : 1 ≤ 1 + 16 * C * Kω := by
    have : 0 ≤ 16 * C * Kω := by positivity
    linarith
  have W := N.powers hK
  set w := S.g ^ (1 / 200 : ℝ)
  have hw := W.pos
  have hg := N.g_pos
  have hs : 0 < √S.g := Real.sqrt_pos.2 hg
  have hh := N.h_pos
  rw [W.t_eq] at ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hht : S.h ≤ t := by
    refine W.h_le.trans (le_trans ?_ ht)
    exact pow_le_pow_of_le_one hw.le W.le_one (by norm_num)
  have hn : 1 ≤ S.n := by
    have h1 := Numbers.n_ge S
    have h2 := Real.rpow_pos_of_pos hg (-(1 / 100) : ℝ)
    exact_mod_cast (lt_of_lt_of_le h2 h1)
  have hn' : (1 : ℝ) ≤ S.n := by exact_mod_cast hn
  have hd : 16 * C * Kω * S.δ ≤ √S.g / w := by
    refine le_trans ?_ W.δ_le
    have := N.δ_nonneg
    nlinarith
  have hcell := isCkTest_cellFun hω hKb hφ hh.le ht0 hht
  set s := (near (S.h⁻¹ • x) (2 * t / S.h + 1)).image (blockOf S) with hsdef
  have hzero : ∀ k ∉ s, ∀ b, blockInt S ω φ k b = 0 := fun k hk b =>
    blockInt_eq_zero hω hh hn hφ.support hk b
  have hms (k) : Measurable[Drift.sigma (blockSet S k)] (blockInt S ω φ k) :=
    measurable_blockInt F hcell k
  have hm (k) : Measurable (blockInt S ω φ k) :=
    (hms k).mono (Drift.sigma_le (isOpen_blockSet k).measurableSet) le_rfl
  have hM (k b) : |blockInt S ω φ k b| ≤ w ^ 15 * √S.g := by
    rw [blockInt, abs_mul, abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left (abs_sum_block_le F _ (fun z _ => hcell z) b) hh.le).trans ?_
    exact arith_size hw hC hKω (by linarith) N.δ_nonneg W.h_le W.n_le hd
  have hi (k) : Integrable (blockInt S ω φ k) S.μ :=
    Integrable.of_bound (hm k).aestronglyMeasurable _ (.of_forall (hM k))
  have hcard : (s.card : ℝ) ≤ (2 * ((2 * t / S.h + 1) / S.n + 1) + 1) ^ 2 := by
    refine le_trans ?_ (card_near_le (c := (S.n : ℝ)⁻¹ • S.h⁻¹ • x) (by positivity))
    exact_mod_cast Finset.card_le_card (image_subset_near hn _ _)
  have hV (s' : Finset (Fin 2 → ℤ)) : ∑ k ∈ s', Var[blockInt S ω φ k; S.μ] ≤
      196 * (32 + 2 * Cv) * t ^ 2 * S.g := by
    have h0 : ∀ k ∉ s, Var[blockInt S ω φ k; S.μ] = 0 := fun k hk => by
      rw [show blockInt S ω φ k = 0 from funext (hzero k hk)]
      exact variance_zero _
    calc ∑ k ∈ s', Var[blockInt S ω φ k; S.μ] ≤ ∑ k ∈ s' ∪ s, Var[blockInt S ω φ k; S.μ] :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ => variance_nonneg _ _
      _ = ∑ k ∈ s, Var[blockInt S ω φ k; S.μ] :=
          (Finset.sum_subset Finset.subset_union_right fun k _ hk => h0 k hk).symm
      _ ≤ ∑ k ∈ s, _ := Finset.sum_le_sum fun k _ =>
          variance_blockInt_le hω hKb F hCv hg hvar hφ hh.le ht0 hht hn k
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact arith_var hw W.le_one hh hC hKω hg hn' N.δ_nonneg W.h_le W.n_le hd ht hCv hcard
  have hsum (b : Drift) : HasSum (fun k => blockInt S ω φ k b - ∫ b', blockInt S ω φ k b' ∂S.μ)
      (S.leading ω b φ - ∫ b', S.leading ω b' φ ∂S.μ) := by
    have e1 : ∫ b', S.leading ω b' φ ∂S.μ = ∑ k ∈ s, ∫ b', blockInt S ω φ k b' ∂S.μ := by
      simp only [leading_eq_blocks hω hh hn hφ.support]
      exact integral_finsetSum _ fun k _ => hi k
    rw [e1, leading_eq_blocks hω hh hn hφ.support b, ← Finset.sum_sub_distrib]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    simp only [hzero k hk, integral_zero, sub_zero]
  have hB := Bg.ColoredBernstein.proof Drift (Fin 2 → ℤ) (Fin 2 → Bool) S.μ colour
    (blockInt S ω φ) (fun b => S.leading ω b φ - ∫ b', S.leading ω b' φ ∂S.μ) (w ^ 15 * √S.g)
    (196 * (32 + 2 * Cv) * t ^ 2 * S.g) (fun k => (hm k).aemeasurable)
    (iIndepFun_blocks hμ N.one_le_r₀ N.N_le hms) (fun k => .of_forall (hM k)) hV
    (.of_forall hsum) (l * √S.g * t / 2) (by positivity)
  rw [card_colour] at hB
  refine (measure_mono fun b hb => ?_).trans (hB.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq] at hb ⊢
    have h1 := abs_sub_abs_le_abs_sub (S.leading ω b φ) (∫ b', S.leading ω b' φ ∂S.μ)
    have h2 : √S.g * t ≤ l * (√S.g * t) := le_mul_of_one_le_left (by positivity) hl
    linarith
  · rw [W.exp_eq]
    have := arith_exp hw hs (Real.sq_sqrt hg.le) ht hl hCv
    norm_num only at this ⊢
    gcongr

end LeadingB

open LeadingB in
/-- `u.CU.bernstein`, §11.4. -/
theorem Residual.Bernstein.proof_of (hsp : Residual.SmallPower.Stmt)
    (hpar : Residual.Params.Stmt) (hF : Residual.LocalField.Stmt) (hM : Residual.Mean.Stmt)
    (hV : Residual.Variance.Stmt) : Residual.Bernstein.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨Kω, hKω, hKb⟩ := exists_profile_bound hω
  obtain ⟨C, hC, hF⟩ := localFacts hF
  obtain ⟨A₁, hM⟩ := hM ω hω μ Q hμ
  obtain ⟨Cv, A₂, hCv, hV⟩ := hV ω hω μ Q hμ
  refine ⟨8, (256 * 196 * (32 + 2 * Cv))⁻¹, max 100 (max A₁ A₂), by norm_num, by positivity,
    fun A hA => ?_⟩
  have hK : 1 ≤ 1 + 16 * C * Kω := by
    have : 0 ≤ 16 * C * Kω := by positivity
    linarith
  refine standing_mono hμ (standing_and (standing_numbers hsp hpar hμ hK
    ((le_max_left _ _).trans hA)) (standing_and
      (hM A ((le_max_left _ _).trans ((le_max_right _ _).trans hA)))
      (hV A ((le_max_right _ _).trans ((le_max_right _ _).trans hA))))) ?_
  rintro S - - hS ⟨N, hmean, hvar⟩ t x φ ht ht1 hφ l hl
  have hr0 : 0 < S.r₀ := by linarith [N.one_le_r₀]
  exact measure_leading_le hω hKω hKb hC hCv.le N
    (hF S N.eta_mem.1 hr0 N.four_le N.δ_nonneg N.sigma) hS hvar ht hφ
    (hmean t x φ ht ht1 hφ) hl

end PlanarDrift
