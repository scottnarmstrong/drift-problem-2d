module

public import PlanarDrift.Proofs.Density.Shell.EventMean
public import PlanarDrift.Proofs.Density.Shell.EventSets
public import PlanarDrift.Statements.Density.Octave

/-! Target `Density.ShellEvent.Stmt` (`u.s910.event`, (9.18), §9.3): the event of the
proof of Proposition 9.7 fails with probability at most `g^n`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

lemma bad_forall {μ : Measure Drift} {ι : Type*} (s : Finset ι) (A : ι → Drift → Prop) {e M : ℝ}
    (he : 0 ≤ e) (hM : (s.card : ℝ) ≤ M) (h : ∀ i ∈ s, μ {b | ¬A i b} ≤ ENNReal.ofReal e) :
    μ {b | ¬∀ i ∈ s, A i b} ≤ ENNReal.ofReal (M * e) := by
  have hsub : {b | ¬∀ i ∈ s, A i b} ⊆ ⋃ i ∈ s, {b | ¬A i b} := fun b hb => by
    simp only [mem_ofPred_eq, not_forall] at hb
    obtain ⟨i, hi, hA⟩ := hb
    exact mem_biUnion hi hA
  calc _ ≤ ∑ i ∈ s, μ {b | ¬A i b} := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal e := Finset.sum_le_sum h
    _ = ENNReal.ofReal (s.card * e) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

lemma bad_and {μ : Measure Drift} {A B : Drift → Prop} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : μ {b | ¬A b} ≤ ENNReal.ofReal x) (hB : μ {b | ¬B b} ≤ ENNReal.ofReal y) :
    μ {b | ¬(A b ∧ B b)} ≤ ENNReal.ofReal (x + y) := by
  have hsub : {b | ¬(A b ∧ B b)} ⊆ {b | ¬A b} ∪ {b | ¬B b} := fun b hb => by
    by_contra h
    have h1 := not_or.1 h
    exact hb ⟨not_not.1 h1.1, not_not.1 h1.2⟩
  rw [ENNReal.ofReal_add hx hy]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hA hB))

/-- The number of the octaves is at most `g⁻²`. -/
lemma Comparable.octaves_le' {η Q : ℝ} (H : Comparable η Q) (j : ℕ) :
    (shellOctaves η Q j : ℝ) ≤ (shellCoupling η Q j ^ 2)⁻¹ := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hg)
  calc _ ≤ 33 * Real.log (shellCoupling η Q j)⁻¹ := H.octaves_le j
    _ ≤ 33 * (shellCoupling η Q j)⁻¹ := by linarith
    _ = 33 * shellCoupling η Q j * (shellCoupling η Q j ^ 2)⁻¹ := by field_simp
    _ ≤ 1 * (shellCoupling η Q j ^ 2)⁻¹ := by gcongr; linarith
    _ = _ := one_mul _

/-- The probability of the event from the probabilities of the conditions. Every condition fails
with probability at most `e`. -/
theorem event_bound {μ : Measure Drift} {η Q δ δ₀ CD C e e' g : ℝ} {j N n₁ n₂ : ℕ}
    {S : Finset Plane} (H : Comparable η Q) (hge : g = shellCoupling η Q j) (he : 0 ≤ e)
    (he' : 0 ≤ e') (h1 : (n₁ : ℝ) ≤ (g ^ 2)⁻¹) (h2 : (n₂ : ℝ) ≤ (g ^ 2)⁻¹)
    (hS : (S.card : ℝ) ≤ (g ^ 29)⁻¹)
    (hdet : ∀ b : Drift, (∀ T ∈ ringSides η Q j N n₁, GoodAt μ η δ b 0 T T) →
      (∀ x ∈ S, ∀ T ∈ tileSides η Q j N n₂, GoodAt μ η δ b x T T) →
      CloseAt Q η CD j b →
      GoodAt μ η δ b 0 (shellLength η Q j) (shellLength η Q j) →
      (∀ x ∈ S, GoodAt μ η δ b x (shellTile η Q j) (16 * shellTile η Q j)) →
      (∀ x ∈ S, ∀ i < shellOctaves η Q j,
        OctaveAt μ Q η (shellGauge η Q j i) (shellOctave η Q j i) x b) →
      GoodAt μ η δ b 0 (shellOctave η Q j (shellOctaves η Q j))
        (16 * shellOctave η Q j (shellOctaves η Q j)) →
      MeanAt Q η j b → IsTypicalShell μ η Q C δ₀ j b)
    (p1 : ∀ T ∈ ringSides η Q j N n₁, μ {b | ¬GoodAt μ η δ b 0 T T} ≤ ENNReal.ofReal e)
    (p2 : ∀ x, ∀ T ∈ tileSides η Q j N n₂, μ {b | ¬GoodAt μ η δ b x T T} ≤ ENNReal.ofReal e)
    (p3 : μ {b | ¬CloseAt Q η CD j b} ≤ ENNReal.ofReal e)
    (p4 : μ {b | ¬GoodAt μ η δ b 0 (shellLength η Q j) (shellLength η Q j)} ≤ ENNReal.ofReal e)
    (p5 : ∀ x, μ {b | ¬GoodAt μ η δ b x (shellTile η Q j) (16 * shellTile η Q j)} ≤
      ENNReal.ofReal e)
    (p6 : ∀ x, ∀ i < shellOctaves η Q j,
      μ {b | ¬OctaveAt μ Q η (shellGauge η Q j i) (shellOctave η Q j i) x b} ≤ ENNReal.ofReal e)
    (p7 : μ {b | ¬GoodAt μ η δ b 0 (shellOctave η Q j (shellOctaves η Q j))
      (16 * shellOctave η Q j (shellOctaves η Q j))} ≤ ENNReal.ofReal e)
    (p8 : μ {b | ¬MeanAt Q η j b} ≤ ENNReal.ofReal e') :
    μ {b | ¬IsTypicalShell μ η Q C δ₀ j b} ≤ ENNReal.ofReal (8 * ((g ^ 31)⁻¹ * e) + e') := by
  have hg : 0 < g := by rw [hge]; exact H.coupling_pos j
  have hg1 : g ≤ 1 := by rw [hge]; linarith [H.coupling_small j]
  have hm := H.octaves_le' j
  rw [← hge] at hm
  have hu1 : 1 ≤ (g ^ 31)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hg.le hg1)
  have hu2 : (g ^ 2)⁻¹ ≤ (g ^ 31)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le hg1 (by norm_num))
  have hu3 : (g ^ 29)⁻¹ ≤ (g ^ 31)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le hg1 (by norm_num))
  have hu4 : (g ^ 29)⁻¹ * (g ^ 2)⁻¹ = (g ^ 31)⁻¹ := by rw [← mul_inv, ← pow_add]
  have single : ∀ A : Drift → Prop, μ {b | ¬A b} ≤ ENNReal.ofReal e →
      μ {b | ¬A b} ≤ ENNReal.ofReal ((g ^ 31)⁻¹ * e) := fun A hA =>
    hA.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left he hu1))
  have hn1 : ((Finset.Icc 1 n₁).card : ℝ) ≤ (g ^ 31)⁻¹ := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact h1.trans hu2
  have q1 := bad_forall (Finset.Icc 1 n₁) (fun i b => GoodAt μ η δ b 0
    (4 * N * (shellOuter η Q j / N ^ i)) (4 * N * (shellOuter η Q j / N ^ i))) he hn1
    fun i hi => p1 _ ⟨i, hi, Or.inl rfl⟩
  have q1' := bad_forall (Finset.Icc 1 n₁) (fun i b => GoodAt μ η δ b 0
    (4 * N * (N ^ i * (shellCoupling η Q j ^ 2 * shellRadius η Q j)))
    (4 * N * (N ^ i * (shellCoupling η Q j ^ 2 * shellRadius η Q j)))) he hn1
    fun i hi => p1 _ ⟨i, hi, Or.inr rfl⟩
  have q2 := bad_forall (S ×ˢ Finset.Icc 1 n₂) (fun q b => GoodAt μ η δ b q.1
    (4 * N * (shellFactor η Q j * shellTile η Q j / 2 / N ^ q.2))
    (4 * N * (shellFactor η Q j * shellTile η Q j / 2 / N ^ q.2))) he
    (M := (g ^ 31)⁻¹) (by
      rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, ← hu4]
      gcongr)
    fun q hq => p2 _ _ ⟨q.2, (Finset.mem_product.1 hq).2, rfl⟩
  have q5 := bad_forall S (fun x b => GoodAt μ η δ b x (shellTile η Q j)
    (16 * shellTile η Q j)) he (hS.trans hu3) fun x _ => p5 x
  have q6 := bad_forall (S ×ˢ Finset.range (shellOctaves η Q j)) (fun q b =>
    OctaveAt μ Q η (shellGauge η Q j q.2) (shellOctave η Q j q.2) q.1 b) he
    (M := (g ^ 31)⁻¹) (by
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul, ← hu4]
      gcongr)
    fun q hq => p6 _ _ (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
  have hz : 0 ≤ (g ^ 31)⁻¹ * e := by positivity
  have hall := bad_and (by positivity) he' (bad_and (by positivity) hz (bad_and (by positivity) hz
    (bad_and (by positivity) hz (bad_and (by positivity) hz (bad_and (by positivity) hz
      (bad_and (by positivity) hz (bad_and hz hz q1 q1') q2) (single _ p3)) (single _ p4)) q5) q6)
        (single _ p7)) p8
  refine le_trans (measure_mono ?_) (hall.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro b hb hb'
    refine hb ?_
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨r1, r1'⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩ := hb'
    refine hdet b ?_ ?_ r3 r4 r5 ?_ r7 r8
    · rintro T ⟨i, hi, rfl | rfl⟩
      · exact r1 i hi
      · exact r1' i hi
    · rintro x hx T ⟨i, hi, rfl⟩
      exact r2 (x, i) (Finset.mem_product.2 ⟨hx, hi⟩)
    · exact fun x hx i hi => r6 (x, i) (Finset.mem_product.2 ⟨hx, Finset.mem_range.2 hi⟩)
  · linarith

end DensShell

open DensShell in
theorem Density.ShellEvent.proof_of (hC : Density.Coupling.Stmt) (hM : Density.CouplingLength.Stmt)
    (hR : Density.Ring.Stmt) (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt)
    (hT : Density.TileMoment.Stmt) (hTA : Density.TileAverage.Stmt) (hN : Density.Neighbors.Stmt)
    (hRt : Good.Ratios.Stmt) (hV : Density.SolutionRules.Stmt) (hD : Good.Densities.Stmt)
    (hA : Density.SmallAverage.Stmt) (hG : Gauge.Density.Stmt) (hS : Density.GoodScale.Stmt)
    (hLD : Density.LogDensity.Stmt) (hLO : Density.LogOctave.Stmt) : Density.ShellEvent.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨γ, hγ, H⟩ := exists_comparable hC hM
  obtain ⟨N, δ₁, L, CR, hN8, hδ₁, hCR, hdet⟩ := exists_typical hRt hV hR hD hA hG
  obtain ⟨CD, P₁, hLD⟩ := hLD μ Q hμ
  obtain ⟨P₂, hLO⟩ := hLO μ Q hμ
  obtain ⟨P₃, hmean⟩ := exists_mean hC hM hW hL hT hTA hN μ Q hμ
  obtain ⟨⟨C₁, hS⟩, hmono⟩ := hS
  obtain ⟨P₄, hS⟩ := hS μ Q hμ
  have hS := hS 0 (1 / 10) 16 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨CR + 2 * |CD| + 41, fun δ₀ hδ₀ n => ?_⟩
  set K : ℝ := 256 * |C₁| + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg C₁]
  set δ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀.1 hδ₁.1
  have hsm : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ γ ∧ 1 * g ^ (1 / 10 : ℝ) ≤ δ ∧ N * g ^ (1 : ℝ) ≤ 1 ∧
      L ≤ Real.log g⁻¹ ∧ 16 * (K * 2 ^ (n + 39)) * g ^ (1 : ℝ) ≤ 1 :=
    (eventually_le hγ).and <| (eventually_const_mul_rpow_le 1 (by norm_num) hδ0).and <|
      (eventually_const_mul_rpow_le _ one_pos one_pos).and <| (eventually_le_log_inv L).and
        (eventually_const_mul_rpow_le _ one_pos one_pos)
  refine ⟨max (max (max (max P₁ P₂) P₃) P₄) (n + 40), ((((hLD.and hLO).and (hmean (n + 1))).and
    hS).and (UnderInduction.of_eventually (P₀ := P₄) hQ hsm)).mono (by simp) ?_⟩
  rintro Cst P η R hP hη hR1 ⟨⟨⟨⟨hLD, hLO⟩, hmean⟩, hS⟩, hsm⟩ j hj
  have hPn : (n : ℝ) + 40 ≤ P := (le_max_right _ _).trans hP
  have H := H η Q hη hQ (hsm 1).2.1
  have hg := H.coupling_pos j
  have hgs := H.coupling_small j
  rw [rpow_neg_five hg] at hj
  obtain ⟨-, -, -, s1, s2, s3⟩ := hsm (shellRadius η Q j)
  change N * shellCoupling η Q j ^ (1 : ℝ) ≤ 1 at s1
  change 16 * (K * 2 ^ (n + 39)) * shellCoupling η Q j ^ (1 : ℝ) ≤ 1 at s3
  rw [Real.rpow_one] at s1 s3
  have hNg : (N : ℝ) ≤ (shellCoupling η Q j)⁻¹ := by
    rwa [← one_div, le_div_iff₀ hg]
  -- the probability of one condition
  set e := K * (2 * shellCoupling η Q j) ^ (n + 39) with he
  have he0 : 0 ≤ e := by positivity
  have small : ∀ x q : ℝ, 0 < x → x ≤ 2 * shellCoupling η Q j → (n : ℝ) + 39 ≤ q →
      x ^ q ≤ (2 * shellCoupling η Q j) ^ (n + 39) := fun x q hx hx2 hq => by
    calc x ^ q ≤ x ^ ((n + 39 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by push_cast; exact hq)
      _ = x ^ (n + 39) := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ hx.le hx2 _
  have small' : ∀ x q : ℝ, 0 < x → x ≤ 2 * shellCoupling η Q j → (n : ℝ) + 39 ≤ q →
      ENNReal.ofReal (x ^ q) ≤ ENNReal.ofReal e := fun x q hx hx2 hq =>
    ENNReal.ofReal_le_ofReal ((small x q hx hx2 hq).trans
      (le_mul_of_one_le_left (by positivity) hK1))
  have good : ∀ (x : Plane) (ℓ T : ℝ), 1 ≤ ℓ →
      ℓ ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) →
      coupling η Q ℓ ≤ 2 * shellCoupling η Q j → ℓ ≤ T → T ≤ 16 * ℓ →
      μ {b | ¬GoodAt μ η δ b x ℓ T} ≤ ENNReal.ofReal e := fun x ℓ T h1 h2 h3 h4 h5 => by
    have hℓ := H.pos ℓ
    have hsub : {b : Drift | ¬GoodAt μ η δ b x ℓ T} ⊆ {b : Drift | ¬IsGoodSquare η
        (runningDiffusivity μ η ℓ) ℓ (coupling η Q ℓ ^ (1 / 10 : ℝ)) b x T} := fun b hb hb' =>
      hb (hmono _ _ _ _ _ _ _ _ (by simpa using (hsm ℓ).2.2.1)
        ((min_le_left _ _).trans hδ₀.2) hb')
    refine (measure_mono hsub).trans ((hS ℓ ⟨h1, h2.trans hj⟩ T h4 (by simpa using h5) x).trans
      (ENNReal.ofReal_le_ofReal ?_))
    calc _ ≤ |C₁| * 16 ^ 2 * (2 * shellCoupling η Q j) ^ (n + 39) := by
          gcongr
          · exact le_abs_self _
          · exact small _ _ hℓ h3 (by linarith)
      _ ≤ _ := by
          rw [he]
          gcongr
          rw [hK]; linarith
  have hx1 : 1 ≤ 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ ∧ 1 ≤ 1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ := by
    have : 8 ≤ (shellCoupling η Q j ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      nlinarith
    constructor <;> linarith
  have hx0 : 0 < (shellCoupling η Q j ^ 2)⁻¹ := by positivity
  obtain ⟨n₁, u1, u2, u3⟩ := exists_exponent hN8 hx1.1
  obtain ⟨n₂, v1, v2, v3⟩ := exists_exponent hN8 hx1.2
  obtain ⟨S, S1, S2, S3⟩ := H.net j
  have hN1 : 1 ≤ N := by omega
  have hh : 0 < shellTile η Q j := by linarith [(H.wide_tile j).1]
  obtain ⟨t1, t2, t3⟩ := H.wide_tile j
  obtain ⟨m1, m2, m3⟩ := H.wide_top j
  obtain ⟨d1, d2, d3⟩ := H.wide_outer j
  obtain ⟨l1, l2⟩ := H.wide_length j
  have fin := event_bound (e' := shellCoupling η Q j ^ (n + 1)) H rfl he0 (by positivity)
    (u3.trans (by linarith)) (v3.trans (by linarith)) S2
    (fun b => hdet μ η Q δ₀ δ CD H hδ₀ (min_le_left _ _) (min_le_right _ _) j b S n₁ n₂ hNg s2
      u1 u2 v1 v2 S1 S3)
    (fun T hT => by
      obtain ⟨w1, w2⟩ := H.ring_side j hN1 hNg u1 hT
      obtain ⟨w3, w4, w5⟩ := H.wide j w1 w2
      exact good 0 T T w3 w4 w5 le_rfl (by linarith))
    (fun x T hT => by
      obtain ⟨w1, w2⟩ := H.tile_side j hN1 v1 hT
      obtain ⟨w3, w4, w5⟩ := H.wide j w1 w2
      exact good x T T w3 w4 w5 le_rfl (by linarith))
    ((hLD _ _ 0 d1 rfl ((H.outer j).2.trans hj)).trans (small' _ _ (H.pos _) d3 (by linarith)))
    (good 0 _ _ l1 (H.outer j).2 l2 le_rfl (by linarith))
    (fun x => good x _ _ t1 t2 t3 (by linarith) le_rfl)
    (fun x i hi => (hLO _ _ _ (H.octave j i hi hj).1 x).trans
      (small' _ _ (H.pos _) (H.gauge_le j i) (by linarith)))
    (good 0 _ _ m1 m2 m3 (by linarith) le_rfl)
    (hmean j hj)
  refine fin.trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : 8 * ((shellCoupling η Q j ^ 31)⁻¹ * e) = 1 / 2 *
      (16 * (K * 2 ^ (n + 39)) * shellCoupling η Q j) * shellCoupling η Q j ^ 7 *
        shellCoupling η Q j ^ n := by
    rw [he, mul_pow, show shellCoupling η Q j ^ (n + 39) = shellCoupling η Q j ^ n *
      shellCoupling η Q j ^ 31 * shellCoupling η Q j * shellCoupling η Q j ^ 7 by ring]
    field_simp
    norm_num
  rw [e1, pow_succ (shellCoupling η Q j) n]
  have h7 : shellCoupling η Q j ^ 7 ≤ 1 := pow_le_one₀ hg.le (by linarith)
  calc _ ≤ 1 / 2 * 1 * 1 * shellCoupling η Q j ^ n + shellCoupling η Q j ^ n * (1 / 2) := by
        gcongr
        linarith
    _ = _ := by ring

end PlanarDrift
