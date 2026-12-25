module

public import PlanarDrift.Proofs.Bg.SpacesNew.Continuous
public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Proofs.Good.AssemblyRatios
public import PlanarDrift.Proofs.Elliptic.Lines.Local
import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder

/-! Section 8, assembly of one step of the contraction (8.11), §8.5, from the
estimate on circles `Good.Ring`, the common value `Good.Ranges` and the comparison principle. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Solutions in relatively compact sets -/

/-- A function in `H¹_loc(V)` is in `H¹(W)` for open sets `W` whose closure is compact in `V`. -/
theorem IsH1Loc.isH1_of_isCompact {V W : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1Loc V u p) (hV : IsOpen V) (hW : IsOpen W) (hc : IsCompact (closure W))
    (hWV : closure W ⊆ V) : IsH1 W u p := by
  have key : MemLp u 2 (volume.restrict (closure W)) ∧ MemLp p 2 (volume.restrict (closure W)) := by
    refine hc.induction_on (p := fun s => MemLp u 2 (volume.restrict s) ∧
      MemLp p 2 (volume.restrict s)) (by simp) (fun s t hst ht => ?_) (fun s t hs ht => ?_)
      fun x hx => ?_
    · exact ⟨ht.1.mono_measure (Measure.restrict_mono hst le_rfl),
        ht.2.mono_measure (Measure.restrict_mono hst le_rfl)⟩
    · exact ⟨Lines.memLp_union hs.1 ht.1, Lines.memLp_union hs.2 ht.2⟩
    · obtain ⟨ε, hε, hsub⟩ := Hoelder.exists_closure_openSquare_subset hV (hWV hx)
      exact ⟨openSquare x ε, mem_nhdsWithin_of_mem_nhds
        ((Spaces.isOpen_openSquare x ε).mem_nhds fun i => by simpa using hε),
        (h x ε hsub).memLp, (h x ε hsub).gradMemLp⟩
  have hle := Measure.restrict_mono (μ := volume) (subset_closure (s := W)) le_rfl
  refine Bg.H1Local.proof W hW u p (key.1.mono_measure hle) (key.2.mono_measure hle) fun x hx => ?_
  obtain ⟨ε, hε, hsub⟩ := Hoelder.exists_closure_openSquare_subset hV (hWV (subset_closure hx))
  exact ⟨openSquare x ε, Spaces.isOpen_openSquare x ε, fun i => by simpa using hε, h x ε hsub⟩

/-- Solutions of `𝓛* w = 0` form a linear space. -/
theorem IsAdjointSol.sub_const_mul {η : ℝ} {b p₁ p₂ : Plane → Plane} {V : Set Plane}
    {w₁ w₂ : Plane → ℝ} (h₁ : IsAdjointSol η b V w₁ p₁) (h₂ : IsAdjointSol η b V w₂ p₂)
    (hV : IsOpen V) (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (m : ℝ) :
    IsAdjointSol η b V (fun x => w₁ x - m * w₂ x) (fun x => p₁ x - m • p₂ x) := by
  refine ⟨h₁.continuousOn.sub (continuousOn_const.mul h₂.continuousOn),
    fun z l h => (h₁.h1Loc z l h).sub ((h₂.h1Loc z l h).const_smul m), fun φ hφ => ?_⟩
  have e : ∀ x, ⟪(p₁ x - m • p₂ x) + (η * (w₁ x - m * w₂ x)) • b x, ∇ φ x⟫ =
      ⟪p₁ x + (η * w₁ x) • b x, ∇ φ x⟫ - m * ⟪p₂ x + (η * w₂ x) • b x, ∇ φ x⟫ := by
    intro x
    rw [← real_inner_smul_left, ← inner_sub_left]
    congr 1
    module
  simp_rw [e]
  rw [integral_sub (h₁.integrableOn hV hbm hb hφ.isFluxTest)
    ((h₂.integrableOn hV hbm hb hφ.isFluxTest).const_mul m), integral_const_mul, h₁.eqn φ hφ,
    h₂.eqn φ hφ, mul_zero, sub_zero]

/-- A solution in a neighborhood of a closed annulus which is nonnegative on the two circles is
nonnegative in the annulus, §8.5. -/
theorem IsAdjointSol.nonneg_annulus (hC : Good.Comparison.Stmt) {η : ℝ} {b p : Plane → Plane}
    {V : Set Plane} {w : Plane → ℝ} (h : IsAdjointSol η b V w p) (hV : IsOpen V) (hη : 0 < η)
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) {a : Plane} {s s' : ℝ}
    (hsV : ∀ x, s ≤ dist x a → dist x a ≤ s' → x ∈ V) (h0 : ∀ x, dist x a = s → 0 ≤ w x)
    (h0' : ∀ x, dist x a = s' → 0 ≤ w x) : ∀ x ∈ annulus a s s', 0 ≤ w x := by
  set W := annulus a s s' with hW
  have hWo : IsOpen W := isOpen_annulus a s s'
  have hcl : ∀ x ∈ closure W, s ≤ dist x a ∧ dist x a ≤ s' := by
    have hc : IsClosed {x : Plane | s ≤ dist x a ∧ dist x a ≤ s'} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    exact closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩) hc
  have hclV : closure W ⊆ V := fun x hx => hsV x (hcl x hx).1 (hcl x hx).2
  have hWb : Bornology.IsBounded W := isBounded_ball.subset fun x hx => mem_ball.2 hx.2
  have hH : IsH1 W w p := h.h1Loc.isH1_of_isCompact hV hWo hWb.isCompact_closure hclV
  have hWV : W ⊆ V := subset_closure.trans hclV
  have hneg : ∃ q, IsH10 W (fun x => max (-w x) 0) q := by
    refine ⟨_, Bg.H10OfContinuous.proof W hWo hWb _ _ (hH.neg.posPart hWo)
      ((h.continuousOn.mono hclV).neg.sup continuousOn_const) fun x hx => ?_⟩
    have h1 := hcl x (frontier_subset_closure hx)
    have h2 : x ∉ W := by
      rw [frontier, hWo.interior_eq] at hx
      exact hx.2
    have h3 : 0 ≤ w x := by
      rcases h1.1.eq_or_lt with h4 | h4
      · exact h0 x h4.symm
      · rcases h1.2.eq_or_lt with h5 | h5
        · exact h0' x h5
        · exact absurd ⟨h4, h5⟩ h2
    exact max_eq_right (by simpa using h3)
  refine nonneg_of_ae_nonneg hWo (h.continuousOn.mono hWV)
    (hC W η b 0 hWo hWb hη hbm hb le_rfl w p hH (fun φ hφ _ => ?_) hneg)
  have h1 := h.eqn φ (IsTest.mono hφ hWV)
  rw [← setIntegral_test_mono hV.measurableSet hWV hφ fun x _ h1 => by simp [h1]] at h1
  simpa using h1.ge

/-! ### Numbers -/

/-- Two functions which are multiples of `ρ` up to the factors `1 ± h` have a quotient which is a
constant up to the factor `((1+h)/(1-h))²`. -/
theorem ring_ratio {V W V' W' c c' ρ ρ' h : ℝ} (hc : 0 < c) (hc' : 0 < c') (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (h1 : h < 1) (hV : |V / (c * ρ) - 1| ≤ h) (hW : |W / (c' * ρ) - 1| ≤ h)
    (hV' : |V' / (c * ρ') - 1| ≤ h) (hW' : |W' / (c' * ρ') - 1| ≤ h) :
    V / W ≤ ((1 + h) / (1 - h)) ^ 2 * (V' / W') := by
  have h0 : 0 ≤ h := (abs_nonneg _).trans hV
  have h2 : 0 < 1 - h := by linarith
  have key : ∀ {A d s : ℝ}, 0 < d * s → |A / (d * s) - 1| ≤ h →
      (1 - h) * (d * s) ≤ A ∧ A ≤ (1 + h) * (d * s) := by
    intro A d s hd hA
    have h3 := abs_le.1 hA
    exact ⟨(le_div_iff₀ hd).1 (by linarith [h3.1]), (div_le_iff₀ hd).1 (by linarith [h3.2])⟩
  have a1 := key (mul_pos hc hρ) hV
  have a2 := key (mul_pos hc' hρ) hW
  have a3 := key (mul_pos hc hρ') hV'
  have a4 := key (mul_pos hc' hρ') hW'
  have b2 : 0 < W := lt_of_lt_of_le (by positivity) a2.1
  have b4 : 0 < W' := lt_of_lt_of_le (by positivity) a4.1
  calc V / W ≤ (1 + h) * (c * ρ) / ((1 - h) * (c' * ρ)) := by gcongr; exacts [a1.2, a2.1]
    _ = ((1 + h) / (1 - h)) ^ 2 * ((1 - h) * (c * ρ') / ((1 + h) * (c' * ρ'))) := by
        field_simp
    _ ≤ _ := by
        have : 0 ≤ V' := le_trans (by positivity) a3.1
        gcongr
        exacts [a3.1, a4.2]

/-- The oscillation of a function between `t/κ` and `κ t`, `κ = ((1+h)/(1-h))²`, `h = 5/N`. -/
theorem ring_osc {N t X Y Z : ℝ} (hN : 8 ≤ N) (ht : 0 < t)
    (hX : X ≤ ((1 + 5 / N) / (1 - 5 / N)) ^ 2 * t) (hY : t ≤ ((1 + 5 / N) / (1 - 5 / N)) ^ 2 * Y)
    (hZ : t ≤ ((1 + 5 / N) / (1 - 5 / N)) ^ 2 * Z) : X - Y ≤ 3000 / N * Z := by
  have hN0 : 0 < N := by linarith
  set h := 5 / N with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 5 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  have h2 : 0 < 1 - h := by linarith
  set κ := (1 + h) / (1 - h) with hκ
  have k1 : κ - 1 ≤ 16 / 3 * h := by
    rw [hκ, div_sub_one h2.ne', div_le_iff₀ h2]
    nlinarith
  have k0 : 1 ≤ κ := by rw [hκ, le_div_iff₀ h2]; linarith
  have k2 : κ ≤ 13 / 3 := by linarith
  have k3 : κ ^ 4 - 1 ≤ 3000 / N := by
    have e : κ ^ 4 - 1 = (κ - 1) * ((κ + 1) * (κ ^ 2 + 1)) := by ring
    have h3 : (κ + 1) * (κ ^ 2 + 1) ≤ 16 / 3 * (178 / 9) := by
      gcongr <;> nlinarith
    calc κ ^ 4 - 1 ≤ 16 / 3 * h * (16 / 3 * (178 / 9)) := by rw [e]; gcongr
      _ ≤ 600 * h := by nlinarith
      _ = 3000 / N := by rw [hh]; ring
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ k0
  have hY' : κ ^ 2 * t - Y ≤ (κ ^ 4 - 1) / κ ^ 2 * t := by
    have h4 : t / κ ^ 2 ≤ Y := (div_le_iff₀ (by positivity)).2 (by linarith)
    have : (κ ^ 4 - 1) / κ ^ 2 * t = κ ^ 2 * t - t / κ ^ 2 := by field_simp
    linarith
  have h5 : 0 ≤ κ ^ 4 - 1 := by nlinarith
  calc X - Y ≤ (κ ^ 4 - 1) / κ ^ 2 * t := by linarith
    _ ≤ (κ ^ 4 - 1) / κ ^ 2 * (κ ^ 2 * Z) := by gcongr
    _ = (κ ^ 4 - 1) * Z := by field_simp
    _ ≤ 3000 / N * Z := by
        have hZ0 : 0 ≤ Z := by
          by_contra hneg
          nlinarith
        gcongr

/-! ### One step -/

theorem mem_openSquare_of_dist_lt {x a : Plane} {s l : ℝ} (h : dist x a < s) (hl : 2 * s ≤ l) :
    x ∈ openSquare a l := fun i => by
  have h1 : |x i - a i| ≤ dist x a := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - a) i
  linarith

/-- (8.11), §8.5. -/
theorem Good.RatioStep.proof_of (hG : Good.OfGood.Stmt) (hR : Good.Ring.Stmt)
    (hr : Good.Ranges.Stmt) (hC : Good.Comparison.Stmt) : Good.RatioStep.Stmt := by
  obtain ⟨CG, hCG, hG⟩ := hG
  refine ⟨3000, by norm_num, fun N hN => ?_⟩
  obtain ⟨δ₁, hδ₁, hR⟩ := hR N hN
  have hCG0 : 0 < CG := by linarith
  have hN0 : 0 < N := by linarith
  have hh : 5 / N < 1 := by rw [div_lt_one hN0]; linarith
  set κ := ((1 + 5 / N) / (1 - 5 / N)) ^ 2 with hκ
  refine ⟨min 1 (δ₁ / CG), ⟨by positivity, min_le_left _ _⟩, fun η b a dp hdp hg₂ => ?_⟩
  have hbm := Drift.measurable_coe b
  have hb1 := Drift.norm_value_le b
  have hδ : CG * min 1 (δ₁ / CG) ≤ δ₁ := by
    calc _ ≤ CG * (δ₁ / CG) := by gcongr; exact min_le_right _ _
      _ = δ₁ := by field_simp
  -- the estimate on one circle, and in a disk
  have circle : ∀ s : ℝ, 0 < s → IsGoodSomeLength η (min 1 (δ₁ / CG)) b a (4 * N * s) →
      (∀ v ∈ fluxSols η b (annulus a (s / N) (N * s)),
        ∀ w ∈ fluxSols η b (annulus a (s / N) (N * s)), ∀ x y, dist x a = s → dist y a = s →
          v x / w x ≤ κ * (v y / w y)) ∧
      ∀ v ∈ posSols η b (ball a (N * s)), ∀ w ∈ posSols η b (ball a (N * s)),
        ∀ x ∈ closedBall a s, ∀ y ∈ closedBall a s, v x / w x ≤ κ * (v y / w y) := by
    rintro s hs ⟨σ, r, hgs⟩
    have hg := hG η σ r _ b a _ hgs
    have hρ : ∀ x, dist x a ≤ s → 0 < density η b r x := fun x hx =>
      hg.gauge.pos (Spaces.isOpen_openSquare _ _)
        (mem_openSquare_of_dist_lt (s := 2 * s) (by linarith) (by nlinarith))
    obtain ⟨h1, h2⟩ := hR η b _ _ _ σ r _ a s hs hg hδ
    refine ⟨fun v hv w hw x y hx hy => ?_, fun v hv w hw x hx y hy => ?_⟩
    · obtain ⟨c, hc, hcv⟩ := h1 v hv
      obtain ⟨c', hc', hcw⟩ := h1 w hw
      exact ring_ratio hc hc' (hρ x hx.le) (hρ y hy.le) hh (hcv x hx) (hcw x hx) (hcv y hy)
        (hcw y hy)
    · obtain ⟨c, hc, hcv⟩ := h2 v hv
      obtain ⟨c', hc', hcw⟩ := h2 w hw
      exact ring_ratio hc hc' (hρ x hx) (hρ y hy) hh (hcv x hx) (hcw x hx) (hcv y hy) (hcw y hy)
  have hNdp : N * (dp / N) = dp := mul_div_cancel₀ _ hN0.ne'
  have hs₂ : 0 < dp / N := by positivity
  have hs₂dp : dp / N < dp := div_lt_self hdp (by linarith)
  have circle₂ := circle (dp / N) hs₂ hg₂
  rw [hNdp] at circle₂
  refine ⟨fun dm hdm hdmp hg₁ v hv w hw x y u hx hx' hy hy' hu hu' => ?_,
    fun v hv w hw x hx y hy u hu => ?_⟩
  · -- the annulus
    set s₁ := N * dm with hs₁
    set s₂ := dp / N with hs₂'
    set A := annulus a dm dp with hA
    have hAo : IsOpen A := isOpen_annulus a dm dp
    have hs₁0 : 0 < s₁ := by positivity
    have hdms : dm < s₁ := by nlinarith
    have hNs₁ : s₁ / N = dm := by rw [hs₁]; field_simp
    have hNs : N * s₁ ≤ dp := by
      calc N * s₁ ≤ N * s₂ := by gcongr
        _ = dp := hNdp
    have hdms₂ : dm ≤ s₂ / N := by
      rw [le_div_iff₀ hN0]
      linarith
    have sub₁ : annulus a (s₁ / N) (N * s₁) ⊆ A := fun z hz =>
      ⟨by have := hz.1; rwa [hNs₁] at this, hz.2.trans_le hNs⟩
    have sub₂ : annulus a (s₂ / N) dp ⊆ A := fun z hz => ⟨hdms₂.trans_lt hz.1, hz.2⟩
    have mem : ∀ z, s₁ ≤ dist z a → dist z a ≤ s₂ → z ∈ A := fun z h1 h2 =>
      ⟨hdms.trans_le h1, h2.trans_lt hs₂dp⟩
    have on₁ : ∀ x y, dist x a = s₁ → dist y a = s₁ → v x / w x ≤ κ * (v y / w y) :=
      (circle s₁ hs₁0 hg₁).1 v (fluxSols.mono hAo sub₁ hv) w (fluxSols.mono hAo sub₁ hw)
    have on₂ : ∀ x y, dist x a = s₂ → dist y a = s₂ → v x / w x ≤ κ * (v y / w y) :=
      circle₂.1 v (fluxSols.mono hAo sub₂ hv) w (fluxSols.mono hAo sub₂ hw)
    have hpos : ∀ z ∈ A, 0 < v z / w z := fun z hz => div_pos (hv.2 z hz) (hw.2 z hz)
    -- the common value
    obtain ⟨t, ht, ht₁, ht₂⟩ : ∃ t : ℝ, 0 < t ∧
        (∀ z, dist z a = s₁ → v z / w z ≤ κ * t ∧ t ≤ κ * (v z / w z)) ∧
        ∀ z, dist z a = s₂ → v z / w z ≤ κ * t ∧ t ≤ κ * (v z / w z) := by
      rcases hdmp.eq_or_lt with he | hlt
      · have hex : ∃ z, dist z a = s₁ := by
          refine ⟨a + EuclideanSpace.single 0 s₁, ?_⟩
          simp [abs_of_pos hs₁0]
        obtain ⟨z₀, hz₀⟩ := hex
        have h1 : ∀ z, dist z a = s₁ →
            v z / w z ≤ κ * (v z₀ / w z₀) ∧ v z₀ / w z₀ ≤ κ * (v z / w z) :=
          fun z hz => ⟨on₁ z z₀ hz hz₀, on₁ z₀ z hz₀ hz⟩
        exact ⟨_, hpos z₀ (mem z₀ hz₀.ge (hz₀.trans he).le), h1,
          fun z hz => h1 z (hz.trans he.symm)⟩
      · obtain ⟨z₁, z₂, h1, h2, h3⟩ := hr η b a dm dp s₁ s₂ hbm hb1 hdm.le hdms hlt hs₂dp v hv w hw
        refine ⟨_, hpos z₁ (mem z₁ h1.ge (h1.trans_le hdmp)),
          fun z hz => ⟨on₁ z z₁ hz h1, on₁ z₁ z h1 hz⟩, fun z hz => ?_⟩
        rw [h3]
        exact ⟨on₂ z z₂ hz h2, on₂ z₂ z h2 hz⟩
    -- the comparison between the circles
    obtain ⟨⟨p, hp, -⟩, hv0⟩ := id hv
    obtain ⟨⟨q, hq, -⟩, hw0⟩ := id hw
    have hη : 0 < η := by
      obtain ⟨σ, r, hgs⟩ := hg₂
      exact hgs.eta_pos
    have hκ0 : 0 < κ := by
      have : 0 < 1 - 5 / N := by linarith
      positivity
    have ring : ∀ z, s₁ ≤ dist z a → dist z a ≤ s₂ → v z / w z ≤ κ * t ∧ t ≤ κ * (v z / w z) := by
      intro z h1 h2
      have hzA := mem z h1 h2
      have hvz := hv0 z hzA
      have hwz := hw0 z hzA
      rcases h1.eq_or_lt with h1 | h1
      · exact ht₁ z h1.symm
      rcases h2.eq_or_lt with h2 | h2
      · exact ht₂ z h2
      have up : ∀ z', z' ∈ A → v z' / w z' ≤ κ * t → 0 ≤ w z' - (κ * t)⁻¹ * v z' := by
        intro z' hz' h
        rw [div_le_iff₀ (hw0 z' hz')] at h
        rw [sub_nonneg, inv_mul_le_iff₀ (by positivity)]
        exact h
      have lo : ∀ z', z' ∈ A → t ≤ κ * (v z' / w z') → 0 ≤ v z' - t / κ * w z' := by
        intro z' hz' h
        rw [sub_nonneg, ← le_div_iff₀ (hw0 z' hz'), div_le_iff₀ hκ0]
        linarith
      have c1 := (hq.sub_const_mul hp hAo hbm hb1 (κ * t)⁻¹).nonneg_annulus hC hAo hη hbm hb1
        (a := a) (s := s₁) (s' := s₂) mem
        (fun z' h => up z' (mem z' h.ge (h.trans_le hdmp)) (ht₁ z' h).1)
        (fun z' h => up z' (mem z' (hdmp.trans h.ge) h.le) (ht₂ z' h).1) z ⟨h1, h2⟩
      have c2 := (hp.sub_const_mul hq hAo hbm hb1 (t / κ)).nonneg_annulus hC hAo hη hbm hb1
        (a := a) (s := s₁) (s' := s₂) mem
        (fun z' h => lo z' (mem z' h.ge (h.trans_le hdmp)) (ht₁ z' h).2)
        (fun z' h => lo z' (mem z' (hdmp.trans h.ge) h.le) (ht₂ z' h).2) z ⟨h1, h2⟩
      constructor
      · rw [div_le_iff₀ hwz]
        rwa [sub_nonneg, inv_mul_le_iff₀ (by positivity)] at c1
      · rw [sub_nonneg, ← le_div_iff₀ hwz, div_le_iff₀ hκ0] at c2
        linarith
    exact ring_osc hN ht (ring x hx hx').1 (ring y hy hy').2 (ring u hu hu').2
  · -- the disk
    have hsub : closedBall a (dp / N) ⊆ ball a dp := closedBall_subset_ball hs₂dp
    exact ring_osc hN (div_pos (hv.2 u (hsub hu)) (hw.2 u (hsub hu)))
      (circle₂.2 v hv w hw x hx u hu) (circle₂.2 v hv w hw u hu y hy)
      (circle₂.2 v hv w hw u hu u hu)

end PlanarDrift
