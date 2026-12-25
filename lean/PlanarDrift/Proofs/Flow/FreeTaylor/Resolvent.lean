module

public import PlanarDrift.Proofs.Flow.FreeTaylor.Expand
public import PlanarDrift.Proofs.Flow.FreeTaylor.Periodic

/-! The periodic function `pot σ u K` of `Flow.Torus.Stmt` in `H¹` of the square of side three: an
expansion of the first order in `θ = K⁻²` with an error `θ²` (§7.6). With `G_t = (t-Δ)⁻¹` the
second divided difference of `t ↦ G_t f` is `G_a G_b G_c f`, by the resolvent identity, and it is
bounded uniformly on the periodic functions with mean zero. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeTaylor

open FlowSpace FlowBonds FreeSum

/-- The parameter `θ = K⁻²`. -/
@[expose] noncomputable def th (K : Ici (1 : ℝ)) : ℝ := ((K : ℝ) ^ 2)⁻¹

theorem th_mem (K : Ici (1 : ℝ)) : th K ∈ Ioc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ K := K.2
  have h0 : (0 : ℝ) < K := by linarith
  exact ⟨by rw [th]; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h)⟩

theorem th_surj : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ K, th K = s := fun s hs => by
  have h1 := Real.sqrt_pos.2 hs.1
  refine ⟨⟨(√s)⁻¹, (one_le_inv₀ h1).2 (Real.sqrt_le_one.2 hs.2)⟩, ?_⟩
  rw [th]
  simp only [inv_pow, inv_inv]
  exact Real.sq_sqrt hs.1.le

private theorem resolvent_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f : Plane → ℝ} (h : PerL2 f) :
    ∀ᵐ x, cv (yukawa t) f x = cv (yukawa s) f x + (s - t) * cv (yukawa s) (cv (yukawa t) f) x := by
  filter_upwards [cv_resolvent hs ht h, ae_cv_add (Res.measurable_yukawa s)
    (Kernels.integrable_yukawa hs) h (h.cv (Res.measurable_yukawa t) (Kernels.integrable_yukawa ht))
    (s - t)] with x h1 h2
  rw [h1, h2, smul_eq_mul]

/-- The second difference of the resolvents. -/
private theorem second_difference {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Plane → ℝ} (h : PerL2 f) :
    ∀ᵐ x, (b - c) * cv (yukawa a) f x + (c - a) * cv (yukawa b) f x + (a - b) * cv (yukawa c) f x =
      (b - c) * (c - a) * (b - a) *
        cv (yukawa a) (cv (yukawa b) (cv (yukawa c) f)) x := by
  filter_upwards [resolvent_sub ha hc h, resolvent_sub hb hc h, resolvent_sub ha hb
    (h.cv (Res.measurable_yukawa c) (Kernels.integrable_yukawa hc))] with x h1 h2 h3
  linear_combination (b - c) * (-h1) + (c - a) * (-h2) - (b - c) * (c - a) * h3

/-- The bound for a function which is a multiple of `G_t F`. -/
private theorem h1Norm_le_of_eq {t : ℝ} {F f : Plane → ℝ} {p q : Plane → Plane} {c A B : ℝ}
    (hf : IsH1 (openSquare 0 3) f p) (hq : IsH1 (openSquare 0 3) (cv (yukawa t) F) q)
    (e : ∀ᵐ x, f x = c * cv (yukawa t) F x) (hc : |c| ≤ A)
    (hn : h1Norm (openSquare 0 3) (cv (yukawa t) F) q ≤ ENNReal.ofReal B) :
    h1Norm (openSquare 0 3) f p ≤ ENNReal.ofReal (A * B) := by
  have e' : f =ᵐ[volume] c • cv (yukawa t) F := e
  have h2 : IsH1 (openSquare 0 3) f (c • q) :=
    (hq.const_smul c).congr_ae (ae_restrict_of_ae e'.symm) .rfl
  have eG := Bg.WeakGradUnique.proof _ (LocalSpace.isOpen_square 0 3) _ _ _ hf h2
  rw [h1Norm, eLpNorm_congr_ae eG, eLpNorm_congr_ae (ae_restrict_of_ae e')]
  refine (h1Norm_smul_le _ _ q hc).trans ?_
  rw [ENNReal.ofReal_mul ((abs_nonneg c).trans hc)]
  gcongr

/-- A function in `H¹` as a datum, together with its gradient in `L²`. -/
private noncomputable def el {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 3) f p) :
    LocalSpace 3 × Lp Plane 2 (volume.restrict (openSquare 0 3)) :=
  (LocalSpace.ofH1 h, h.gradMemLp.toLp p)

private theorem el_add {f f' : Plane → ℝ} {p p' : Plane → Plane}
    (h : IsH1 (openSquare 0 3) f p) (h' : IsH1 (openSquare 0 3) f' p') :
    el (LocalSpace.isH1_add h h') = el h + el h' := Prod.ext (ofH1_add h h') rfl

private theorem el_smul (c : ℝ) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare 0 3) f p) : el (LocalSpace.isH1_smul c h) = c • el h :=
  Prod.ext (ofH1_smul c h) rfl

private theorem norm_el_le {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 3) f p)
    {D : ℝ} (hD : 0 ≤ D) (hn : h1Norm (openSquare 0 3) f p ≤ ENNReal.ofReal D) :
    ‖el h‖ ≤ 4 * D := by
  rw [h1Norm] at hn
  have q1 := l2_le hD (le_self_add.trans hn)
  have q2 := l2_le hD (le_add_self.trans hn)
  have q3 := norm_ofH1_le (by norm_num) h
  refine max_le (q3.trans (by linarith)) ?_
  have : ‖(el h).2‖ = l2 3 p := Lp.norm_toLp _ h.gradMemLp
  rw [this]
  linarith

/-- The expansion of the periodic function and of its gradient. -/
theorem exists_pot_taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (u : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
    IsLocalFun u → ∃ (X : Ici (1 : ℝ) → LocalSpace 3) (p : Ici (1 : ℝ) → Plane → Plane),
      (∀ K : Ici (1 : ℝ), IsH1 (openSquare 0 3) (pot σ u K) (p K) ∧
        ∀ᵐ x, x ∈ openSquare 0 3 → (X K).fn x = pot σ u K x) ∧
      IsTaylor th (C * nrm u) X ∧ ∃ q₀ q₁ : Plane → Plane,
        MemLp q₀ 2 (volume.restrict (openSquare 0 3)) ∧
        MemLp q₁ 2 (volume.restrict (openSquare 0 3)) ∧
        l2 3 q₀ ≤ C * nrm u ∧ l2 3 q₁ ≤ C * nrm u ∧
        ∀ K : Ici (1 : ℝ), l2 3 (fun x => p K x - q₀ x - th K • q₁ x) ≤ C * nrm u * th K ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_uniform_bound
  obtain ⟨C₂, hC₂, H₂⟩ := exists_h1_bound
  refine ⟨16 * (4 * (8 * (C₂ * (C₁ * (C₁ * 32))))), by positivity, fun σ u hσ hu => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hσi : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith [hσ.1]
  have hσi0 : 0 < σ⁻¹ := inv_pos.2 hσ0
  obtain ⟨f, hf, hf0, hfn, hP⟩ := exists_periodic hu
  have n0 := nrm_nonneg u
  have K0 : ∀ K : Ici (1 : ℝ), (0 : ℝ) < K := fun K => zero_lt_one.trans_le K.2
  -- the masses
  set t : Ici (1 : ℝ) → ℝ := fun K => ((K : ℝ) ^ 2)⁻¹ / σ with ht
  have tth : ∀ K, t K = σ⁻¹ * th K := fun K => by rw [ht, th]; ring
  have t0 : ∀ K, 0 < t K := fun K => by rw [tth]; exact mul_pos hσi0 (th_mem K).1
  have t2 : ∀ K, t K ≤ 2 := fun K => by
    rw [tth]; nlinarith [(th_mem K).1, (th_mem K).2]
  -- the resolvents keep the mean zero and are bounded
  have step : ∀ (K : Ici (1 : ℝ)) (g : Plane → ℝ) (m : ℝ), 0 ≤ m → PerL2 g →
      ∫ x in unitCell, g x = 0 → cellNorm g ≤ ENNReal.ofReal m →
      PerL2 (cv (yukawa (t K)) g) ∧ ∫ x in unitCell, cv (yukawa (t K)) g x = 0 ∧
        cellNorm (cv (yukawa (t K)) g) ≤ ENNReal.ofReal (C₁ * m) := fun K g m hm h h0 hn => by
    have mt := Res.measurable_yukawa (t K)
    have it := Kernels.integrable_yukawa (t0 K)
    refine ⟨h.cv mt it, by rw [integral_cv mt it h, h0, mul_zero],
      (H₁ _ g (t0 K) (t2 K) h h0).trans ?_⟩
    rw [ENNReal.ofReal_mul (by linarith)]
    gcongr
  have h1b : ∀ (K : Ici (1 : ℝ)) (g : Plane → ℝ) (m : ℝ), 0 ≤ m → PerL2 g →
      ∫ x in unitCell, g x = 0 → cellNorm g ≤ ENNReal.ofReal m →
      ∃ p, IsH1 (openSquare 0 3) (cv (yukawa (t K)) g) p ∧
        h1Norm (openSquare 0 3) (cv (yukawa (t K)) g) p ≤ ENNReal.ofReal (C₂ * m) :=
    fun K g m hm h h0 hn => by
      obtain ⟨p, hp, hpn⟩ := H₂ _ g (t0 K) (t2 K) h h0
      refine ⟨p, hp, hpn.trans ?_⟩
      rw [ENNReal.ofReal_mul hC₂.le]
      gcongr
  choose q hq hqn using fun K => h1b K f _ (by positivity) hf hf0 hfn
  have hPe : ∀ K : Ici (1 : ℝ), pot σ u K =ᵐ[volume] σ⁻¹ • cv (yukawa (t K)) f := fun K =>
    hP σ K hσ0 (K0 K)
  have hH : ∀ K : Ici (1 : ℝ), IsH1 (openSquare 0 3) (pot σ u K) (σ⁻¹ • q K) := fun K =>
    ((hq K).const_smul σ⁻¹).congr_ae (ae_restrict_of_ae (hPe K).symm) .rfl
  set M := 4 * (8 * (C₂ * (C₁ * (C₁ * (32 * nrm u))))) with hM
  have hM0 : 0 ≤ M := by positivity
  have hW : IsTaylor th (16 * M) fun K => el (hH K) := by
    refine isTaylor_of_second th_mem th_surj hM0 (fun K => ?_) fun i j k => ?_
    · have h1 := h1Norm_le_of_eq (hH K) (hq K) (hPe K) (A := 2)
        (by rwa [abs_of_pos hσi0]) (hqn K)
      refine (norm_el_le _ (by positivity) h1).trans ?_
      have h2 : 32 * nrm u ≤ C₁ * (C₁ * (32 * nrm u)) := by
        have h3 : 0 ≤ 32 * nrm u := by positivity
        have h4 : 32 * nrm u ≤ C₁ * (32 * nrm u) := le_mul_of_one_le_left h3 hC₁
        exact h4.trans (le_mul_of_one_le_left (by positivity) hC₁)
      have h5 : C₂ * (32 * nrm u) ≤ C₂ * (C₁ * (C₁ * (32 * nrm u))) := by gcongr
      have h6 : 0 ≤ C₂ * (C₁ * (C₁ * (32 * nrm u))) := by positivity
      rw [hM]
      linarith
    · obtain ⟨a1, a2, a3⟩ := step k f _ (by positivity) hf hf0 hfn
      obtain ⟨b1, b2, b3⟩ := step j _ _ (by positivity) a1 a2 a3
      obtain ⟨r, hr, hrn⟩ := h1b i _ _ (by positivity) b1 b2 b3
      have hc := LocalSpace.isH1_add (LocalSpace.isH1_add
        (LocalSpace.isH1_smul (th j - th k) (hH i)) (LocalSpace.isH1_smul (th k - th i) (hH j)))
        (LocalSpace.isH1_smul (th i - th j) (hH k))
      have e : (th j - th k) • el (hH i) + (th k - th i) • el (hH j) +
          (th i - th j) • el (hH k) = el hc := by
        rw [el_add (LocalSpace.isH1_add (LocalSpace.isH1_smul (th j - th k) (hH i))
          (LocalSpace.isH1_smul (th k - th i) (hH j)))
          (LocalSpace.isH1_smul (th i - th j) (hH k)),
          el_add (LocalSpace.isH1_smul (th j - th k) (hH i))
          (LocalSpace.isH1_smul (th k - th i) (hH j)), el_smul, el_smul, el_smul]
      have ec : ∀ᵐ x, ((th j - th k) • pot σ u i + (th k - th i) • pot σ u j +
          (th i - th j) • pot σ u k) x =
          (σ⁻¹ ^ 3 * ((th j - th k) * (th k - th i) * (th j - th i))) *
            cv (yukawa (t i)) (cv (yukawa (t j)) (cv (yukawa (t k)) f)) x := by
        filter_upwards [hPe i, hPe j, hPe k, second_difference (t0 i) (t0 j) (t0 k) hf]
          with x x1 x2 x3 x4
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x1, x2, x3]
        rw [tth i, tth j, tth k] at x4 ⊢
        linear_combination x4
      set d := |th i - th j| * |th j - th k| * |th k - th i| with hd
      have hd0 : 0 ≤ d := by positivity
      have hcoef : |σ⁻¹ ^ 3 * ((th j - th k) * (th k - th i) * (th j - th i))| ≤ 8 * d := by
        rw [abs_mul, abs_of_pos (by positivity), abs_mul, abs_mul, abs_sub_comm (th j) (th i)]
        have h1 : σ⁻¹ ^ 3 ≤ 8 := (pow_le_pow_left₀ hσi0.le hσi 3).trans (by norm_num)
        calc _ = σ⁻¹ ^ 3 * d := by rw [hd]; ring
          _ ≤ _ := by gcongr
      have h1 := h1Norm_le_of_eq hc hr ec hcoef hrn
      rw [e]
      exact (norm_el_le hc (by positivity) h1).trans_eq (by rw [hM]; ring)
  have hC : 16 * (4 * (8 * (C₂ * (C₁ * (C₁ * 32))))) * nrm u = 16 * M := by rw [hM]; ring
  rw [hC]
  refine ⟨fun K => LocalSpace.ofH1 (hH K), fun K => σ⁻¹ • q K,
    fun K : Ici (1 : ℝ) => ⟨hH K, ?_⟩, ?_, ?_⟩
  · filter_upwards [fn_ofH1 (hH K)] with x hx hxS
    rw [hx, indicator_of_mem hxS]
  · have h1 := hW.map (ContinuousLinearMap.fst ℝ _ _) (q := 1)
      (ContinuousLinearMap.norm_fst_le _ _ _)
    rw [one_mul] at h1
    exact h1
  · obtain ⟨a, b, ha, hb, hF⟩ := hW
    have nl : ∀ g : Lp Plane 2 (volume.restrict (openSquare (0 : Plane) 3)), l2 3 g = ‖g‖ :=
      fun g => (Lp.norm_def g).symm
    refine ⟨a.2, b.2, Lp.memLp _, Lp.memLp _, ?_, ?_, fun K => ?_⟩
    · rw [nl]; exact (norm_snd_le a).trans ha
    · rw [nl]; exact (norm_snd_le b).trans hb
    · have h1 := (norm_snd_le (el (hH K) - a - th K • b)).trans (hF K)
      refine le_trans (le_of_eq ?_) h1
      rw [← nl, l2, l2]
      congr 1
      refine eLpNorm_congr_ae ?_
      change _ =ᵐ[_] ⇑((hH K).gradMemLp.toLp _ - a.2 - th K • b.2)
      filter_upwards [Lp.coeFn_sub ((hH K).gradMemLp.toLp _ - a.2) (th K • b.2),
        Lp.coeFn_sub ((hH K).gradMemLp.toLp _) a.2, Lp.coeFn_smul (th K) b.2,
        (hH K).gradMemLp.coeFn_toLp] with x y1 y2 y3 y4
      rw [y1, Pi.sub_apply, y2, Pi.sub_apply, y3, y4]
      rfl

end PlanarDrift.FreeTaylor
