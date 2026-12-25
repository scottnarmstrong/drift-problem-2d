module

public import PlanarDrift.Proofs.Good.Dirichlet.Fields

/-! Target `Good.DirichletEnergy` (`u.s8.whitney.energy`, Step 2 of Lemma 8.5, §8.2): the
energy of the solution is bounded by the data. The equation is tested with `w = u - h`; all pairings
are sums over the Whitney squares, and the norm of `w` comes from the dual problem. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace WDir

variable {U : Set Plane}

/-- `∫ (ρ-1) f v = -r² ∫ 𝐞 · ∇(f v)` for `v ∈ H¹₀(U)`, in Lemma 8.2, §8.1. -/
lemma density_identity (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) {r K : ℝ} (hK : 0 ≤ K)
    {β e : Plane → Plane} {ρ k : Plane → ℝ} (hg : IsLocalGauge U r β ρ k e)
    (he : holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal K) {f v : Plane → ℝ} {q p : Plane → Plane}
    (hf : IsH1 U f q) (hv : IsH10 U v p) :
    ∫ x in U, (ρ x - 1) * f x * v x =
      -(r ^ 2 * ((∫ x in U, ⟪p x, f x • e x⟫) + ∫ x in U, ⟪q x, v x • e x⟫)) := by
  obtain ⟨hem, heb, hmul⟩ := memLp_mul_residual hUo hU hK he
  have hfe := hmul f hf.memLp
  have hve := hmul v hv.memLp
  have hc := hg.isCoeff
  obtain ⟨m, hm, hbd⟩ := hc.bounds
  have hρf : MemLp (fun x => ρ x * f x) 2 (volume.restrict U) :=
    Norms.memLp_mul_of_bound (M := m) hc.aestronglyMeasurable_rho
      (hbd.mono fun x hx => abs_le.2 ⟨by linarith [inv_pos.2 hm], hx.2.1⟩) hf.memLp
  have hρf1 : MemLp (fun x => (ρ x - 1) * f x) 2 (volume.restrict U) :=
    (hρf.sub hf.memLp).ae_eq (.of_forall fun x => by simp [sub_mul])
  have heq : MemLp (fun x => ⟪e x, q x⟫) 2 (volume.restrict U) :=
    hf.gradMemLp.of_le_mul (c := K) (hem.inner hf.gradMemLp.aestronglyMeasurable)
      ((ae_restrict_iff' hUo.measurableSet).2 (.of_forall fun x hx =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (heb x hx) (norm_nonneg _))))
  have hloc : IsH1Loc U f q := fun z l h =>
    IsH1.mono (Norms.isOpen_openSquare _ _) (subset_closure.trans h) hf
  have hA : MemLp (fun x => r ^ 2 • (f x • e x)) 2 (volume.restrict U) := hfe.const_smul (r ^ 2)
  have hB : MemLp (fun x => r ^ 2 * ⟪e x, q x⟫ + (ρ x - 1) * f x) 2 (volume.restrict U) :=
    (heq.const_mul (r ^ 2)).add hρf1
  have h := DirichletAux.eq_of_isTest hA (g := 0) MemLp.zero hB (q := 0) MemLp.zero
    (fun φ hφ => by
      have h1 := TK.Density.proof U r β e ρ k hUo hg f q hloc φ hφ
      have hφ2 := hφ.memLp 2 (volume.restrict U)
      have i1 : Integrable (fun x => ρ x * f x * φ x) (volume.restrict U) :=
        hρf.integrable_mul hφ2
      have i2 : Integrable (fun x => f x * φ x) (volume.restrict U) := hf.memLp.integrable_mul hφ2
      have i3 : Integrable (fun x => ⟪e x, q x⟫ * φ x) (volume.restrict U) := heq.integrable_mul hφ2
      have i4 := DirichletAux.integrable_inner hfe (hφ.memLp_gradient 2 (volume.restrict U))
      simp only [real_inner_smul_left] at i4
      have i5 : Integrable (fun x => f x * φ x - r ^ 2 * (f x * ⟪e x, ∇ φ x⟫ + ⟪e x, q x⟫ * φ x))
          (volume.restrict U) := i2.sub ((i4.add i3).const_mul (r ^ 2))
      rw [← sub_eq_zero, ← integral_sub i1 i5] at h1
      simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero]
      rw [← h1]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [real_inner_smul_left]
      ring) hv
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at h
  have j1 := DirichletAux.integrable_inner hv.gradMemLp hfe
  have j2 := DirichletAux.integrable_inner hf.gradMemLp hve
  have j3 : Integrable (fun x => (ρ x - 1) * f x * v x) (volume.restrict U) :=
    hρf1.integrable_mul hv.memLp
  have e1 : ∫ x in U, (⟪r ^ 2 • f x • e x, p x⟫ + (r ^ 2 * ⟪e x, q x⟫ + (ρ x - 1) * f x) * v x) =
      r ^ 2 * ((∫ x in U, ⟪p x, f x • e x⟫) + ∫ x in U, ⟪q x, v x • e x⟫) +
        ∫ x in U, (ρ x - 1) * f x * v x := by
    have j4 : Integrable (fun x => r ^ 2 * (⟪p x, f x • e x⟫ + ⟪q x, v x • e x⟫))
        (volume.restrict U) := (j1.add j2).const_mul _
    rw [← integral_add j1 j2, ← integral_const_mul, ← integral_add j4 j3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (e x) (p x), real_inner_comm (e x) (q x)]
    ring
  rw [e1] at h
  linarith

/-- The residual in a gauged square of side one, with the factor `r²`. -/
lemma holderNorm_le_div {η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ} {e : Plane → Plane}
    {σ r δ : ℝ} (h : IsGaugedSquare η b ρ k e σ r δ 0 1) :
    holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal (δ / (1 + r ^ 2)) := by
  have h1 := h.residual
  simp only [div_one, mul_one] at h1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1

/-- The integral with `ρ - 1`. -/
lemma exists_density_bound (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
      (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 → ∀ (f v : Plane → ℝ)
      (q p : Plane → Plane) (α : Plane → ℝ≥0∞), IsH1 U f q → IsH10 U v p → NB U p α →
      ENNReal.ofReal |∫ x in U, (ρ x - 1) * f x * v x| ≤ ENNReal.ofReal (C * δ) *
        h1Norm U f q * (l2 U (fun x => ‖v x‖ₑ) + l2 U α) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pb_mul_h1 hL hU
  obtain ⟨C₂, hC₂, h2⟩ := exists_pairing
  refine ⟨C₂ * C₁ + 1, by positivity, fun η b ρ k e σ r δ hg f v q p α hf hv hα => ?_⟩
  have hδ := hg.delta_pos
  set κ := δ / (1 + r ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hrκ : r ^ 2 * κ ≤ δ := by
    rw [hκ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r]
  have he := holderNorm_le_div hg
  obtain ⟨hem, heb, hmul⟩ := memLp_mul_residual hL.isOpen hU hκ0 he
  rw [density_identity hL.isOpen hU hκ0 (hg.gauge.mono hL.isOpen hU) he hf hv, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg r), ENNReal.ofReal_mul (sq_nonneg r)]
  obtain ⟨β, hβ, hβ2⟩ := h1 e κ f q hκ0 he hf
  have t1 := (h2 U hL.isOpen hL.isBounded _ _ _ _ hα hβ).trans (mul_le_mul' le_rfl hβ2)
  have t2 : ENNReal.ofReal |∫ x in U, ⟪q x, v x • e x⟫| ≤
      l2 U (fun x => ‖q x‖ₑ) * (ENNReal.ofReal κ * l2 U (fun x => ‖v x‖ₑ)) := by
    refine (ofReal_abs_integral_inner_le hf.gradMemLp.aestronglyMeasurable
      (hmul v hv.memLp).aestronglyMeasurable).trans (mul_le_mul' le_rfl ?_)
    rw [← l2_const_mul ENNReal.ofReal_ne_top]
    refine l2_mono hL.isOpen.measurableSet fun x hx => ?_
    rw [enorm_smul, mul_comm, ← ofReal_norm (e x)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (heb x hx)) le_rfl
  rw [h1Norm, eLpNorm_eq_l2 hf.memLp.aestronglyMeasurable,
    eLpNorm_eq_l2 hf.gradMemLp.aestronglyMeasurable]
  set F := l2 U (fun x => ‖f x‖ₑ)
  set Q := l2 U (fun x => ‖q x‖ₑ)
  set N := l2 U (fun x => ‖v x‖ₑ)
  have t3 : ENNReal.ofReal |(∫ x in U, ⟪p x, f x • e x⟫) + ∫ x in U, ⟪q x, v x • e x⟫| ≤
      ENNReal.ofReal κ * (ENNReal.ofReal (C₂ * C₁ + 1) * (F + Q) * (N + l2 U α)) := by
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans
      ((add_le_add t1 t2).trans ?_))
    rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal κ * (ENNReal.ofReal C₂ * ENNReal.ofReal C₁ * (F + Q) * l2 U α +
          Q * N) := by ring
      _ ≤ ENNReal.ofReal κ * ((ENNReal.ofReal C₂ * ENNReal.ofReal C₁ + 1) * (F + Q) *
          (N + l2 U α)) := by
        refine mul_le_mul' le_rfl ?_
        calc _ ≤ (ENNReal.ofReal C₂ * ENNReal.ofReal C₁) * (F + Q) * (N + l2 U α) +
              (F + Q) * (N + l2 U α) :=
              add_le_add (mul_le_mul' le_rfl le_add_self) (mul_le_mul' le_add_self le_self_add)
          _ = _ := by ring
  refine (mul_le_mul' le_rfl t3).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hrκ) le_rfl).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := C₂ * C₁ + 1) (by positivity)]
  ring

/-- The integral with the residual. -/
lemma exists_residual_bound : ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 →
    ∀ (e : Plane → Plane) (δ : ℝ), 0 ≤ δ → holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal δ →
    ∀ (v : Plane → ℝ) (P p : Plane → Plane) (α α' : Plane → ℝ≥0∞), NB U P α → IsH1 U v p →
      NB U p α' → ENNReal.ofReal |∫ x in U, ⟪e x, P x⟫ * v x| ≤ ENNReal.ofReal (C * δ) *
        l2 U α * (l2 U (fun x => wt U x * ‖v x‖ₑ) + l2 U α') := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pb_mul_nb
  obtain ⟨C₂, hC₂, h2⟩ := exists_pairing
  refine ⟨C₂ * C₁, by positivity, fun U hUo hU e δ hδ he v P p α α' hα hv hα' => ?_⟩
  obtain ⟨β, hβ, hβ2⟩ := h1 U hUo hU e δ v p α' hδ he hv hα'
  have e1 : ∫ x in U, ⟪e x, P x⟫ * v x = ∫ x in U, ⟪P x, v x • e x⟫ :=
    integral_congr_ae (.of_forall fun x => by
      simp only [real_inner_smul_right, real_inner_comm (e x) (P x)]; ring)
  rw [e1]
  refine (h2 U hUo (isBounded_of_sub hU) _ _ _ _ hα hβ).trans
    ((mul_le_mul' le_rfl hβ2).trans (le_of_eq ?_))
  rw [mul_assoc C₂, ENNReal.ofReal_mul hC₂.le]
  ring

/-- A function in `H¹₀(U)` from the local norms of its gradient, by the dual problem. -/
lemma exists_weight_nb (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (w : Plane → ℝ) (p : Plane → Plane) (α : Plane → ℝ≥0∞), IsH10 U w p → NB U p α →
      l2 U (fun x => wt U x * ‖w x‖ₑ) ≤ ENNReal.ofReal C * l2 U α := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pb_dual hL hU
  obtain ⟨C₂, hC₂, h2⟩ := exists_pairing
  obtain ⟨C₃, hC₃, h3⟩ := exists_weight_h10 hL hU
  refine ⟨C₂ * C₁, by positivity, fun w p α hw hα => ?_⟩
  obtain ⟨ψ, r, β, -, he, hs, -, hβ, hβ2⟩ := h1 w p hw
  have hfin : l2 U (fun x => wt U x * ‖w x‖ₑ) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (l2_enorm_ne_top hw.gradMemLp)) (h3 w p hw)
  set F := l2 U (fun x => wt U x * ‖w x‖ₑ)
  have h4 : F * F ≤ (ENNReal.ofReal (C₂ * C₁) * l2 U α) * F := by
    rw [← sq, ← hs, ← he w p hw]
    simp only [real_inner_comm (p _) (r _)]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      ((h2 U hL.isOpen hL.isBounded _ _ _ _ hα hβ).trans ((mul_le_mul' le_rfl hβ2).trans
        (le_of_eq ?_)))
    rw [ENNReal.ofReal_mul hC₂.le]
    ring
  rcases eq_or_ne F 0 with h0 | h0
  · rw [h0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_left h0 hfin).1 h4

/-- The absorption of the energy. -/
lemma energy_absorb {K δ Z D : ℝ} (hK : 1 ≤ K) (hδ : K * δ ≤ 1 / 8) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (h : Z ^ 2 ≤ K * ((Z + D) * D) + K * δ * (Z + D) ^ 2) : Z ≤ 4 * K * D := by
  by_contra! hlt
  have h1 : K * δ * (Z + D) ^ 2 ≤ 1 / 8 * (Z + D) ^ 2 := by gcongr
  have h2 : D ≤ Z / 4 := by nlinarith
  have h3 : (Z + D) * (4 * K * D) ≤ (Z + D) * Z := by gcongr
  have hZ0 : 0 < Z := lt_of_le_of_lt (by positivity) hlt
  nlinarith

end WDir

open WDir

/-- The energy of the solution is bounded by the data. -/
theorem Good.DirichletEnergy.proof_of (hW : Good.WhitneyLocal.Stmt) :
    Good.DirichletEnergy.Stmt := by
  intro U hL hU
  obtain ⟨δ₀, C₀, hδ₀, hC₀, h0⟩ := exists_nb_sol hW
  obtain ⟨C₁, hC₁, h1⟩ := exists_weight_nb hL hU
  obtain ⟨C₂, hC₂, h2⟩ := exists_pb_h2 hL hU
  obtain ⟨C₃, hC₃, h3⟩ := exists_density_bound hL hU
  obtain ⟨C₄, hC₄, h4⟩ := exists_residual_bound
  obtain ⟨C₅, hC₅, h5⟩ := exists_pairing
  -- the constants of the bounds of `α`, `α'` and `w`
  set A := 2 * (C₀ + 1) with hA
  set K := C₅ * C₀ * C₂ + C₁ * A + C₃ * (C₁ * A + A) + C₄ * C₀ * (C₁ * A + A) + 1 with hK
  have hA0 : 0 < A := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; exact le_add_of_nonneg_left (by positivity)
  have hK0 : 0 < K := by linarith
  refine ⟨min (min δ₀ 1) (1 / (8 * K)), 4 * K, by positivity, by positivity,
    fun η b ρ k e σ r δ hg hδ f h u p ph pu pw H hf hh hu hw hsol => ?_⟩
  have hδp := hg.delta_pos
  have hδ1 : δ ≤ δ₀ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδK : K * δ ≤ 1 / 8 := by
    have := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hUo := hL.isOpen
  have hc := hg.gauge.isCoeff.mono hU
  obtain ⟨α, hα1, hα2, -, hα4⟩ := h0 U hUo hU η b ρ k e σ r δ hg hδ1 u f pu p hu hf hsol
  -- the gradient of `u - h`
  have hpw : (fun x => pu x - ph x) =ᵐ[volume.restrict U] pw :=
    Bg.WeakGradUnique.proof U hUo _ _ _ (hu.sub hh.isH1) hw.toIsH1
  have hα' := (hα1.sub (NB.of_memLp hU hh.isH1.gradMemLp)).congr_ae hpw
  set D' := h1Norm U f p + h2Norm U h ph H with hD'
  have hDf : D' ≠ ∞ := by
    simp only [hD', h2Norm, h1Norm, Fin.sum_univ_two]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hf.memLp.eLpNorm_ne_top,
      hf.gradMemLp.eLpNorm_ne_top⟩, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨hh.isH1.memLp.eLpNorm_ne_top, hh.isH1.gradMemLp.eLpNorm_ne_top⟩, ENNReal.add_ne_top.2
          ⟨(hh.grad 0).gradMemLp.eLpNorm_ne_top, (hh.grad 1).gradMemLp.eLpNorm_ne_top⟩⟩⟩
  set D := D'.toReal with hD
  have hDD : D' = ENNReal.ofReal D := (ENNReal.ofReal_toReal hDf).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  set Z := energyNorm U ρ pu
  have hZ0 : 0 ≤ Z := Norms.energyNorm_nonneg _ _ _
  set X := Z + D with hX
  have hX0 : 0 ≤ X := by positivity
  have hXe : ENNReal.ofReal X = ENNReal.ofReal Z + D' := by rw [hDD, hX, ENNReal.ofReal_add hZ0 hD0]
  have b0 : l2 U α ≤ ENNReal.ofReal (C₀ * X) := by
    rw [ENNReal.ofReal_mul hC₀.le, hXe]
    exact hα4.trans (mul_le_mul' le_rfl (add_le_add le_rfl le_self_add))
  have bph : l2 U (fun x => ‖ph x‖ₑ) ≤ D' := by
    rw [← eLpNorm_eq_l2 hh.isH1.gradMemLp.aestronglyMeasurable]
    exact (le_add_self.trans le_self_add).trans le_add_self
  have b1 : l2 U (fun x => 2 * (α x + ‖ph x‖ₑ)) ≤ ENNReal.ofReal (A * X) := by
    rw [l2_const_mul (by simp)]
    refine (mul_le_mul' le_rfl ((l2_add_le hα1.aem
      hh.isH1.gradMemLp.aestronglyMeasurable.enorm).trans
        (add_le_add b0 (bph.trans (hDD.le.trans (ENNReal.ofReal_le_ofReal
          (show D ≤ X from le_add_of_nonneg_left hZ0))))))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) hX0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hA]; ring
  have b2 : l2 U (fun x => wt U x * ‖(fun x => u x - h x) x‖ₑ) ≤ ENNReal.ofReal (C₁ * (A * X)) := by
    rw [ENNReal.ofReal_mul hC₁.le]
    exact (h1 _ _ _ hw hα').trans (mul_le_mul' le_rfl b1)
  have b3 : l2 U (fun x => ‖(fun x => u x - h x) x‖ₑ) ≤ ENNReal.ofReal (C₁ * (A * X)) :=
    (l2_mono hUo.measurableSet fun x hx => le_mul_of_one_le_left' (one_le_wt hUo hU hx)).trans b2
  have b4 : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t + ENNReal.ofReal (A * X) =
      ENNReal.ofReal (t + A * X) := fun ht => (ENNReal.ofReal_add ht (by positivity)).symm
  have bf : h1Norm U f p ≤ ENNReal.ofReal D := by rw [← hDD]; exact le_self_add
  -- the four terms
  have t1 : |∫ x in U, ⟪flux ρ k pu x, ph x⟫| ≤ C₅ * (C₀ * X) * (C₂ * D) := by
    obtain ⟨β, hβ, hβ2⟩ := h2 h ph H hh
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((h5 U hUo hL.isBounded _ _ _ _ hα2 hβ).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₅.le, ENNReal.ofReal_mul hC₂.le,
      ← hDD]
    exact mul_le_mul' (mul_le_mul' le_rfl b0) (hβ2.trans (mul_le_mul' le_rfl le_add_self))
  have t2 : |∫ x in U, f x * (u x - h x)| ≤ D * (C₁ * (A * X)) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ofReal_abs_integral_mul_le hf.memLp.aestronglyMeasurable
        hw.memLp.aestronglyMeasurable).trans ?_)
    rw [ENNReal.ofReal_mul hD0]
    refine mul_le_mul' (le_trans ?_ bf) b3
    rw [← eLpNorm_eq_l2 hf.memLp.aestronglyMeasurable]
    exact le_self_add
  have t3 : |∫ x in U, (ρ x - 1) * f x * (u x - h x)| ≤
      C₃ * δ * D * (C₁ * (A * X) + A * X) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((h3 η b ρ k e σ r δ hg f _ p pw _ hf hw hα').trans ?_)
    rw [ENNReal.ofReal_mul (p := C₃ * δ * D) (by positivity),
      ENNReal.ofReal_mul (p := C₃ * δ) (by positivity), ← b4 (by positivity)]
    exact mul_le_mul' (mul_le_mul' le_rfl bf) (add_le_add b3 b1)
  have t4 : |∫ x in U, ⟪e x, pu x⟫ * (u x - h x)| ≤
      C₄ * δ * (C₀ * X) * (C₁ * (A * X) + A * X) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((h4 U hUo hU e δ hδp.le (holderNorm_le hg) _ pu pw _ _ hα1 hw.toIsH1 hα').trans ?_)
    rw [ENNReal.ofReal_mul (p := C₄ * δ * (C₀ * X)) (by positivity),
      ENNReal.ofReal_mul (p := C₄ * δ) (by positivity), ← b4 (by positivity)]
    exact mul_le_mul' (mul_le_mul' le_rfl b0) (add_le_add b2 b1)
  -- the equation, tested with `u - h`
  have hid : Z ^ 2 = (∫ x in U, ⟪flux ρ k pu x, ph x⟫) + (∫ x in U, f x * (u x - h x)) +
      (∫ x in U, (ρ x - 1) * f x * (u x - h x)) - ∫ x in U, ⟪e x, pu x⟫ * (u x - h x) := by
    obtain ⟨hem, heb, -⟩ := memLp_mul_residual hUo hU hδp.le (holderNorm_le hg)
    obtain ⟨m, hm, hbd⟩ := hc.bounds
    have hρf : MemLp (fun x => ρ x * f x) 2 (volume.restrict U) :=
      Norms.memLp_mul_of_bound (M := m) hc.aestronglyMeasurable_rho
        (hbd.mono fun x hx => abs_le.2 ⟨by linarith [inv_pos.2 hm], hx.2.1⟩) hf.memLp
    have hρf1 : MemLp (fun x => (ρ x - 1) * f x) 2 (volume.restrict U) :=
      (hρf.sub hf.memLp).ae_eq (.of_forall fun x => by simp [sub_mul])
    have hep : MemLp (fun x => ⟪e x, pu x⟫) 2 (volume.restrict U) :=
      hu.gradMemLp.of_le_mul (c := δ) (hem.inner hu.gradMemLp.aestronglyMeasurable)
        ((ae_restrict_iff' hUo.measurableSet).2 (.of_forall fun x hx =>
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (heb x hx) (norm_nonneg _))))
    have hfl := hc.memLp_flux hu.gradMemLp
    have s1 := Bg.WeakSolH10.proof U ρ k 0 pu _ hUo hc MemLp.zero (hρf.sub hep) hu.gradMemLp hsol
      _ pw hw
    have s2 : ∫ x in U, ⟪flux ρ k pu x, pw x⟫ =
        Z ^ 2 - ∫ x in U, ⟪flux ρ k pu x, ph x⟫ := by
      rw [Norms.energyNorm_sq hc pu, ← integral_sub (DirichletAux.integrable_inner hfl hu.gradMemLp)
        (DirichletAux.integrable_inner hfl hh.isH1.gradMemLp)]
      refine integral_congr_ae (hpw.mono fun x hx => ?_)
      simp only [← hx, inner_sub_right]
    have i1 : Integrable (fun x => f x * (u x - h x)) (volume.restrict U) :=
      hf.memLp.integrable_mul hw.memLp
    have i2 : Integrable (fun x => (ρ x - 1) * f x * (u x - h x)) (volume.restrict U) :=
      hρf1.integrable_mul hw.memLp
    have i3 : Integrable (fun x => ⟪e x, pu x⟫ * (u x - h x)) (volume.restrict U) :=
      hep.integrable_mul hw.memLp
    have s3 : (∫ x in U, f x * (u x - h x)) + (∫ x in U, (ρ x - 1) * f x * (u x - h x)) -
        (∫ x in U, ⟪e x, pu x⟫ * (u x - h x)) = ∫ x in U, ⟪flux ρ k pu x, pw x⟫ := by
      have i4 : Integrable (fun x => f x * (u x - h x) + (ρ x - 1) * f x * (u x - h x))
          (volume.restrict U) := i1.add i2
      rw [s1, ← integral_add i1 i2, ← integral_sub i4 i3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Pi.sub_apply, Pi.zero_apply, inner_zero_left, sub_zero]
      ring
    linarith
  have hDX : D ≤ X := le_add_of_nonneg_left hZ0
  have hfin : Z ^ 2 ≤ K * (X * D) + K * δ * X ^ 2 := by
    have q1 : Z ^ 2 ≤ C₅ * (C₀ * X) * (C₂ * D) + D * (C₁ * (A * X)) +
        C₃ * δ * D * (C₁ * (A * X) + A * X) + C₄ * δ * (C₀ * X) * (C₁ * (A * X) + A * X) := by
      rw [hid]
      linarith [(abs_le.1 t1).2, (abs_le.1 t2).2, (abs_le.1 t3).2, (abs_le.1 t4).1]
    have q2 : C₃ * δ * D * (C₁ * (A * X) + A * X) ≤ C₃ * (C₁ * A + A) * (δ * X ^ 2) := by
      calc _ = C₃ * (C₁ * A + A) * δ * X * D := by ring
        _ ≤ C₃ * (C₁ * A + A) * δ * X * X := by gcongr
        _ = _ := by ring
    have q3 : C₄ * δ * (C₀ * X) * (C₁ * (A * X) + A * X) =
        C₄ * C₀ * (C₁ * A + A) * (δ * X ^ 2) := by ring
    have p1 : (C₅ * C₀ * C₂ + C₁ * A) * (X * D) ≤ K * (X * D) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hK, add_assoc, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have p2 : (C₃ * (C₁ * A + A) + C₄ * C₀ * (C₁ * A + A)) * (δ * X ^ 2) ≤ K * (δ * X ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ C₅ * C₀ * C₂ + C₁ * A := by positivity
      rw [hK]; linarith
    calc Z ^ 2 ≤ (C₅ * C₀ * C₂ + C₁ * A) * (X * D) +
          (C₃ * (C₁ * A + A) + C₄ * C₀ * (C₁ * A + A)) * (δ * X ^ 2) := by linarith
      _ ≤ _ := by linarith
  rw [hDD, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (energy_absorb hK1 hδK hZ0 hD0 hfin)

/-- `u.s8.whitney.energy`, §8.2. -/
theorem Good.DirichletEnergy.proof : Good.DirichletEnergy.Stmt :=
  Good.DirichletEnergy.proof_of Good.WhitneyLocal.proof

end PlanarDrift
