module

public import PlanarDrift.Proofs.Flow.FreeTaylor.Resolvent

/-! The periodic function of `ω p_i`, where `p` is the gradient of the periodic function of `u` and
`ω` is the window (§7.3, §7.6): here the source depends on the length too, and the
expansions in `θ = K⁻²` are composed. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeTaylor

open FlowSpace FlowBonds FreeSum

theorem th_mem' (K : Ici (1 : ℝ)) : th K ∈ Icc (0 : ℝ) 1 := ⟨(th_mem K).1.le, (th_mem K).2⟩

private theorem pot_const_mul (σ c : ℝ) (f : Plane → ℝ) (K : ℝ) (x : Plane) :
    pot σ (fun y => c * f y) K x = c * pot σ f K x := by
  rw [pot, pot, funext (conv_const_mul (gk σ K) c f), per_const_mul, integral_const_mul]
  ring

/-- The expansions of the periodic functions of `u` and of `ω p_i`. -/
theorem exists_second_taylor {ω : Plane → ℝ} (hω : IsWindow ω) {b : ℝ} (hb : ∀ x, ‖ω x‖ ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (u : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → IsLocalFun u →
      ∃ (X : Ici (1 : ℝ) → LocalSpace 3) (Y : Fin 2 → Ici (1 : ℝ) → LocalSpace 3)
        (p : Ici (1 : ℝ) → Plane → Plane),
        (∀ K : Ici (1 : ℝ), IsH1 (openSquare 0 3) (pot σ u K) (p K) ∧
          (∀ᵐ x, x ∈ openSquare 0 3 → (X K).fn x = pot σ u K x) ∧
          ∀ i, ∀ᵐ x, x ∈ openSquare 0 3 →
            (Y i K).fn x = pot σ (fun x => ω x * p K x i) K x) ∧
        IsTaylor th (C * nrm u) X ∧ ∀ i, IsTaylor th (C * nrm u) (Y i) := by
  obtain ⟨C, hC, H⟩ := exists_pot_taylor
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  refine ⟨C + 6 * (C * (b * C)), by positivity, fun σ u hσ hu => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have n0 := nrm_nonneg u
  obtain ⟨X, p, hX, hXt, q₀, q₁, m0, m1, l0, l1, lr⟩ := H σ u hσ hu
  set m := b * (C * nrm u) with hm
  have hm0 : 0 ≤ m := by positivity
  have mr : ∀ K : Ici (1 : ℝ), MemLp (fun x => p K x - q₀ x - th K • q₁ x) 2
      (volume.restrict (openSquare 0 3)) := fun K =>
    ((hX K).1.gradMemLp.sub m0).sub (m1.const_smul (th K))
  have key : ∀ i : Fin 2, ∃ Y : Ici (1 : ℝ) → LocalSpace 3, (∀ K : Ici (1 : ℝ),
      ∀ᵐ x, x ∈ openSquare 0 3 → (Y K).fn x = pot σ (fun x => ω x * p K x i) K x) ∧
      IsTaylor th (C * m + 2 * (C * m) + 3 * (C * m)) Y := fun i => by
    obtain ⟨w0, n1⟩ := window_mul hω hb m0 i
    obtain ⟨w1, n2⟩ := window_mul hω hb m1 i
    have wr := fun K => window_mul hω hb (mr K) i
    obtain ⟨Y₀, _, hY₀, hY₀t, -⟩ := H σ _ hσ w0
    obtain ⟨Y₁, _, hY₁, hY₁t, -⟩ := H σ _ hσ w1
    choose Z z hZ hZt using fun K => H σ _ hσ (wr K).1
    refine ⟨fun K => Y₀ K + th K • Y₁ K + Z K K, fun K => ?_, ?_⟩
    · have hK : (0 : ℝ) < K := zero_lt_one.trans_le K.2
      have i1 := w0.integrable
      have i2 := w1.integrable.const_mul (th K)
      have i12 : Integrable fun x => ω x * q₀ x i + th K * (ω x * q₁ x i) := i1.add i2
      have i3 := (wr K).1.integrable
      have e : (fun x => ω x * p K x i) = fun x => (ω x * q₀ x i + th K * (ω x * q₁ x i)) +
          ω x * (p K x - q₀ x - th K • q₁ x) i := by
        funext x
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [e]
      filter_upwards [(hY₀ K).2, (hY₁ K).2, (hZ K K).2, pot_add_ae hσ0 hK i12 i3,
        pot_add_ae hσ0 hK i1 i2, fn_add (Y₀ K + th K • Y₁ K) (Z K K),
        fn_add (Y₀ K) (th K • Y₁ K), fn_smul (th K) (Y₁ K)] with x a1 a2 a3 a4 a5 a6 a7 a8 hx
      refine Eq.trans ?_ a4.symm
      rw [a5, pot_const_mul, a6, a7, a8, a1 hx, a2 hx, a3 hx]
    · have t0 := hY₀t.mono (M' := C * m)
        (mul_le_mul_of_nonneg_left (n1.trans (mul_le_mul_of_nonneg_left l0 b0)) hC)
      have t1 := (hY₁t.mono (M' := C * m)
        (mul_le_mul_of_nonneg_left (n2.trans (mul_le_mul_of_nonneg_left l1 b0)) hC)).theta_smul
        th_mem'
      refine (t0.add t1).add (.of_error (by positivity) fun K => ?_)
      refine ((hZt K).1.norm_le th_mem' K).trans ?_
      calc _ ≤ 3 * (C * (b * (C * nrm u * th K ^ 2))) := by
            gcongr; exact (wr K).2.trans (by gcongr; exact lr K)
        _ = _ := by rw [hm]; ring
  choose Y hY hYt using key
  refine ⟨X, Y, p, fun K => ⟨(hX K).1, (hX K).2, fun i => hY i K⟩, hXt.mono ?_,
    fun i => (hYt i).mono ?_⟩
  · gcongr
    linarith [show 0 ≤ C * (b * C) by positivity]
  · rw [hm]
    nlinarith [mul_nonneg hC n0]

end PlanarDrift.FreeTaylor
