module

public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Statements.Elliptic.Norms

/-! Proposition 6.4 from its inner statements: §6.3 (reduction to a right side `∇·g`)
and §§6.3–6.4 (functions with zero boundary values). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open Norms

/-- Proposition 6.4 (i) from `TK.NormsSource`, `TK.DualField` and `TK.NormsGradient`. -/
theorem TK.Dual.proof_of (h1 : TK.NormsSource.Stmt) (h2 : TK.DualField.Stmt)
    (h3 : TK.NormsGradient.Stmt) : TK.Dual.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := h1 (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := h2
  obtain ⟨C₃, hC₃, h3⟩ := h3 (1 / 10) (by norm_num) (by norm_num)
  refine ⟨(C₃ + 4) * (C₂ * (1 + C₁)), by positivity, ?_⟩
  intro z l σ E Y ρ k hl hc hσ hE hY hex v p hv hdiv
  have hp := hv.gradMemLp
  have hF := hc.memLp_flux hp
  obtain ⟨g, hg, hgn, hgeq⟩ := h1 z l Y hl hY (flux ρ k p) (fun _ => 0) hF MemLp.zero
    (by simpa [divNorm] using hdiv)
  have hweak : IsWeakSol (openSquare z l) ρ k (fun x => (-1 : ℝ) • g x) 0 p := fun φ hφ => by
    have := hgeq φ (∇ φ) hφ.isH10
    simp only [zero_mul, add_zero] at this
    rw [this]
    simp
  have hsemi : ENNReal.ofReal l * fracSemi (1 / 10) z l (fun x => (-1 : ℝ) • g x) ≤
      ENNReal.ofReal (C₁ * Y) := by
    refine (mul_le_mul_right (fracSemi_le_posNorm _ _) _).trans ?_
    rw [posNorm_const_smul]
    simpa using hgn
  obtain ⟨a1, a2⟩ := h2 z l σ E ρ k hl hc hσ hE hex v p _ (C₁ * Y) hv (by positivity)
    (hg.const_smul (-1 : ℝ)) hweak hsemi
  set Z := energyNorm (openSquare z l) ρ p
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  set D := C₂ * (1 + C₁)
  have hD : 0 < D := by positivity
  have hCD : C₂ ≤ D := by simp only [D]; nlinarith
  have hCD' : C₂ * C₁ ≤ D := by simp only [D]; nlinarith
  have b1 : C₂ * E * (Z + (1 + E) * (C₁ * Y)) ≤ D * (E * (Z + (1 + E) * Y)) := by
    have e1 := mul_le_mul_of_nonneg_right hCD (mul_nonneg hE hZ)
    have e2 := mul_le_mul_of_nonneg_right hCD' (show 0 ≤ E * ((1 + E) * Y) by positivity)
    nlinarith
  have b2 : C₂ * (1 + E) * (Z + E * (C₁ * Y)) ≤ D * ((1 + E) * (Z + E * Y)) := by
    have e1 := mul_le_mul_of_nonneg_right hCD (show 0 ≤ (1 + E) * Z by positivity)
    have e2 := mul_le_mul_of_nonneg_right hCD' (show 0 ≤ (1 + E) * (E * Y) by positivity)
    nlinarith
  have a1' := a1.trans (ENNReal.ofReal_le_ofReal b1)
  have a2' := a2.trans (ENNReal.ofReal_le_ofReal b2)
  set A := E * (Z + (1 + E) * Y)
  set B := (1 + E) * (Z + E * Y)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : A ≤ B := by simp only [A, B]; nlinarith
  refine ⟨a1'.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have : D * A ≤ (C₃ + 4) * (D * A) := le_mul_of_one_le_left (by positivity) (by linarith)
    calc D * A ≤ (C₃ + 4) * (D * A) := this
      _ = (C₃ + 4) * D * E * (Z + (1 + E) * Y) := by simp only [A]; ring
  have c1 : avgNorm 2 z l (fun x => v x - ⨍ y in openSquare z l, v y) ≤
      ENNReal.ofReal (C₃ * (D * B)) := by
    refine (h3 z l hl v p hv).2.1.trans ?_
    rw [ENNReal.ofReal_mul hC₃.le, mul_assoc, ENNReal.ofReal_mul hC₃.le]
    exact mul_le_mul_right a2' _
  have c2 : ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p) ≤
      ENNReal.ofReal (D * A + 2 * (D * B)) := by
    have e : flux ρ k p = fun x => (flux ρ k p x - σ • p x) + σ • p x := by
      funext x; simp
    have hs := negNorm_add_le (z := z) (l := l) (1 / 10) (hF.sub (hp.const_smul σ))
      (hp.const_smul σ)
    rw [e]
    refine (mul_le_mul_right hs _).trans ?_
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add a1' ?_
    refine (mul_le_mul_right (negNorm_const_smul_le hl _ σ p) _).trans ?_
    rw [mul_left_comm, ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul' ?_ a2'
    rw [Real.enorm_eq_ofReal (by linarith [hσ.1])]
    exact ENNReal.ofReal_le_ofReal hσ.2
  calc _ ≤ (ENNReal.ofReal (C₃ * (D * B)) + ENNReal.ofReal (D * B)) +
        ENNReal.ofReal (D * A + 2 * (D * B)) := add_le_add (add_le_add c1 a2') c2
    _ = ENNReal.ofReal (C₃ * (D * B) + D * B + (D * A + 2 * (D * B))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : D * A ≤ D * B := mul_le_mul_of_nonneg_left hAB hD.le
        calc _ ≤ (C₃ + 4) * (D * B) := by linarith
          _ = (C₃ + 4) * D * (1 + E) * (Z + E * Y) := by simp only [B]; ring

/-- Proposition 6.4 (ii) from the first part and `TK.NormsGradient`: test the equation with `v`. -/
theorem TK.DualZero.proof_of (h1 : TK.Dual.Stmt) (h3 : TK.NormsGradient.Stmt) :
    TK.DualZero.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := h1
  obtain ⟨C₃, hC₃, h3⟩ := h3 (1 / 10) (by norm_num) (by norm_num)
  set K := (C₃ + 1) * C₁
  have hK : 0 < K := by positivity
  refine ⟨K + 1 + K * (K + 2), by positivity, ?_⟩
  intro z l σ E Y ρ k hl hc hσ hE hY hex v p hv hdiv
  have hp := hv.gradMemLp
  set Z := energyNorm (openSquare z l) ρ p
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  have hB : 0 ≤ (1 + E) * (Z + E * Y) := by positivity
  have a2 : ENNReal.ofReal l * negNorm (1 / 10) z l p ≤
      ENNReal.ofReal (C₁ * ((1 + E) * (Z + E * Y))) := by
    have := (h1 z l σ E Y ρ k hl hc hσ hE hY hex v p hv.toIsH1 hdiv).2
    refine (le_trans ?_ this).trans (le_of_eq (by simp only [Z]; ring_nf))
    exact le_add_right (le_add_left le_rfl)
  have hX : funNorm (1 / 10) z l v p ≤ ENNReal.ofReal (K * ((1 + E) * (Z + E * Y))) := by
    have c1 : avgNorm 2 z l v ≤ ENNReal.ofReal (C₃ * (C₁ * ((1 + E) * (Z + E * Y)))) := by
      refine ((h3 z l hl v p hv.toIsH1).2.2 hv).trans ?_
      rw [ENNReal.ofReal_mul hC₃.le, mul_assoc, ENNReal.ofReal_mul hC₃.le]
      exact mul_le_mul_right a2 _
    refine (add_le_add c1 a2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [K]; ring
  have hXr : (funNorm (1 / 10) z l v p).toReal ≤ K * ((1 + E) * (Z + E * Y)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hX
  have hsq : Z ^ 2 ≤ Y * (K * ((1 + E) * (Z + E * Y))) := by
    rw [energyNorm_sq hc p]
    exact (le_of_divNorm_le hl hY hdiv hv).trans (mul_le_mul_of_nonneg_left hXr hY)
  have hEa : E * Y ≤ (1 + E) * Y := by nlinarith
  have ha : 0 ≤ (1 + E) * Y := by positivity
  have hZa : Z ≤ (K + 1) * ((1 + E) * Y) := by
    set a := (1 + E) * Y
    have e1 : Z ^ 2 ≤ K * a * Z + K * a ^ 2 := by
      have : K * a * (E * Y) ≤ K * a * a := mul_le_mul_of_nonneg_left hEa (by positivity)
      calc Z ^ 2 ≤ Y * (K * ((1 + E) * (Z + E * Y))) := hsq
        _ = K * a * Z + K * a * (E * Y) := by simp only [a]; ring
        _ ≤ _ := by nlinarith
    have e2 : (Z - K / 2 * a) ^ 2 ≤ ((K / 2 + 1) * a) ^ 2 := by nlinarith [sq_nonneg a]
    linarith [(abs_le_of_sq_le_sq' e2 (by positivity)).2]
  constructor
  · calc Z ≤ (K + 1) * ((1 + E) * Y) := hZa
      _ ≤ (K + 1 + K * (K + 2)) * ((1 + E) * Y) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha
      _ = _ := by ring
  · refine hX.trans (ENNReal.ofReal_le_ofReal ?_)
    calc K * ((1 + E) * (Z + E * Y)) ≤ K * ((1 + E) * ((K + 1) * ((1 + E) * Y) + (1 + E) * Y)) := by
          gcongr
      _ = K * (K + 2) * ((1 + E) ^ 2 * Y) := by ring
      _ ≤ (K + 1 + K * (K + 2)) * ((1 + E) ^ 2 * Y) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = _ := by ring

end PlanarDrift
