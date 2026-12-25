module

public import PlanarDrift.Statements.Bg.Elementary
public import PlanarDrift.Proofs.Bg.Elementary.ChainingDyadic
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Proof of `Bg.Chaining.Stmt` (node `b.chaining`, §5.1 of the paper): the chaining bound on
the unit cube, carried to a closed square by the affine map of the cube onto it. -/

public section

open Set

namespace PlanarDrift

namespace Elementary

/-- The affine map of the unit cube onto the closed square with centre `z` and side `l`. -/
private noncomputable def squareMap (z : Plane) (l : ℝ) (u : Fin 2 → ℝ) : Plane :=
  WithLp.toLp 2 fun i => z i - l / 2 + l * u i

private theorem squareMap_continuous (z : Plane) (l : ℝ) : Continuous (squareMap z l) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
    (continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i)))

private theorem squareMap_mapsTo (z : Plane) {l : ℝ} (hl : 0 < l) :
    MapsTo (squareMap z l) (Chaining.Cube 2) (closure (openSquare z l)) := by
  intro u hu
  have hcube : u ∈ closure (Set.pi univ fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
    rw [closure_pi_set]
    intro i _
    rw [closure_Ioo zero_ne_one]
    exact ⟨hu.1 i, hu.2 i⟩
  refine map_mem_closure (squareMap_continuous z l) hcube fun v hv i => ?_
  obtain ⟨h0, h1⟩ := hv i (mem_univ i)
  have h2 : 0 < l * v i := mul_pos hl h0
  have h3 : l * v i < l * 1 := mul_lt_mul_of_pos_left h1 hl
  change |z i - l / 2 + l * v i - z i| < l / 2
  rw [abs_lt]
  constructor <;> linarith

/-- The preimage in the unit cube of a point of the closed square. -/
private theorem exists_squareMap_eq {z x : Plane} {l : ℝ} (hl : 0 < l)
    (hx : x ∈ closure (openSquare z l)) :
    ∃ u ∈ Chaining.Cube 2, squareMap z l u = x ∧ ∀ i, u i = (x i - z i + l / 2) / l := by
  refine ⟨fun i => (x i - z i + l / 2) / l, ?_, ?_, fun _ => rfl⟩
  · have h := fun i => abs_le.1 (Basic.abs_le_of_mem_closure hx i)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact div_nonneg (by linarith [(h i).1]) hl.le
    · exact (div_le_one hl).2 (by linarith [(h i).2])
  · ext i
    change z i - l / 2 + l * ((x i - z i + l / 2) / l) = x i
    rw [mul_div_cancel₀ _ hl.ne']
    ring

end Elementary

open Elementary Elementary.Chaining

theorem Bg.Chaining.proof : Bg.Chaining.Stmt := by
  intro b hb
  set σ := (2 : ℝ)⁻¹ ^ b with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg (by norm_num) _
  have hσ1 : σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have h1σ : 0 < 1 - σ := by linarith
  refine ⟨2 * (1 + 2 * σ / (1 - σ)),
    mul_pos two_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by linarith) h1σ.le)), ?_⟩
  intro β hbβ hβ1 z l hl F A hF hA hgrid s hs t ht
  have hβ0 : 0 ≤ β := hb.le.trans hbβ
  have hG : ContinuousOn (F ∘ squareMap z l) (Cube 2) :=
    hF.comp (squareMap_continuous z l).continuousOn (squareMap_mapsTo z hl)
  have hbound : ∀ (n : ℕ) (a : Nearby 2 n),
      |(F ∘ squareMap z l) (gridPoint a.val.1) - (F ∘ squareMap z l) (gridPoint a.val.2)| ≤
        A * ((2 : ℝ)⁻¹ ^ β) ^ n := by
    intro n a
    have hpt : ∀ g : Grid 2 n, squareMap z l (gridPoint g) =
        WithLp.toLp 2 fun i => z i - l / 2 + l * ((g i).val : ℕ) / 2 ^ n := by
      intro g
      refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      simp only [gridPoint, mesh, inv_pow]
      ring
    have hk : ∀ i : Fin 2, (a.val.1 i).val ≤ 2 ^ n ∧ (a.val.2 i).val ≤ 2 ^ n ∧
        |((a.val.1 i).val : ℤ) - (a.val.2 i).val| ≤ 3 := by
      intro i
      have h1 := (a.val.1 i).isLt
      have h2 := (a.val.2 i).isLt
      have h3 := a.property i
      refine ⟨by omega, by omega, ?_⟩
      rw [abs_le]
      omega
    have h := hgrid n (fun i => (a.val.1 i).val) (fun i => (a.val.2 i).val) hk
    have hpow : (2 : ℝ) ^ (-(β * n)) = ((2 : ℝ)⁻¹ ^ β) ^ n := by
      rw [Real.rpow_neg two_pos.le, Real.inv_rpow two_pos.le, inv_pow,
        ← Real.rpow_mul_natCast two_pos.le]
    rw [Function.comp_apply, Function.comp_apply, hpt, hpt, ← hpow]
    exact h
  obtain ⟨u, hu, hus, huc⟩ := exists_squareMap_eq hl hs
  obtain ⟨v, hv, hvt, hvc⟩ := exists_squareMap_eq hl ht
  have h := holder_of_grid hG hb hbβ hβ1 hA hbound hu hv
  rw [Function.comp_apply, Function.comp_apply, hus, hvt] at h
  have hdist : dist u v ≤ ‖s - t‖ / l := by
    refine (dist_pi_le_iff (div_nonneg (norm_nonneg _) hl.le)).2 fun i => ?_
    have e : u i - v i = (s - t) i / l := by
      rw [huc, hvc, PiLp.sub_apply]
      ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (PiLp.norm_apply_le (s - t) i) hl.le
  refine h.trans ?_
  have hK : 0 ≤ A * (2 * (1 + 2 * σ / (1 - σ))) :=
    mul_nonneg hA (mul_nonneg two_pos.le
      (add_nonneg zero_le_one (div_nonneg (by linarith) h1σ.le)))
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hβ0) hK).trans_eq ?_
  ring

end PlanarDrift
