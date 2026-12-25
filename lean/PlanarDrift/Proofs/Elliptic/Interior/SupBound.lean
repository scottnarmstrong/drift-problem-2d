module

public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Elliptic.Norms.Source
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `TK.SupBound`, Step 3 of Proposition 6.7, §6.4. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace InteriorAux

open Norms

/-- The source in a small square `V`, in the units of `V`, §6.4: if the equation in `□` has
the right side `∇·G`, then its norm in `V` has the factor `(l'/l)^{1/10}`. -/
theorem exists_divNorm_small (hB : TK.SourceBounds.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z x : Plane) (l l' T : ℝ) (ρ k : Plane → ℝ) (p q G : Plane → Plane), 0 < l → 0 < l' →
      0 ≤ T → openSquare x l' ⊆ openSquare z l → IsCoeff (openSquare z l) ρ k →
      MemLp p 2 (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare x l')) →
      MemLp G 2 (volume.restrict (openSquare z l)) →
      ENNReal.ofReal l * posNorm (1 / 10) z l G ≤ ENNReal.ofReal T →
      (∀ φ r, IsH10 (openSquare z l) φ r → ∫ y in openSquare z l, ⟪flux ρ k p y, r y⟫ =
        ∫ y in openSquare z l, ⟪G y, r y⟫) →
      (∀ φ, IsTest (openSquare x l') φ → ∫ y in openSquare x l', ⟪flux ρ k q y, ∇ φ y⟫ =
        ∫ y in openSquare x l', ⟪flux ρ k p y, ∇ φ y⟫) →
      divNorm (1 / 10) x l' (flux ρ k q) ≤
        ENNReal.ofReal (C * (l' / l) ^ (1 / 10 : ℝ) * T) := by
  obtain ⟨C, hC, hSc⟩ := TK.Scaling.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C', -, hB⟩ := hB (1 / 10) (1 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro z x l l' T ρ k p q G hl hl' hT hsub hc hp hq hG hGT hGeq hqeq
  set V := openSquare x l'
  have hV := isOpen_openSquare x l'
  have hcV := hc.mono hsub
  have hmono : volume.restrict V ≤ volume.restrict (openSquare z l) :=
    Measure.restrict_mono hsub le_rfl
  have hpV := hp.mono_measure hmono
  have hGV := hG.mono_measure hmono
  set a := ⨍ y in V, G y
  have hGa : MemLp (fun y => G y - a) 2 (volume.restrict V) := hGV.sub (memLp_const a)
  -- the functional in `V`
  have key : ∀ φ r, IsH10 V φ r → ∫ y in V, ⟪flux ρ k q y, r y⟫ = ∫ y in V, ⟪G y - a, r y⟫ := by
    intro φ r hφ
    have h1 : ∫ y in V, ⟪flux ρ k q y, r y⟫ = ∫ y in V, ⟪flux ρ k p y, r y⟫ := by
      have := DirichletAux.eq_of_isTest (F := flux ρ k q) (g := fun y => -flux ρ k p y) (h := 0)
        (q := 0) (hcV.memLp_flux hq) (hcV.memLp_flux hpV).neg MemLp.zero MemLp.zero
        (fun ψ hψ => by simpa using hqeq ψ hψ) hφ
      simpa using this
    have hex := hφ.extend hV (isOpen_openSquare z l) hsub
    have h2 : ∀ F : Plane → Plane, ∫ y in openSquare z l, ⟪F y, V.indicator r y⟫ =
        ∫ y in V, ⟪F y, r y⟫ := fun F => by
      have e : (fun y => ⟪F y, V.indicator r y⟫) = V.indicator fun y => ⟪F y, r y⟫ := by
        ext y
        by_cases hy : y ∈ V <;> simp [hy]
      rw [e, setIntegral_indicator hV.measurableSet, inter_eq_right.2 hsub]
    have h3 : ∫ y in V, ⟪a, r y⟫ = 0 := by
      rw [integral_inner (hφ.gradMemLp.integrable one_le_two),
        hφ.integral_grad (Spaces.isBounded_openSquare x l'), inner_zero_right]
    rw [h1, ← h2, hGeq _ _ hex, h2]
    simp only [inner_sub_left]
    rw [integral_sub (integrable_inner hGV hφ.gradMemLp)
      (integrable_inner (memLp_const a) hφ.gradMemLp), h3, sub_zero]
  have e1 : divNorm (1 / 10) x l' (flux ρ k q) = divNorm (1 / 10) x l' fun y => G y - a := by
    refine iSup_congr fun φ => iSup_congr fun r => iSup_congr fun hφ => iSup_congr fun _ => ?_
    exact congrArg ENNReal.ofReal (key φ r hφ)
  rw [e1]
  refine ((hB x l' hl').1 _ hGa).trans ?_
  have h4 := (hSc Plane z x l l' hl hl' hsub G).trans
    (mul_le_mul_right (fracSemi_le_posNorm (1 / 10) G) _)
  calc _ ≤ ENNReal.ofReal l' * (2 * fracSemi (1 / 10) x l' G) :=
        mul_le_mul_right (DualAux.posNorm_sub_average_le hl' _ hGV) _
    _ = 2 * (ENNReal.ofReal l' * fracSemi (1 / 10) x l' G) := by ring
    _ ≤ 2 * (ENNReal.ofReal (C * l * (l' / l) ^ (1 / 10 : ℝ)) * posNorm (1 / 10) z l G) :=
        mul_le_mul_right h4 _
    _ = ENNReal.ofReal (2 * C * (l' / l) ^ (1 / 10 : ℝ)) *
          (ENNReal.ofReal l * posNorm (1 / 10) z l G) := by
        have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity) (q := T)]
        exact mul_le_mul_right hGT _

end InteriorAux

open Norms InteriorAux

/-- Step 3 of Proposition 6.7, §6.4. -/
theorem TK.SupBound.proof_of (hT : TK.Telescope.Stmt) (hS : TK.SquaresCover.Stmt)
    (hD : TK.DualZero.Stmt) : TK.SupBound.Stmt := by
  intro K₀ κ hκ
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKK : ENNReal.ofReal K₀ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  set γ : ℝ := 1 / 10 - 2 / 96 with hγ
  have hγ0 : 0 < γ := by norm_num [hγ]
  obtain ⟨C₁, hC₁, hT⟩ := hT γ hγ0
  obtain ⟨C₂, hC₂, hN⟩ := TK.NormsSource.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hsm⟩ := exists_divNorm_small TK.SourceBounds.proof
  obtain ⟨C₄, hC₄, hS⟩ := hS
  obtain ⟨C₅, hC₅, hD⟩ := hD
  obtain ⟨Cf, hCf, hR⟩ := restrict_funNorm TK.GridChange.proof (s := 1 / 10) (m := max 1 κ⁻¹)
    (by norm_num) (by norm_num) (le_max_left _ _)
  have hCf0 : 0 < Cf := by linarith [le_max_left 1 κ⁻¹]
  set A := C₅ * (1 + C₄ * K) ^ 2 * (C₃ * C₂) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C₁ * (Cf + A), by positivity, ?_⟩
  intro z l σ M ρ k hl hc hσ hex hM f p hf hfc hfn hfd x hx
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hκl : 0 < κ * l := by positivity
  have hκ1 : κ * l ≤ l := by
    have h1 := measure_mono (μ := volume) hx
    rw [volume_openSquare x hκl.le, volume_openSquare z hl.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact le_of_sq_le_sq h1 hl.le
  have hcV := hc.mono hx
  have hfV := hf.mono (isOpen_openSquare x _) hx
  obtain ⟨G, hG, hGn, hGeq⟩ := hN z l M hl hM (flux ρ k p) (fun _ => 0)
    (hc.memLp_flux hf.gradMemLp) MemLp.zero (by simpa [divNorm] using hfd)
  simp only [zero_mul, add_zero] at hGeq
  have h0 : ∀ v : Plane → ℝ, (fun y => v y - (0 : Plane → ℝ) y) = v := fun v => by ext; simp
  have h0' : ∀ q : Plane → Plane, (fun y => q y - (0 : Plane → Plane) y) = q := fun q => by
    ext1 y; simp
  have := hT x (κ * l) ((Cf + A) * M) ρ k hκl (by positivity) hcV f 0 p 0 hfV IsH1.zero
    (hfc.mono hx) continuousOn_const ?_ ?_
  · simpa [mul_assoc] using this
  · rw [h0, h0']
    refine (hR z x l (κ * l) hκl hκ1 ?_ hx f p).trans ((mul_le_mul_right hfn _).trans ?_)
    · calc l = κ⁻¹ * (κ * l) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hκl.le
    · rw [← ENNReal.ofReal_mul hCf0.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA0.le hM])
  · intro l' hl' hle v q hv hv0 hveq
    rw [h0, h0'] at hv0 ⊢
    have hl'l : l' ≤ l := hle.trans hκ1
    have hsub : openSquare x l' ⊆ openSquare z l := (Hoelder.openSquare_mono x hle).trans hx
    have hdiv := hsm z x l l' (C₂ * M) ρ k p q G hl hl' (by positivity) hsub hc hf.gradMemLp
      hv.gradMemLp hG hGn hGeq hveq
    set θ := l' / l with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hl).2 hl'l
    set w := θ ^ (-(1 / 96) : ℝ) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1 (by norm_num)
    have hexV : excess x l' ρ k σ ≤ ENNReal.ofReal (C₄ * K * w) := by
      have h1 := hS x l' l σ K ρ k {z} hl' hl hσ0 (hc.mono hsub) (by simp)
        (by simp [sdiff_eq_empty.2 hsub]) (by simpa using hex.trans hKK)
      have e : max 1 (l / l') ^ (1 / 96 : ℝ) = w := by
        have e1 : l / l' = θ⁻¹ := by rw [hθ, inv_div]
        rw [e1, max_eq_right (one_le_inv₀ hθ0 |>.2 hθ1), hw, Real.inv_rpow hθ0.le,
          ← Real.rpow_neg hθ0.le]
      rwa [e] at h1
    have h2 := (hD x l' σ _ _ ρ k hl' (hc.mono hsub) hσ (by positivity) (by positivity) hexV v q
      hv0 hdiv).2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : 1 + C₄ * K * w ≤ (1 + C₄ * K) * w := by nlinarith
    have e2 : w ^ 2 * θ ^ (1 / 10 : ℝ) = θ ^ γ := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, ← Real.rpow_add hθ0]
      congr 1; norm_num [hγ]
    have e3 : θ ^ γ ≤ (l' / (κ * l)) ^ γ :=
      Real.rpow_le_rpow hθ0.le (div_le_div_of_nonneg_left hl'.le hκl hκ1) hγ0.le
    calc C₅ * (1 + C₄ * K * w) ^ 2 * (C₃ * θ ^ (1 / 10 : ℝ) * (C₂ * M))
        ≤ C₅ * ((1 + C₄ * K) * w) ^ 2 * (C₃ * θ ^ (1 / 10 : ℝ) * (C₂ * M)) := by gcongr
      _ = A * M * (w ^ 2 * θ ^ (1 / 10 : ℝ)) := by rw [hA]; ring
      _ ≤ (Cf + A) * M * (l' / (κ * l)) ^ γ := by rw [e2]; gcongr; linarith

end PlanarDrift
