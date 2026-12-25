module

public import PlanarDrift.Proofs.Flow.AssemblyTwoLengths

/-! The class `Λ` of §7.2 for the proofs of `Statements/Flow/Diffusivity.lean`: the nonnegative
functions of `g ∈ (0, 1)` which are at most `logs C g` for some `C` are closed under sums, products
and powers. -/

public section

open Set Real

namespace PlanarDrift.FlowDiff

/-- A nonnegative function of `g` of the class `Λ`. -/
@[expose] def LogBd (f : ℝ → ℝ) : Prop := ∃ C : ℕ, ∀ g ∈ Ioo (0 : ℝ) 1, 0 ≤ f g ∧ f g ≤ logs C g

theorem one_le_logvar {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) : 1 ≤ 1 + log g⁻¹ := by
  have := log_nonneg ((one_le_inv₀ hg.1).2 hg.2.le)
  linarith

theorem logs_mono {C C' : ℕ} (h : C ≤ C') {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) :
    logs C g ≤ logs C' g := by
  have h1 := one_le_logvar hg
  have h2 : (C : ℝ) ≤ C' := by exact_mod_cast h
  unfold logs
  gcongr

theorem LogBd.logs (C : ℕ) : LogBd (logs C) :=
  ⟨C, fun _ hg => ⟨logs_nonneg hg.1 hg.2.le, le_rfl⟩⟩

theorem LogBd.const {c : ℝ} (hc : 0 ≤ c) : LogBd fun _ => c := by
  obtain ⟨C, hC⟩ := exists_nat_ge c
  refine ⟨C, fun g hg => ⟨hc, hC.trans ?_⟩⟩
  have h1 := one_le_pow₀ (one_le_logvar hg) (n := C)
  exact le_mul_of_one_le_right (Nat.cast_nonneg C) h1

theorem LogBd.mul {f h : ℝ → ℝ} (hf : LogBd f) (hh : LogBd h) : LogBd fun g => f g * h g := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hh
  refine ⟨C * C' + C + C', fun g hg => ⟨mul_nonneg (hC g hg).1 (hC' g hg).1, ?_⟩⟩
  have h1 := one_le_logvar hg
  refine (mul_le_mul (hC g hg).2 (hC' g hg).2 (hC' g hg).1
    (logs_nonneg hg.1 hg.2.le)).trans ?_
  have h2 : (1 + log g⁻¹) ^ (C + C') ≤ (1 + log g⁻¹) ^ (C * C' + C + C') :=
    pow_le_pow_right₀ h1 (by rw [add_assoc]; exact Nat.le_add_left _ _)
  unfold PlanarDrift.logs
  push_cast
  calc _ = (C * C' : ℝ) * (1 + log g⁻¹) ^ (C + C') := by ring
    _ ≤ _ := by
      gcongr
      have : (0 : ℝ) ≤ C + C' := by positivity
      linarith

theorem LogBd.add {f h : ℝ → ℝ} (hf : LogBd f) (hh : LogBd h) : LogBd fun g => f g + h g := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hh
  refine ⟨C + C', fun g hg => ⟨add_nonneg (hC g hg).1 (hC' g hg).1, ?_⟩⟩
  have h1 := one_le_logvar hg
  refine (add_le_add (hC g hg).2 (hC' g hg).2).trans ?_
  have h2 : (1 + log g⁻¹) ^ C ≤ (1 + log g⁻¹) ^ (C + C') :=
    pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
  have h3 : (1 + log g⁻¹) ^ C' ≤ (1 + log g⁻¹) ^ (C + C') :=
    pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
  unfold PlanarDrift.logs
  push_cast
  rw [add_mul]
  gcongr

theorem LogBd.pow {f : ℝ → ℝ} (hf : LogBd f) : ∀ n : ℕ, LogBd fun g => f g ^ n
  | 0 => by simpa using LogBd.const zero_le_one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem LogBd.of_le {f h : ℝ → ℝ} (hh : LogBd h)
    (hf : ∀ g ∈ Ioo (0 : ℝ) 1, 0 ≤ f g ∧ f g ≤ h g) : LogBd f := by
  obtain ⟨C, hC⟩ := hh
  exact ⟨C, fun g hg => ⟨(hf g hg).1, (hf g hg).2.trans (hC g hg).2⟩⟩

theorem LogBd.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i, LogBd (f i)) :
    LogBd fun g => ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LogBd.const le_rfl
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- `log K` is of the class `Λ` in the range of the lengths. -/
theorem log_two_mul_le {g M : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) (hM : 1 ≤ M)
    {F : ℝ} (hF : 1 ≤ F) (h : M ≤ F * g⁻¹) : log (2 * M) ≤ 2 * F * (1 + log g⁻¹) := by
  have hg0 : 0 < g⁻¹ := inv_pos.2 hg.1
  have h1 : log (2 * M) ≤ log (2 * F * g⁻¹) := log_le_log (by linarith) (by nlinarith)
  rw [log_mul (by positivity) hg0.ne'] at h1
  have h2 := log_le_sub_one_of_pos (show 0 < 2 * F by linarith)
  have h3 := one_le_logvar hg
  nlinarith

end PlanarDrift.FlowDiff
