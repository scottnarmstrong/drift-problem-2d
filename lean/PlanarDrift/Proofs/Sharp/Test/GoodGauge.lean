module

public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Excess.TilesA.Local
public import PlanarDrift.Statements.Sharp.Test
import PlanarDrift.Proofs.Bg.Basic.Square

/-! `Sharp.Test.GoodGauge` (Lemma 13.1, §13.1): on the event that `𝒢(□_z)` holds for the tiles
of `□`, the gauge at the length `r₀`, in units of `r`, is as in `IsTiledGauge`. The change of units
is the chain rule; the bounds of the residual at two points come from one halo if the points are at
a distance less than `h`, and from the supremum otherwise. -/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace GoodGauge

/-! ### The change of units -/

lemma divergence_curl_units {r : ℝ} {e : Plane → Plane} {x : Plane}
    (h : DifferentiableAt ℝ e (0 + r • x)) :
    divergence (rescale 0 r (r • e)) x = r ^ 2 * divergence e (0 + r • x) ∧
      curl (rescale 0 r (r • e)) x = r ^ 2 * curl e (0 + r • x) := by
  have h1 : HasFDerivAt (fun u : Plane => 0 + r • u) (r • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).const_smul r).const_add 0
  have h2 := ((h.hasFDerivAt.comp x h1).const_smul r).fderiv
  have h3 : fderiv ℝ (rescale 0 r (r • e)) x = _ := h2
  constructor
  · simp only [divergence, h3]
    simp
    ring
  · simp only [curl, h3]
    simp
    ring

/-- A local gauge in units of `r`. -/
lemma isLocalGauge_units {r s l : ℝ} (hr : 0 < r) {β e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsLocalGauge (openSquare 0 (r * l)) s β ρ k e) :
    IsLocalGauge (openSquare 0 l) (s / r) (fun x => r • β (r • x)) (rescale 0 r ρ)
      (rescale 0 r k) (rescale 0 r (r • e)) := by
  have hU : (fun y : Plane => 0 + r • y) ⁻¹' openSquare 0 (r * l) = openSquare 0 l := by
    have := GaugeNorms.preimage_square 0 0 l hr
    rwa [smul_zero, add_zero] at this
  have hmem : ∀ x ∈ openSquare 0 l, 0 + r • x ∈ openSquare 0 (r * l) := fun x hx => by
    rw [← hU] at hx; exact hx
  have hO := Norms.isOpen_openSquare 0 (r * l)
  have hd : ∀ x ∈ openSquare 0 l, DifferentiableAt ℝ e (0 + r • x) := fun x hx =>
    (h.contDiffOn.contDiffAt (hO.mem_nhds (hmem x hx))).differentiableAt (by simp)
  have hq : Measure.QuasiMeasurePreserving (fun y : Plane => 0 + r • y)
      (volume.restrict (openSquare 0 l)) (volume.restrict (openSquare 0 (r * l))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hU, Spaces.map_affine_restrict 0 hr.ne']
    exact Measure.smul_absolutelyContinuous
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  obtain ⟨p, q, h1, h2, h3⟩ := h.current
  refine ⟨⟨h.isCoeff.aestronglyMeasurable_rho.comp_quasiMeasurePreserving hq,
    h.isCoeff.aestronglyMeasurable_k.comp_quasiMeasurePreserving hq, M, hM, hq.ae hb⟩, ?_, ?_, ?_,
    _, _, hU ▸ h1.comp_affine 0 hr.ne', hU ▸ h2.comp_affine 0 hr.ne', ?_⟩
  · have hc : ContDiffOn ℝ 1 (fun x : Plane => e (0 + r • x)) (openSquare 0 l) :=
      h.contDiffOn.comp (g := e) (f := fun x : Plane => 0 + r • x) (by fun_prop) hmem
    exact hc.const_smul r
  · intro x hx
    rw [(divergence_curl_units (hd x hx)).1, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr.ne']
    exact h.divergence_eq _ (hmem x hx)
  · intro x hx
    rw [(divergence_curl_units (hd x hx)).2, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr.ne']
    exact h.curl_eq _ (hmem x hx)
  · filter_upwards [hq.ae h3] with x hx
    simp only [zero_add] at hx
    simp only [rescale, zero_add, Pi.smul_apply, Spaces.rot_smul]
    rw [smul_comm, hx, smul_sub, smul_sub]

/-! ### Tiles -/

/-- A number in `[-(m+1/2), m+1/2]` is at a distance at most `1/2` from an integer in `[-m, m]`. -/
lemma exists_int {m : ℕ} {t : ℝ} (h : |t| ≤ m + 1 / 2) :
    ∃ n ∈ Finset.Icc (-(m : ℤ)) m, |t - n| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_sub_round t)
  rcases lt_or_ge (m : ℤ) (round t) with h5 | h5
  · have h6 : (m : ℝ) + 1 ≤ round t := by exact_mod_cast h5
    refine ⟨m, by simp, abs_le.2 ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith only [h2, h3, h6]
  rcases lt_or_ge (round t) (-(m : ℤ)) with h7 | h7
  · have h8 : (round t : ℝ) + 1 ≤ -m := by exact_mod_cast h7
    refine ⟨-m, by simp, abs_le.2 ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith only [h1, h4, h8]
  · exact ⟨round t, Finset.mem_Icc.2 ⟨h7, h5⟩, abs_sub_round t⟩

/-- The closed tiles cover the closure of `□`. -/
lemma exists_tile {m : ℕ} {h : ℝ} (hh : 0 < h) {y : Plane}
    (hy : y ∈ closure (openSquare 0 ((2 * m + 1) * h))) :
    ∃ z ∈ tileBox m, ∀ i, |y i - (h • latticePoint z) i| ≤ h / 2 := by
  have key : ∀ i, ∃ n ∈ Finset.Icc (-(m : ℤ)) m, |y i - h * n| ≤ h / 2 := fun i => by
    have h1 := Basic.abs_le_of_mem_closure hy i
    rw [PiLp.zero_apply, sub_zero] at h1
    have h2 : |y i / h| ≤ m + 1 / 2 := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; linarith
    obtain ⟨n, hn, h3⟩ := exists_int h2
    refine ⟨n, hn, ?_⟩
    have e : y i - h * n = h * (y i / h - n) := by field_simp
    rw [e, abs_mul, abs_of_pos hh]
    linarith only [mul_le_mul_of_nonneg_left h3 hh.le]
  choose n hn h3 using key
  exact ⟨n, Fintype.mem_piFinset.2 hn, fun i => by simpa [latticePoint] using h3 i⟩

/-- The squares of the partition of `□` into `(2m+1)²` squares are the tiles. -/
lemma subCentre_eq (m : ℕ) (h : ℝ) (K : Fin 2 → Fin (2 * m + 1)) :
    ∃ z ∈ tileBox m, subCentre 0 ((2 * m + 1) * h) (2 * m + 1) K = h • latticePoint z := by
  refine ⟨fun i => (K i : ℤ) - m, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, ?_⟩
  · have := (K i).2
    omega
  · ext i
    simp only [subCentre, latticePoint, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- For odd `N` the square is the central one of its halo. -/
lemma exists_centre {N : ℕ} (hN : Odd N) (x : Plane) (s : ℝ) :
    ∃ K : Fin 2 → Fin N, subCentre x (N * s) N K = x := by
  obtain ⟨j, rfl⟩ := hN
  refine ⟨fun _ => ⟨j, by omega⟩, ?_⟩
  ext i
  simp only [subCentre]
  push_cast
  field_simp
  ring

/-! ### The residual -/

/-- The first clause of `𝒢(□_z)` in units of `r`, in the threefold tile. -/
lemma residual_units {μ : Measure Drift} {Q η P δ s r h : ℝ} {N : ℕ} {z : Plane} {b : Drift}
    (hG : IsGoodHalo μ Q η P N δ s (s • z) b) (hr : 0 < r) (hh : 0 < h) (hs : s = r * h)
    (hN : 3 ≤ N) (hδ : 0 ≤ δ) :
    (∀ y ∈ openSquare (h • z) (3 * h),
      ‖rescale 0 r (r • residual η b s) y‖ ≤ δ / h) ∧
    ∀ y ∈ openSquare (h • z) (3 * h), ∀ y' ∈ openSquare (h • z) (3 * h),
      ‖rescale 0 r (r • residual η b s) y - rescale 0 r (r • residual η b s) y'‖ ≤
        δ / h * (‖y - y'‖ / h) ^ (99 / 100 : ℝ) := by
  have hs0 : 0 < s := hs ▸ mul_pos hr hh
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNs : 0 < N * s := by positivity
  have h1 : holderNorm (99 / 100) (s • z) (N * s) (residual η b s) ≤
      ENNReal.ofReal (δ / (N * s)) := by
    rw [ENNReal.ofReal_div_of_pos hNs, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hNs).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hG.residual
  obtain ⟨h2, h3⟩ := Norms.holderNorm_bounds hNs (by positivity) h1
  have hm : ∀ y ∈ openSquare (h • z) (3 * h), 0 + r • y ∈ openSquare (s • z) (N * s) := by
    intro y hy
    have h4 := (Norms.mem_openSquare_aff (z := 0) (c := h • z) (t := 3 * h) hr y).2 hy
    rw [zero_add (r • h • z), smul_smul, ← hs] at h4
    intro i
    have := h4 i
    have h5 : r * (3 * h) ≤ N * s := by
      have h6 := mul_le_mul_of_nonneg_right hN3 hs0.le
      rw [hs] at h6 ⊢
      linarith only [h6]
    linarith
  have e1 : r * (δ / (N * s)) = δ / h / N := by rw [hs]; field_simp
  have e2 : δ / h / N ≤ δ / h := div_le_self (by positivity) (by linarith)
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · change ‖r • residual η b s (0 + r • y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (h2 _ (hm y hy)) hr.le).trans (e1.trans_le e2)
  · change ‖r • residual η b s (0 + r • y) - r • residual η b s (0 + r • y')‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have h4 := h3 _ (hm y hy) _ (hm y' hy')
    have e3 : ‖0 + r • y - (0 + r • y')‖ / (N * s) = ‖y - y'‖ / h / N := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, hs]
      field_simp
    rw [e3] at h4
    have e4 : ‖y - y'‖ / h / N ≤ ‖y - y'‖ / h := div_le_self (by positivity) (by linarith)
    calc _ ≤ r * (δ / (N * s) * (‖y - y'‖ / h / N) ^ (99 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 hr.le
      _ = δ / h / N * (‖y - y'‖ / h / N) ^ (99 / 100 : ℝ) := by rw [← mul_assoc, e1]
      _ ≤ _ := mul_le_mul e2 (Real.rpow_le_rpow (by positivity) e4 (by norm_num))
          (Real.rpow_nonneg (by positivity) _) (div_nonneg hδ hh.le)

/-- From the threefold tiles to the norm of `C^{1/8}(□)`, §13.1. -/
lemma holder_square {m : ℕ} {h δ L : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hL : (2 * m + 1) * h ≤ L) {e : Plane → Plane}
    (h1 : ∀ z ∈ tileBox m, ∀ y ∈ openSquare (h • latticePoint z) (3 * h), ‖e y‖ ≤ δ / h)
    (h2 : ∀ z ∈ tileBox m, ∀ y ∈ openSquare (h • latticePoint z) (3 * h),
      ∀ y' ∈ openSquare (h • latticePoint z) (3 * h),
        ‖e y - e y'‖ ≤ δ / h * (‖y - y'‖ / h) ^ (99 / 100 : ℝ)) :
    holderNorm (1 / 8) 0 ((2 * m + 1) * h) e ≤
      ENNReal.ofReal ((1 + 2 * L ^ (1 / 8 : ℝ)) * δ / h ^ 2) := by
  obtain ⟨hh0, hh1⟩ := hh
  have hl : 0 < (2 * m + 1) * h := by positivity
  have hsup : ∀ y ∈ openSquare 0 ((2 * m + 1) * h), ‖e y‖ ≤ δ / h := fun y hy => by
    obtain ⟨z, hz, h3⟩ := exists_tile hh0 (subset_closure hy)
    exact h1 z hz y fun i => by linarith only [h3 i, hh0]
  refine (TilesA.holderNorm_le_of_points (A := δ / h) (B := 2 * (δ / h) / h ^ (1 / 8 : ℝ))
    (by norm_num) hl (by positivity) hsup fun y hy y' hy' => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have e1 : 2 * (δ / h) / h ^ (1 / 8 : ℝ) * ‖y - y'‖ ^ (1 / 8 : ℝ) =
        2 * (δ / h) * (‖y - y'‖ / h) ^ (1 / 8 : ℝ) := by
      rw [Real.div_rpow (norm_nonneg _) hh0.le]; ring
    rw [e1]
    have ht : 0 ≤ ‖y - y'‖ / h := by positivity
    rcases lt_or_ge (‖y - y'‖ / h) 1 with h3 | h3
    · obtain ⟨z, hz, h4⟩ := exists_tile hh0 (subset_closure hy)
      have h5 : ‖y - y'‖ < h := by rwa [div_lt_one hh0] at h3
      refine (h2 z hz y (fun i => by linarith only [h4 i, hh0]) y' fun i => ?_).trans ?_
      · have h6 := PiLp.norm_apply_le (y - y') i
        rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm] at h6
        have h7 := abs_sub_le (y' i) (y i) ((h • latticePoint z) i)
        linarith only [h4 i, h5, h6, h7]
      · have h6 : (‖y - y'‖ / h) ^ (99 / 100 : ℝ) ≤ (‖y - y'‖ / h) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' ht h3.le (by norm_num) (by norm_num)
        have h7 : 0 ≤ δ / h * (‖y - y'‖ / h) ^ (1 / 8 : ℝ) := by positivity
        have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ δ / h)
        linarith only [h7, h8]
    · have h6 : 1 ≤ (‖y - y'‖ / h) ^ (1 / 8 : ℝ) := Real.one_le_rpow h3 (by norm_num)
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * (δ / h))
      linarith only [h7, norm_sub_le (e y) (e y'), hsup y hy, hsup y' hy']
  · have h3 : δ / h ≤ δ / h ^ 2 := by
      gcongr
      exact pow_le_of_le_one hh0.le hh1 two_ne_zero
    have h4 : h ≤ h ^ (1 / 8 : ℝ) := Real.self_le_rpow_of_le_one hh0.le hh1 (by norm_num)
    have h5 : δ / h / h ^ (1 / 8 : ℝ) ≤ δ / h ^ 2 := by
      rw [pow_two, ← div_div]
      gcongr
    have hL0 : 0 ≤ L := hl.le.trans hL
    have h6 : ((2 * m + 1) * h) ^ (1 / 8 : ℝ) ≤ L ^ (1 / 8 : ℝ) := by gcongr
    calc _ = δ / h + 2 * (((2 * m + 1) * h) ^ (1 / 8 : ℝ) * (δ / h / h ^ (1 / 8 : ℝ))) := by ring
      _ ≤ δ / h ^ 2 + 2 * (L ^ (1 / 8 : ℝ) * (δ / h ^ 2)) := by gcongr
      _ = _ := by ring

/-! ### The excess -/

/-- §13.1: the excess of `□`, from that of the tiles, by Lemma 6.2 (iii). -/
lemma excess_square : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (h σ δ : ℝ) (ρ k : Plane → ℝ), 0 < h → 0 < σ →
    IsCoeff (openSquare 0 ((2 * m + 1) * h)) ρ k →
    (∀ z ∈ tileBox m, excess (h • latticePoint z) h ρ k σ ≤ ENNReal.ofReal δ) →
    excess 0 ((2 * m + 1) * h) ρ k σ ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, H⟩ := TK.SquaresCover.proof
  refine ⟨C, hC, fun m h σ δ ρ k hh hσ hc ht => ?_⟩
  have hl : 0 < (2 * m + 1) * h := by positivity
  have e1 : (2 * m + 1) * h / ((2 * m + 1 : ℕ) : ℝ) = h := by push_cast; field_simp
  have hd := Triadic.pairwise_disjoint_subSquare 0 hl.le (2 * m + 1)
  have hv := Triadic.volume_subSquares_compl 0 hl (N := 2 * m + 1) (by omega)
  rw [e1] at hd hv
  refine (H 0 _ h σ δ ρ k
    (Finset.univ.image fun K => subCentre 0 ((2 * m + 1) * h) (2 * m + 1) K) hl hh hσ hc
    ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · intro a ha a' ha' hne
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨K', -, rfl⟩ := Finset.mem_image.1 ha'
    exact hd fun e => hne (by rw [e])
  · refine measure_mono_null (sdiff_subset_sdiff subset_rfl ?_) hv
    refine iUnion_subset fun K => ?_
    exact subset_biUnion_of_mem (u := fun y => openSquare y h)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ K)))
  · intro a ha
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨z, hz, e⟩ := subCentre_eq m h K
    rw [e]
    exact ht z hz
  · have : h / ((2 * m + 1) * h) ≤ 1 := (div_le_one hl).2
      (le_mul_of_one_le_left hh.le (le_add_of_nonneg_left (by positivity)))
    rw [max_eq_left this, Real.one_rpow, mul_one]

end GoodGauge

open GoodGauge

/-- §13.1, deterministic, from `Excess.LocalGauge`. -/
theorem Sharp.Test.GoodGauge.proof_of (hL : Excess.LocalGauge.Stmt) :
    Sharp.Test.GoodGauge.Stmt := by
  obtain ⟨C, hC, hE⟩ := excess_square
  intro L₀ hL₀
  refine ⟨max C (1 + 2 * (3 * L₀) ^ (1 / 8 : ℝ)), le_max_of_le_right
    (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro S m b hη hr hr₀ hh1 hodd hN hδ hσ hside hgood
  have hh : 0 < S.h := div_pos hr₀ hr
  have hs : S.r₀ = S.r * S.h := by unfold Scales.h; field_simp
  have hδ0 := hδ.1
  have hσ0 : 0 < S.σ := by linarith [hσ.1]
  have hl : 0 < (2 * m + 1) * S.h := by positivity
  have hg : IsLocalGauge (openSquare 0 ((2 * m + 1) * S.h)) S.h
      (fun x => (S.η * S.r) • b (S.r • x)) (rescale 0 S.r (density S.η b S.r₀))
      (rescale 0 S.r (stream S.η b S.r₀)) (rescale 0 S.r (S.r • residual S.η b S.r₀)) := by
    have h1 := isLocalGauge_units hr (hL S.η S.r₀ b hη hr₀ 0 (S.r * ((2 * m + 1) * S.h))
      (by positivity))
    simpa only [Scales.h, smul_smul, mul_comm S.r S.η] using h1
  have hres := fun z hz => residual_units (hgood z hz) hr hh hs hN hδ0.le
  have htile : ∀ z ∈ tileBox m, excess (S.h • latticePoint z) S.h
      (rescale 0 S.r (density S.η b S.r₀)) (rescale 0 S.r (stream S.η b S.r₀)) S.σ ≤
        ENNReal.ofReal S.δ := fun z hz => by
    obtain ⟨K, hK⟩ := exists_centre hodd (S.r₀ • latticePoint z) S.r₀
    have h1 := (hgood z hz : IsGoodHalo _ _ _ _ _ _ _ _ _).excess K
    rw [hK] at h1
    rw [(CG.Affine.proof 0 _ S.r S.h S.σ _ _ hr hh).2.2, zero_add, smul_smul, ← hs]
    exact h1
  refine ⟨⟨hh, hh1⟩, hδ, hσ, hg, ?_, fun y hy => ?_, ?_, htile, ?_⟩
  · have h1 := TilesA.contDiff_residual hL hη hr₀ b
    have h2 : ContDiff ℝ 1 fun x : Plane => S.r • residual S.η b S.r₀ (0 + S.r • x) :=
      (h1.comp (by fun_prop)).const_smul S.r
    exact h2
  · obtain ⟨z, hz, h3⟩ := exists_tile hh hy
    have h4 := (hres z hz).1 y fun i => by linarith [h3 i]
    rwa [le_div_iff₀ hh, mul_comm] at h4
  · refine (holder_square ⟨hh, hh1⟩ hδ0.le hside.2 (fun z hz => (hres z hz).1)
      fun z hz => (hres z hz).2).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  · refine (hE m S.h S.σ S.δ _ _ hh hσ0 hg.isCoeff htile).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _

end PlanarDrift
