module

public import PlanarDrift.Defs.Induction

/-! Locally good squares and their completions, Definition 11.3, §11.2 (Definition 11.3), and
the conditional expectations given the drift in a halo which Sections 11 and 12 use as "local"
quantities (`x.CU.local`, §11.4; the local flux defect of §12.5).

**One kernel for each halo.** The paper takes conditional probabilities and expectations given
`𝐛|_{N□}`. Here they are integrals against one kernel, `Drift.condLaw μ U` of `Defs/Space.lean`: the
regular conditional law on the space of drifts, given the drift in `U = N□`. For the realization `b`
it is `condLaw μ U (cut U b)`. So "locally good" is a property of `b 1_U`, all local quantities are
functions of `b 1_U`, and independence for distant halos follows from (P2). A kernel is determined
only for almost every `b`; the facts which need it hold almost surely (`docs/design.md`, D9).

**A square with a completion.** "A locally good square has a completion" holds only almost surely.
The deterministic lemmas (Lemma 11.5, Lemma 11.6, the tiles of Section 12) are therefore
stated for a square with a completion, `IsCompletion`, and not for a locally good square.

The definitions are read for `s ≥ 1`, `δ ∈ (0, 1]` and an odd `N ≥ 3`; these are hypotheses of the
statements. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Two drifts are equal in `U` (almost everywhere, since a drift is a class). For a measurable `U`
this is `cut U b = cut U d`. -/
def Drift.AgreeOn (U : Set Plane) (b d : Drift) : Prop :=
  ∀ᵐ y ∂volume.restrict U, b y = d y

/-- The local quantity `𝔼[1_𝒢 F | 𝐛|_U]` at the realization `b`, §11.4 and §12.5: the integral
of `F` over `𝒢` against the conditional law of the drift, given the drift in `U`. It is a function
of `cut U b`. -/
noncomputable def Drift.localMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Drift) [IsFiniteMeasure μ] (U : Set Plane) (G : Set Drift) (F : Drift → E)
    (b : Drift) : E :=
  ∫ d in G, F d ∂(Drift.condLaw μ U (Drift.cut U b))

/-- The halo `N□` of the square `□` with centre `x` and side `s`, §11.2. -/
def halo (N : ℕ) (s : ℝ) (x : Plane) : Set Plane := openSquare x (N * s)

/-- The event `𝒢(□)` of Definition 11.3, §11.2, for the square `□` with centre `x` and side `s`, the
gauge at the length `s` and the law `μ`, which enters through `ā_s`; `g_s = coupling η Q s`. The
squares `□'` of side `s` which partition the halo have the centres `subCentre x (N * s) N K`. -/
structure IsGoodHalo (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (x : Plane) (b : Drift) :
    Prop where
  /-- `Ns ‖𝐞_s‖ ≤ δ` in the normalized norm of `C^{.99}(N□)`. -/
  residual : ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) (residual η b s) ≤
    ENNReal.ofReal δ
  /-- `ℰ_s(□') ≤ δ` for each of the `N²` squares `□'`. -/
  excess : ∀ K : Fin 2 → Fin N,
    gaugeExcess μ η s (subCentre x (N * s) N K) s b ≤ ENNReal.ofReal δ
  /-- `‖ρ_s‖ + ‖ρ_s⁻¹‖ ≤ g_s^{-P}` in the normalized norms of `L⁴(N□)`. -/
  moments : avgNorm 4 x (N * s) (density η b s) +
      avgNorm 4 x (N * s) (fun y => (density η b s y)⁻¹) ≤ ENNReal.ofReal (coupling η Q s ^ (-P))

/-- The event `𝒢(□)` as a set of drifts. -/
def goodHalo (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (x : Plane) : Set Drift :=
  {b | IsGoodHalo μ Q η P N δ s x b}

/-- The square `□` with centre `x` and side `s` is locally good for the realization `b`, §11.2:
`ℙ[𝒢(□) | 𝐛|_{N□}] ≥ 1 - g_s²`. -/
def IsLocallyGood (μ : Measure Drift) [IsFiniteMeasure μ] (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (x : Plane)
    (b : Drift) : Prop :=
  ENNReal.ofReal (1 - coupling η Q s ^ 2) ≤
    Drift.condLaw μ (halo N s x) (Drift.cut (halo N s x) b) (goodHalo μ Q η P N δ s x)

/-- The drift `d` is a completion of the square `□` with centre `x` and side `s` for the realization
`b`, §11.2: it is equal to `b` in `N□`, and `𝒢(□)` holds for it. -/
structure IsCompletion (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (x : Plane) (b d : Drift) :
    Prop where
  /-- `d = b` in the halo. -/
  agree : Drift.AgreeOn (halo N s x) b d
  /-- `𝒢(□)` holds for `d`. -/
  good : IsGoodHalo μ Q η P N δ s x d

end PlanarDrift
