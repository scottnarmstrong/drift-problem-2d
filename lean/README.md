# Lean formalization

[Overview](../README.md) · [The main theorems](docs/theorems.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md) · [Design](docs/design.md)

A complete formalization in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4) of the [paper](../paper/drift-2d.pdf): Theorems A, B and C, the estimate (1.3) at a single scale, Proposition 7.14 on the variance, and everything they use. The library has about 192,000 lines in 1,260 files, without comments and blank lines. It contains no `sorry`, no axiom besides the
standard ones (`propext`, `Classical.choice`, `Quot.sound`), and no option which bypasses the kernel.

## Main results

| In the paper | Statement | Proof |
|---|---|---|
| Theorem A: homogenization | [`TheoremA.Stmt`](PlanarDrift/Statements/Main.lean#L66) | [`Model/MainTransfer.lean`](PlanarDrift/Proofs/Model/MainTransfer.lean#L120) |
| Theorem B: the flow | [`TheoremB.Stmt`](PlanarDrift/Statements/Main.lean#L107) | [`Model/SetupTransfer.lean`](PlanarDrift/Proofs/Model/SetupTransfer.lean#L137) |
| Theorem C: the rate is sharp | [`TheoremC.Stmt`](PlanarDrift/Statements/Main.lean#L141) | [`Model/MainTransfer.lean`](PlanarDrift/Proofs/Model/MainTransfer.lean#L130) |
| Estimate (1.3) at a single scale | [`SingleScale.Stmt`](PlanarDrift/Statements/Main.lean#L41) | [`Model/SetupTransfer.lean`](PlanarDrift/Proofs/Model/SetupTransfer.lean#L129) |
| All of these with the same constants | [`MainTheorems.Stmt`](PlanarDrift/Statements/MainTheorems.lean#L19) | [`Model/MainTransfer.lean`](PlanarDrift/Proofs/Model/MainTransfer.lean#L105) |
| Proposition 7.14: the variance | [`MeanDisplacement.Stmt`](PlanarDrift/Statements/Process/Variance.lean#L69) | [`Process/Variance/MeanDisplacement.lean`](PlanarDrift/Proofs/Process/Variance/MeanDisplacement.lean#L62) |
| Theorem 4.1: the induction | [`InductionTheorem.Stmt`](PlanarDrift/Statements/Excess/Main.lean#L49) | [`Excess/AssemblyInduction.lean`](PlanarDrift/Proofs/Excess/AssemblyInduction.lean#L318) |
| Proposition 4.2: small scales | [`BC.Small.Stmt`](PlanarDrift/Statements/Elliptic/Small.lean#L150) | [`Elliptic/AssemblySmall.lean`](PlanarDrift/Proofs/Elliptic/AssemblySmall.lean#L18) |
| Proposition 4.3: the flow, without (4.3) | [`Flow.Running.Stmt`](PlanarDrift/Statements/Flow/Main.lean#L54) | [`Flow/AssemblyFlow.lean`](PlanarDrift/Proofs/Flow/AssemblyFlow.lean#L18) |
| Proposition 4.4: approach to the limit | [`Flow.Limit.Stmt`](PlanarDrift/Statements/Flow/Limit.lean#L58) | [`Flow/LimitProof/Main.lean`](PlanarDrift/Proofs/Flow/LimitProof/Main.lean#L18) |
| Proposition 4.5: displacement | [`Flow.Displacement.Stmt`](PlanarDrift/Statements/Flow/Main.lean#L36) | [`Flow/AssemblyDisplacement.lean`](PlanarDrift/Proofs/Flow/AssemblyDisplacement.lean#L87) |
| Proposition 4.6: Dirichlet problem, with the norm of L² | [`Good.Dirichlet.Stmt`](PlanarDrift/Statements/Good/Dirichlet.lean#L33) | [`Good/AssemblyBasic.lean`](PlanarDrift/Proofs/Good/AssemblyBasic.lean#L169) |
| Proposition 4.7: Harnack inequality | [`Good.HarnackSquare.Stmt`](PlanarDrift/Statements/Good/Harnack.lean#L41) | [`Good/AssemblyBasic.lean`](PlanarDrift/Proofs/Good/AssemblyBasic.lean#L137) |
| Proposition 4.8: oscillation of the density | [`Density.Oscillation.Stmt`](PlanarDrift/Statements/Density/Main.lean#L34) | [`Density/AssemblyDensity.lean`](PlanarDrift/Proofs/Density/AssemblyDensity.lean#L246) |
| Proposition 4.9: moments | [`Density.Moments.Stmt`](PlanarDrift/Statements/Density/Main.lean#L51) | [`Density/AssemblyMoments.lean`](PlanarDrift/Proofs/Density/AssemblyMoments.lean#L184) |
| Proposition 4.10: the residual | [`Residual.NextScale.Stmt`](PlanarDrift/Statements/Residual/Main.lean#L32) | [`Residual/Assembly.lean`](PlanarDrift/Proofs/Residual/Assembly.lean#L208) |
| Proposition 4.11: the excess | [`Excess.NextScale.Stmt`](PlanarDrift/Statements/Excess/Main.lean#L25) | [`Excess/AssemblyGoal.lean`](PlanarDrift/Proofs/Excess/AssemblyGoal.lean#L311) |
| Lemma 3.1: the gauge | [`Good.GaugePrimal.Stmt`](PlanarDrift/Statements/Good/Gauge.lean#L39) | [`Good/Exit/GaugeEquations.lean`](PlanarDrift/Proofs/Good/Exit/GaugeEquations.lean#L201) |
| Lemma 3.2: the covariance of the residual | [`Covariance.Stmt`](PlanarDrift/Statements/Model/Covariance.lean#L92) | [`Model/SetupCovariance.lean`](PlanarDrift/Proofs/Model/SetupCovariance.lean#L151) |

The [correspondence with the paper](docs/correspondence.md) continues this table for all results.

## How close it is to the paper

The proof has the architecture of the paper: the same gauge, the same induction, and the same propositions. It is not a translation line by line. The paper uses Fourier analysis at several places, for example the Floquet–Bloch decomposition in §7.3, and the Lean uses Neumann series and integration by parts there. The paper follows the particle, and the Lean uses resolvents.
A few internal statements are weaker than in the paper, because the main theorems need no more: the bounds (4.3) of the derivatives are omitted, and Proposition 4.6 has the norm of $L^2$ in place of $H^{3/4}$. The page [Differences from the paper](docs/differences.md) lists all major differences and says which statements of the paper Lean has not checked.

## What the theorems say

The page [The main theorems](docs/theorems.md) explains the formal statements in words and lists the five places where a choice had to be made in reading the paper. The main ones:

- The drift is any random field, on any probability space, with $|\mathbf b|\leq1$ and the assumptions (P1)–(P4) of the paper.
- Theorem A contains the existence and uniqueness of the solutions of both Dirichlet problems. The random length depends on the drift only, and not on the data.
- Theorem B contains the existence and uniqueness of the diffusion, for every realization of the drift and every starting point, as a solution of the martingale problem.
- Theorem C contains the existence of the first eigenvalue of the domain. The limit superior is taken over all real numbers $R$.
- All these theorems hold with the same $\eta_0$ and the same number $\bar{\mathbf a}$. This is a statement of its own, `MainTheorems.Stmt`.
- The constants depend only on the law of the drift, and on the domain where the paper says so. They do not depend on the realization, the scale or the data.

## How it is checked

- **Build.** Lean checks every proof when the library is built.
- **Sources.** [`scripts/check-sources.py`](scripts/check-sources.py) checks that the code contains no `sorry`, no axiom and no option which bypasses the kernel.
- **Axioms.** [`scripts/check-axioms.py`](scripts/check-axioms.py) asks Lean for the axioms of each result of the table.
- **Comparator.** [`Comparator/Main/Challenge.lean`](Comparator/Main/Challenge.lean) states Theorems A, B and C and the estimate (1.3) in one file of about 580 lines. It imports only Mathlib and contains every definition which the statements need. Its one `sorry`, in place of the proof, is intentional.
  [`Solution.lean`](Comparator/Main/Solution.lean) proves the same statement from the library, with the help of [`SolutionBasic.lean`](Comparator/Main/SolutionBasic.lean). The program `lake comparator` checks that the two statements agree and that the proof uses only the standard axioms. Then it replays the proof in Lean's kernel and in two independent kernels, NanoDa and con-ron.

The workflows [Build and verify](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/build.yml) and [Comparator](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/comparator.yml) repeat these checks on GitHub.

**What no machine checks.** That the formal statements express the theorems of the paper is a matter of reading. AI agents who had not written the statements compared them with the paper, clause by clause. The Challenge file is made for readers who want to do this themselves.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects the version of Lean. Mathlib, [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and
[MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) are pinned to exact commits in `lakefile.lean`.

```bash
git clone https://github.com/scottnarmstrong/drift-problem-2d && cd drift-problem-2d/lean
lake exe cache get                  # Mathlib, already compiled
lake build PlanarDrift Comparator
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh        # needs bubblewrap
```

## Organization

| | |
|---|---|
| [`PlanarDrift/Defs`](PlanarDrift/Defs) | definitions |
| [`PlanarDrift/Statements`](PlanarDrift/Statements) | the statements of the theorems, propositions and lemmas, as definitions `X.Stmt : Prop`, by section of the paper |
| [`PlanarDrift/Proofs`](PlanarDrift/Proofs) | their proofs, as theorems `X.proof : X.Stmt` |
| [`PlanarDrift/Bridge`](PlanarDrift/Bridge) | what is used from CoarseGraining |
| [`Comparator`](Comparator) | the independent statement and its proof from the library |
| [`docs`](docs) | documentation |
| [`scripts`](scripts) | the checks |

Many proofs are first given as `X.proof_of`, with the statements which they use as hypotheses. The files in `Proofs/Closing` insert the proofs of these hypotheses.

In the comments of the code, numbers such as Lemma 7.5, (7.20) or §7.5 are those of the paper. Names such as `u.s7.exit`, `x.CU.local` or `b.hoeffding` belong to facts which have no number in the paper: steps inside a proof (`u`), definitions (`x`) and background from the literature (`b`). The [correspondence](docs/correspondence.md) lists them.
