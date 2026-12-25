module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.Resolvent.Poly
public import PlanarDrift.Proofs.Model.Resolvent.Solves
public import PlanarDrift.Proofs.Process.Assembly
public import PlanarDrift.Proofs.Process.Law.Measurable
public import PlanarDrift.Proofs.Process.Law.Resolvent
public import PlanarDrift.Proofs.Process.Particle.C0
public import PlanarDrift.Proofs.Process.Particle.Dynkin
public import PlanarDrift.Proofs.Process.Particle.Markov
public import PlanarDrift.Proofs.Process.Particle.Moments
public import PlanarDrift.Proofs.Process.Particle.ParticleLaw
public import PlanarDrift.Proofs.Process.Particle.ResolventUnique
public import PlanarDrift.Proofs.Process.Particle.Running
public import PlanarDrift.Proofs.Process.Particle.Unique
public import PlanarDrift.Proofs.Process.Semigroup.C0Resolvent
public import PlanarDrift.Proofs.Process.Semigroup.PathKernel
public import PlanarDrift.Statements.Process.Particle
public import PlanarDrift.Statements.Process.Resolvent

/-! The statements of `Statements/Process`, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Process.ResolventLaw.proof : Process.ResolventLaw.Stmt :=
  Process.ResolventLaw.proof_of Resolvent.Law.proof Resolvent.Solves.proof Resolvent.Poly.proof

theorem Process.ResolventLawUnique.proof : Process.ResolventLawUnique.Stmt :=
  Process.ResolventLawUnique.proof_of Process.ResolventLaw.proof Bg.YukawaBasic.proof
    Bg.YukawaConv.proof

theorem Process.ParticleUnique.proof : Process.ParticleUnique.Stmt :=
  Process.ParticleUnique.proof_of Process.ResolventLawUnique.proof

theorem Process.ResolventC0.proof : Process.ResolventC0.Stmt :=
  Process.ResolventC0.proof_of Process.ResolventLaw.proof Process.ResolventLawUnique.proof

theorem Process.TransitionFamily.proof : Process.TransitionFamily.Stmt :=
  Process.TransitionFamily.proof_of Process.ResolventLaw.proof
    Process.ResolventLawMeasurable.proof Process.ResolventC0.proof Bg.C0Resolvent.proof

theorem Process.ParticleKernel.proof : Process.ParticleKernel.Stmt :=
  Process.ParticleKernel.proof_of Process.ResolventLaw.proof Process.TransitionFamily.proof
    Process.Dynkin.proof Process.Moments.proof Bg.PathKernel.proof
    Process.MartingaleOfMarkov.proof Process.ParticleUnique.proof

theorem Process.ResolventFormula.proof : Process.ResolventFormula.Stmt :=
  Process.ResolventFormula.proof_of Process.ResolventLaw.proof Process.ParticleResolventLaw.proof
    Process.ResolventLawUnique.proof

theorem Process.Running.proof : Process.Running.Stmt :=
  Process.Running.proof_of Process.ResolventLaw.proof Process.ResolventLawMeasurable.proof
    Process.ResolventFormula.proof Drift.Law.proof _root_.PlanarDrift.Running.proof

end PlanarDrift
