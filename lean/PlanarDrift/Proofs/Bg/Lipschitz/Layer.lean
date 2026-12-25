module

public import PlanarDrift.Proofs.Bg.LipLayerStrong.Main

/-! Target `Bg.LipLayer`, nodes `b.lip.layer` and `b.lip.weighted` (§8.2): the exponents
`0 ≤ s < 1` of `Bg.LipLayerStrong`. -/

public section

namespace PlanarDrift

theorem Bg.LipLayer.proof : Bg.LipLayer.Stmt := fun U hU s hs0 hs1 =>
  Bg.LipLayerStrong.proof U hU s hs0 (hs1.trans one_lt_two)

end PlanarDrift
