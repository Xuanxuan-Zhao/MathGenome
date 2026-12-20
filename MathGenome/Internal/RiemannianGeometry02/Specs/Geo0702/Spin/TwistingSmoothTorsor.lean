import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Twisting

namespace Specs.Geo0702.Spin.TwistingSmoothTorsor

open Specs.Geo0702.Spin.Twisting

universe u

/-- The smooth class torsor follows from the smooth bundle-level constructions
and the comparison between twisting and taking the difference. -/
def smoothTorsorOfConstructionsType : Prop :=
  smoothContractBundleType.{u} →
  smoothTwistBundleType.{u} →
  smoothDifferenceBundleType.{u} →
  smoothTwistDifferenceType.{u} →
  smoothTwistingTorsorType.{u}

end Specs.Geo0702.Spin.TwistingSmoothTorsor
