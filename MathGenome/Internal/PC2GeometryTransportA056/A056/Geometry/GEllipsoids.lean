import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

namespace GEllipsoids

abbrev IsFullBody {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) : Prop :=
  A056.Geometry.IsFullBody K

abbrev IsEllipsoidAt {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (z : V) (Q : Set V) : Prop :=
  A056.Geometry.IsEllipsoidAt z Q

abbrev IsEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Q : Set V) : Prop :=
  A056.Geometry.IsEllipsoid Q

abbrev IsCenteredEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Q : Set V) : Prop :=
  A056.Geometry.IsCenteredEllipsoid Q

abbrev IsJohnEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) : Prop :=
  A056.Geometry.IsJohnEllipsoid K Q

abbrev IsLoewnerEllipsoid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (Q : Set V) : Prop :=
  A056.Geometry.IsLoewnerEllipsoid K Q

abbrev IsContact {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) (x : V) : Prop :=
  A056.Geometry.IsContact K x

abbrev HasMomentDecomposition {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Set V) : Prop :=
  A056.Geometry.HasMomentDecomposition S

abbrev HasContactDecomposition {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (K : ConvexBody V) : Prop :=
  A056.Geometry.HasContactDecomposition K

end GEllipsoids
end A056.Geometry
