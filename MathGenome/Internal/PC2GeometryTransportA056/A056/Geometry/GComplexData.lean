import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData

noncomputable section
universe u
namespace A056.Geometry.GComplexData

abbrev IsPolytopeComplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Set (Set V)) : Prop :=
  A056.Geometry.IsPolytopeComplex C

abbrev complexSupport {V : Type u}
    (C : Set (Set V)) : Set V :=
  A056.Geometry.complexSupport C

abbrev complexVertices {V : Type u}
    (C : Set (Set V)) : Set V :=
  A056.Geometry.complexVertices C

abbrev complexFaceCount {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Set (Set V)) (k : ℕ) : ℕ :=
  A056.Geometry.complexFaceCount C k

abbrev IsSimplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Set V) : Prop :=
  A056.Geometry.IsSimplex P

abbrev IsSubcomplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D C : Set (Set V)) : Prop :=
  A056.Geometry.IsSubcomplex D C

abbrev IsTriangulation {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Set (Set V)) (P : Set V) : Prop :=
  A056.Geometry.IsTriangulation C P

abbrev IsTriangulationRespecting {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : Set (Set V)) (P : Set V) (faces : Set (Set V)) : Prop :=
  A056.Geometry.IsTriangulationRespecting C P faces

end A056.Geometry.GComplexData
