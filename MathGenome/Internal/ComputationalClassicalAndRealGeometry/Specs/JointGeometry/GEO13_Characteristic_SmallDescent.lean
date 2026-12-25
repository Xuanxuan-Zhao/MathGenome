import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic

/-! Characteristic numbers on the small geometric bordism quotient. -/

namespace JointGeometry.Characteristic.SmallDescentSpecs

noncomputable section

open CategoryTheory
open SmoothManifolds (ModelKind)
open JointGeometry.Smooth (Manifold boundary IsClosedManifold HasInducedBoundaryCharts)
open JointGeometry.Characteristic.Specs (tangentClass characteristicNumber)
open JointGeometry.Homology.Specs (HC cohomologyFunctor)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)
open _root_.Specs.JointGeometry.GEO13_Bordism
  (Representative onePiece emptyValue sumValue)
open _root_.Specs.JointGeometry.GEO13_BordismGroup (NValue classOfValue)
open scoped BigOperators

abbrev representativeNumber_type :=
  ∀ {d : ℕ}, Nat.Partition d → Representative d → F₂

/-- Sum the tangent characteristic numbers of the closed pieces. -/
def representativeNumber_value : representativeNumber_type :=
  fun {d} lam A => ∑ i : Fin A.count, @characteristicNumber d (A.piece i).kind (A.piece i).points (A.piece i).topology
      (A.piece i).atlas (A.piece i).closed lam

def representativeNumber_eq_characteristicNumber_type : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {Y : Type} [TopologicalSpace Y] (T : Manifold d a Y)
    (hT : IsClosedManifold T) (A : Representative d)
    (_D : (onePiece T).Diffeomorph A.manifold) (lam : Nat.Partition d),
    representativeNumber_value lam A = characteristicNumber T hT lam

/-- The geometric input: the characteristic class of the induced boundary
atlas is the restriction of an ambient class in the partition's degree. -/
def boundaryExtension_type : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {W : Type} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold (d + 1) a W) (T : Manifold d .euclidean (boundary S)),
    HasInducedBoundaryCharts (d + 1) S T → ∀ lam : Nat.Partition d,
    ∃ c : HC F₂ (TopCat.of W) (d : ℤ),
      tangentClass T lam d =
        (cohomologyFunctor F₂ (d : ℤ)).map (boundaryPair W (boundary S)).inclusion.op c

/-- The linear map on the geometric quotient evaluates to the coded
representative's characteristic number on every representative. -/
def representativeNumber_descends_of_boundary_extension_type : Prop :=
  boundaryExtension_type →
    ∀ (d : ℕ) (lam : Nat.Partition d) (G : AddCommGroup (NValue d)),
      letI := G
      ∀ [Module F₂ (NValue d)],
        classOfValue (emptyValue d) = 0 →
        (∀ A B : Representative d,
          classOfValue (sumValue A B) = classOfValue A + classOfValue B) →
        ∃ L : NValue d →ₗ[F₂] F₂,
          ∀ A, L (classOfValue A) = representativeNumber_value lam A

def bordismFunctional_of_boundary_extension_type : Prop :=
  boundaryExtension_type → Specs.bordismFunctional_type.{0}

end

end JointGeometry.Characteristic.SmallDescentSpecs
