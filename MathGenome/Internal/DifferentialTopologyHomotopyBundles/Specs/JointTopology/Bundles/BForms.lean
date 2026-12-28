import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

/-! TOP-06 chapter 5. Intrinsic forms in fixed coefficient coordinates. -/
namespace JointTopology.Bundles.FormData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds.ModelData
noncomputable section
universe u

variable {n m d r k l : ℕ} {M N G P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G] [Group G]
  [TopologicalSpace P] {a b : SmoothManifolds.ModelKind}
  {S : Manifold n a M} {T : Manifold m b N}
  {L : Manifold d .euclidean G}

/-- Forms with coefficients in a real vector space in r linear coordinates. -/
abbrev VectorForm (S : Manifold n a M) (r k : ℕ) := Fin r → smoothFormValue S k

def vectorDerivative (α : VectorForm S r k) : VectorForm S r (k+1) :=
  fun i => exteriorDerivativeValue S k (α i)

def vectorPullback (f : M → N) (hf : IsSmooth S T f) (α : VectorForm T r k) :
    VectorForm S r k :=
  fun i => pullbackValue f hf k (α i)

/-- Coordinates of T₁G are those used by PrincipalConnection. -/
abbrev LieForm (S : Manifold n a M) (_L : Manifold d .euclidean G) (k : ℕ) :=
  VectorForm S d k

def lieBasisVector (L : Manifold d .euclidean G) (i : Fin d) : PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm (Pi.single i 1)

def formBracket (H : LieStructure L) (α : LieForm S L k) (β : LieForm S L l) :
    LieForm S L (k+l) :=
  fun t => ∑ i : Fin d, ∑ j : Fin d,
    (principalLieCoordinates L (principalLieBracket H
      (lieBasisVector L i) (lieBasisVector L j)) t) • wedgeValue (α i) (β j)

/-- The slots can have different degrees. For zero slots the sole summand
is the constant coefficient times the exterior unit. -/
def multilinearWedge {q : ℕ}
    (Q : MultilinearMap ℝ (fun _ : Fin q => PrincipalLieAlgebra L) ℝ)
    (degrees : Fin q → ℕ) (α : (i : Fin q) → LieForm S L (degrees i)) :
    smoothFormValue S (∑ i, degrees i) :=
  ∑ j : Fin q → Fin d, Q (fun i => lieBasisVector L (j i)) •
    Specs.Geo0702.Euler.Pfaffian.wedgeProductValue (S := S) degrees (fun i => α i (j i))

/-- Only the degree index is transported. A stays on the left. -/
def covariantDerivative (H : LieStructure L) (A : LieForm S L 1) (η : LieForm S L k) :
    LieForm S L (k+1) :=
  vectorDerivative η + cast (congrArg (LieForm S L) (Nat.add_comm 1 k)) (formBracket H A η)

def localCurvature (H : LieStructure L) (A : LieForm S L 1) : LieForm S L 2 :=
  fun i => exteriorDerivativeValue S 1 (A i) + (1 / 2 : ℝ) • formBracket H A A i

variable {X : Manifold n .euclidean M} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle X L H P)

abbrev Connection := PrincipalConnection B
abbrev fundamental := principalFundamental B
abbrev horizontal := horizontalSpace B
abbrev curvature := principalCurvature B

structure LocalSection (U : Set M) (hU : IsOpen U) where
  toFun : U → P
  projects : ∀ x : U, B.proj (toFun x) = x.val
  smooth : IsSmooth (openManifold X U hU) B.totalManifold toFun

def localForm (ω : Connection B) {U : Set M} {hU : IsOpen U} (s : LocalSection B U hU) :
    LieForm (openManifold X U hU) L 1 :=
  vectorPullback s.toFun s.smooth ω.form

end
end JointTopology.Bundles.FormData

namespace JointTopology.Bundles.FormExpected
noncomputable section
abbrev VectorFormType := type_of% @FormData.VectorForm
abbrev VectorFormValue : VectorFormType := @FormData.VectorForm
abbrev vectorDerivativeType := type_of% @FormData.vectorDerivative
abbrev vectorDerivativeValue : vectorDerivativeType := @FormData.vectorDerivative
abbrev vectorPullbackType := type_of% @FormData.vectorPullback
abbrev vectorPullbackValue : vectorPullbackType := @FormData.vectorPullback
abbrev LieFormType := type_of% @FormData.LieForm
abbrev LieFormValue : LieFormType := @FormData.LieForm
abbrev lieBasisVectorType := type_of% @FormData.lieBasisVector
abbrev lieBasisVectorValue : lieBasisVectorType := @FormData.lieBasisVector
abbrev formBracketType := type_of% @FormData.formBracket
abbrev formBracketValue : formBracketType := @FormData.formBracket
abbrev multilinearWedgeType := type_of% @FormData.multilinearWedge
abbrev multilinearWedgeValue : multilinearWedgeType := @FormData.multilinearWedge
abbrev covariantDerivativeType := type_of% @FormData.covariantDerivative
abbrev covariantDerivativeValue : covariantDerivativeType := @FormData.covariantDerivative
abbrev localCurvatureType := type_of% @FormData.localCurvature
abbrev localCurvatureValue : localCurvatureType := @FormData.localCurvature
abbrev ConnectionType := type_of% @FormData.Connection
abbrev ConnectionValue : ConnectionType := @FormData.Connection
abbrev fundamentalType := type_of% @FormData.fundamental
abbrev fundamentalValue : fundamentalType := @FormData.fundamental
abbrev horizontalType := type_of% @FormData.horizontal
abbrev horizontalValue : horizontalType := @FormData.horizontal
abbrev curvatureType := type_of% @FormData.curvature
abbrev curvatureValue : curvatureType := @FormData.curvature
abbrev LocalSectionType := type_of% @FormData.LocalSection
abbrev LocalSectionValue : LocalSectionType := @FormData.LocalSection
abbrev localFormType := type_of% @FormData.localForm
abbrev localFormValue : localFormType := @FormData.localForm
end
end JointTopology.Bundles.FormExpected
