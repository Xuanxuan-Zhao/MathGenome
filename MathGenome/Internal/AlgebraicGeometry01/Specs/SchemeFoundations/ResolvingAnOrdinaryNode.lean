import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupIntersectionFormulas

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal)
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointIdeal exceptional)
open Specs.SchemeFoundations.PointBlowupIntersectionFormulas
  (PureSurface blowupScheme projection strictTransformIdeal)

universe u

namespace Specs.SchemeFoundations.ResolvingAnOrdinaryNode

noncomputable section

/-- The ground-field structure on the ring of sections of an affine open. -/
abbrev sectionsAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.affineOpens) : Algebra k Γ(X, U.1) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra

/-- Affine data for the node, choosing the two distinct linear factors of
its quadratic initial form as the coordinate axes. Thus the equation is
`x₀ x₁` modulo the cube of the point ideal. -/
structure TangentCoordinates {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (p : X) (I : X.IdealSheafData) where
  U : X.affineOpens
  mem_U : p ∈ U.1
  x : Fin 2 → Γ(X, U.1)
  equation : Γ(X, U.1)
  etale : letI := sectionsAlgebra s U
    (MvPolynomial.aeval (R := k) x).toRingHom.Etale
  center : (pointIdeal p).ideal U = Ideal.span (Set.range x)
  curve : I.ideal U = Ideal.span {equation}
  initial : equation - x 0 * x 1 ∈ (pointIdeal p).ideal U ^ 3

variable {k : Type u} [Field k] {X : Scheme.{u}}
  {s : X ⟶ Spec (.of k)} {p : X} {I : X.IdealSheafData}

/-- The actual degree-zero Rees chart at a tangent coordinate. -/
abbrev NodeChart (C : TangentCoordinates s p I) (i : Fin 2) :=
  chartAlgebra ((pointIdeal p).ideal C.U) (C.x i)

/-- The exceptional coordinate in the chart at the corresponding tangent axis. -/
abbrev exceptionalCoordinate (C : TangentCoordinates s p I) (i : Fin 2) :
    NodeChart C i :=
  algebraMap Γ(X, C.U.1) (NodeChart C i) (C.x i)

/-- The structure map of the schematic strict transform. -/
abbrev strictTransformStructure (s : X ⟶ Spec (.of k)) (p : X) (I : X.IdealSheafData) :=
  (strictTransformIdeal p I).subschemeι ≫ projection p ≫ s

/-- The strict transform on the actual two Rees charts is obtained by
removing the exceptional square. Its reduction in the ratio coordinate
is the variable on each affine exceptional line. -/
def nodeChartEquationsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X)
    (p : X) (hp : IsClosed ({p} : Set X)) (I : X.IdealSheafData)
    (C : TangentCoordinates s p I),
    ∃ j : ∀ i : Fin 2, Spec (.of (NodeChart C i)) ⟶ blowupScheme p,
      (∀ z : blowupScheme p, projection p z ∈ C.U.1 → ∃ i, z ∈ Set.range (j i)) ∧
      ∀ i : Fin 2,
        let B := NodeChart C i
        let a := exceptionalCoordinate C i
        let R := Γ(X, C.U.1)
        let J : Ideal B := Ideal.span {a}
        IsOpenImmersion (j i) ∧
        j i ≫ projection p =
          Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ C.U.2.fromSpec ∧
        (exceptional p).comap (j i) = affineIdeal (.of B) J ∧
        ∃ (t g : B) (e : B ⧸ J ≃+* Polynomial k),
          a * t = algebraMap R B (C.x (1 - i)) ∧
          e (Ideal.Quotient.mk J t) = Polynomial.X ∧
          (∀ c : k, e (Ideal.Quotient.mk J (algebraMap R B ((sectionsAlgebra s C.U).algebraMap c))) =
            Polynomial.C c) ∧
          algebraMap R B C.equation = a ^ 2 * g ∧
          (strictTransformIdeal p I).comap (j i) = affineIdeal (.of B) (Ideal.span {g}) ∧
          e (Ideal.Quotient.mk J g) = Polynomial.X ∧
          (e (Ideal.Quotient.mk J g)).derivative.eval 0 ≠ 0

/-- The two points of the actual strict transform over the node are distinct
and its ground-field morphism is smooth locally at each of them. -/
def resolvesOrdinaryNodeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X)
    (p : X) (hp : IsClosed ({p} : Set X)) (I : X.IdealSheafData),
    Nonempty (TangentCoordinates s p I) →
    let T := strictTransformIdeal p I
    let f := strictTransformStructure s p I
    ∃ b : Fin 2 → T.subscheme,
      Function.Injective b ∧
      (∀ z : T.subscheme, projection p (T.subschemeι z) = p ↔ z ∈ Set.range b) ∧
      ∀ i, ∃ (V : T.subscheme.Opens) (_ : b i ∈ V), Smooth (V.ι ≫ f)

end

end Specs.SchemeFoundations.ResolvingAnOrdinaryNode
