import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Regular.RegularSequence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence
open SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SmoothEmbeddingAdjunction

noncomputable section

/-- Pure dimension means that every irreducible component has dimension (d). -/
def PureDimension (Z : Scheme.{u}) (d : ℕ) : Prop :=
  ∀ T ∈ irreducibleComponents Z, topologicalKrullDim T = (d : WithBot ℕ∞)

/-- Projective space over the given field, using the relative projective space of P06. -/
abbrev projective (k : Type u) [Field k] (n : ℕ) :=
  RelativeProjectiveSpace.projectiveSpace (Spec (CommRingCat.of k)) n

/-- A regular closed embedding of codimension (n-d), with equations on
affine neighbourhoods in the ambient space. -/
def RegularEmbedding : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)] [Nonempty Z],
    PureDimension Z d →
    d ≤ n ∧ ∀ z : Z, ∃ U : (projective k n).left.affineOpens, i z ∈ U.1 ∧
      ∃ fs : List Γ((projective k n).left, U.1),
        fs.length = n - d ∧
        Ideal.ofList fs = RingHom.ker (i.app U.1).hom ∧
        RingTheory.Sequence.IsRegular Γ((projective k n).left, U.1) fs

/-- On each preimage of an ambient affine open the conormal sheaf is locally
free of the same rank. -/
def ConormalRank : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)],
    PureDimension Z d → IsLocallyFreeOfRank (conormal i) (n - d)

variable {Z P S : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)

abbrev Middle := (Scheme.Modules.pullback i).obj (relativeDifferentials p)
abbrev Last := relativeDifferentials (i ≫ p)

/-- The conormal and quotient arrows are specified by their effects on universal
differentials, as in LOC09. -/
structure ConormalSequence where
  inclusion : conormal i ⟶ Middle i p
  projection : Middle i p ⟶ Last i p
  zero : inclusion ≫ projection = 0
  exact : (ShortComplex.mk inclusion projection zero).ShortExact
  inclusion_section (U : P.Opens) (r : RingHom.ker (i.app U).hom) :
    inclusion.app (i ⁻¹ᵁ U) (conormalSection i U r) =
      pullSection i (relativeDifferentials p) U ((relativeDifferential p).d r.1)
  projection_section (U : P.Opens) (b : Γ(P, U)) :
    projection.app (i ⁻¹ᵁ U)
      (pullSection i (relativeDifferentials p) U ((relativeDifferential p).d b)) =
      (relativeDifferential (i ≫ p)).d (i.app U b)

/-- The conormal sequence is short exact for the smooth closed embedding. -/
def ShortExactConormalSequence : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)],
    Nonempty (ConormalSequence i (projective k n).hom)

/-- The canonical determinant isomorphisms, characterized by pullback of wedges
and by the ordered conormal-first wedge and dual evaluation formula. -/
structure DeterminantComparison (q : ConormalSequence i p) (n d : ℕ) where
  pullbackForms : (Scheme.Modules.pullback i).obj (relativeDifferentialForms p n) ≅
    exteriorPower (Middle i p) n
  pullbackForms_section (U : P.Opens) (v : Fin n → Γ(relativeDifferentials p, U)) :
    pullbackForms.hom.app (i ⁻¹ᵁ U)
      (pullSection i (relativeDifferentialForms p n) U
        (exteriorProduct (relativeDifferentials p) n U v)) =
      exteriorProduct (Middle i p) n (i ⁻¹ᵁ U)
        (fun j ↦ pullSection i (relativeDifferentials p) U (v j))
  cancelConormal : tensor (exteriorPower (Middle i p) n)
      (exteriorPower (dual (conormal i)) (n - d)) ≅ relativeDifferentialForms (i ≫ p) d
  cancelConormal_section (h : (n - d) + d = n) (U : Z.Opens)
      (a : Fin (n - d) → Γ(conormal i, U)) (b : Fin d → Γ(Middle i p, U))
      (ℓ : Fin (n - d) → HomOn (conormal i) (unit Z) U) :
    cancelConormal.hom.app U
      (tensorSection _ _ U
        (exteriorProduct (Middle i p) n U
          (fun j ↦ Fin.append (fun r ↦ q.inclusion.app U (a r)) b (Fin.cast h.symm j)))
        (exteriorProduct (dual (conormal i)) (n - d) U
          (fun r ↦ (homToSheaf (conormal i) (unit Z)).app (op U) (ℓ r)))) =
      Matrix.det (show Matrix (Fin (n - d)) (Fin (n - d)) Γ(Z, U) from
        fun r s ↦ AdditiveHomOn.apply (ℓ r).val (Over.mk (𝟙 U)) (a s)) •
        (show Γ(exteriorPower (Last i p) d, U) from
          exteriorProduct (Last i p) d U (fun j ↦ q.projection.app U (b j)))

/-- Adjunction for the top differential sheaf, also when (Z) is empty. -/
def Adjunction : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)],
    PureDimension Z d →
    ∃ q : ConormalSequence i (projective k n).hom,
      Nonempty (DeterminantComparison i (projective k n).hom q n d)

end

end Specs.SchemeFoundations.SmoothEmbeddingAdjunction
