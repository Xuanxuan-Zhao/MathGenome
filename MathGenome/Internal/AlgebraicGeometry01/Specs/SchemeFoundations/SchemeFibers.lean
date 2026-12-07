import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Div
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineFiberProducts

/-! Scheme fibres, geometric fibres, and the double fibre of the squaring map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.SchemeFibers

noncomputable section

def fiberType :=
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → S → Scheme.{u}

def fiberValue : fiberType.{u} :=
  fun f s => f.fiber s

def fiberInclusionType :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S), fiberValue f s ⟶ X

def fiberInclusionValue : fiberInclusionType.{u} :=
  fun f s => f.fiberι s

def fiberProjectionType :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S), fiberValue f s ⟶ Spec (S.residueField s)

def fiberProjectionValue : fiberProjectionType.{u} :=
  fun f s => f.fiberToSpecResidueField s

def fiber_isPullback : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S),
    IsPullback (fiberInclusionValue f s) (fiberProjectionValue f s)
      f (S.fromSpecResidueField s)

def geometricFiberType :=
  ∀ {X S : Scheme.{u}} (_f : X ⟶ S) (s : S) (L : Type u) [Field L]
    [Algebra (S.residueField s) L] [IsAlgClosure (S.residueField s) L], Scheme.{u}

def geometricFiberValue : geometricFiberType.{u} :=
  fun {_ S} f s L _ _ _ => pullback (fiberProjectionValue f s)
    (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) L)))

def geometric_fiber_comparison : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S) (L : Type u) [Field L]
    [Algebra (S.residueField s) L] [IsAlgClosure (S.residueField s) L],
    let g := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) L))
    ∃ e : geometricFiberValue f s L ≅ pullback f (g ≫ S.fromSpecResidueField s),
      e.hom ≫ pullback.fst _ _ = pullback.fst (fiberProjectionValue f s) g ≫
        fiberInclusionValue f s ∧
      e.hom ≫ pullback.snd _ _ = pullback.snd (fiberProjectionValue f s) g

def fiber_homeomorphism : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S),
    ∃ e : fiberValue f s ≃ₜ (f ⁻¹' {s}),
      ∀ x, (e x).1 = fiberInclusionValue f s x

/-- The affine residue field with its canonical algebra structure over the base ring. -/
abbrev affineResidueMap {A : CommRingCat.{u}} (p : PrimeSpectrum A) :
    A ⟶ CommRingCat.of p.asIdeal.ResidueField :=
  CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)

open AffineFiberProducts in
/-- The comparison respects both projections, using the standard identification of
the stalk residue field of an affine scheme with the residue field of its prime. -/
def affine_fiber : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (p : PrimeSpectrum A),
    ∃ e : fiberValue (Spec.map f) p ≅ tensorSpectrum f (affineResidueMap p),
      e.hom ≫ fst f (affineResidueMap p) = fiberInclusionValue (Spec.map f) p ∧
      e.hom ≫ snd f (affineResidueMap p) ≫ Spec.map (Scheme.Spec.residueFieldIso A p).hom =
        fiberProjectionValue (Spec.map f) p

/-- The ring identification is over B, with B acting by the left tensor factor
and by the composite from B to its localization and then to the quotient. -/
def affine_fiber_localized_quotient : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (p : PrimeSpectrum A),
    letI : Algebra A B := f.hom.toAlgebra
    let Bp := Localization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl)
    let J := (p.asIdeal.map (algebraMap A B)).map (algebraMap B Bp)
    Nonempty (B ⊗[A] p.asIdeal.ResidueField ≃ₐ[B] Bp ⧸ J)

/-- In this example the single polynomial type models the two copies k[u] and k[t]. -/
abbrev squaringRingMap (k : Type u) [Field k] :
    CommRingCat.of (Polynomial k) ⟶ CommRingCat.of (Polynomial k) :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2))

abbrev origin (k : Type u) [Field k] : Spec (CommRingCat.of (Polynomial k)) :=
  PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) (IsLocalRing.closedPoint k)

abbrev squareIdeal (k : Type u) [Field k] : Ideal (Polynomial k) :=
  Ideal.span {Polynomial.X ^ 2}

def origin_ideal : Prop :=
  ∀ (k : Type u) [Field k], (origin k).asIdeal = Ideal.span {Polynomial.X}

def squaring_fiber : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : fiberValue (Spec.map (squaringRingMap k)) (origin k) ≅
        Spec (CommRingCat.of (Polynomial k ⧸ squareIdeal k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (squareIdeal k))) =
        fiberInclusionValue (Spec.map (squaringRingMap k)) (origin k)

def squaring_fiber_nilpotent : Prop :=
  ∀ (k : Type u) [Field k],
    let t := Ideal.Quotient.mk (squareIdeal k) Polynomial.X
    t ≠ 0 ∧ t ^ 2 = 0

/-- Both copies of the affine line are reduced, and the fibre at the origin is nonreduced. -/
def squaring_fiber_nonreduced : Prop :=
  ∀ (k : Type u) [Field k],
    IsReduced (Spec (CommRingCat.of (Polynomial k))) ∧
    ¬ IsReduced (fiberValue (Spec.map (squaringRingMap k)) (origin k))

end

end Specs.SchemeFoundations.SchemeFibers
