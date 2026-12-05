import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamCoverExactSequence
import Mathlib.Algebra.Exact.Basic

/-! The natural de Rham Mayer–Vietoris sequence of a labeled open cover. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo06.DeRhamMayerVietoris

open CategoryTheory
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.DeRhamData _root_.SmoothManifolds.MayerVietorisData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus OpenSubset)

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  {K : Calculus C B} {O : OpenCover M}

/-- Project both closed forms from a closed pair and take their classes. -/
def pairClass (A B : Cochain.{u}) (k : ℕ) (x : (A.prod B).closed k) :
    A.H k × B.H k :=
  (A.classOf k ((ChainMap.fst A B).onClosed k x),
   B.classOf k ((ChainMap.snd A B).onClosed k x))

/-- The maps on ordinary de Rham cohomology, with the middle group written
as the direct sum of the cohomologies of the two open submanifolds. -/
structure LongExactSequence (D : CoverComplex K O) where
  restriction : ∀ k, K.Cohomology k →ₗ[ℝ] (D.onU.complex.H k × D.onV.complex.H k)
  difference : ∀ k, (D.onU.complex.H k × D.onV.complex.H k) →ₗ[ℝ] D.onOverlap.complex.H k
  connecting : ∀ k, D.onOverlap.complex.H k →ₗ[ℝ] K.Cohomology (k+1)
  restriction_class : ∀ k (x : K.closed k),
    restriction k (K.classOf k x) =
      pairClass D.onU.complex D.onV.complex k (D.sequence.r.onClosed k x)
  difference_class : ∀ k (y : (D.onU.complex.prod D.onV.complex).closed k),
    difference k (pairClass D.onU.complex D.onV.complex k y) =
      D.onOverlap.complex.classOf k (D.sequence.q.onClosed k y)
  connecting_class : IsConnecting D.sequence connecting
  injective_zero : Function.Injective (restriction 0)
  exact_middle : ∀ k, Function.Exact (restriction k) (difference k)
  exact_overlap : ∀ k, Function.Exact (difference k) (connecting k)
  exact_global : ∀ k, Function.Exact (connecting k) (restriction (k+1))

def sequence_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : Calculus C B} {O : OpenCover M} (D : CoverComplex K O),
    Nonempty (LongExactSequence D)

/-- Existence for every smooth manifold and every pair of open sets covering it. -/
def cover_long_exactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (O : OpenCover M),
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k) (K : CanonicalCalculus C B)
      (D : CoverComplex K.val O), Nonempty (LongExactSequence D)

/-- Every lift has a unique closed descending derivative. Its class is
the value of the connecting map on the class of the overlap form. -/
def connecting_liftType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : Calculus C B} {O : OpenCover M} {D : CoverComplex K O} (L : LongExactSequence D)
    (k : ℕ) (γ : D.onOverlap.complex.closed k),
    (∃ b, D.sequence.q.map k b = γ.val) ∧
    ∀ b, D.sequence.q.map k b = γ.val →
      ∃! θ : K.closed (k+1),
        D.sequence.r.map (k+1) θ.val = (D.onU.complex.prod D.onV.complex).d k b ∧
        L.connecting k (D.onOverlap.complex.classOf k γ) = K.classOf (k+1) θ

/-- Cohomology of restricted sections identifies with the intrinsic
de Rham quotient of the induced smooth structure on the open set. -/
def open_cohomology_comparisonType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (_K : CanonicalCalculus C B) (U : TopologicalSpace.Opens M)
    (R : OpenSubset S U U.isOpen) (C' : CotangentBundle R.manifold)
    (B' : ∀ k, FormBundle C' k) (J : CanonicalCalculus C' B')
    (D : OpenCalculus C B U),
    ∃ P : ChainMap D.complex (globalComplex J.val),
      (∀ k, Function.Bijective (P.map k)) ∧
      (∀ k (ω : D.complex.Obj k), (P.map k ω).val =
        FormPullback.smoothPullbackValue R.manifold S Subtype.val R.smooth_inclusion
          (zeroExtend (D.field k ω))) ∧
      ∃ e : ∀ k, D.complex.H k ≃ₗ[ℝ] J.val.Cohomology k,
        IsInduced P (fun k => (e k).toLinearMap)

/-- Negative-degree cohomology of an open set is the zero real vector space. -/
def cohomologyTerm (A : Cochain.{u}) : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (A.H k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

def middleTerm (D : CoverComplex K O) : ℤ → ModuleCat.{u} ℝ
  | .ofNat k => ModuleCat.of ℝ (D.onU.complex.H k × D.onV.complex.H k)
  | .negSucc _ => ModuleCat.of ℝ (ULift.{u} (Fin 0) → ℝ)

namespace LongExactSequence

variable {D : CoverComplex K O} (L : LongExactSequence D)

def restrictionZ : ∀ i, DeRhamComplex.cohomologyTerm K i ⟶ middleTerm D i
  | .ofNat k => ModuleCat.ofHom (L.restriction k)
  | .negSucc _ => 0

def differenceZ : ∀ i, middleTerm D i ⟶ cohomologyTerm D.onOverlap.complex i
  | .ofNat k => ModuleCat.ofHom (L.difference k)
  | .negSucc _ => 0

def connectingZ : ∀ i, cohomologyTerm D.onOverlap.complex i ⟶ DeRhamComplex.cohomologyTerm K (i+1)
  | .ofNat k => ModuleCat.ofHom (L.connecting k)
  | .negSucc _ => 0

end LongExactSequence

def integer_exactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : Calculus C B} {O : OpenCover M} {D : CoverComplex K O} (L : LongExactSequence D)
    (i : ℤ),
    Function.Exact (L.restrictionZ i).hom (L.differenceZ i).hom ∧
    Function.Exact (L.differenceZ i).hom (L.connectingZ i).hom ∧
    Function.Exact (L.connectingZ i).hom (L.restrictionZ (i+1)).hom

section Naturality

variable {m : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold m b N} {A : CotangentBundle T} {E : ∀ k, FormBundle A k}
  {J : Calculus A E} {Q : OpenCover N} {D : CoverComplex K O} {G : CoverComplex J Q}
  {f : M → N} {hf : IsSmoothMap S T f} {hU : Set.MapsTo f O.U Q.U}
  {hV : Set.MapsTo f O.V Q.V}

/-- All three squares commute with the maps induced by the genuine
pullbacks on closed representatives, in the contravariant direction. -/
structure Natural
    (P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV)
    (L : LongExactSequence D) (L' : LongExactSequence G) where
  global : ∀ k, J.Cohomology k →ₗ[ℝ] K.Cohomology k
  middle : ∀ k, (G.onU.complex.H k × G.onV.complex.H k) →ₗ[ℝ]
    (D.onU.complex.H k × D.onV.complex.H k)
  overlap : ∀ k, G.onOverlap.complex.H k →ₗ[ℝ] D.onOverlap.complex.H k
  global_class : IsInduced P.morphism.left global
  middle_class : ∀ k (x : (G.onU.complex.prod G.onV.complex).closed k),
    middle k (pairClass G.onU.complex G.onV.complex k x) =
      pairClass D.onU.complex D.onV.complex k (P.morphism.middle.onClosed k x)
  overlap_class : IsInduced P.morphism.right overlap
  restriction_comm : ∀ k x, middle k (L'.restriction k x) = L.restriction k (global k x)
  difference_comm : ∀ k y, overlap k (L'.difference k y) = L.difference k (middle k y)
  connecting_comm : ∀ k z, global (k+1) (L'.connecting k z) = L.connecting k (overlap k z)

def naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {O : OpenCover M} {Q : OpenCover N}
    {D : CoverComplex K O} {G : CoverComplex J Q} (L : LongExactSequence D)
    (L' : LongExactSequence G) (f : M → N) (hf : IsSmoothMap S T f)
    (hU : Set.MapsTo f O.U Q.U) (hV : Set.MapsTo f O.V Q.V)
    (P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV),
    Nonempty (Natural P L L')

def naturality_existsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {O : OpenCover M} {Q : OpenCover N}
    {D : CoverComplex K O} {G : CoverComplex J Q} (L : LongExactSequence D)
    (L' : LongExactSequence G) (f : M → N) (hf : IsSmoothMap S T f)
    (hU : Set.MapsTo f O.U Q.U) (hV : Set.MapsTo f O.V Q.V),
    ∃ P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV,
      Nonempty (Natural P L L')

namespace Natural

variable {P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV}
  {L : LongExactSequence D} {L' : LongExactSequence G} (F : Natural P L L')

def globalZ : ∀ i, DeRhamComplex.cohomologyTerm J i ⟶ DeRhamComplex.cohomologyTerm K i
  | .ofNat k => ModuleCat.ofHom (F.global k)
  | .negSucc _ => 0

def middleZ : ∀ i, middleTerm G i ⟶ middleTerm D i
  | .ofNat k => ModuleCat.ofHom (F.middle k)
  | .negSucc _ => 0

def overlapZ : ∀ i, cohomologyTerm G.onOverlap.complex i ⟶ cohomologyTerm D.onOverlap.complex i
  | .ofNat k => ModuleCat.ofHom (F.overlap k)
  | .negSucc _ => 0

end Natural

def integer_naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : Calculus C B} {J : Calculus A E} {O : OpenCover M} {Q : OpenCover N}
    {D : CoverComplex K O} {G : CoverComplex J Q} {L : LongExactSequence D}
    {L' : LongExactSequence G} {f : M → N} {hf : IsSmoothMap S T f}
    {hU : Set.MapsTo f O.U Q.U} {hV : Set.MapsTo f O.V Q.V}
    {P : CoverPullback D G f (TangentDifferential.differentialValue S T f hf) hU hV}
    (F : Natural P L L') (i : ℤ),
    L'.restrictionZ i ≫ F.middleZ i = F.globalZ i ≫ L.restrictionZ i ∧
    L'.differenceZ i ≫ F.overlapZ i = F.middleZ i ≫ L.differenceZ i ∧
    L'.connectingZ i ≫ F.globalZ (i+1) = F.overlapZ i ≫ L.connectingZ i

end Naturality

end Specs.Geo06.DeRhamMayerVietoris
