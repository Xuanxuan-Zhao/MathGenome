import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
import Batteries.Tactic.OpenPrivate

/-! The second projection in the compact-open path model of a homotopy pullback. -/

noncomputable section

open CategoryTheory Topology
open KTheoryFoundations.TopologyModelSpec (IsWeakEquivalence)

universe u

namespace KTheoryFoundations.PathPullbackProjectionSpec

open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback

def ordinarySecondProjection {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y) :
    PathPullbackSpec.subspace a p ⟶ E :=
  TopCat.ofHom ⟨fun q ↦ q.val.2.1,
    (continuous_fst.comp continuous_snd).comp continuous_subtype_val⟩

def secondProjection {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y) :
    PathPullbackSpec.space a p ⟶ E :=
  @TopCat.ofHom _ _ (PathPullbackSpec.space a p).str E.str ⟨fun q ↦ q.val.2.1,
    (ordinarySecondProjection a p).hom.continuous.comp
      (coarsen (PathPullbackSpec.subspace a p))⟩

def secondProjectionCoordinates : Prop :=
  ∀ {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y) (q : PathPullbackSpec.space a p),
    secondProjection a p q = q.val.2.1

def ordinarySecondProjectionCoordinates : Prop :=
  ∀ {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y) (q : PathPullbackSpec.subspace a p),
    ordinarySecondProjection a p q = q.val.2.1

def secondProjectionWeakEquivalence : Prop :=
  ∀ {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y),
    IsWeakEquivalence a.hom → IsWeakEquivalence (secondProjection a p).hom

def ordinarySecondProjectionWeakEquivalence : Prop :=
  ∀ {X E Y : TopCat.{u}} (a : X ⟶ Y) (p : E ⟶ Y),
    IsWeakEquivalence a.hom → IsWeakEquivalence (ordinarySecondProjection a p).hom

open Lean in
def secondProjectionType := type_of% (@secondProjection)

open Lean in
def ordinarySecondProjectionType := type_of% (@ordinarySecondProjection)

end KTheoryFoundations.PathPullbackProjectionSpec
