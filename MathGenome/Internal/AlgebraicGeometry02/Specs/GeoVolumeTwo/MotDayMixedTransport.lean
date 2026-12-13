import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay
open Mot Mot.SmallCategories Mot.Yoneda Operations
namespace Mixed
abbrev onSlot {X P : SSet.{v}} (y : X ⟶ P) (D : SSet.{v}) {r k : ℕ}
    (φ : Fin r → Option (Fin k)) (o : Fin k) :=
  Core.induced (restriction.{u,v} y D (Core.arity φ o))

end Mixed

namespace Invariance
abbrev source (P D : SSet.{v}) (n : ℕ) :=
  (core (operations.{u,v} P D n).toSSet).toSSet
abbrev target (A D : SSet.{v}) (n : ℕ) :=
  (core (Mapping (power A n) D)).toSSet

end Invariance

namespace Expected
open Invariance

def freeComponent : Prop :=
  ∀ {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (F G : SymmetricMonoidal.{max (u+1) v})
    (e : raised.{u,v} X ⟶ value F.val 1) (he : CategoricalEquivalence e)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (q : raised.{u,v} (presheaves X) ⟶ value G.val 1) (hq : CategoricalEquivalence q)
    (f : value F.val 1 ⟶ value G.val 1)
    (hw : NaturallyEquivalent (e ≫ f) (SSet.uliftFunctor.{v,u+1}.map y ≫ q)),
    free.{u,_} f

def multilinearComponent : Prop :=
  ∀ {X : SSet.{u+1}} [X.Quasicategory] (hs : Small.{u} X.N)
    (F G : SymmetricMonoidal.{max (u+1) v})
    (e : raised.{u,v} X ⟶ value F.val 1) (he : CategoricalEquivalence e)
    (y : X ⟶ presheaves X) (hr : represents y) (hf : fullyFaithful y) (hd : dense.{u,u+1} y)
    (q : raised.{u,v} (presheaves X) ⟶ value G.val 1) (hq : CategoricalEquivalence q)
    (f : value F.val 1 ⟶ value G.val 1)
    (hw : NaturallyEquivalent (e ≫ f) (SSet.uliftFunctor.{v,u+1}.map y ≫ q))
    (C : SSet.{max (u+1) v}) [C.Quasicategory] (hc : HasSmallColimits.{_,u} C) (n : ℕ),
    CategoricalEquivalence (restriction.{u,_} f C n)

def compareOutputs : Prop :=
  ∀ {A P D U T : SSet.{v}} [D.Quasicategory] (y : A ⟶ P)
    (h : ∀ n, CategoricalEquivalence (restriction.{u,v} y D n))
    (i : U ⟶ T) [Mono i] {m k : ℕ} (φ : Fin m → Option (Fin k))
    (a : ∀ o, U ⟶ source.{u,v} P D (Core.arity φ o))
    (b : ∀ o, T ⟶ target A D (Core.arity φ o))
    (H : ∀ o, U ⟶ Mapping Δ[1] (target A D (Core.arity φ o)))
    (s : ∀ o, H o ≫ evalAt _ 1 0 = a o ≫ Mixed.onSlot.{u,v} y D φ o)
    (t : ∀ o, H o ≫ evalAt _ 1 1 = i ≫ b o),
    ∃ (d : ∀ o, T ⟶ source.{u,v} P D (Core.arity φ o))
      (K : ∀ o, T ⟶ Mapping Δ[1] (target A D (Core.arity φ o))),
      (∀ o, i ≫ d o = a o) ∧ (∀ o, i ≫ K o = H o) ∧
      (∀ o, K o ≫ evalAt _ 1 0 = d o ≫ Mixed.onSlot.{u,v} y D φ o) ∧
      (∀ o, K o ≫ evalAt _ 1 1 = b o)

end Expected
end GeoVolumeTwo.MotDay
