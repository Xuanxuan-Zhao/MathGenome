import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanEdges
open Mot Mot.Filtered

def Truncated (A : SSet.{u}) : Prop :=
  ∀ y : Vertex A, ∀ n : ℕ, Subsingleton (homotopyGroup (n+1) y)

def onComponents {x y : Vertex Spaces.{u}} (e : Edge x y) : π₀ (Obj x) ⟶ π₀ (Obj y) :=
  ↾fun z => mapπ₀ (action e) z

namespace Expected

def monoAnodyne : Prop :=
  ∀ {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (i : A ⟶ B) [Mono i],
    Truncated A → Truncated B → Function.Bijective (mapπ₀ i) → anodyneExtensions i

def edgeIso : Prop :=
  ∀ {x y : Vertex Spaces.{u}} (e : Edge x y), Truncated (Obj x) → Truncated (Obj y) →
    Function.Bijective (mapπ₀ (action e)) → IsIso (SSet.HomotopyCategory.homMk e)

def testCocone : Prop :=
  ∀ F : Δ[1] ⟶ Spaces.{u}, ∃ c : Vertex (cocones F),
    ∃ l : Edge (F.app _ (stdSimplex.obj₀Equiv.symm 0)) (apex F c),
      Leg c (stdSimplex.obj₀Equiv.symm 0) l ∧ Mono (action l)

def filteredTruncated : Prop :=
  ∀ {J : SSet.{u+1}}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
    ∀ (F : J ⟶ Spaces.{u}) (c : Vertex (cocones F)), IsColimit F c →
      (∀ j, Truncated (Obj (F.app _ j))) → Truncated (Obj (apex F c))

def legRelation : Prop :=
  ∀ {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
    {j k : Vertex J} (e : Edge j k)
    (l : Edge (F.app _ j) (apex F c)) (r : Edge (F.app _ k) (apex F c)),
    Leg c j l → Leg c k r → ∀ z : π₀ (Obj (F.app _ j)),
      onComponents r (onComponents (e.map F) z) = onComponents l z

end Expected
end GeoVolumeTwo.MotSpanEdges
