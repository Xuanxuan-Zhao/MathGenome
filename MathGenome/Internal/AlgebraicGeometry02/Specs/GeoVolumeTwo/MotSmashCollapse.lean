import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed

open CategoryTheory SSet SSet.HomotopyCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotSmashCollapse
open Mot Motivic Pointed

variable {C : SSet.{u+1}}

/-- The part of QuotientDiagram before choosing a span and its pushout. -/
def Matrix (x y z w P : Vertex C) (a : Edge w P) (b : Edge w z) : Prop :=
  ∃ (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
    (r : mk P ⟶ mk x) (s : mk P ⟶ mk y),
    (∀ (d : Vertex C) (f : mk x ⟶ mk d) (g : mk y ⟶ mk d),
      ∃! h : mk w ⟶ mk d, i ≫ h = f ∧ j ≫ h = g) ∧
    (∀ (d : Vertex C) (f : mk d ⟶ mk x) (g : mk d ⟶ mk y),
      ∃! h : mk d ⟶ mk P, h ≫ r = f ∧ h ≫ s = g) ∧
    i ≫ homMk a ≫ r = 𝟙 _ ∧ j ≫ homMk a ≫ s = 𝟙 _ ∧
    ∃ (l : mk z ⟶ mk x) (m : mk z ⟶ mk y),
      i ≫ homMk a ≫ s = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ l

variable {t : Vertex C}
abbrev U (x : Vertex (Under t)) := (Pointed.forget t).app _ x

def Basepoint (x : Vertex (Under t)) (f : mk t ⟶ mk (U x)) : Prop :=
  ∃ e : Edge t (U x), e.edge = Relations.component (sectionMap t) x ∧ homMk e = f

def Collapse (x z w P : Vertex (Under t)) (a : Edge w P) (b : Edge w z) : Prop :=
  ∃ (l : mk P ⟶ mk x) (r : mk z ⟶ mk x),
    homMk a ≫ l = homMk b ≫ r ∧
    ∃ (i : mk (U x) ⟶ mk (U P)) (q : mk t ⟶ mk (U w)) (f : mk t ⟶ mk (U x)),
      Basepoint x f ∧ i ≫ (mapHomotopyCategory (Pointed.forget t)).map l = 𝟙 _ ∧
      f ≫ i = q ≫ homMk (a.map (Pointed.forget t))

def Expected.collapse : Prop :=
  ∀ {k : Type u} [Field k] {M : Model k} (p : Construction M),
    let t := (localization M).app _ p.pt
    ∀ (x z w P : Vertex (Under t)) (a : Edge w P) (b : Edge w z),
      Initial z → Terminal z → Matrix x (p.free.app _ t) z w P a b → Collapse x z w P a b
end GeoVolumeTwo.MotSmashCollapse
