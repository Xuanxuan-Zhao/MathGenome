import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRimTransport

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
universe v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Active RimTransport
variable {T U V A B D F : SSet.{v}}

def Solvable {q : U ⟶ V} (S : T.Subcomplex) (Q : Comparison q S.toSSet) (b : T ⟶ V) :=
  ∃ C : Comparison q T, C.b = b ∧ C.restrict S.ι = Q

def postCore (A : SSet.{v}) (f : D ⟶ F) : space A D ⟶ space A F :=
  Core.induced ((ihom A).map f)

lemma postCore_pull (a : A ⟶ B) (f : D ⟶ F) :
    postCore B f ≫ pull F a = pull D a ≫ postCore A f :=
  congrArg Core.induced ((MonoidalClosed.pre a).naturality f)

def postComparison {a : A ⟶ B} (Q : Comparison (pull D a) T) (f : D ⟶ F) :
    Comparison (pull F a) T where
  b := Q.b ≫ postCore A f
  d := Q.d ≫ postCore B f
  K := Q.K ≫ postCore A f
  startEq := by rw [← Category.assoc,Q.startEq]
  endEq := by rw [← Category.assoc,Q.endEq,Category.assoc,Category.assoc,postCore_pull]

def Expected.outputDescent : Prop :=
  ∀ {T A B : SSet.{v}} (a : A ⟶ B) (E : SymmetricMonoidal.{v}) (l : ℕ)
    (S : T.Subcomplex) (Q : Comparison (pull (value E.val l) a) S.toSSet)
    (b : T ⟶ space A (value E.val l)), Q.b = S.ι ≫ b →
    (Solvable S Q b ↔ ∀ o : Fin l, Solvable S (postComparison Q (projection E.val l o))
      (b ≫ postCore A (projection E.val l o)))

end GeoVolumeTwo.MotDay.Restriction.PanelStages
