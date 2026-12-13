import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayPowerTransport
open Mot MotDay.Operations

def Coordinates (D : SymmetricMonoidal.{v}) (C : SSet.{v}) : Prop :=
  ∀ n (x : (nerve PointedArity.{v+1}).obj (op n)) (i : Mot.Index n),
    ((D.val.app _ x).ob i).val = power C (x.obj i).size

variable {D : SymmetricMonoidal.{v}} {C : SSet.{v}}

def coord (c : Coordinates D C) (n : ℕ) : value D.val n ≅ power C n :=
  eqToIso (c ⦋0⦌ (nerveEquiv.symm ⟨n⟩) 0)

def single (c : Coordinates D C) : C ⟶ value D.val 1 :=
  (collect fun _ : Fin 1 => 𝟙 C) ≫ (coord c 1).inv

def Strict (c : Coordinates D C) : Prop :=
  ∀ n (i : Fin n),
    ((coord c n).inv ≫ Mot.projection D.val n i ≫ (coord c 1).hom) ≫
      entry C 1 0 = entry C n i

def Expected.transport : Prop :=
  ∀ (F : SymmetricMonoidal.{v}) (X C : SSet.{v}) [X.Quasicategory] [C.Quasicategory]
    (e : X ⟶ value F.val 1) (r : X ⟶ C),
    CategoricalEquivalence e → CategoricalEquivalence r →
    ∃ (D : SymmetricMonoidal.{v}) (c : Coordinates D C)
      (k : Vertex (Day.strong F D)) (a : value F.val 1 ⟶ value D.val 1),
      Strict c ∧ Day.component (F := F) (G := D) k a ∧
        NaturallyEquivalent (e ≫ a) (r ≫ single c)

end GeoVolumeTwo.MotDayPowerTransport
