import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSmash

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations MotSite SSet.HomotopyCategory
variable {A C D : SSet.{u+1}}

def foldMap (F : MonoidalDiagram.{u+1}) : value F 2 ⟶ value F 1 :=
  let a : (⟨2⟩ : PointedArity.{u+2}) ⟶ (⟨1⟩ : PointedArity.{u+2}) := fun _ => some 0
  let e := (nerve.edgeMk a).map F
  have h : (e.edge.ob 0).val = value F 2 := congrArg underlying e.src_eq
  have g : (e.edge.ob 1).val = value F 1 := congrArg underlying e.tgt_eq
  eqToHom h.symm ≫ edgeFunctor e.edge ≫ eqToHom g

def Monoidal (sm : C ⊗ C ⟶ C) : Prop :=
  ∃ (F : SymmetricMonoidal.{u+1}) (e : value F.val 1 ⟶ C), CategoricalEquivalence e ∧
    NaturallyEquivalent (foldMap F.val ≫ e)
      (lift (projection F.val 2 0 ≫ e) (projection F.val 2 1 ≫ e) ≫ sm)

def Expected.coherence : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∀ sm : Under y ⊗ Under y ⟶ Under y, Smash sm → Separate sm → Monoidal sm

end GeoVolumeTwo.Mot.Based
