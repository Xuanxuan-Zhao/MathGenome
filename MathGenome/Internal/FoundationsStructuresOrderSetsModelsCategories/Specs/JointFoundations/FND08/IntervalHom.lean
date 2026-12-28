import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SimplicialOperators

noncomputable section
open CategoryTheory JointFoundations.FND08
namespace Specs.JointFoundations.FND08.IntervalHom
open SOp Operators
universe w

abbrev cubes (n : ℕ) := singularOperad (littleCubesOperad.{w} n)
abbrev target := discreteSimp assValue.{w}

def localKan : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ C, Realizes (cubes.{w} n) C) ∧
    (∀ (I : Type w) [Finite I], IsKanComplex ((cubes n).Op (fun _ : I => ()) ())) ∧
    ∀ X Y, IsKanComplex (hom (cubes.{w} n) X Y)

abbrev Dom (d : SimplexCategoryᵒᵖ) := SimplexCategory.toTop.{w}.obj d.unop

def value {T : Type w} [TopologicalSpace T] {d}
    (a : (Singular.obj (TopCat.of T)).obj d) : C(Dom.{w} d,T) :=
  (show ULift.{0} (Dom d ⟶ TopCat.of T) from a).down.hom

def discreteIso : Prop :=
  ∀ (T : Type w) [TopologicalSpace T] [DiscreteTopology T],
    ∃ e : Singular.obj (TopCat.of T) ≅ (Functor.const _).obj T,
      ∀ d a (t : Dom.{w} d), e.hom.app d a = value a t

abbrev Comparison := (cubes.{w} 1).Hom target

def opMap (F : Comparison.{w}) (I : Type w) [Finite I] :
    (cubes 1).Op (fun _ : I => ()) () ⟶ target.Op (fun _ : I => ()) () where
  app d := ↾fun a => F.map (n := d) (x := fun _ : I => ()) (z := ()) a
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun a =>
    (F.natural θ (x := fun _ : I => ()) (z := ()) a).symm

def totalMap (F : Comparison.{w}) (X Y : Obj (cubes.{w} 1)) :
    hom (cubes.{w} 1) X Y ⟶ hom target.{w} X Y where
  app d := ↾fun a => ⟨a.1, fun j => (opMap F (Block.{w} a.1 j)).app d (a.2 j)⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact ConcreteCategory.congr_hom ((opMap F (Block.{w} a.1 j)).naturality θ) (a.2 j)

def comparison : Prop :=
  ∃ F : Comparison.{w},
    (∀ (I : Type w) [Finite I] d a (t : Dom.{w} d),
      (opMap F I).app d a = intervalOrder (value (T := LittleCubes 1 I) a t)) ∧
    (∀ (I : Type w) [Finite I], SimplicialHomotopyEquivalence (opMap F I)) ∧
    ∀ X Y, SimplicialHomotopyEquivalence (totalMap F X Y) ∧
      IsTrivialKanFibration (totalMap F X Y)

end Specs.JointFoundations.FND08.IntervalHom
