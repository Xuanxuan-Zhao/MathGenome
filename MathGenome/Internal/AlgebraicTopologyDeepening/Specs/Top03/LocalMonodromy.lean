import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSystems
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RepresentationTheory.Rep.Iso

/-! # Monodromy (Proposition 2.2) -/

open CategoryTheory
open scoped MonoidAlgebra

universe u v

noncomputable section

namespace Top03Specs.LocalMonodromy

variable {X : Type u} [TopologicalSpace X]

/-- The loop representation on the actual fiber at the base point. -/
def fiberRepresentation (b : X) (L : Top03Specs.LocalSystem.{u, v} X) :
    Representation ℤ (FundamentalGroup X b) (LocalSystem.fiber L b) :=
  (ModuleCat.endRingEquiv (LocalSystem.fiber L b)).toMulEquiv.toMonoidHom.comp
    (L.mapEnd (X := FundamentalGroupoid.mk b))

/-- Evaluation at the base point as a functor to integral representations. -/
def evaluateRepresentation (b : X) :
    Top03Specs.LocalSystem.{u, v} X ⥤ Rep.{v} ℤ (FundamentalGroup X b) where
  obj L := Rep.of (fiberRepresentation b L)
  map {L K} f := Rep.ofHom
    { toLinearMap := LocalSystem.homApp f b
      isIntertwining' g := by
        exact congrArg (fun h : LocalSystem.fiber L b ⟶ LocalSystem.fiber K b => h.hom)
          (f.naturality g.toArrow) }

/-- Evaluation at the base point with the left group-algebra module structure. -/
def evaluate (b : X) :
    Top03Specs.LocalSystem.{u, v} X ⥤ ModuleCat.{v} ℤ[FundamentalGroup X b] :=
  evaluateRepresentation b ⋙ Rep.toModuleMonoidAlgebra

abbrev EvaluateType :=
  {X : Type u} → [TopologicalSpace X] → (b : X) →
    Top03Specs.LocalSystem.{u, v} X ⥤ ModuleCat.{v} ℤ[FundamentalGroup X b]

def EvaluateAction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (L : Top03Specs.LocalSystem.{u, v} X)
    (g : FundamentalGroup X b) (a : LocalSystem.fiber L b),
    (MonoidAlgebra.of ℤ (FundamentalGroup X b) g : ℤ[FundamentalGroup X b]) •
      (show (evaluate b).obj L from a) = LocalSystem.transport L g.toPath a

def EvaluateMap : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) {L K : Top03Specs.LocalSystem.{u, v} X}
    (f : L ⟶ K) (a : LocalSystem.fiber L b),
    (evaluate b).map f (show (evaluate b).obj L from a) = LocalSystem.homApp f b a

section PathConnected

variable [PathConnectedSpace X]

/-- The selected path class from the base point, made constant at the base point. -/
def basePath (b : X) (x : FundamentalGroupoid X) : FundamentalGroupoid.mk b ≅ x := by
  classical
  exact if h : FundamentalGroupoid.mk b = x then eqToIso h else
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath b x.as⟧

@[simp]
theorem basePath_base (b : X) : basePath b (FundamentalGroupoid.mk b) = Iso.refl _ := by
  classical
  simp [basePath]

/-- The loop traversing the selected path to x, then γ, then the reversal
of the selected path to y. -/
def basedLoop (b : X) {x y : FundamentalGroupoid X} (γ : x ⟶ y) : FundamentalGroup X b :=
  End.of ((basePath b x).hom ≫ γ ≫ (basePath b y).inv)

@[simp]
theorem basedLoop_id (b : X) (x : FundamentalGroupoid X) :
    basedLoop b (𝟙 x) = 1 := by
  apply End.ext
  simp [basedLoop]

theorem basedLoop_comp (b : X) {x y z : FundamentalGroupoid X}
    (f : x ⟶ y) (g : y ⟶ z) :
    basedLoop b (f ≫ g) = basedLoop b g * basedLoop b f := by
  apply End.ext
  simp [basedLoop, End.mul_asHom]

/-- A representation gives a constant family of fibers with conjugated transport. -/
def reconstructRepresentation (b : X) :
    Rep.{v} ℤ (FundamentalGroup X b) ⥤ Top03Specs.LocalSystem.{u, v} X where
  obj V :=
    { obj := fun _ => ModuleCat.of ℤ V.V
      map := fun γ => ModuleCat.ofHom (V.ρ (basedLoop b γ))
      map_id := fun x => by rw [basedLoop_id, map_one]; rfl
      map_comp := fun f g => by rw [basedLoop_comp, map_mul]; rfl }
  map f :=
    { app := fun _ => ModuleCat.ofHom f.hom.toLinearMap
      naturality := fun x y γ => ModuleCat.hom_ext (f.hom.isIntertwining' (basedLoop b γ)) }

/-- Reconstruction from a left group-algebra module by restricted scalars and
the action of the loop associated to each path class. -/
def reconstruct (b : X) :
    ModuleCat.{v} ℤ[FundamentalGroup X b] ⥤ Top03Specs.LocalSystem.{u, v} X :=
  Rep.ofModuleMonoidAlgebra ⋙ reconstructRepresentation b

abbrev ReconstructType :=
  {X : Type u} → [TopologicalSpace X] → [PathConnectedSpace X] → (b : X) →
    ModuleCat.{v} ℤ[FundamentalGroup X b] ⥤ Top03Specs.LocalSystem.{u, v} X

/-- The prescribed functors form an equivalence. The inverse unit identifies
the reconstructed system with the original via transport from the base point.
The counit is the identity on elements of the recovered module. -/
def Monodromy : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (b : X),
    ∃ (η : 𝟭 _ ≅ evaluate.{u, v} b ⋙ reconstruct b)
      (ε : reconstruct b ⋙ evaluate b ≅ 𝟭 _),
      (∀ L x (a : LocalSystem.fiber L b),
        (η.inv.app L).app x a = L.map (basePath b x).hom a) ∧
      (∀ (M : ModuleCat.{v} ℤ[FundamentalGroup X b]) (a : M), ε.hom.app M a = a) ∧
      (∀ L, (evaluate b).map (η.hom.app L) ≫ ε.hom.app ((evaluate b).obj L) = 𝟙 _)

end PathConnected

end Top03Specs.LocalMonodromy
