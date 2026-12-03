import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.CoherentBarModuleTelescopeSpec

open ReducedBarSpec
open TopologyModelSpec (HomotopyFiber fiberProjection integralHomology
  IsWeakEquivalence)
open DerivedBarSegalComparisonSpec (kRealization)

abbrev LeftModule (X : ReducedSimplicialBar.{u}) := BarModuleDiagram X .left

abbrev OverMap {X : ReducedSimplicialBar.{u}} (P Q : LeftModule X) :=
  P.Hom Q (𝟙 X.rows)

/-- A sequence of module spans over the same reduced bar. -/
structure SpanSequence (X : ReducedSimplicialBar.{u}) where
  stages : ℕ → LeftModule X
  bridges : ℕ → LeftModule X
  incoming (n : ℕ) : OverMap (bridges n) (stages n)
  outgoing (n : ℕ) : OverMap (bridges n) (stages (n + 1))

/-- The cylinder uses only the inner simplicial direction. -/
def cylinder (P : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  P ⋙ tensorRight (Δ[1] : SSet.{u})

def endZero (P : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : P ⟶ cylinder P where
  app _ := SSet.ι₀
  naturality i j f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [cylinder]
    · simp [cylinder, SSet.ι₀]

def endOne (P : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : P ⟶ cylinder P where
  app _ := SSet.ι₁
  naturality i j f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [cylinder]
    · simp [cylinder, SSet.ι₁]

def cylinderProjection (P : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : cylinder P ⟶ P where
  app n := fst (P.obj n) (Δ[1] : SSet.{u})
  naturality i j f := by simp [cylinder]

/-- The given stage maps are connected by simplicial homotopies over the base. -/
structure CylinderCocone {X : ReducedSimplicialBar.{u}} (S : SpanSequence X) where
  module : LeftModule X
  stage (n : ℕ) : OverMap (S.stages n) module
  bridge (n : ℕ) : cylinder (S.bridges n).rows ⟶ module.rows
  zero (n : ℕ) : endZero _ ≫ bridge n = (S.incoming n).map ≫ (stage n).map
  one (n : ℕ) : endOne _ ≫ bridge n = (S.outgoing n).map ≫ (stage (n + 1)).map
  over (n : ℕ) : bridge n ≫ module.augmentation =
    cylinderProjection _ ≫ (S.bridges n).augmentation

/-- Universal property of the degreewise double mapping cylinder union over X.
The test cocones carry maps on the same stages and the same entire cylinders. -/
def CylinderCocone.IsTelescope {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    (C : CylinderCocone S) : Prop :=
  ∀ D : CylinderCocone S, ∃! f : OverMap C.module D.module,
    (∀ n, (C.stage n).map ≫ f.map = (D.stage n).map) ∧
    (∀ n, C.bridge n ≫ f.map = D.bridge n)

abbrev zeroSpace {X : ReducedSimplicialBar.{u}} (P : LeftModule X) :=
  P.realizedRows.obj (op ⦋0⦌)

abbrev zeroMap {X : ReducedSimplicialBar.{u}} {P Q : LeftModule X} (f : OverMap P Q) :
    zeroSpace P ⟶ zeroSpace Q :=
  f.realizedMap.app (op ⦋0⦌)

abbrev firstBase (X : ReducedSimplicialBar.{u}) :=
  kRealization.obj (X.rows.obj (op ⦋1⦌))

def firstFiber {X : ReducedSimplicialBar.{u}} (P : LeftModule X) (b : firstBase X) : TopCat.{u} :=
  let f := P.realizedAugmentation.app (op ⦋1⦌)
  @TopCat.of (HomotopyFiber f.hom b) (TopologyModelSpec.instTopologicalSpaceHomotopyFiber f.hom b)

/-- Over the fixed base this map keeps the actual path coordinate. -/
def firstFiberMap {X : ReducedSimplicialBar.{u}} {P Q : LeftModule X} (f : OverMap P Q)
    (b : firstBase X) : firstFiber P b ⟶ firstFiber Q b :=
  @TopCat.ofHom (firstFiber P b) (firstFiber Q b) (firstFiber P b).str (firstFiber Q b).str
    ⟨fun p ↦ ⟨(f.realizedMap.app _ p.val.1, p.val.2),
        p.property.1.trans (by
          have h := f.realizedMap_app_over (op ⦋1⦌)
          change f.realizedMap.app (op ⦋1⦌) ≫ Q.realizedAugmentation.app (op ⦋1⦌) =
            P.realizedAugmentation.app (op ⦋1⦌) ≫
              kRealization.map (𝟙 (X.rows.obj (op ⦋1⦌))) at h
          have hid := kRealization.map_id (X.rows.obj (op ⦋1⦌))
          rw [hid] at h
          exact (CategoryTheory.congr_fun h p.val.1).symm), p.property.2⟩,
      (((f.realizedMap.app (op ⦋1⦌)).hom.continuous.comp continuous_fst).prodMk
        continuous_snd).comp continuous_subtype_val |>.subtype_mk _⟩

/-- Both maps of the action span are restricted to the path fiber using its first projection. -/
def fiberVertex {X : ReducedSimplicialBar.{u}} (P : LeftModule X) (b : firstBase X)
    (i : Fin 2) : firstFiber P b ⟶ zeroSpace P :=
  @TopCat.ofHom (firstFiber P b) (P.realizedRows.obj (op ⦋1⦌))
      (firstFiber P b).str (P.realizedRows.obj (op ⦋1⦌)).str
      (fiberProjection (P.realizedAugmentation.app (op ⦋1⦌)).hom b) ≫
    kRealization.map (P.vertex (n := ⦋1⦌) i)

abbrev realizedModule {X : ReducedSimplicialBar.{u}} (P : LeftModule X) :=
  realize P.realizedRows

def Contractible (A : TopCat.{u}) : Prop :=
  ∃ a : A, (ContinuousMap.const A a).Homotopic (ContinuousMap.id A)

/-- A concrete colimit comparison on integral homology. The equation and the
isomorphism of the incoming map specify the transition as its inverse followed
by the outgoing map. -/
structure HomologyComparison {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    (C : CylinderCocone S) (k : ℤ) (space : LeftModule X → TopCat.{u})
    (map : ∀ {P Q : LeftModule X}, OverMap P Q → (space P ⟶ space Q)) where
  transition (n : ℕ) :
    (integralHomology k).obj (space (S.stages n)) ⟶
      (integralHomology k).obj (space (S.stages (n + 1)))
  incomingIso (n : ℕ) : IsIso ((integralHomology k).map (map (S.incoming n)))
  transition_eq (n : ℕ) :
    (integralHomology k).map (map (S.incoming n)) ≫ transition n =
      (integralHomology k).map (map (S.outgoing n))
  legs : Functor.ofSequence transition ⟶
    (Functor.const ℕ).obj ((integralHomology k).obj (space C.module))
  legs_eq (n : ℕ) : legs.app n = (integralHomology k).map (map (C.stage n))
  isColimit : IsColimit (Cocone.mk _ legs)

def cylinderCoconeExists : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (S : SpanSequence X), ∃ C : CylinderCocone S, C.IsTelescope

def telescope : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (S : SpanSequence X), IsSegal X →
    (∀ n, (S.stages n).IsSegal) →
    (∀ n i, IsWeakEquivalence (SSet.toTop.map ((S.incoming n).map.app i)).hom) →
    ∃ C : CylinderCocone S,
      C.IsTelescope ∧ C.module.IsSegal ∧
      ((∀ n, Contractible (realizedModule (S.stages n))) →
        Contractible (realizedModule C.module)) ∧
      ∀ k : ℤ, ∃ Z : HomologyComparison C k zeroSpace (fun f ↦ zeroMap f),
        ∀ b : firstBase X,
          ∃ F : HomologyComparison C k (fun P ↦ firstFiber P b) (fun f ↦ firstFiberMap f b),
            (∀ i : Fin 2, ∀ n,
              F.transition n ≫ (integralHomology k).map (fiberVertex (S.stages (n + 1)) b i) =
                (integralHomology k).map (fiberVertex (S.stages n) b i) ≫ Z.transition n) ∧
            (∀ i : Fin 2, ∀ n,
              F.legs.app n ≫ (integralHomology k).map (fiberVertex C.module b i) =
                (integralHomology k).map (fiberVertex (S.stages n) b i) ≫ Z.legs.app n)

end KTheoryFoundations.CoherentBarModuleTelescopeSpec
