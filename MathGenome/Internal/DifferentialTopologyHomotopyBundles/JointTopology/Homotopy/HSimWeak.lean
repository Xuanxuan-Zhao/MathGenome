import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealizePrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimTests
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
noncomputable section
variable {X Y : SSet.{u}}

private abbrev ends (X : SSet.{u}) : SSet.{u} :=
  X ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

private def pairEnds (a b : X ⟶ Y) : ends X ⟶ Y where
  app n := ↾fun z => if z.2.down then b.app n z.1 else a.app n z.1
  naturality n m t := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,⟨_|_⟩⟩
    · exact a.naturality_apply t x
    · exact b.naturality_apply t x

private theorem monoEnds (X : SSet.{u}) :
    Mono (pairEnds (SSet.ι₀ (X := X)) SSet.ι₁) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  rintro ⟨x,⟨_|_⟩⟩ ⟨y,⟨_|_⟩⟩ h
  · exact congrArg (fun z => (z, ULift.up false)) (congrArg Prod.fst h)
  · have e : (0 : Fin 2) = 1 := congrArg (fun z => z.2 0) h
    exact absurd e (by decide)
  · have e : (1 : Fin 2) = 0 := congrArg (fun z => z.2 0) h
    exact absurd e (by decide)
  · exact congrArg (fun z => (z, ULift.up true)) (congrArg Prod.fst h)

private theorem allMono (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hp n

theorem boundarySection : Spec.boundarySection.{u} := by
  intro X Y p hp
  have h := allMono p hp
  let i := (⊥ : Y.Subcomplex).ι
  have : HasLiftingProperty i p := h i (by change Mono i; unfold i; infer_instance)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) i p (𝟙 Y) :=
    ⟨Subsingleton.elim _ _⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 Y := sq.fac_right
  refine ⟨s, hs, ?_⟩
  let j := pairEnds (SSet.ι₀ (X := X)) SSet.ι₁
  have : HasLiftingProperty j p := h j (monoEnds X)
  have sq' : CommSq (pairEnds (p ≫ s) (𝟙 X)) j p (fst X Δ[1] ≫ p) := by
    constructor
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨x,⟨_|_⟩⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs _) (p.app _ x)
    · rfl
  refine ⟨⟨sq'.lift, ?_, ?_, ?_⟩⟩
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : (ends X).obj n ⟶ X.obj n => f (x, ULift.up false))
      (NatTrans.congr_app sq'.fac_left n)
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : (ends X).obj n ⟶ X.obj n => f (x, ULift.up true))
      (NatTrans.congr_app sq'.fac_left n)
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, hfalse⟩, _⟩
    exact False.elim hfalse

private theorem realizeHomotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (SSet.toTop.map f).hom.Homotopic (SSet.toTop.map g).hom := by
  obtain ⟨_, _, r⟩ := Realization.prismTheorem X
  obtain ⟨F, _⟩ := r Y f g H
  exact ⟨F⟩

theorem realizationWeakOfBoundary : Spec.realizationWeakOfBoundary.{u} := by
  intro X Y p hp
  obtain ⟨s, hs, ⟨H⟩⟩ := boundarySection p hp
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(SSet.toTop.map s).hom, ?_, ?_⟩
  · have e := realizeHomotopy H
    rw [SSet.toTop.map_comp, SSet.toTop.map_id] at e
    exact e
  · have K : SSet.Homotopy (s ≫ p) (𝟙 Y) := by
      rw [hs]
      exact SSet.RelativeMorphism.Homotopy.refl _
    have e := realizeHomotopy K
    rw [SSet.toTop.map_comp, SSet.toTop.map_id] at e
    exact e

theorem objectwiseWeakOfBoundary : Spec.objectwiseWeakOfBoundary.{u} := by
  intro G _ F D η h A
  exact realizationWeakOfBoundary (η.app A) (h A)

end
end JointTopology.Homotopy.Equivariant.Simplicial
