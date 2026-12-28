import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal
universe u
variable {X Y E D G : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [Group G] [TopologicalSpace G]

structure LocalChart (π : E → X) (F : Type u) [TopologicalSpace F] where
  baseSet : Set X
  isOpen_baseSet : IsOpen baseSet
  trivialization : (π ⁻¹' baseSet) ≃ₜ (baseSet × F)
  over_base : ∀ p : π ⁻¹' baseSet, (trivialization p).1.val = π p.val

/-- The cover by constant-index open sets makes each index stratum clopen. -/
structure LocalBundle {I : Type u} (F : I → Type u) [∀ i, TopologicalSpace (F i)]
    (X E : Type u) [TopologicalSpace X] [TopologicalSpace E] where
  proj : E → X
  continuous_proj : Continuous proj
  index : X → I
  charts : ∀ i, Set (LocalChart proj (F i))
  constant_index : ∀ i, ∀ c ∈ charts i, ∀ x ∈ c.baseSet, index x = i
  covers : ∀ x, ∃ c ∈ charts (index x), x ∈ c.baseSet

abbrev OrdinaryBundle (F X E : Type u) [TopologicalSpace F] [TopologicalSpace X]
    [TopologicalSpace E] := LocalBundle (fun _ : PUnit.{u+1} => F) X E

variable {I J : Type u} {F : I → Type u} {H : J → Type u}
  [∀ i, TopologicalSpace (F i)] [∀ j, TopologicalSpace (H j)]

structure BundleMap (B : LocalBundle F X E) (C : LocalBundle H Y D) (f : C(X, Y)) where
  toFun : C(E, D)
  over_base : ∀ p, C.proj (toFun p) = f (B.proj p)

structure BundleIso (B : LocalBundle F X E) (C : LocalBundle H X D) where
  toHomeomorph : E ≃ₜ D
  over_base : ∀ p, C.proj (toHomeomorph p) = B.proj p

structure BundleSection (B : LocalBundle F X E) where
  toFun : C(X, E)
  right_inv : ∀ x, B.proj (toFun x) = x

structure PrincipalMap (B : PrincipalBundle G X E) (C : PrincipalBundle G Y D)
    (f : C(X, Y)) where
  toFun : C(E, D)
  over_base : ∀ p, C.proj (toFun p) = f (B.proj p)
  equivariant : ∀ p g, toFun (B.action.act p g) = C.action.act (toFun p) g

abbrev PrincipalCover (G X E : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] [TopologicalSpace E] := PrincipalBundle G X E

structure PrincipalObject (G X : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  total : Type u
  [top : TopologicalSpace total]
  bundle : PrincipalBundle G X total

structure BundleObject {I : Type u} (F : I → Type u) [∀ i, TopologicalSpace (F i)]
    (X : Type u) [TopologicalSpace X] where
  total : Type u
  [top : TopologicalSpace total]
  bundle : LocalBundle F X total

attribute [instance] PrincipalObject.top BundleObject.top

def PrincipalClasses (G X : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace X] :=
  Quot (fun B C : PrincipalObject G X => Nonempty (PrincipalIso B.bundle C.bundle))

def BundleClasses {I : Type u} (F : I → Type u) [∀ i, TopologicalSpace (F i)]
    (X : Type u) [TopologicalSpace X] :=
  Quot (fun B C : BundleObject F X => Nonempty (BundleIso B.bundle C.bundle))

namespace Expected

def uniqueActionType : Prop :=
  ∀ {G X E : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace E] (B : PrincipalBundle G X E) (p q : E),
    B.proj p = B.proj q → ∃! g, B.action.act p g = q
abbrev RightActionType := type_of% @RightAction
abbrev RightActionValue : RightActionType := @RightAction
abbrev PrincipalChartType := type_of% @PrincipalChart
abbrev PrincipalChartValue : PrincipalChartType := @PrincipalChart
abbrev PrincipalBundleType := type_of% @PrincipalBundle
abbrev PrincipalBundleValue : PrincipalBundleType := @PrincipalBundle
abbrev PrincipalSectionType := type_of% @PrincipalSection
abbrev PrincipalSectionValue : PrincipalSectionType := @PrincipalSection
abbrev PrincipalIsoType := type_of% @PrincipalIso
abbrev PrincipalIsoValue : PrincipalIsoType := @PrincipalIso
abbrev ContinuousRepresentationType := type_of% @ContinuousRepresentation
abbrev ContinuousRepresentationValue : ContinuousRepresentationType := @ContinuousRepresentation
abbrev LocalChartType := type_of% @LocalChart
abbrev LocalChartValue : LocalChartType := @LocalChart
abbrev LocalBundleType := type_of% @LocalBundle
abbrev LocalBundleValue : LocalBundleType := @LocalBundle
abbrev OrdinaryBundleType := type_of% @OrdinaryBundle
abbrev OrdinaryBundleValue : OrdinaryBundleType := @OrdinaryBundle
abbrev BundleMapType := type_of% @BundleMap
abbrev BundleMapValue : BundleMapType := @BundleMap
abbrev BundleIsoType := type_of% @BundleIso
abbrev BundleIsoValue : BundleIsoType := @BundleIso
abbrev BundleSectionType := type_of% @BundleSection
abbrev BundleSectionValue : BundleSectionType := @BundleSection
abbrev PrincipalMapType := type_of% @PrincipalMap
abbrev PrincipalMapValue : PrincipalMapType := @PrincipalMap
abbrev PrincipalCoverType := type_of% @PrincipalCover
abbrev PrincipalCoverValue : PrincipalCoverType := @PrincipalCover
abbrev PrincipalObjectType := type_of% @PrincipalObject
abbrev PrincipalObjectValue : PrincipalObjectType := @PrincipalObject
abbrev BundleObjectType := type_of% @BundleObject
abbrev BundleObjectValue : BundleObjectType := @BundleObject
abbrev PrincipalClassesType := type_of% @PrincipalClasses
abbrev PrincipalClassesValue : PrincipalClassesType := @PrincipalClasses
abbrev BundleClassesType := type_of% @BundleClasses
abbrev BundleClassesValue : BundleClassesType := @BundleClasses
end Expected
end JointTopology.Bundles
