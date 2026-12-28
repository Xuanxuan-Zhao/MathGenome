import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPull

namespace JointTopology.Bundles.Associated.Expected
open Specs.Geo0702.Core.Principal
universe u

def charts : Prop :=
  ∀ {G X P F : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace F] (B : PrincipalBundle G X P)
    (R : ContinuousRepresentation G F),
    ∃ A : OrdinaryBundle F X (AssociatedTotal B R.rep),
      A.proj = associatedProj B R.rep ∧
      ∀ c ∈ B.charts, ∃ d ∈ A.charts PUnit.unit, d.baseSet = c.baseSet ∧
        ∀ z : A.proj ⁻¹' d.baseSet, ∀ h : associatedProj B R.rep z.val ∈ c.baseSet,
          (d.trivialization z).2 = (associatedChart B R c ⟨z.val,h⟩).2

def coordinates : Prop :=
  ∀ {G X P F : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace F] (B : PrincipalBundle G X P)
    (R : ContinuousRepresentation G F) (c : PrincipalChart B.proj B.action)
    (x : c.baseSet) (g : G) (v : F),
    ((associatedChart B R c).symm (x, R.rep g v)).val =
      associatedMk B R.rep (B.action.act (c.section x) g) v

def changeBase : Prop :=
  ∀ {G X Y P F : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace F]
    (B : PrincipalBundle G X P) (R : ContinuousRepresentation G F) (f : C(Y,X)),
    ∃ e : AssociatedTotal (pullback B f f.continuous) R.rep ≃ₜ
      BundlePullbackTotal (associatedProj B R.rep) f,
      ∀ p v, (e (associatedMk (pullback B f f.continuous) R.rep p v)).val =
        (p.val.1, associatedMk B R.rep p.val.2 v)

def iso : Prop :=
  ∀ {G X P Q : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace Q] (B : PrincipalBundle G X P)
    (D : PrincipalBundle G X Q) (a : PrincipalMap B D (ContinuousMap.id X)),
    ∃ e : PrincipalIso B D, ∀ p, e.toHomeomorph p = a.toFun p

def sections : Prop :=
  ∀ {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] (B : PrincipalBundle G X P),
    (∀ s : PrincipalSection B, ∃ e : (X × G) ≃ₜ P,
      ∀ x g, e (x,g) = B.action.act (s.toFun x) g) ∧
    (Nonempty (PrincipalSection B) ↔ ∃ e : (X × G) ≃ₜ P,
      (∀ x g, B.proj (e (x,g)) = x) ∧
      ∀ x g h, e (x,g*h) = B.action.act (e (x,g)) h)

end JointTopology.Bundles.Associated.Expected
