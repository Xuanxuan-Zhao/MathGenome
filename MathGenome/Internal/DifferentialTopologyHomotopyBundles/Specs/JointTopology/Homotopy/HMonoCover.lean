import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal

noncomputable section
universe u
namespace JointTopology.Homotopy.HMonoCover.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCover.Spec
open Specs.Geo0702.Core.Principal Bundles Topology

variable {X Y G : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] {b : X} {c : Y}

structure Marked (G : Type u) [Group G] [TopologicalSpace G] (b : X)
    extends PrincipalObject G X where
  mark : total
  point : bundle.proj mark = b

def move (B : Marked G b) (h : G) : Marked G b :=
  { B with mark := B.bundle.action.act B.mark h
           point := (B.bundle.proj_act _ _).trans B.point }

def Represents (B : Marked G b) (ρ : Pi1 X b →* G) : Prop :=
  ∀ a : Path b b, ∃ l : C(unitInterval,B.total),
    l 0 = B.mark ∧ (∀ t, B.bundle.proj (l t) = a t) ∧
    l 1 = B.bundle.action.act B.mark (ρ (loopClass a))⁻¹

def Same (B D : Marked G b) : Prop :=
  ∃ i : PrincipalIso B.bundle D.bundle, i.toHomeomorph B.mark = D.mark

def Model (ρ : Pi1 X b →* G) (B : Marked G b) (q : Total b × G → B.total) : Prop :=
  IsQuotientMap q ∧
  (∀ x y, q x = q y ↔ ∃ a : Pi1 X b, y = (prepend a x.1, ρ a * x.2)) ∧
  (∀ x g, B.bundle.proj (q (x,g)) = endpoint ⊥ x) ∧
  (∀ x g h, B.bundle.action.act (q (x,g)) h = q (x,g*h)) ∧
  q (basepoint ⊥,1) = B.mark

def classification : Prop :=
  ∀ {X G : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] {b : X},
    (∀ B : Marked G b, ∃! ρ, Represents B ρ) ∧
    (∀ (B D : Marked G b) (ρ σ), Represents B ρ → Represents D σ →
      (Same B D ↔ ρ = σ)) ∧
    (∀ (B : Marked G b) (ρ σ), Represents B ρ → ∀ h, Represents (move B h) σ →
      ∀ a, σ a = h⁻¹ * ρ a * h)

def realization : Prop :=
  ∀ {X G : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] {b : X} (ρ : Pi1 X b →* G),
    ∃ (B : Marked G b) (q : Total b × G → B.total), Model ρ B q ∧ Represents B ρ ∧
      ∀ D : Marked G b, Represents D ρ →
        ∃ i : PrincipalIso B.bundle D.bundle, i.toHomeomorph B.mark = D.mark ∧
          ∀ (z : X) (a : Path b z) (g : G) (l : C(unitInterval,D.total)),
            l 0 = D.mark → (∀ t, D.bundle.proj (l t) = a t) →
            i.toHomeomorph (q (SubgroupCover.mk ⊥ a,g)) = D.bundle.action.act (l 1) g

def naturality : Prop :=
  ∀ {X Y G : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] {b : X} {c : Y}
    (B : Marked G b) (D : Marked G c) (ρ σ), Represents B ρ → Represents D σ →
    ∀ (f : PointedMap X Y b c) (F : PrincipalMap B.bundle D.bundle f.map),
      F.toFun B.mark = D.mark → ρ = σ.comp f.induced

end JointTopology.Homotopy.HMonoCover.Spec
