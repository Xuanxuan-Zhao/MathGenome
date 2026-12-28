import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealize
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Covering.Basic

noncomputable section
open P202.Cellular CategoryTheory JointTopology.Realization Topology Convexity
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.Bar

variable {G H K : Type u} [Group G] [Group H] [Group K]

def mapStrings (f : G →* H) : strings G ⟶ strings H where
  app _ := TypeCat.ofHom fun x i => f (x i)
  naturality _ _ _ := rfl

def mapOrbits (f : G →* H) : orbits G ⟶ orbits H where
  app n := TypeCat.ofHom (Quotient.map ((mapStrings f).app n) (by
    rintro x y ⟨g,h⟩
    exact ⟨f g, fun i => (map_mul f _ _).symm.trans (congrArg f (h i))⟩))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)

abbrev mapE (f : G →* H) := SSet.toTop.map (mapStrings f)
abbrev mapB (f : G →* H) := SSet.toTop.map (mapOrbits f)

namespace CoverSpec

def cells : Prop := cwSpec.{u} ∧
  ∀ (G : Type u) [Group G],
  (∀ n (x : Fin (n+2) → G), x ∈ (strings G).nonDegenerate (n+1) ↔
    ∀ i : Fin (n+1), x i.castSucc ≠ x i.succ) ∧
  (∀ n (x : (strings G) _⦋n⦌), (projection G).app _ x ∈ (orbits G).nonDegenerate n ↔
    x ∈ (strings G).nonDegenerate n) ∧
  ∃ t : StandardSimplex 0, identityVertex G = chart (strings G) 0 (fun _ => 1) t ∧
    vertex G = chart (orbits G) 0 ((projection G).app _ (fun _ => 1)) t

def contraction : Prop := ∀ (G : Type u) [Group G],
  ContractibleSpace (EG G) ∧ ContinuousMap.Homotopic (ContinuousMap.id (EG G))
    (ContinuousMap.const _ (identityVertex G))

def quotient : Prop := ∀ (G : Type u) [Group G],
  IsQuotientMap (barMap G) ∧
  (∀ x y : EG G, barMap G x = barMap G y ↔ ∃! g, (action G).act x g = y) ∧
  ∀ x : EG G, ∃ U : Set (EG G), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, ∀ g, (action G).act y g ∈ U → g = 1

def principal : Prop := ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G],
  IsCoveringMap (barMap G) ∧
  ∃ B : Cover G (BG G) (EG G), B.proj = ⇑(barMap G) ∧ B.action = action G

def natural : Prop :=
  (∀ (G : Type u) [Group G], mapE (MonoidHom.id G) = 𝟙 _ ∧ mapB (MonoidHom.id G) = 𝟙 _) ∧
  ∀ {G H : Type u} [Group G] [Group H] (f : G →* H),
    mapE f (identityVertex G) = identityVertex H ∧ mapB f (vertex G) = vertex H ∧
    (∀ x, barMap H (mapE f x) = mapB f (barMap G x)) ∧
    (∀ x g, mapE f ((action G).act x g) = (action H).act (mapE f x) (f g)) ∧
    ∀ {K : Type u} [Group K] (k : H →* K),
      mapE (k.comp f) = mapE f ≫ mapE k ∧ mapB (k.comp f) = mapB f ≫ mapB k

end CoverSpec
end JointTopology.Homotopy.Bar
