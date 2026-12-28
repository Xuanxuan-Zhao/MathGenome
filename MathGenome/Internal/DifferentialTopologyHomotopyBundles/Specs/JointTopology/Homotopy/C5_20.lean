import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section
open CategoryTheory P202.Cellular
universe u
namespace JointTopology.Homotopy.Equivariant
open HCG

/-- Functoriality of the probe topology. -/
def kMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(K A, K B) where
  toFun a := forgetK.symm (f (forgetK a))
  continuous_toFun := by
    apply continuous_from_compactlyGenerated.{u} (X := A) (Y := K B)
    intro S g
    let ev : (Σ i : (T : CompHaus.{u}) × C(T, B), i.1) → K B :=
      fun p => forgetK.symm (p.1.2 p.2)
    have he : Continuous ev := continuous_coinduced_rng
    exact he.comp (continuous_sigmaMk (i := (⟨S, f.comp g⟩ : (T : CompHaus.{u}) × C(T, B))))

variable (G : Type u) [Group G]

/-- One object per subgroup, including conjugate subgroups separately. -/
structure Orbit where
  subgroup : Subgroup G

variable {G}
def Coset (H : Subgroup G) := G ⧸ H
instance (H : Subgroup G) : TopologicalSpace (Coset H) := ⊥
instance (H : Subgroup G) : DiscreteTopology (Coset H) := ⟨rfl⟩
instance (H : Subgroup G) : MulAction G (Coset H) :=
  inferInstanceAs (MulAction G (G ⧸ H))

def base (H : Subgroup G) : Coset H := QuotientGroup.mk (1 : G)

abbrev Arrow (A B : Orbit G) :=
  {f : Coset A.subgroup → Coset B.subgroup // ∀ g : G, ∀ x, f (g • x) = g • f x}

instance orbitCategory : Category (Orbit G) where
  Hom := Arrow
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun a x => by
    change g.val (f.val (a • x)) = a • g.val (f.val x)
    rw [f.property, g.property]⟩

variable (G) [Finite G] (X : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Ordinary CW attachment, grouped into discrete orbits. Equivariance on
the entire characteristic disk includes its attaching sphere. -/
structure CellOrbits [CWStructure X] where
  Index : ℕ → Type u
  stabilizer : ∀ n, Index n → Subgroup G
  label : ∀ n, (Σ i, Coset (stabilizer n i)) ≃ Cell X n
  action : ∀ n i (q : Coset (stabilizer n i)) (g : G) (d : Disk n),
    characteristic X n (label n ⟨i, g • q⟩) d =
      g • characteristic X n (label n ⟨i, q⟩) d

namespace Spec
def hasCellOrbits : Prop := ∃ _c : CWStructure X, Nonempty (CellOrbits G X)

variable {G}
abbrev rawFixed (H : Subgroup G) := {x : X // ∀ g : G, g ∈ H → g • x = x}
abbrev fixed (H : Subgroup G) := K (rawFixed X H)

variable (G) (Y : Type u) [TopologicalSpace Y] [CompactlyGeneratedSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y]
abbrev rawMap := {f : C(X, Y) // ∀ g : G, ∀ x, f (g • x) = g • f x}
abbrev mapping := K (rawMap G X Y)

variable {G X Y}
def restrictFixed (f : rawMap G X Y) (H : Subgroup G) :
    C(fixed X H, fixed Y H) :=
  kMap (A := rawFixed X H) (B := rawFixed Y H)
    ⟨fun x => ⟨f.val x.val, fun g hg => by
      rw [← f.property, x.property g hg]⟩,
      (f.val.continuous.comp continuous_subtype_val).subtype_mk _⟩

def weakOnFixed (f : rawMap G X Y) : Prop :=
  ∀ H : Subgroup G, HPi.Spec.weakEquivalence (restrictFixed f H)

variable (X)
abbrev orbitMaps (H : Subgroup G) := mapping G (Coset H) X

def precomp {A B : Orbit G} (a : Arrow A B) :
    C(orbitMaps X B.subgroup, orbitMaps X A.subgroup) :=
  let b : C(Coset A.subgroup, Coset B.subgroup) := ⟨a.val, continuous_of_discreteTopology⟩
  kMap (A := rawMap G (Coset B.subgroup) X) (B := rawMap G (Coset A.subgroup) X)
    ⟨fun f => ⟨f.val.comp b, fun g x => by
      change f.val (a.val (g • x)) = g • f.val (a.val x)
      rw [a.property, f.property]⟩,
      ((ContinuousMap.continuous_precomp b).comp continuous_subtype_val).subtype_mk _⟩

variable (G)
def orbitFunctor : (Orbit G)ᵒᵖ ⥤ TopCat.{u} where
  obj A := TopCat.of (orbitMaps X A.unop.subgroup)
  map a := TopCat.ofHom (precomp X a.unop)
  map_id _ := by rfl
  map_comp _ _ := by rfl

def evaluationType : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (X : Type u) [TopologicalSpace X]
    [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X] (H : Subgroup G),
    ∃ e : orbitMaps X H ≃ₜ fixed X H, ∀ f,
      (forgetK (e f)).val = (forgetK f).val (base H)

set_option linter.unusedVariables false

abbrev categoryType := ∀ {G : Type u} [Group G], Category.{u} (Orbit G)
@[instance_reducible] def category : categoryType.{u} := @orbitCategory

abbrev isGCWType := ∀ (G : Type u) [Group G] [Finite G] (X : Type u)
  [TopologicalSpace X] [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X], Prop
def isGCW : isGCWType.{u} := fun G _ _ X _ _ _ _ => hasCellOrbits G X

abbrev fixedType := ∀ {G : Type u} [Group G] (X : Type u)
  [TopologicalSpace X] [MulAction G X], Subgroup G → Type u
abbrev mappingType := ∀ (G : Type u) [Group G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] (Y : Type u) [TopologicalSpace Y] [MulAction G Y], Type u

abbrev restrictFixedType := ∀ {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {Y : Type u} [TopologicalSpace Y] [MulAction G Y],
  rawMap G X Y → ∀ H : Subgroup G, C(fixed X H, fixed Y H)

abbrev fixedWeakType := ∀ {G : Type u} [Group G] [Finite G] {X : Type u}
  [TopologicalSpace X] [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type u} [TopologicalSpace Y] [CompactlyGeneratedSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y], rawMap G X Y → Prop
def fixedWeak : fixedWeakType.{u} := fun f => weakOnFixed f

abbrev precompType := ∀ {G : Type u} [Group G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] {A B : Orbit G}, Arrow A B → C(orbitMaps X B.subgroup, orbitMaps X A.subgroup)

abbrev diagramType := ∀ (G : Type u) [Group G] [Finite G] (X : Type u)
  [TopologicalSpace X] [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X],
  (Orbit G)ᵒᵖ ⥤ TopCat.{u}
def diagram : diagramType.{u} := fun G _ _ X _ _ _ _ => orbitFunctor G X

end Spec
end JointTopology.Homotopy.Equivariant
