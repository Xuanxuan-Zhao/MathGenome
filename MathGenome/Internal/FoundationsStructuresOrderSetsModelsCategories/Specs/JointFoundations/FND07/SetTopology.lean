import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace JointFoundations.FND07.Topology
variable {M : Type w} (E : M → M → Prop)

/-- Internal finiteness via an enumeration, allowing repetitions. -/
def isFinite (A : M) : Prop :=
  ∃ o, leastInductive E o ∧ ∃ n, E n o ∧ ∃ f, graphOn E f n ∧ isRange E f A

def familyOn (X C : M) : Prop := ∀ U, E U C → incl E U X

def intersection (A B D : M) : Prop := ∀ x, E x D ↔ E x A ∧ E x B

def isTopology (X T : M) : Prop :=
  familyOn E X T ∧ (∃ z, E z T ∧ voidSet E z) ∧ E X T ∧
  (∀ C, incl E C T → ∃ U, E U T ∧ ∀ x, E x U ↔ ∃ V, E V C ∧ E x V) ∧
  ∀ U, E U T → ∀ V, E V T → ∃ W, E W T ∧ intersection E U V W

def complement (X A B : M) : Prop := ∀ x, E x B ↔ E x X ∧ ¬ E x A

/-- Properties relative to a given space (X,T). -/
def isClosed (X T A : M) : Prop := incl E A X ∧ ∃ U, E U T ∧ complement E X A U

def isClopen (X T A : M) : Prop := E A T ∧ isClosed E X T A

def isBasis (X T B : M) : Prop :=
  isTopology E X T ∧ incl E B T ∧
  ∀ U, E U T → ∀ x, E x U → ∃ V, E V B ∧ E x V ∧ incl E V U

/-- Intersection relative to X, hence X itself for an empty family. -/
def commonPoint (X C x : M) : Prop := E x X ∧ ∀ U, E U C → E x U

def basicIntersection (X S V : M) : Prop :=
  ∃ C, incl E C S ∧ isFinite E C ∧ ∀ x, E x V ↔ commonPoint E X C x

def generatedBy (X T S : M) : Prop :=
  familyOn E X S ∧ isTopology E X T ∧
  ∀ U, E U T ↔ ∃ B, (∀ V, E V B → basicIntersection E X S V) ∧
    ∀ x, E x U ↔ ∃ V, E V B ∧ E x V

def isSubspace (X T Y R : M) : Prop :=
  isTopology E X T ∧ incl E Y X ∧ ∀ V, E V R ↔ ∃ U, E U T ∧ intersection E Y U V

def preimage (X f V U : M) : Prop :=
  ∀ x, E x U ↔ E x X ∧ ∃ y, E y V ∧ graphValue E f x y

def isContinuous (X T Y R f : M) : Prop :=
  isTopology E X T ∧ isTopology E Y R ∧ graphOn E f X ∧
  (∀ x y, graphValue E f x y → E y Y) ∧
  ∀ V, E V R → ∃ U, E U T ∧ preimage E X f V U

def isHausdorff (X T : M) : Prop :=
  isTopology E X T ∧ ∀ x, E x X → ∀ y, E y X → x ≠ y →
    ∃ U, E U T ∧ E x U ∧ ∃ V, E V T ∧ E y V ∧ ∀ z, E z U → ¬ E z V

def covers (X C : M) : Prop := ∀ x, E x X → ∃ U, E U C ∧ E x U

def isCompact (X T : M) : Prop :=
  isTopology E X T ∧ ∀ C, incl E C T → covers E X C →
    ∃ D, incl E D C ∧ isFinite E D ∧ covers E X D

def finiteIntersectionProperty (X C : M) : Prop :=
  familyOn E X C ∧ ∀ D, incl E D C → isFinite E D → ∃ x, commonPoint E X D x

namespace Syntax
open JointFoundations.FND02
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def indF (a : α) : Form α :=
  bex a (empty v0) ⊓ ball a (bex (↑₁ a) (successor v1 v0))

def omegaF (o : α) : Form α :=
  indF o ⊓ univ ((indF v0).imp (subset (↑₁ o) v0))

def isFiniteF (A : α) : Form α :=
  exist (omegaF v0 ⊓ bex v0 (exist (functionGraph v0 v1 ⊓
    exactSet (rangeEntry v1 v0) (↑₃ A))))

def familyOnF (X C : α) : Form α := ball C (subset v0 (↑₁ X))

def intersectionF (A B D : α) : Form α :=
  exactSet (mem v0 (↑₁ A) ⊓ mem v0 (↑₁ B)) D

def isTopologyF (X T : α) : Form α :=
  familyOnF X T ⊓ (bex T (empty v0) ⊓ (mem X T ⊓
    (univ ((subset v0 (↑₁ T)).imp (bex (↑₁ T) (exactSet (bex v2 (mem v1 v0)) v0))) ⊓
      ball T (ball (↑₁ T) (bex (↑₂ T) (intersectionF v2 v1 v0))))))

def complementF (X A B : α) : Form α :=
  exactSet (mem v0 (↑₁ X) ⊓ (mem v0 (↑₁ A)).not) B

def isClosedF (X T A : α) : Form α :=
  subset A X ⊓ bex T (complementF (↑₁ X) (↑₁ A) v0)

def isClopenF (X T A : α) : Form α := mem A T ⊓ isClosedF X T A

def isBasisF (X T B : α) : Form α :=
  isTopologyF X T ⊓ (subset B T ⊓ ball T (ball v0 (bex (↑₂ B)
    (mem v1 v0 ⊓ subset v0 v2))))

def commonPointF (X C x : α) : Form α := mem x X ⊓ ball C (mem (↑₁ x) v0)

def basicIntersectionF (X S V : α) : Form α :=
  exist (subset v0 (↑₁ S) ⊓ (isFiniteF v0 ⊓ exactSet (commonPointF (↑₂ X) v1 v0) (↑₁ V)))

def generatedByF (X T S : α) : Form α :=
  familyOnF X S ⊓ (isTopologyF X T ⊓ exactSet (exist
    (ball v0 (basicIntersectionF (↑₃ X) (↑₃ S) v0) ⊓
      exactSet (bex v1 (mem v1 v0)) v1)) T)

def isSubspaceF (X T Y R : α) : Form α :=
  isTopologyF X T ⊓ (subset Y X ⊓ exactSet
    (bex (↑₁ T) (intersectionF (↑₂ Y) v0 v1)) R)

def preimageF (X f V U : α) : Form α :=
  exactSet (mem v0 (↑₁ X) ⊓ bex (↑₁ V) (eval (↑₂ f) v1 v0)) U

def isContinuousF (X T Y R f : α) : Form α :=
  isTopologyF X T ⊓ (isTopologyF Y R ⊓ (functionGraph f X ⊓
    (univ (univ ((eval (↑₂ f) v1 v0).imp (mem v0 (↑₂ Y)))) ⊓
      ball R (bex (↑₁ T) (preimageF (↑₂ X) (↑₂ f) v1 v0)))))

def isHausdorffF (X T : α) : Form α :=
  isTopologyF X T ⊓ ball X (ball (↑₁ X) ((Core.eq v1 v0).not.imp
    (bex (↑₂ T) (mem v2 v0 ⊓ bex (↑₃ T) (mem v2 v0 ⊓ ball v1 (mem v0 v1).not)))))

def coversF (X C : α) : Form α := ball X (bex (↑₁ C) (mem v1 v0))

def isCompactF (X T : α) : Form α :=
  isTopologyF X T ⊓ univ ((subset v0 (↑₁ T)).imp ((coversF (↑₁ X) v0).imp
    (exist (subset v0 v1 ⊓ (isFiniteF v0 ⊓ coversF (↑₂ X) v0)))))

def finiteIntersectionPropertyF (X C : α) : Form α :=
  familyOnF X C ⊓ univ ((subset v0 (↑₁ C)).imp ((isFiniteF v0).imp
    (exist (commonPointF (↑₂ X) v1 v0))))

end Syntax
end JointFoundations.FND07.Topology

open JointFoundations.FND02 JointFoundations.FND07.Topology
open JointFoundations.FND07.Topology.Syntax
namespace Specs.JointFoundations.FND07

def isFinite_type := ∀ {M : Type w}, (M → M → Prop) → M → Prop
def isFinite_value : isFinite_type.{w} := @isFinite

def isFiniteSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (A : α),
  satisfies E (isFiniteF A) s ↔ isFinite E (s A)

def familyOn_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def familyOn_value : familyOn_type.{w} := @familyOn

def familyOnSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α),
  satisfies E (familyOnF X C) s ↔ familyOn E (s X) (s C)

def intersection_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def intersection_value : intersection_type.{w} := @intersection

def intersectionSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (A B D : α),
  satisfies E (intersectionF A B D) s ↔ intersection E (s A) (s B) (s D)

def isTopology_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def isTopology_value : isTopology_type.{w} := @isTopology

def isTopologySemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α),
  satisfies E (isTopologyF X T) s ↔ isTopology E (s X) (s T)

def complement_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def complement_value : complement_type.{w} := @complement

def complementSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X A B : α),
  satisfies E (complementF X A B) s ↔ complement E (s X) (s A) (s B)

def isClosed_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isClosed_value : isClosed_type.{w} := @isClosed

def isClosedSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T A : α),
  satisfies E (isClosedF X T A) s ↔ isClosed E (s X) (s T) (s A)

def isClopen_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isClopen_value : isClopen_type.{w} := @isClopen

def isClopenSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T A : α),
  satisfies E (isClopenF X T A) s ↔ isClopen E (s X) (s T) (s A)

def isBasis_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isBasis_value : isBasis_type.{w} := @isBasis

def isBasisSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T B : α),
  satisfies E (isBasisF X T B) s ↔ isBasis E (s X) (s T) (s B)

def commonPoint_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def commonPoint_value : commonPoint_type.{w} := @commonPoint

def commonPointSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C x : α),
  satisfies E (commonPointF X C x) s ↔ commonPoint E (s X) (s C) (s x)

def basicIntersection_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def basicIntersection_value : basicIntersection_type.{w} := @basicIntersection

def basicIntersectionSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X S V : α),
  satisfies E (basicIntersectionF X S V) s ↔ basicIntersection E (s X) (s S) (s V)

def generatedBy_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def generatedBy_value : generatedBy_type.{w} := @generatedBy

def generatedBySemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T S : α),
  satisfies E (generatedByF X T S) s ↔ generatedBy E (s X) (s T) (s S)

def isSubspace_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def isSubspace_value : isSubspace_type.{w} := @isSubspace

def isSubspaceSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T Y R : α),
  satisfies E (isSubspaceF X T Y R) s ↔ isSubspace E (s X) (s T) (s Y) (s R)

def preimage_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def preimage_value : preimage_type.{w} := @preimage

def preimageSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X f V U : α),
  satisfies E (preimageF X f V U) s ↔ preimage E (s X) (s f) (s V) (s U)

def isContinuous_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → Prop
def isContinuous_value : isContinuous_type.{w} := @isContinuous

def isContinuousSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T Y R f : α),
  satisfies E (isContinuousF X T Y R f) s ↔ isContinuous E (s X) (s T) (s Y) (s R) (s f)

def isHausdorff_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def isHausdorff_value : isHausdorff_type.{w} := @isHausdorff

def isHausdorffSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α),
  satisfies E (isHausdorffF X T) s ↔ isHausdorff E (s X) (s T)

def covers_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def covers_value : covers_type.{w} := @covers

def coversSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α),
  satisfies E (coversF X C) s ↔ covers E (s X) (s C)

def isCompact_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def isCompact_value : isCompact_type.{w} := @isCompact

def isCompactSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X T : α),
  satisfies E (isCompactF X T) s ↔ isCompact E (s X) (s T)

def finiteIntersectionProperty_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def finiteIntersectionProperty_value : finiteIntersectionProperty_type.{w} := @finiteIntersectionProperty

def finiteIntersectionPropertySemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (X C : α),
  satisfies E (finiteIntersectionPropertyF X C) s ↔ finiteIntersectionProperty E (s X) (s C)

end Specs.JointFoundations.FND07
