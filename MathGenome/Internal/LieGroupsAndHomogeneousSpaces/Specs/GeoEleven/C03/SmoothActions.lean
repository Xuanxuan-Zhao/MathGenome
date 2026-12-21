import Mathlib.Algebra.Group.Subgroup.MulOpposite
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Algebra.ProperAction.Basic

open MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SmoothActions

section Algebraic

set_option linter.checkUnivs false

variable {G M : Type*} [Group G]

section Left

variable [MulAction G M]

def leftOrbitMapType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction G M], M → G → M

/-- The orbit map at `x` for the left action. -/
def leftOrbitMapValue (x : M) (g : G) : M := g • x

def leftStabilizerType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction G M], M → Subgroup G

/-- The subgroup of elements fixing `x`. -/
abbrev leftStabilizerValue (x : M) : Subgroup G := MulAction.stabilizer G x

def LeftOrbitSpaceType.{g, m} : Type _ :=
  ∀ (G : Type g) (M : Type m) [Group G] [MulAction G M], Type m

/-- The quotient of `M` by the left action's orbit relation. With a topology on `M`,
the standard quotient instance gives this space the quotient topology. -/
abbrev LeftOrbitSpaceValue (G M : Type*) [Group G] [MulAction G M] :=
  MulAction.orbitRel.Quotient G M

def leftOrbitProjectionType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction G M], M → LeftOrbitSpaceValue G M

/-- The left orbit quotient projection. -/
def leftOrbitProjectionValue (x : M) : LeftOrbitSpaceValue G M :=
  Quotient.mk (MulAction.orbitRel G M) x

def ProperLeftActionType : Type _ :=
  ∀ (G M : Type*) [Group G] [MulAction G M] [TopologicalSpace G] [TopologicalSpace M], Prop

/-- Properness of the left action map `(g, x) ↦ (g • x, x)`. -/
abbrev ProperLeftActionValue (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace G] [TopologicalSpace M] : Prop :=
  ProperSMul G M

def leftOrbitProjection_isQuotientMapType : Prop :=
  ∀ {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M],
    Topology.IsQuotientMap (leftOrbitProjectionValue (G := G) (M := M))

end Left

section Right

variable [MulAction Gᵐᵒᵖ M]

def rightOrbitMapType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction Gᵐᵒᵖ M], M → G → M

/-- The orbit map `g ↦ xg` for the right action, expressed as an opposite group action. -/
def rightOrbitMapValue (x : M) (g : G) : M := op g • x

def rightStabilizerType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction Gᵐᵒᵖ M], M → Subgroup G

/-- The right stabilizer, regarded as a subgroup of the original group. -/
abbrev rightStabilizerValue (x : M) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ x).unop

def RightOrbitSpaceType.{g, m} : Type _ :=
  ∀ (G : Type g) (M : Type m) [Group G] [MulAction Gᵐᵒᵖ M], Type m

/-- The quotient of `M` by the right action's orbit relation, with the standard quotient
topology whenever `M` has a topology. -/
abbrev RightOrbitSpaceValue (G M : Type*) [Group G] [MulAction Gᵐᵒᵖ M] :=
  MulAction.orbitRel.Quotient Gᵐᵒᵖ M

def rightOrbitProjectionType : Type _ :=
  ∀ {G M : Type*} [Group G] [MulAction Gᵐᵒᵖ M], M → RightOrbitSpaceValue G M

/-- The right orbit quotient projection. -/
def rightOrbitProjectionValue (x : M) : RightOrbitSpaceValue G M :=
  Quotient.mk (MulAction.orbitRel Gᵐᵒᵖ M) x

def ProperRightActionType : Type _ :=
  ∀ (G M : Type*) [Group G] [MulAction Gᵐᵒᵖ M] [TopologicalSpace G] [TopologicalSpace M], Prop

/-- Properness of the right action map `(x, g) ↦ (xg, x)`. -/
def ProperRightActionValue (G M : Type*) [Group G] [MulAction Gᵐᵒᵖ M]
    [TopologicalSpace G] [TopologicalSpace M] : Prop :=
  IsProperMap (fun p : M × G ↦ (op p.2 • p.1, p.1))

def rightOrbitProjection_isQuotientMapType : Prop :=
  ∀ {G M : Type*} [Group G] [MulAction Gᵐᵒᵖ M] [TopologicalSpace M],
    Topology.IsQuotientMap (rightOrbitProjectionValue (G := G) (M := M))

end Right

end Algebraic

section Smooth

variable {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]

-- Using a general target model includes identity and ordinary half-space models.
-- The Lie group uses the boundaryless model throughout.
section Left

variable [MulAction G M]

set_option linter.checkUnivs false in
def SmoothLeftActionType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M], ModelWithCorners ℝ F H → Prop

/-- A left action is smooth if its action on the product is jointly smooth. -/
abbrev SmoothLeftActionValue (I : ModelWithCorners ℝ F H) : Prop :=
  ContMDiffSMul 𝓘(ℝ, E) I ∞ G M

set_option linter.checkUnivs false in
def leftOrbitDifferentialType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H) (x : M),
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I x

/-- The orbit differential at the identity, with target fiber at `x` by the unit action law. -/
noncomputable def leftOrbitDifferentialValue (I : ModelWithCorners ℝ F H) (x : M) :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I x :=
  Eq.rec (motive := fun y _ ↦ TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I y)
    (mfderiv 𝓘(ℝ, E) I (leftOrbitMapValue x) (1 : G)) (one_smul G x)

set_option linter.checkUnivs false in
def leftFundamentalFieldType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H),
    TangentSpace 𝓘(ℝ, E) (1 : G) → (x : M) → TangentSpace I x

/-- Apply the left orbit differential at the identity to the fixed Lie algebra vector. -/
noncomputable def leftFundamentalFieldValue (I : ModelWithCorners ℝ F H)
    (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M) : TangentSpace I x :=
  leftOrbitDifferentialValue I x X

set_option linter.checkUnivs false in
def leftOrbitMap_contMDiffType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H),
    SmoothLeftActionValue (E := E) (G := G) (M := M) I →
    ∀ x : M, ContMDiff 𝓘(ℝ, E) I ∞ (leftOrbitMapValue (G := G) x)

end Left

section Right

variable [MulAction Gᵐᵒᵖ M]

set_option linter.checkUnivs false in
def SmoothRightActionType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M], ModelWithCorners ℝ F H → Prop

/-- A right action is smooth if `(x, g) ↦ xg` is jointly smooth. -/
def SmoothRightActionValue (I : ModelWithCorners ℝ F H) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, E)) I ∞ (fun p : M × G ↦ op p.2 • p.1)

set_option linter.checkUnivs false in
def rightOrbitDifferentialType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H) (x : M),
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I x

/-- The right orbit differential at the identity, with target fiber at `x`. -/
noncomputable def rightOrbitDifferentialValue (I : ModelWithCorners ℝ F H) (x : M) :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I x :=
  Eq.rec (motive := fun y _ ↦ TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace I y)
    (mfderiv 𝓘(ℝ, E) I (rightOrbitMapValue x) (1 : G)) (one_smul Gᵐᵒᵖ x)

set_option linter.checkUnivs false in
def rightFundamentalFieldType : Type _ :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H),
    TangentSpace 𝓘(ℝ, E) (1 : G) → (x : M) → TangentSpace I x

/-- Apply the right orbit differential at the identity to the fixed Lie algebra vector. -/
noncomputable def rightFundamentalFieldValue (I : ModelWithCorners ℝ F H)
    (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M) : TangentSpace I x :=
  rightOrbitDifferentialValue I x X

set_option linter.checkUnivs false in
def rightOrbitMap_contMDiffType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H),
    SmoothRightActionValue (E := E) (G := G) (M := M) I →
    ∀ x : M, ContMDiff 𝓘(ℝ, E) I ∞ (rightOrbitMapValue (G := G) x)

end Right

end Smooth

end Specs.GeoEleven.SmoothActions
