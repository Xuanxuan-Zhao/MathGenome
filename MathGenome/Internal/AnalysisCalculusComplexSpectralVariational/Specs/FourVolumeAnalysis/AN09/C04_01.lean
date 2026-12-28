import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.OperatorDomains
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! AN09-C04-01. We use LinearPMap.graph, IsClosed and IsClosable directly.
The basic definitions work already on normed spaces. -/
noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.GraphSpec

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

def graphL2Type := Operator 𝕜 X Y → Submodule 𝕜 (WithLp 2 (X × Y))
def graphL2 (A : Operator 𝕜 X Y) : Submodule 𝕜 (WithLp 2 (X × Y)) :=
  A.graph.comap (WithLp.linearEquiv 2 𝕜 (X × Y)).toLinearMap

def graphPointType := (A : Operator 𝕜 X Y) → A.domain → graphL2 A
def graphPoint (A : Operator 𝕜 X Y) (x : A.domain) : graphL2 A :=
  ⟨WithLp.toLp 2 ((x : X), A x), A.mem_graph x⟩

def IsCoreType := Operator 𝕜 X Y → Submodule 𝕜 X → Prop
def IsCore (A : Operator 𝕜 X Y) (D : Submodule 𝕜 X) : Prop :=
  A.IsClosed ∧ D ≤ A.domain ∧ Dense {p : graphL2 A | p.val.fst ∈ D}

def resolventSetType := Operator 𝕜 X X → Set 𝕜
def resolventSet (A : Operator 𝕜 X X) : Set 𝕜 :=
  {ζ | Nonempty (ResolventInverse A ζ)}

def spectrumType := Operator 𝕜 X X → Set 𝕜
def spectrum (A : Operator 𝕜 X X) : Set 𝕜 := (resolventSet A)ᶜ

def reversedInverseType := (A : Operator 𝕜 X X) → (ζ : 𝕜) → ResolventInverse A ζ → X →L[𝕜] X
def reversedInverse (A : Operator 𝕜 X X) (ζ : 𝕜) (R : ResolventInverse A ζ) : X →L[𝕜] X :=
  -R.inverse

def graphLaws : Prop :=
  ∀ A B : Operator 𝕜 X Y,
    (∀ p : X × Y, p ∈ A.graph ↔ ∃ x : A.domain, ((x : X), A x) = p) ∧
    (A = B ↔ A.graph = B.graph) ∧ (A ≤ B ↔ A.graph ≤ B.graph) ∧
    (A.IsClosed ↔ IsClosed (A.graph : Set (X × Y))) ∧
    (A.IsClosable ↔ ∃ C : Operator 𝕜 X Y, A.graph.topologicalClosure = C.graph) ∧
    (A.IsClosable → A.closure.graph = A.graph.topologicalClosure)

def domainLaws : Prop :=
  ∀ (A : Operator 𝕜 Y Z) (B C : Operator 𝕜 X Y),
    (B + C).domain = B.domain ⊓ C.domain ∧
    ∀ x : X, x ∈ (OperatorDomainsSpec.productValue A B).domain ↔
      ∃ h : x ∈ B.domain, B ⟨x, h⟩ ∈ A.domain

def graphNormLaw : Prop :=
  ∀ (A : Operator 𝕜 X Y) (x : A.domain),
    ‖graphPoint A x‖ = Real.sqrt (‖(x : X)‖ ^ 2 + ‖A x‖ ^ 2)

def inverseLaws : Prop :=
  ∀ (A : Operator 𝕜 X X) (ζ : 𝕜) (R : ResolventInverse A ζ),
    let S := reversedInverse A ζ R
    (∀ y, ∃ h : S y ∈ A.domain, A ⟨S y, h⟩ - ζ • S y = y) ∧
    (∀ x : A.domain, S (A x - ζ • (x : X)) = (x : X))

def graphL2TypeFull :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    graphL2Type (𝕜 := 𝕜) (X := X) (Y := Y)

def graphPointTypeFull :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    graphPointType (𝕜 := 𝕜) (X := X) (Y := Y)

def IsCoreTypeFull :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    IsCoreType (𝕜 := 𝕜) (X := X) (Y := Y)

def resolventSetTypeFull :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    resolventSetType (𝕜 := 𝕜) (X := X)

def spectrumTypeFull :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    spectrumType (𝕜 := 𝕜) (X := X)

def reversedInverseTypeFull :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    reversedInverseType (𝕜 := 𝕜) (X := X)

def graphLawsFull :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    graphLaws (𝕜 := 𝕜) (X := X) (Y := Y)

def domainLawsFull :=
  ∀ {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z],
    domainLaws (𝕜 := 𝕜) (X := X) (Y := Y) (Z := Z)

def graphNormLawFull :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    graphNormLaw (𝕜 := 𝕜) (X := X) (Y := Y)

def inverseLawsFull :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    inverseLaws (𝕜 := 𝕜) (X := X)

end FourVolumeAnalysis.AN09.GraphSpec
