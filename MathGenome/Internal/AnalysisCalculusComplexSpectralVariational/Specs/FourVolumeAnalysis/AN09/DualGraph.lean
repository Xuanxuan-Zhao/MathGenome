import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.BanachAdjoint

/-! AN09, Theorem 3.3. The adjoint is the partial map of the continuous
extension relation. The duals are scalar-linear even over the complex field. -/
open ExpandedFA.Unbounded BanachAdjointSpec
namespace FourVolumeAnalysis.AN09.DualGraphSpec

def adjointDomain : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    ∀ g : Y →L[𝕜] 𝕜, g ∈ (adjointValue A).domain ↔
      ∃ C : ℝ, ∀ x : A.domain, ‖g (A x)‖ ≤ C * ‖(x : X)‖

def adjointExtension : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    ∀ g : (adjointValue A).domain, ∀ f : X →L[𝕜] 𝕜,
      f = adjointValue A g ↔ ∀ x : A.domain, f (x : X) = (g : Y →L[𝕜] 𝕜) (A x)

def adjointAnnihilator : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    {p : (X →L[𝕜] 𝕜) × (Y →L[𝕜] 𝕜) |
      ∀ z : X × Y, z ∈ A.graph → p.1 z.1 + p.2 z.2 = 0} =
    {p | ∃ g : (adjointValue A).domain, p = (-adjointValue A g, (g : Y →L[𝕜] 𝕜))}

def adjointKernel : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    {g : Y →L[𝕜] 𝕜 | ∀ y ∈ A.toFun.range, g y = 0} =
      ((adjointValue A).ker : Set (Y →L[𝕜] 𝕜))

def adjointClosed : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    (adjointValue A).IsClosed

def adjointClosure : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    A.IsClosable → adjointValue A.closure = adjointValue A

end FourVolumeAnalysis.AN09.DualGraphSpec
