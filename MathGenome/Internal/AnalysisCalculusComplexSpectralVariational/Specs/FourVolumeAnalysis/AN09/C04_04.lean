import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01
import Mathlib.Analysis.InnerProductSpace.LinearPMap

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.AdjointSpec

def adjoint_graph_iff :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (y : K) (z : H),
    (y, z) ∈ A.adjoint.graph ↔
      ∀ x : A.domain, inner 𝕜 y (A x) = inner 𝕜 z (x : H)

def adjoint_domain_iff_bound :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (y : K),
    y ∈ A.adjoint.domain ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : A.domain, ‖inner 𝕜 y (A x)‖ ≤ C * ‖(x : H)‖

def adjoint_closed :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)), A.adjoint.IsClosed

def adjoint_antitone :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (B : Operator 𝕜 H K)
    (hB : Dense (B.domain : Set H)) (h : A ≤ B), B.adjoint ≤ A.adjoint

def closable_iff_dense_adjoint :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)),
    A.IsClosable ↔ Dense (A.adjoint.domain : Set K)

def closure_eq_double_adjoint :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (hc : A.IsClosable),
    A.closure = A.adjoint.adjoint

def adjoint_closure_eq :=
  ∀ {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (hc : A.IsClosable),
    A.closure.adjoint = A.adjoint

end FourVolumeAnalysis.AN09.AdjointSpec
