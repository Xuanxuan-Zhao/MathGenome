import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.ClosabilityAndDoubleAdjoint

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

theorem adjoint_graph_iff {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (y : K) (z : H) :
    (y, z) ∈ A.adjoint.graph ↔
      ∀ x : A.domain, inner 𝕜 y (A x) = inner 𝕜 z (x : H) := by
  rw [show A.adjoint.graph = (hilbertAdjoint A).graph from rfl,
    mem_hilbertAdjoint_graph_iff A hA]
  constructor <;> intro h x <;> simpa only [inner_conj_symm] using
    congrArg (starRingEnd 𝕜) (h x)

theorem adjoint_domain_iff_bound {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (y : K) :
    y ∈ A.adjoint.domain ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : A.domain, ‖inner 𝕜 y (A x)‖ ≤ C * ‖(x : H)‖ := by
  constructor
  · intro hy
    let u : A.adjoint.domain := ⟨y, hy⟩
    refine ⟨‖A.adjoint u‖, norm_nonneg _, fun x => ?_⟩
    rw [(adjoint_graph_iff A hA y _).mp (A.adjoint.mem_graph u) x]
    exact norm_inner_le_norm _ _
  · rintro ⟨C, _, h⟩
    rw [LinearPMap.mem_adjoint_domain_iff]
    exact (((innerₛₗ 𝕜 y).comp A.toFun).mkContinuous C h).continuous

theorem adjoint_closed {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) : A.adjoint.IsClosed := by
  exact LinearPMap.adjoint_isClosed hA

theorem adjoint_antitone {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (B : Operator 𝕜 H K)
    (hB : Dense (B.domain : Set H)) (h : A ≤ B) : B.adjoint ≤ A.adjoint := by
  apply LinearPMap.le_of_le_graph
  rintro ⟨y, z⟩ hy
  apply (adjoint_graph_iff A hA y z).mpr
  intro x
  let u : B.domain := ⟨x, h.1 x.prop⟩
  have he : A x = B u := h.2 rfl
  rw [he]
  exact (adjoint_graph_iff B hB y z).mp hy u

theorem closable_iff_dense_adjoint {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) :
    A.IsClosable ↔ Dense (A.adjoint.domain : Set K) := by
  exact isClosable_iff_dense_hilbertAdjoint A hA

theorem closure_eq_double_adjoint {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (hc : A.IsClosable) :
    A.closure = A.adjoint.adjoint := by
  exact closure_eq_hilbertAdjoint_hilbertAdjoint A hA hc

theorem adjoint_closure_eq {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : Operator 𝕜 H K) (hA : Dense (A.domain : Set H)) (hc : A.IsClosable) :
    A.closure.adjoint = A.adjoint := by
  have hd : Dense (A.closure.domain : Set H) := hA.mono A.le_closure.1
  refine le_antisymm (adjoint_antitone A hA _ hd A.le_closure) ?_
  apply LinearPMap.le_of_le_graph
  rintro ⟨y, z⟩ hy
  apply (adjoint_graph_iff A.closure hd y z).mpr
  intro x
  have hs : IsClosed {p : H × K | inner 𝕜 y p.2 = inner 𝕜 z p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  have hg : (A.graph : Set (H × K)) ⊆ {p | inner 𝕜 y p.2 = inner 𝕜 z p.1} := by
    intro p hp
    obtain ⟨u, rfl⟩ := A.mem_graph_iff'.mp hp
    exact (adjoint_graph_iff A hA y z).mp hy u
  have hx := A.closure.mem_graph x
  rw [← hc.graph_closure_eq_closure_graph] at hx
  exact closure_minimal hg hs hx

end FourVolumeAnalysis.AN09
