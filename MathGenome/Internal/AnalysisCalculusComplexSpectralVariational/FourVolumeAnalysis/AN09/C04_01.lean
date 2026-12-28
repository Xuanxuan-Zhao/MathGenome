import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01

noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

abbrev graphL2 (A : Operator 𝕜 X Y) : Submodule 𝕜 (WithLp 2 (X × Y)) :=
  GraphSpec.graphL2 A

abbrev graphPoint (A : Operator 𝕜 X Y) (x : A.domain) : graphL2 A :=
  GraphSpec.graphPoint A x

def IsCore (A : Operator 𝕜 X Y) (D : Submodule 𝕜 X) : Prop :=
  GraphSpec.IsCore A D

def resolventSet (A : Operator 𝕜 X X) : Set 𝕜 := GraphSpec.resolventSet A

def spectrum (A : Operator 𝕜 X X) : Set 𝕜 := GraphSpec.spectrum A

/-- Inverse in the sign convention of the normal spectral theorem. -/
def reversedInverse (A : Operator 𝕜 X X) (ζ : 𝕜) (R : ResolventInverse A ζ) : X →L[𝕜] X :=
  GraphSpec.reversedInverse A ζ R

theorem graphLaws : GraphSpec.graphLaws (𝕜 := 𝕜) (X := X) (Y := Y) := by
  intro A B
  exact ⟨fun _ => A.mem_graph_iff', ⟨congrArg LinearPMap.graph, LinearPMap.eq_of_eq_graph⟩,
    ⟨LinearPMap.le_graph_of_le, LinearPMap.le_of_le_graph⟩, Iff.rfl, Iff.rfl,
    fun h => h.graph_closure_eq_closure_graph.symm⟩

theorem domainLaws : GraphSpec.domainLaws (𝕜 := 𝕜) (X := X) (Y := Y) (Z := Z) := by
  intro A B C
  exact ⟨rfl, fun _ => Iff.rfl⟩

theorem graphNormLaw : GraphSpec.graphNormLaw (𝕜 := 𝕜) (X := X) (Y := Y) := by
  intro A x
  exact WithLp.prod_norm_eq_of_L2 (graphPoint A x).val

theorem inverseLaws : GraphSpec.inverseLaws (𝕜 := 𝕜) (X := X) := by
  intro A ζ R
  constructor
  · intro y
    refine ⟨A.domain.neg_mem (R.mem_domain y), ?_⟩
    change A (-(⟨R.inverse y, R.mem_domain y⟩ : A.domain)) - ζ • (-R.inverse y) = y
    rw [A.map_neg, smul_neg, neg_sub_neg, R.right_inverse]
  · intro x
    change -R.inverse (A x - ζ • (x : X)) = (x : X)
    rw [← map_neg, neg_sub, R.left_inverse]

end FourVolumeAnalysis.AN09
