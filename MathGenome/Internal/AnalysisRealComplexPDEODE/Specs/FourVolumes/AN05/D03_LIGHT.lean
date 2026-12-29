import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CutFibers

open CategoryTheory TopologicalSpace Topology
namespace FourVolumes.AN05

def Expected.perturbDiscreteFibers : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n : ℕ}, IsStein A → DimensionLE A n →
    ∀ (U : Opens X) {m : ℕ}, n ≤ m → ∀ a : Fin m → Scalars A.ring U,
      letI : TopologicalSpace (GlobalHolomorphic A) :=
        SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤
      ∀ N ∈ 𝓝 (0 : Fin m → GlobalHolomorphic A), ∃ b ∈ N, ∀ v : Cn m,
        DiscreteTopology {x : U // ∀ i, sectionValue A (a i) x + globalValue A (b i) x.val = v i}

end FourVolumes.AN05
