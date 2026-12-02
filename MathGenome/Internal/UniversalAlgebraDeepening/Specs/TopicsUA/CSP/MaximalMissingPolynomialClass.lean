import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.StrongArcPruning

namespace TopicsUA.CSP.MaximalMissingPolynomialClassSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec

universe u v w

variable {n : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (signature n) (D x)}

/-- The full lists with one parent pinned to the specified ambient congruence class. -/
def pinClass (y : V) (σ : Congruence (A y)) (q : Quotient σ.toSetoid) :
    ∀ x, Set (D x) :=
  fun x => {a | ∀ h : x = y, σ.quotientMap (h ▸ a) = q}

/-- A class is attainable when all copies of the pinned parent can be assigned to it
in a single solution. All other copies have their full ambient domains. -/
def attainableClasses {W : Type w} (parent : W → V)
    (J : TableInstance (fun x => D (parent x)))
    (y : V) (σ : Congruence (A y)) : Set (Quotient σ.toSetoid) :=
  {q | (J.capSpec (fun x => pinClass y σ q (parent x))).SolvableSpec}

def maximalMissingPolynomialClass : Prop :=
  ∀ {n : ℕ} {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (y : V) (σ : Congruence (A y)) (G : Set (D y)),
    (∀ x, ambient (A x) ()) →
    I.CompatibleSpec A → I.CycleConsistentSpec →
    CrucialInstanceSpec.supportedIncidenceIrreducible I → I.SolvableSpec →
    isStep () (.PC σ) G Set.univ →
    (¬ ∃ a ∈ I.solutionsSpec, a y ∈ G) →
    I.UsedSpec y ∧
    (CrucialInstanceSpec.omitNullary I).solutionsSpec = I.solutionsSpec ∧
    ∃ (W : Type v) (hW : Finite W) (parent : W → V)
      (J K : TableInstance (fun x => D (parent x))) (q : Quotient σ.toSetoid),
      let U := fun x => pinClass y σ q (parent x)
      let T := ArcPruningTreesSpec.arcClosure J U
      ExpandedCoverSpec.expandedCover (CrucialInstanceSpec.omitNullary I) parent J ∧
      ExpandedCoverSpec.expandedCover I parent J ∧
      J.CompatibleSpec (fun x => A (parent x)) ∧
      (∀ k : J.Index, (J.table k).scope.Nonempty) ∧
      J.CycleConsistentSpec ∧ CrucialInstanceSpec.supportedIncidenceIrreducible J ∧
      (attainableClasses parent J y σ).Nonempty ∧ q ∉ attainableClasses parent J y σ ∧
      (∀ (X : Type v) (_ : Finite X) (p : X → V)
        (H : TableInstance (fun x => D (p x))),
        ExpandedCoverSpec.expandedCover I p H → H.CompatibleSpec (fun x => A (p x)) →
        attainableClasses p H y σ ≠ Set.univ →
        attainableClasses parent J y σ ⊆ attainableClasses p H y σ →
        attainableClasses p H y σ = attainableClasses parent J y σ) ∧
      isStep () (.PC σ) (pinClass y σ q y) Set.univ ∧
      T ≤ U ∧ J.ArcConsistentCapSpec T ∧ (∀ x, (T x).Nonempty) ∧
      (∀ x, isStrong (A (parent x)) () (T x)) ∧
      (∀ x, ∃ (Y : Type v) (_ : Finite Y) (p : Y → W)
        (B : TableInstance (fun z => D (parent (p z)))) (r : Y),
        p r = x ∧ ExpandedCoverSpec.treeCover J p B ∧
        ExpandedCoverSpec.expandedCover I (parent ∘ p) B ∧
        ArcPruningTreesSpec.rootValues (parent := p) B r U = T (p r)) ∧
      CrucialWeakeningSpec.descendant J K ∧
      ExpandedCoverSpec.expandedCover J (id : W → W) K ∧
      ExpandedCoverSpec.expandedCover I parent K ∧
      K.CompatibleSpec (fun x => A (parent x)) ∧
      (∀ k : K.Index, (K.table k).scope.Nonempty) ∧
      K.CycleConsistentSpec ∧ CrucialInstanceSpec.supportedIncidenceIrreducible K ∧
      K.ArcConsistentCapSpec T ∧
      @CrucialInstanceSpec.crucial W (fun x => D (parent x)) (signature n)
        (fun x => ‹∀ x, Finite (D x)› (parent x)) K (fun x => A (parent x)) T

end TopicsUA.CSP.MaximalMissingPolynomialClassSpec
