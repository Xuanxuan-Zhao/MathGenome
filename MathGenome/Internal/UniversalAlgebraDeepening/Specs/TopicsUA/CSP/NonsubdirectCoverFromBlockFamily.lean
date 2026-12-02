import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.DeficientBlockWeakenings

namespace TopicsUA.CSP.NonsubdirectCoverFromBlockFamilySpec

open UniversalAlgebra
open BlockClosureTreesSpec
open CrucialInstanceSpec
open DeficientBlockWeakeningsSpec
open OperationIdentitiesSpec (signature specialWNU)
open Strong.StepsSpec (DividingType dividingStep)

universe u v

/-- Keep a subset of the variables and actual tables of the larger instance.
The embedding uses the same ambient algebra at each retained variable. -/
def IsSubinstance {V W : Type v} {D : V → Type u} (J : TableInstance D)
    (e : W ↪ V) (H : TableInstance (fun x => D (e x))) : Prop :=
  ∀ T ∈ H.constraints, copyTable e (fun _ => rfl) T ∈ J.constraints

/-- The second structural outcome in V214. All solution and walk tests on
the subinstance use its unrestricted domains. -/
def HasCrucialNonsubdirectCover {V : Type v} {D : V → Type u} {n : ℕ}
    [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra (signature n) (D x)) (U : ∀ x, Set (D x)) : Prop :=
  ∃ (W : Type v) (_ : Finite W) (p : W → V)
    (J : TableInstance (fun x => D (p x))),
    ExpandedCoverSpec.expandedCover I p J ∧
    J.CompatibleSpec (fun x => A (p x)) ∧
    crucial J (fun x => A (p x)) (fun x => U (p x)) ∧
    ∃ (X : Type v) (_ : Finite X) (e : X ↪ W)
      (H : TableInstance (fun x => D (p (e x)))),
      IsSubinstance J e H ∧ H.LinkedSpec ∧
      bridgeConnected H (fun x => A (p (e x))) ∧ ¬ H.SubdirectSolutionsSpec

/-- The structural dichotomy available by strong induction on total cap size,
in its supported-incidence form. Variables that become unused may be kept. -/
def StructuralAlternativeBelow.{ud, vd} (n rank : ℕ) : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)),
    totalSize U < rank →
    (∀ x, specialWNU ((A x).op ())) →
    (∀ x, (U x).Nonempty) →
    I.CompatibleSpec A → I.CycleConsistentSpec →
    supportedIncidenceIrreducible I →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    I.ArcConsistentCapSpec U → strongCaps A () U → crucial I A U →
    (bridgeConnected I A ∧ linearType I A ∧ I.SubdirectSolutionsSpec) ∨
      HasCrucialNonsubdirectCover I A U

/-- The deficient-family branch of V214 in which one of the normalized
weakenings fails the first structural outcome. -/
def nonsubdirectCoverFromBlockFamily.{ud, vd} : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z))
    (t : DividingType) (C : Set (D z)),
    (∀ x, specialWNU ((A x).op ())) → (∀ x, (U x).Nonempty) →
    I.CompatibleSpec A → I.CycleConsistentSpec →
    supportedIncidenceIrreducible I →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    (∀ x, I.UsedSpec x) → incidenceConnected I →
    I.ArcConsistentCapSpec U → strongCaps A () U → crucial I A U →
    dividingStep () t σ C (U z) →
    StructuralAlternativeBelow.{ud, vd} n (totalSize U) →
    ∀ (K₀ : NormalizedInstance A) (F : Set (NormalizedInstance A)),
      IsDeficientFamily I U σ K₀ F →
    ∀ K ∈ F,
      ¬ (bridgeConnected K.toInstance A ∧ linearType K.toInstance A ∧
        K.toInstance.SubdirectSolutionsSpec) →
      HasCrucialNonsubdirectCover I A U

end TopicsUA.CSP.NonsubdirectCoverFromBlockFamilySpec
