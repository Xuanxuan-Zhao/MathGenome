import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM

/-! Postnikov coefficient change (TOP04-5.5). The predicates are uniform
in the coefficient ring B, in particular for localRing P and primeField p.
No B-module structure is required on a cohomology coefficient group. -/
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
universe u v
namespace JointTopology.Homotopy.HStageData.Spec

abbrev comparisonType := ∀ (B : Type v) [CommRing B] (A : Type u) [AddCommGroup A], Prop

/-- Pullback on ordinary cohomology for all based CW tests, including
disconnected tests. Universe u indexes test spaces. -/
def comparison (B : Type v) [CommRing B] (A : Type u) [AddCommGroup A] : Prop :=
  ∀ {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V] {a : U} {b : V},
    a ∈ skeleton U 0 → b ∈ skeleton V 0 →
    ∀ f : PointedMap U V a b, HLocalData.Spec.homologyEquivalence B f →
      ∀ q : ℤ, IsIso ((Chains.ordinaryCohomologyFunctor_value ℤ A q).map
        (TopCat.ofHom f.map).op)

abbrev emComparisonType := ∀ (B : Type v) [CommRing B] (_ : ℕ)
  {A D : Type u} [AddCommGroup A] [AddCommGroup D], (A →+ D) → Prop

/-- Degree r+2. The labels specify which homomorphism the map represents. -/
def emComparison (B : Type v) [CommRing B] (r : ℕ)
    {A D : Type u} [AddCommGroup A] [AddCommGroup D] (φ : A →+ D) : Prop :=
  ∀ {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V]
    (K : HEM.Spec.Model (Multiplicative A) (r+1) U)
    (L : HEM.Spec.Model (Multiplicative D) (r+1) V)
    (f : PointedMap U V K.point L.point),
    (∀ z, (L.label (HPi.Spec.induced (r+1) f z)).toAdd = φ (K.label z).toAdd) →
    HLocalData.Spec.homologyEquivalence B f

abbrev stageHypothesesType := ∀ (B : Type v) [CommRing B] {X : Type u}
  [TopologicalSpace X] [CWStructure X] [SimplyConnectedSpace X]
  (x : X) (_ : x ∈ skeleton X 0) (D : ℕ → Type u) [∀ r, AddCommGroup (D r)],
  (∀ r, HPi.Spec.additivePi (r+1) X x →+ D r) → Prop

/-- D r is A' in degree r+2. The maps are given, not existentially chosen. -/
def stageHypotheses : stageHypothesesType.{u,v} :=
  fun B _ _ _ _ _ _ _ D _ φ =>
    ∀ r, emComparison B r (φ r) ∧ comparison.{u,v} B (D r)

abbrev localityCriterionType := ∀ (B : Type v) [CommRing B] {Y : Type u}
  [TopologicalSpace Y] [CWStructure Y] [SimplyConnectedSpace Y]
  (y : Y) (_ : y ∈ skeleton Y 0), Prop

/-- Only the cohomology criterion is imposed on the higher groups of Y. -/
def localityCriterion : localityCriterionType.{u,v} :=
  fun B _ Y _ _ _ y _ => ∀ r, comparison.{u,v} B (HPi.Spec.additivePi (r+1) Y y)

end JointTopology.Homotopy.HStageData.Spec
