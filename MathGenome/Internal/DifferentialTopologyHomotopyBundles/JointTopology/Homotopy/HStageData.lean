import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HStageData

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
universe u v
namespace JointTopology.Homotopy.HStageData

/-- Pullback on ordinary cohomology for all based CW tests, including
disconnected tests. Universe u indexes test spaces. -/
def comparison (B : Type v) [CommRing B] (A : Type u) [AddCommGroup A] : Prop :=
  ∀ {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V] {a : U} {b : V},
    a ∈ skeleton U 0 → b ∈ skeleton V 0 →
    ∀ f : PointedMap U V a b, HLocalData.Spec.homologyEquivalence B f →
      ∀ q : ℤ, IsIso ((Chains.ordinaryCohomologyFunctor_value ℤ A q).map
        (TopCat.ofHom f.map).op)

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

/-- The two assumptions of TOP04-5.5 on the given sequence of homomorphisms. -/
def stageHypotheses : Spec.stageHypothesesType.{u,v} :=
  fun B _ _ _ _ _ _ _ D _ φ =>
    ∀ r, emComparison B r (φ r) ∧ comparison B (D r)

/-- The hypothesis for locality refers only to the target's own groups. -/
def localityCriterion : Spec.localityCriterionType.{u,v} :=
  fun B _ Y _ _ _ y _ => ∀ r, comparison B (HPi.Spec.additivePi (r+1) Y y)

end JointTopology.Homotopy.HStageData
