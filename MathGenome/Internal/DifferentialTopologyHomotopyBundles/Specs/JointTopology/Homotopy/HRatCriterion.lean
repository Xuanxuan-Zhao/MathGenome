import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_13

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.HRatCriterion.Spec
open C5_1.Spec PL

/-- Rationalizations are localizations at all primes. The induced map exists
and the test applies to every representative of its based homotopy class.
The map criterion does not require finite type. -/
def criterion : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X Y U V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure X] [CWStructure Y] [CWStructure U] [CWStructure V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0))
    (a : ↥(skeleton U 0)) (b : ↥(skeleton V 0))
    (i : PointedMap X U x.val a.val) (j : PointedMap Y V y.val b.val),
    rLocal Set.univ a → rLocal Set.univ b →
    C5_6.Spec.universal Set.univ i → C5_6.Spec.universal Set.univ j →
    ∀ f : PointedMap X Y x.val y.val,
    (∃ g : PointedMap U V a.val b.val,
      (g.map.comp i.map).HomotopicRel (j.map.comp f.map) {x.val}) ∧
    ∀ g : PointedMap U V a.val b.val,
      (g.map.comp i.map).HomotopicRel (j.map.comp f.map) {x.val} →
      ((∃ h : PointedMap V U b.val a.val,
         (h.map.comp g.map).HomotopicRel (ContinuousMap.id U) {a.val} ∧
         (g.map.comp h.map).HomotopicRel (ContinuousMap.id V) {b.val}) ↔
       (spacePull P (TopCat.ofHom f.map)).IsQuasiIso)

end JointTopology.Homotopy.HRatCriterion.Spec
