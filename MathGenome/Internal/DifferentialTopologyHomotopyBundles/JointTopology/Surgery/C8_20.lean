import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_20
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
import Batteries.Tactic.OpenPrivate

namespace JointTopology.SourceRank
open Whitney Control DifferentRank SmoothManifolds ModelData FiniteRegularityData
  Filter Topology
open FiniteRegularity (chartDerivative_comp chartDerivative_id coordinateDerivative_eq)
open private goodNear from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_8
open private valid center onTube smooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
noncomputable section
universe u v w z b t
set_option maxHeartbeats 800000

private theorem sameImage {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {A B : Stratum S} {P : Stratum R}
    {r : A.carrier → P.carrier} {s : B.carrier → P.carrier}
    (sr : IsSmooth A.smooth P.smooth r)
    {U : StratumTube.{u,w,z} A} {V : StratumTube.{v,b,t} P} {x : B.carrier}
    (hx : x.val ∈ U.tube.domain)
    (ht : TubeSubmersionAt A B U.tube x hx)
    (hg : s =ᶠ[𝓝 x] r ∘ (retract U ∘ Subtype.val)) :
    radialRankAt A B P P r s U V x := by
  let p : B.carrier → A.carrier := retract U ∘ Subtype.val
  have ea : r (p x) = s x := hg.self_of_nhds.symm
  obtain ⟨hy,ey⟩ := center V (s x)
  obtain ⟨_,c,hc,xc,d,hd,ad,F,hF,onto,rep⟩ := ht
  have xd : p x ∈ d.source := by
    change retract U x.val ∈ d.source
    rwa [onTube U hx]
  refine ⟨hx,hy,ea.trans ey.symm,c,hc,xc,d,hd,xd,F,hF,rep,?_⟩
  let e := chart P (s x)
  obtain ⟨he,ye⟩ := valid P (s x)
  have re : r (p x) ∈ e.source := ea.symm ▸ ye
  have hp := manifoldContDiffAt_comp S.smoothStructure.property.1.1
    (B.embedded.1 x) (smooth U hx)
  have chain := chartDerivative_comp ⊤ le_top c d e p r x xc hp.1
    (hp.2 c hc d hd xc xd) ((sr (p x)).2 d hd e he xd re)
  have proj : chartDerivative c d p x =
      (ContinuousLinearMap.fst ℝ (ModelData.Euclidean A.dim) ℝ).comp (fderiv ℝ F (c x).val) := by
    refine coordinateDerivative_eq c _ x xc _ ⟨_,(hF.differentiableAt (by simp)).hasFDerivAt.fst,?_⟩
    filter_upwards [rep] with z hz
    obtain ⟨h,_,eq⟩ := hz
    change (F (c z).val).1 = (d (retract U z.val)).val
    rw [eq,onTube U h]
  have ds := (DomainDefiningFunctions.chartDerivative_congr c e hg).trans chain
  rw [proj] at ds
  have ident : (retract V ∘ Subtype.val : P.carrier → P.carrier) = id :=
    funext fun y => (center V y).2
  intro L H J K w v q
  change (∃ u, chartDerivative c e s x u = w ∧ fderiv ℝ F (c x).val u = (v,q)) ↔
    chartDerivative e (chart P (r (p x))) (retract V ∘ Subtype.val) (s x) w =
      chartDerivative d (chart P (r (p x))) r (p x) v
  have ce : chart P (r (p x)) = e := congrArg (chart P) ea
  rw [ce,ident,chartDerivative_id e _ ye,ds]
  change (∃ u, chartDerivative d e r (p x) (fderiv ℝ F (c x).val u).1 = w ∧
    fderiv ℝ F (c x).val u = (v,q)) ↔ w = chartDerivative d e r (p x) v
  constructor
  · rintro ⟨u,hu,hv⟩
    rw [← hu,hv]
  · intro hw
    obtain ⟨u,hu⟩ := onto (v,q)
    exact ⟨u,by rw [hu]; exact hw.symm,hu⟩

theorem near : statement.{u,v,w,z,b,t} := by
  intro n m k l M N _ _ S R A B P Q g r s dis wh hg hr hs sr ss subr subs af U V compat a
  have base := DifferentRank.near A B P Q g r s hg hr hs sr ss subr subs af U V compat a
  filter_upwards [base.eventually_nhds, goodNear U.tube dis a (wh a)] with y hbase ht
  rintro x rfl
  have hx := hbase.self_of_nhds x rfl
  refine ⟨hx,?_⟩
  rintro rfl
  apply sameImage sr hx.1 (ht x.property hx.1)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually hbase] with z hz
  exact (center V (s z)).2.symm.trans (hz z rfl).2.2.1.symm

end
end JointTopology.SourceRank
