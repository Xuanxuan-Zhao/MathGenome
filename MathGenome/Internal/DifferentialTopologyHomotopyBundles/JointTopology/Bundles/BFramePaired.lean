import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFramePullCells
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open Top03Specs.LocalSingular P202Specs.SingularChains P202.Cellular P202Specs.Topology CategoryTheory HomologicalComplex
open P202.Homology.CellLocalization JointTopology.Homotopy HObCo.Spec
open C3_10.Spec HCellularCover Stages.FirstGroup
open private connectivity emptyPart empty_carrier from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u

open Loop.Obstruction.Naturality ConeGeometry
variable {X Y Dst : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [TopologicalSpace Dst] [CWStructure Dst] [ConnectedSpace Dst]
    (V : VBundle ℝ X) (m : V.Metric) {j n : ℕ}
    (f : C(Y,X)) (T : System f (projection V m j) n) (a : Points f (projection V m j))

lemma paired (g : CellularMap Dst Y) (hr : V.rank = j+(n+3))
    (s : Loop.Section (pullInc (inc V m j) f) (n+2))
    (q : Loop.Section (pullInc (inc V m j) (f.comp g.map)) (n+2)) :
    ∃ v : BigCo T a (n+3), ∃ w : BigCo (induced T g) (basePts a g) (n+3),
      Valid V m f T a s v ∧ Valid V m (f.comp g.map) (induced T g) (basePts a g) q w ∧
      BigSame (induced T g) (basePts a g) w (onCo (L:=T) a g v) := by
  let := C1_6.cwGenerated X
  let := CWParacompact.base X
  let y := Classical.choice (inferInstance : Nonempty Y)
  let z := Classical.choice (inferInstance : Nonempty Dst)
  let A := skeletalSubcomplex Y (n+3)
  let B := skeletalSubcomplex Dst (n+3)
  obtain ⟨_,_,⟨Q⟩,_,pr⟩ := connected_primary V m stiefel hr f
  obtain ⟨_,_,_,_,pr'⟩ := connected_primary V m stiefel hr (f.comp g.map)
  obtain ⟨cs,⟨S⟩⟩ := (pr T a A y).1
  obtain ⟨U,hU⟩ := @(pr T a A y).2 cs S
  obtain ⟨ds,⟨P⟩⟩ := (pr' (induced T g) (basePts a g) B z).1
  obtain ⟨W,hW⟩ := @(pr' (induced T g) (basePts a g) B z).2 ds P
  obtain ⟨e,t,ht,he⟩ := ConeGeometry.fundamental.{u} n Q
  obtain ⟨v,hv,hv',h0,_⟩ := relative_obstruction U Q e (hU Q e) (sectionLift V m f s)
  obtain ⟨w,hw,hw',h1,_⟩ := relative_obstruction W Q e (hW Q e) (sectionLift V m (f.comp g.map) q)
  have hp := primary_pull z (fibration V m j) (connectivity V m stiefel hr)
    U g W Q e _ _ v w hv hw hv' hw'
  refine ⟨(U.z _ v).val,(W.z _ w).val,⟨closed_co U v hv,h0,?_⟩,⟨closed_co W w hw,h1,?_⟩,hp⟩
  · refine independently V m f hr U s v hv Q ?_
    intro c F
    have hc : c ∉ A.cells (n+3) := by simp [A,skeletalSubcomplex]
    obtain ⟨k,d,i,hk,hi,hv⟩ := oriented_value Q e t ht he U _ v hv hv' ⟨c,hc⟩
    exact move_constant f T Q i hi (chart_transport V m f s c F k hk) _ hv
  · refine independently V m _ hr W q w hw Q ?_
    intro c F
    have hc : c ∉ B.cells (n+3) := by simp [B,skeletalSubcomplex]
    obtain ⟨k,d,i,hk,hi,hw⟩ := oriented_value Q e t ht he W _ w hw hw' ⟨c,hc⟩
    exact move_constant (f.comp g.map) (induced T g) Q i hi
      (chart_transport V m (f.comp g.map) q c F k hk) _ hw

def joinCells (b : CellularMap Y X) (g : CellularMap Dst Y) : CellularMap Dst X :=
  ⟨b.map.comp g.map,fun i _ h => b.skeletal i (g.skeletal i h)⟩

lemma induced_join (L : TransportSystem V m j n) (b : CellularMap Y X) (g : CellularMap Dst Y) :
    induced (induced L b) g = induced L (joinCells b g) := by
  unfold induced
  congr 1
  funext i k t
  have ht : (t.map g.map).map b.map = t.map (joinCells b g).map := by
    induction t using Quotient.inductionOn; rfl
  exact congrArg (fun r => L.T r) ht

end JointTopology.Bundles.FrameNatural.Twisted
end
