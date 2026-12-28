import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwisted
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
variable {X Y Dst : Type u} [TopologicalSpace Dst] [CWStructure Dst] {z : Dst} [zz : CWStructure (HCover.Spec.Total z)] [TopologicalSpace X] [TopologicalSpace Y] [CWStructure Y]
    {E : Type u} [TopologicalSpace E] {f : C(Y,X)} {p : C(E,X)} {n : ℕ}
    {L : System f p n} {a : Points f p} {y : Y} [orig : CWStructure (HCover.Spec.Total y)]
    {A : Subcomplex Y} {R : Lifted A y}


lemma induced_id (L : System f p n) : induced L (idCells Y) = L := by
  cases L
  unfold induced
  congr 1
  funext i j t
  have ht : t.map (idCells Y).map = t := by induction t using Quotient.inductionOn; rfl
  rw [ht]

variable [ConnectedSpace Y] [ConnectedSpace Dst] [HCG.Spec.Generated E] [HCG.Spec.Generated X]

abbrev basePts (a : Points f p) (g : CellularMap Dst Y) : Points (f.comp g.map) p :=
  fun t => a (g.map t)

abbrev onCo (a : Points f p) (g : CellularMap Dst Y) (v : BigCo L a (n+3)) :
    BigCo (induced L g) (basePts a g) (n+3) :=
  fun t => v (postcompose (TopCat.ofHom g.map) t)


def Grounded (L : System f p n) (a : Points f p) (Q : HObChange.Spec.Orientation (n+2))
    (e : Ori.{u} (n+3)) (v : BigCo L a (n+3)) : Prop :=
  ∀ (x : Y) [CWStructure (HCover.Spec.Total x)] (P : Lifted (emptyPart Y) x)
    (K : C3_7.Model P (coeff L a)), C3_10.Spec.Result K Q e →
      ∃ q : K.co.cycles (n+3), (K.z _ (K.co.iCycles _ q)).val = v ∧
        ∃ s u, C3_10.Spec.Realizes K Q e s u ∧ ClassOf K _ u (K.co.homologyπ _ q)

lemma push_empty (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p)
    (hc : ∀ x, ConnectedThrough (HTransport.Spec.Fiber p x) (n+2))
    (U : C3_7.Model R (coeff L a)) (g : CellularMap Dst Y)
    (Q : HObChange.Spec.Orientation (n+2)) (e : Ori.{u} (n+3))
    (s : LiftOn f p (stage A (n+3))) (v : U.co.X (n+3))
    (hv : U.co.d (n+3) (n+4) v = 0)
    (sv : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v)) :
    Grounded (induced L g) (basePts a g) Q e (onCo (L:=L) a g (U.z _ v).val) := by
  intro x cs P K hK
  have h : Set.MapsTo g.map (emptyPart Dst).carrier A.carrier := by
    rw [empty_carrier];intro y hy; exact False.elim hy
  obtain ⟨k,hk,hn⟩ := @C3_10.natural Y Dst _ _ _ _ _ _ E X _ _ _ _ f p hp n hc L a A _ g h y x orig cs R P U K
  let q := U.co.cyclesMk v (n+4) ((ComplexShape.up ℕ).next_eq' rfl) hv
  have eq : U.co.iCycles _ q = v := U.co.i_cyclesMk _ _ _ _
  let s' := HObNatural.Spec.pull g h s
  obtain ⟨u,hu⟩ := hK.2.1 s'
  have hv' := class_cycle U q
  rw [eq] at hv'
  have hc' := hn Q e s _ u _ sv hu hv'
  refine ⟨cyclesMap k _ q,?_,s',u,hu,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,eq,hk]
    rfl
  · rw [←ModuleCat.comp_apply,←homologyπ_naturality,ModuleCat.comp_apply]
    exact hc'

lemma push_id (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p)
    (hc : ∀ x, ConnectedThrough (HTransport.Spec.Fiber p x) (n+2))
    (U : C3_7.Model R (coeff L a))
    (Q : HObChange.Spec.Orientation (n+2)) (e : Ori.{u} (n+3))
    (s : LiftOn f p (stage A (n+3))) (v : U.co.X (n+3))
    (hv : U.co.d (n+3) (n+4) v = 0)
    (sv : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v)) :
    Grounded L a Q e (U.z _ v).val := by
  have h := push_empty hp hc U (idCells Y) Q e s v hv sv
  change Grounded (f:=f) (induced L (idCells Y)) a Q e (U.z _ v).val at h
  rw [induced_id] at h
  exact h

lemma primary_pull (other : Dst) (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p)
    (hc : ∀ x, ConnectedThrough (HTransport.Spec.Fiber p x) (n+2))
    (U : C3_7.Model R (coeff L a)) (g : CellularMap Dst Y)
    {D : Subcomplex Dst} {S : Lifted D z}
    (W : C3_7.Model S (coeff (induced L g) (basePts a g)))
    (Q : HObChange.Spec.Orientation (n+2)) (e : Ori.{u} (n+3))
    (s : LiftOn f p (stage A (n+3))) (t : LiftOn (f.comp g.map) p (stage D (n+3)))
    (v : U.co.X (n+3)) (w : W.co.X (n+3)) (hv : U.co.d (n+3) (n+4) v = 0) (hw : W.co.d (n+3) (n+4) w = 0)
    (sv : C3_10.Spec.Realizes U Q e s (U.hom.hom.f _ v)) (tw : C3_10.Spec.Realizes W Q e t (W.hom.hom.f _ w)) :
    BigSame (induced L g) (basePts a g) (W.z _ w).val (onCo (L:=L) a g (U.z _ v).val) := by
  let B := emptyPart Dst
  let L' := induced L g
  let a' := basePts a g
  have hB : B.carrier = ∅ := empty_carrier
  have h : Set.MapsTo g.map B.carrier A.carrier := by rw [hB];intro x hx; exact False.elim hx
  have i : Set.MapsTo (idCells Dst).map B.carrier D.carrier := by rw [hB];intro x hx; exact False.elim hx
  obtain ⟨_,_,_,_,pr⟩ := C3_10.primary (f.comp g.map) p hp n hc
  obtain ⟨cs,⟨P⟩⟩ := (pr L' a' B other).1
  obtain ⟨K,hK⟩ := @(pr L' a' B other).2 cs P

  have pre : LiftOn (f.comp g.map) p B.carrier := by
    rw [hB]
    exact ⟨⟨fun u => False.elim u.property,continuous_of_discreteTopology⟩,fun u => False.elim u.property⟩
  obtain ⟨α,hα,_⟩ := (hK Q e).2.2.2.2 pre
  have canonical (r : BigCo L' a' (n+3)) (hr : Grounded L' a' Q e r) :
      ∃ q : K.co.cycles (n+3), (K.z _ (K.co.iCycles _ q)).val = r ∧ K.co.homologyπ _ q = α := by
    obtain ⟨q,hq,s',u,hu,hcl⟩ := @hr other cs P K (hK Q e)
    have hf := hα s' u (by intro b; exact False.elim (show b.val ∈ (∅ : Set Dst) from hB ▸ b.property)) hu
    exact ⟨q,hq,((hK Q e).2.2.1 _ u hu).2.2.unique hcl hf⟩
  obtain ⟨w',ew,pw⟩ := canonical _ (push_id hp hc W Q e t w hw tw)
  obtain ⟨v',ev,pv⟩ := canonical _ (push_empty hp hc U g Q e s v hv sv)
  obtain ⟨b,hb⟩ := homologous w' v' (pw.trans pv.symm)
  have eq := K.dz (n+2) b
  rw [hb,map_sub] at eq
  refine ⟨(K.z _ b).val,?_⟩
  rw [←ew,←ev]
  exact congrArg Subtype.val eq.symm
end JointTopology.Bundles.FrameNatural.Twisted
end
