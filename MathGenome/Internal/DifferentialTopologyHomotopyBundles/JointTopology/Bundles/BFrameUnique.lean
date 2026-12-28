import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwisted
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open ConeGeometry
open P202.Cellular P202Specs.Topology Loop Loop.Obstruction Loop.Difference
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open JointTopology.CellQuotients JointTopology.CellChains HCover.Spec
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.CellularDegrees P202.Homology.CellularDegrees
open P202Specs.SingularChains Top03Specs.LocalSingular
open Top03.UniversalCoverDeckAction HSingLocalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [CWStructure X]

variable {L : LocalSystems.integral.{0,u} X} [ConnectedSpace X]

lemma zero_local (Q : HObChange.Spec.Orientation (n+2)) (w : Z L (n+3))
    (hw : Vanishes w.val)
    (hc : ∀ c : Cell X (n+3), read w.val (characteristic X (n+3) c) Q.q = 0) :
    Same L w.val 0 := by
  let x : X := Classical.arbitrary _
  obtain ⟨⟨S,⟨B⟩⟩,model⟩ := C3_7.prove_comparison
    (skeletalSubcomplex X (n+3)) x L
  obtain ⟨U,_⟩ := model B
  have coordinates (Q : HObChange.Spec.Orientation (n+2)) (v : U.co.X (n+3))
      (hv : U.co.d (n+3) (n+4) v = 0)
      (hv0 : ∀ c : Cell X (n+3), read (U.z _ v).val (characteristic X (n+3) c) Q.q = 0) :
      U.hom.hom.f (n+3) v = 0 := by
    obtain ⟨e,t,ht0,he⟩ := ConeGeometry.fundamental.{u} n Q
    have cmp := HCellularCover.comparison B
    let o := Function.update (fun r => (cmp.2.2.1 r).some) (n+3) e
    obtain ⟨b,hb,act,_⟩ := cmp.2.2.2 o
    apply (U.h _).injective
    rw [map_zero]
    apply Subtype.ext
    apply (b (n+3)).ext
    intro j
    obtain ⟨⟨i,g⟩,rfl⟩ := (B.label _).surjective j
    have ht := act _ i g 1
    rw [mul_one] at ht
    rw [← ht,(U.h _ _).property g,hb]
    simp only [o,Function.update_self]
    obtain ⟨γ,hγ⟩ := (pathClassBijective x (characteristic X (n+3) i.val (Loop.center _))).surjective
      ⟨_,B.projects _ i 1 (Loop.center _)⟩
    have hγ' := congrArg Subtype.val hγ
    have hz : valueOn (U.z _ v).val (characteristic X (n+3) i.val) Q.q = 0 := hv0 i.val
    rw [wide_integral Q e t ht0 he U v hv i γ hγ',hz,back,map_zero,map_zero]
    rfl
  let t : LocalSystems.RelativeCochain (CellChains.total (skeletalSubcomplex X (n+3))) L
      (n+3) := ⟨w.val,fun a ha => hw a fun y => by
        have h := ha y
        change P202Specs.SingularChains.simplexEquiv (TopCat.of X) _ a y ∈
          (skeletalSubcomplex X (n+3)).carrier at h
        rwa [skeletalSubcomplex_carrier] at h⟩
  let v := (U.z _).symm t
  have e : U.z _ v = t := (U.z _).apply_symm_apply t
  have hv : U.co.d (n+3) (n+4) v = 0 := by
    apply (U.z _).injective
    rw [U.dz,e,map_zero]
    exact Subtype.ext w.property
  obtain ⟨a,ha⟩ := Relative.kernel U v hv (coordinates Q v hv (by rw [e]; exact hc))
  refine ⟨(U.z _ a).val,?_⟩
  rw [sub_zero]
  have h := U.dz (n+2) a
  rw [ha,e] at h
  exact congrArg Subtype.val h.symm

lemma same_local (Q : HObChange.Spec.Orientation (n+2))
    {a b : Co L (n+3)} {v w : Z L (n+3)}
    (ha : Same L v.val a) (hb : Same L w.val b)
    (hv : Vanishes v.val) (hw : Vanishes w.val)
    (h : ∀ c : Cell X (n+3), read v.val (characteristic X (n+3) c) Q.q =
      read w.val (characteristic X (n+3) c) Q.q) : Same L a b := by
  have van : Vanishes (v-w).val := by
    intro t ht
    change v.val t - w.val t = 0
    rw [hv t ht,hw t ht,sub_zero]
  have zero (c : Cell X (n+3)) :
      read (v-w).val (characteristic X (n+3) c) Q.q = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr (h c))
    unfold read Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [AddSubgroup.coe_sub,Pi.sub_apply,lifted,map_sub]
    have subZ {A : Type} [AddCommGroup A] (k : ℤ) (a b : A) : k • (a-b) = k • a - k • b := smul_sub k a b
    exact subZ _ _ _
  obtain ⟨p,hp⟩ := zero_local Q (v-w) van zero
  obtain ⟨q,hq⟩ := ha
  obtain ⟨r,hr⟩ := hb
  refine ⟨p-q+r,?_⟩
  rw [map_add,map_sub,hp,hq,hr,sub_zero]
  change v.val - w.val - (v.val - a) + (w.val - b) = a - b
  abel


end JointTopology.Bundles.FrameNatural.Twisted
end
