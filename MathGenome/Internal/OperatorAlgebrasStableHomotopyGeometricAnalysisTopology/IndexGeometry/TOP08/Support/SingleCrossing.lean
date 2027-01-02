import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SingleCrossing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBallTube
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.SingleCrossing
open JointTopology HandleData SurgeryData Crossing Set Filter Topology
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
universe u

theorem bridge : bridgeType.{u} := by
  intro d k q L M a R b h
  obtain ⟨c,hc,unique,X,localEq,sur⟩ := h
  obtain ⟨p,hp,ep⟩ := (unique (c.symm 0)).mpr rfl
  obtain ⟨j,hj,ej⟩ := JointTopology.Surgery.centered p.1
  have dz {i : ℕ} : (disk (0 : V i)).val = 0 := by simp [disk]
  have hd : DifferentiableAt ℝ X 0 := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at sur
    have zero (v : V k) : (0 : V k) = v := (sur v).choose_spec
    let : Subsingleton (V k) := ⟨fun x y => (zero x).symm.trans (zero y)⟩
    exact hn (hasFDerivAt_of_subsingleton X 0).differentiableAt
  let D := (fderiv ℝ X 0).toLinearMap
  have bij : Function.Bijective D := ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let e := (LinearEquiv.ofBijective D bij).toContinuousLinearEquiv
  refine ⟨c,j,hc,hj,?_,?_,X,e,?_,hd.hasFDerivAt⟩
  · rw [ej,← ep]
    exact congrArg R.insert (Prod.ext rfl (Subtype.ext (hp.1.trans dz.symm)))
  · ext y
    constructor
    · rintro ⟨⟨⟨t,v⟩,hv,rfl⟩,hy⟩
      have eq : v = disk 0 := Subtype.ext (Eq.trans hv dz.symm)
      subst v
      rw [(unique t).mp hy]
      rfl
    · rintro (rfl : y = _)
      exact ⟨⟨_,dz,rfl⟩,(unique _).mpr rfl⟩
  · filter_upwards [localEq] with u hu
    obtain ⟨w,hw,hx⟩ := hu
    exact ⟨w.1,w.2,hw.symm,hx.symm⟩

theorem cancel : cancelType.{u} := by
  intro d k q _ _ A L M P C D E c a b S T hs ht h
  obtain ⟨G,g,hG,hg,top,fix⟩ :=
    Cancellation.cancel c a b S T hs ht (bridge h)
  exact ⟨G,g,hG,hg,top,fun f => BallTube.carry hg f,fix⟩

theorem zero : zeroType.{u} := BallTube.cancel

open ReorderData

theorem matched : matchedType.{u} := by
  intro d k A B C hk hd P m
  obtain ⟨J⟩ := JointTopology.Surgery.reducedProduct hk hd P m
  obtain ⟨b,hb,eb⟩ := Lower.cylinderCollar J
  obtain ⟨F,r,hF,lo,hi,hr,fix⟩ := Lower.compareIncoming (D := C) b P.collars.left
  obtain ⟨op,sur⟩ := Lower.diffeoProduct (Y := C.W) (Z := C.W) hF
  have prod : initialProduct A C.W (F ∘ J.j) := by
    refine ⟨⟨op.1.comp J.product.1.1,?_⟩,sur.comp J.product.2⟩
    intro z n s f x h
    exact (J.product.1.2 z n s f x h).trans (op.2 _ n s (J.j ∘ f) x rfl)
  have top : range (fun x => F (J.j (x,1))) = range C.outgoing.map := by
    change range (F ∘ fun x => J.j (x,1)) = _
    rw [range_comp,J.top,← range_comp,hi]
  let K : Cylinder C := ⟨F ∘ J.j,prod,fun x =>
    (congrArg F (J.base x)).trans (congrFun lo x),top⟩
  obtain ⟨f,hf,sf,eq⟩ := Lower.cylinderTop K
  let e := (Equiv.ofBijective f ⟨hf.1.injective,sf⟩).toHomeomorphOfContinuousOpen
    hf.1.continuous hf.1.isOpenMap
  have g : IsDiffeomorphism B.smooth A.smooth e.symm := by
    refine ⟨DGlue.smoothOfMatches e.symm.continuous ?_,f,
      DGlue.smoothOfMatches hf.1.continuous hf.2,e.apply_symm_apply,e.symm_apply_apply⟩
    intro z n s l x _
    rw [hf.2 _ n s (e.symm ∘ l) x rfl,
      show f ∘ e.symm ∘ l = l from funext fun y => e.apply_symm_apply (l y)]
  refine ⟨K,e.symm,g,fun a => BallTube.carry g a,fun y => ?_,
    min r 1,lt_min hr one_pos,fun x s t h ht => ?_⟩
  · exact (eq (e.symm y)).symm.trans (congrArg C.outgoing.map (e.apply_symm_apply y))
  · let v : Ico (0:ℝ) b.width := ⟨s.val,s.property.1,by rw [hb]; exact (lt_min_iff.mp ht).2⟩
    exact (congrArg F (eb x v t h).symm).trans (fix x v s rfl (lt_min_iff.mp ht).1)

end IndexGeometry.TOP08.SingleCrossing
