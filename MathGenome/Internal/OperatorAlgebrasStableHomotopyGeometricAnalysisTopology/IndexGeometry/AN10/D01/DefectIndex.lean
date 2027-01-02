import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.DefectIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.IndexBoundary

noncomputable section
namespace IndexGeometry.AN10.D01.DefectIndex
open StableData.Spec StableOperations ProjectionNormal Groups Basics IndexMap
open Suspension.Spec Algebra GrothendieckAddGroup
universe u
set_option maxHeartbeats 2000000
variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D} {n : ℕ}

lemma pushQuad (f : A →⋆ₙₐ[ℂ] D) (a b c d : AugMat A n) :
    push f (quad a b c d) = quad (push f a) (push f b) (push f c) (push f d) := by
  ext j k : 1
  change Unitization.starMap f (quad a b c d j k) = _
  simp only [quad,blocks,CStarMatrix.ofMatrix_apply,Matrix.submatrix_apply]
  cases finSumFinEquiv.symm j <;> cases finSumFinEquiv.symm k <;> rfl

lemma idealProjection (h : IsExtension i π) {a : AugMat A n}
    (ha : Projection (U A) a) (e : push π a = 0) :
    ∃ b : AugMat I n, Projection (U I) b ∧ eps b = 0 ∧ push i b = a := by
  obtain ⟨b,hb⟩ := descend h (x:=a) (y:=0) (by rw [e,map_zero,map_zero])
  refine ⟨b,⟨inj h ?_,inj h ?_⟩, (epsAmp i b).symm.trans ?_,hb⟩
  · rw [map_star,hb,ha.1]
  · rw [map_mul,hb,ha.2]
  · change eps (push i b) = 0
    rw [hb,← epsAmp π a]
    exact (congrArg eps e).trans eps_zero

def doubled (a : AugMat A n) := quad a (1-a*star a) (1-star a*a) (star a)

lemma doubledProperties {a : AugMat A n} (ha : PartialIsometry (U A) a) :
    doubled a ∈ unitary _ ∧
    doubled a * q (U A) n * star (doubled a) = B (a*star a) (1-star a*a) := by
  have ak : a * (1-star a*a) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,(complP ha.1).1,← mul_assoc,mul_assoc _ (star a) a,
      sub_mul,one_mul,ha.1.2,sub_self,zero_mul]
  have ca : (1-a*star a)*a = 0 := by
    rw [mul_sub,mul_one] at ak
    rw [sub_mul,one_mul,mul_assoc,ak]
  have ka : (1-star a*a)*star a = 0 := by
    simpa only [star_mul,(complP ha.1).1,star_zero] using congrArg star ak
  have ac : star a*(1-a*star a) = 0 := by
    simpa only [star_mul,(complP ha.2).1,star_zero] using congrArg star ca
  have total (b : AugMat A n) : b + (1-b) = 1 := by rw [add_comm,sub_add_cancel]
  have oneQ : quad (1 : AugMat A n) 0 0 1 = 1 := Bone
  unfold doubled
  have eqQ : q (U A) n = quad (1 : AugMat A n) 0 0 0 := rfl
  rw [eqQ]
  refine ⟨⟨?_,?_⟩,?_⟩ <;>
    simp only [qstar,star_star,(complP ha.1).1,(complP ha.2).1,qmul,
      mul_one,mul_zero,zero_mul,add_zero,ak,ca,ka,ac,
      (complP ha.1).2,(complP ha.2).2,
      total,sub_add_cancel,oneQ] <;> try rfl

lemma defectFormula (h : IsExtension i π) {x : AugMat D n} (hx : Rel x)
    (a : AugMat A n) (ha : PartialIsometry (U A) a) (e : push π a = x) :
    ∃ (k c : AugMat I n) (hk : Projection (U I) k) (hc : Projection (U I) c),
      eps k = 0 ∧ eps c = 0 ∧ push i k = 1-star a*a ∧ push i c = 1-a*star a ∧
      value h hx = of (v hk) - of (v hc) := by
  have ek : push π (1-star a*a) = 0 := by
    rw [map_sub,map_mul,map_star,e,hx.1.1,ampOne,sub_self]
  have ec : push π (1-a*star a) = 0 := by
    rw [map_sub,map_mul,map_star,e,hx.1.2,ampOne,sub_self]
  obtain ⟨k,hk,sk,ik⟩ := idealProjection h (complP ha.1) ek
  obtain ⟨c,hc,sc,ic⟩ := idealProjection h (complP ha.2) ec
  refine ⟨k,c,hk,hc,sk,sc,ik,ic,?_⟩
  have im : push π (doubled a) = B x (star x) := by
    unfold doubled
    rw [pushQuad,ek,ec,map_star,e]
    rfl
  have rel : Rel (doubled a) :=
    ⟨(doubledProperties ha).1,(epsAmp π _).symm.trans
      ((congrArg eps im).trans (rel_B hx (rel_star hx)).2)⟩
  let l : IndexMap.Lift π x := ⟨doubled a,rel,im⟩
  have eq : projDown h hx l = B (1-c) k := by
    apply inj h
    rw [projImage]
    change doubled a * q (U A) n * star (doubled a) = amp (unitMap i) (B (1-c) k)
    rw [(doubledProperties ha).2,ampB,map_sub,ampOne]
    change _ = B (1-push i c) (push i k)
    rw [ic,ik,sub_sub_cancel]
  rw [formula h hx l,vcongr (isProj h hx l) (projB (complP hc) hk) eq,
    vadd (complP hc) hk]
  have eq' : v (pq (U I) n) = v hc + v (complP hc) := by
    rw [complement hc]
    exact (vadd (po (C:=U I) (n:=n)) (pz (n:=n))).trans (by rw [vz,add_zero])
  rw [eq',map_add,map_add]
  abel

theorem defectIndex : Spec.defectIndex.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@index,?_,?_⟩
  · intro I A D _ _ _ i π h n x hx
    obtain ⟨l⟩ := liftExists h hx
    refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
    intro w hw e
    let k : IndexMap.Lift π x := ⟨w,hw,e⟩
    rw [q_eq,q_eq]
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,formula h hx k⟩
  · intro I A D _ _ _ i π h n x hx a ha e
    exact defectFormula h hx a ha e

end IndexGeometry.AN10.D01.DefectIndex
