import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.IndexBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IndexKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IndexRange

noncomputable section
namespace IndexGeometry.AN10.D01.IndexBoundary
open StableData.Spec StableOperations ProjectionNormal Groups Basics IndexMap
open Suspension.Spec Algebra GrothendieckAddGroup
open InvertiblePicture (uc)
universe u
set_option maxHeartbeats 2000000
variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D} {n : ℕ}

lemma throughIdeal (h : IsExtension i π) (x : AugMat I n) :
    push π (push i x) = liftM D (eps x) := by
  have e : π.comp i = 0 := by
    ext a
    have t : i a ∈ Set.range i := ⟨a,rfl⟩
    rw [h.2.1] at t
    exact t
  rw [← ampComp i π,e]
  ext a b : 1
  change Unitization.starMap (0 : I →⋆ₙₐ[ℂ] D) (x a b) =
    algebraMap ℂ (U D) (x a b).fst
  simp [Unitization.starMap_apply]

lemma exactOne (h : IsExtension i π) (z : K1 A) :
    kOne π z = 0 ↔ ∃ a, kOne i a = z := by
  constructor
  · obtain ⟨⟨m,x,hx⟩,rfl⟩ := Quot.exists_rep z
    intro e
    obtain ⟨N,a,b,p⟩ := (InvertiblePicture.ueq (ampU π hx) (rel_one (n:=m))
      (Classical.choice (unitaryGroup D))).mp (e.trans ucZero.symm)
    obtain ⟨hr,hs⟩ := u_pad (A:=A) (n:=N) ⟨m,x,hx⟩ a
    let y := identityPad (U A) a x
    have hy : Rel y := hr
    have ey : uc x hx = uc y hy := Quot.sound hs
    obtain ⟨f,c,s,t,r⟩ := p
    obtain ⟨g,cg,g0,rg,eg⟩ := PathLifting.unitaryPaths A D π h.2.2 N f c r y hy
      ((ampIdPad π a x).trans s.symm)
    have endEq : push π (g 1) = push π (push i (1 : AugMat I N)) := by
      refine (eg 1).trans ?_
      rw [t,throughIdeal h,eps_one,liftOne]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
      change (uTheory D).pad b (1 : AugMat D m) = _
      rw [Theory.pad_add]
      exact Bone
    obtain ⟨w,hw⟩ := descend h endEq
    have rw' : Rel w := by
      refine ⟨⟨inj h ?_,inj h ?_⟩, (epsAmp i w).symm.trans ?_⟩
      · rw [map_mul,map_star,hw,(rg 1).1.1,ampOne]
      · rw [map_mul,map_star,hw,(rg 1).1.2,ampOne]
      · change eps (push i w) = 1
        rw [hw]
        exact (rg 1).2
    refine ⟨uc w rw', (ucCongr (ampU i rw') (rg 1) hw).trans ?_⟩
    exact (ey.trans (ucPath hy (rg 1) ⟨g,cg,g0,rfl,rg⟩)).symm
  · rintro ⟨a,rfl⟩
    obtain ⟨⟨m,x,hx⟩,rfl⟩ := Quot.exists_rep a
    refine (ucCongr (ampU π (ampU i hx)) (rel_one (n:=m)) ?_).trans ucZero
    exact (throughIdeal h x).trans ((congrArg (liftM D) hx.2).trans liftOne)

open scoped ComplexOrder
lemma frameDescent (h : IsExtension i π) {x : AugMat A n} {y : AugMat I n}
    (hx : Projection (U A) x)
    (p : PathIn (fun b => Projection (U D) b ∧ eps b = eps (push π x))
      (push π x) (push π (push i y))) :
    ∃ z : AugMat I n, ∃ hz : Projection (U I) z, v (ampP (unitMap i) hz) = v hx := by
  obtain ⟨f,c,s,t,r⟩ := p
  obtain ⟨w,cw,w0,hw,hs⟩ := FramePath.single.{u,0} _ f c
    (fun j => ⟨(r j).1.2,(r j).1.1⟩)
  have rel (j) : Rel (w j) :=
    ⟨(hw j).1,hs _ (IndexRange.scalarHom D n) (fun a => (r a).2.trans (r 0).2.symm) j⟩
  obtain ⟨g,_,_,rg,eg⟩ := PathLifting.unitaryPaths A D π h.2.2 n w cw rel 1 rel_one
    ((ampOne π).trans w0.symm)
  have a := (hw 1).2
  rw [s,t] at a
  have ew : push π (g 1) = w 1 := eg 1
  obtain ⟨z,e⟩ := descend h (x:=g 1*x*star (g 1)) (y:=y)
    (by rw [map_mul,map_mul,map_star,ew]; exact a)
  have hz : Projection (U I) z := by
    constructor <;> apply inj h
    · rw [map_star,e,star_mul,star_star,star_mul,hx.1,mul_assoc]
    · rw [map_mul,e,← mul_assoc,← mul_assoc,mul_assoc _ (star (g 1)),
        (rg 1).1.1,mul_one,mul_assoc _ x x,hx.2]
  exact ⟨z,hz,IndexRange.conjClass hx (ampP (unitMap i) hz) (rg 1).1 e.symm⟩

def pad {E : Type u} [NonUnitalCStarAlgebra E] {k N : ℕ} (a : n+k ≤ N)
    (x : AugMat E n) := zeroPad (U E) a (B x (1 : AugMat E k))

lemma pushPad (f : I →⋆ₙₐ[ℂ] A) {k N : ℕ} (a : n+k ≤ N) (x : AugMat I n) :
    push f (pad a x) = pad a (push f x) := by
  unfold push pad
  rw [ampPad,ampB,ampOne]

lemma padClass {k N : ℕ} (a : n+k ≤ N) {x : AugMat A n} (hx : Projection (U A) x) :
    ∃ hp : Projection (U A) (pad a x), v hp = v hx + v (po (C:=U A) (n:=k)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  have e : pad a x = B (B x (1 : AugMat A k)) (0 : AugMat A j) :=
    Theory.pad_add (projTheory (U A)) _ _
  rw [e]
  refine ⟨projB (projB hx po) pz,?_⟩
  rw [vadd (projB hx po) pz,vz,add_zero,vadd hx po]

lemma descendDifference (h : IsExtension i π) {x : AugMat A n} {y : AugMat I n}
    (hx : Projection (U A) x) (hy : Projection (U I) y)
    (he : eps x = eps y)
    (e : of (v (ampP (unitMap π) hx)) =
      of (v (ampP (unitMap π) (ampP (unitMap i) hy)))) :
    ∃ t : GV (U I), gvMap (unitMap i) t = of (v hx) - of (v (ampP (unitMap i) hy)) := by
  have d : eps (push π x) = eps (push π (push i y)) :=
    (epsAmp π x).trans (he.trans ((epsAmp π _).trans (epsAmp i y)).symm)
  obtain ⟨k,N,a,p⟩ := (stableEquality projectionMonoid D n _ _ (ampP (unitMap π) hx)
    (ampP (unitMap π) (ampP (unitMap i) hy)) d).mp e
  change PathIn (fun b => Projection (U D) b ∧ eps b = eps (pad a (push π x)))
    (pad a (push π x)) (pad a (push π (push i y))) at p
  rw [← pushPad,← pushPad,← pushPad] at p
  obtain ⟨hp,ep⟩ := padClass a hx
  obtain ⟨hq,eq⟩ := padClass a hy
  obtain ⟨hr,er⟩ := padClass a (ampP (unitMap i) hy)
  obtain ⟨z,hz,ez⟩ := frameDescent h hp p
  have vq := (vcongr (ampP (unitMap i) hq) hr (pushPad i a y)).trans er
  refine ⟨of (v hz) - of (v hq),?_⟩
  rw [map_sub,gv_of,gv_of,ez,ep,vq,map_add,map_add,add_sub_add_right_eq_sub]

lemma exactZero (h : IsExtension i π) (z : K0 A) :
    kZero π z = 0 ↔ ∃ a, kZero i a = z := by
  constructor
  · intro hz
    obtain ⟨n,x,hx,e⟩ := normalAux z
    have hy := liftP (A:=I) (epsP hx)
    have s : push i (liftM I (eps x)) = liftM A (eps x) := by
      ext a b : 1
      change Unitization.starMap i (algebraMap ℂ (U I) (eps x a b)) = _
      exact (Unitization.starMap i).commutes _
    rw [← vcongr (ampP (unitMap i) hy) (liftP (A:=A) (epsP hx)) s] at e
    have b : gvMap (unitMap π) z.val = 0 := congrArg Subtype.val hz
    rw [e,map_sub,gv_of,gv_of,sub_eq_zero] at b
    obtain ⟨t,ht⟩ := descendDifference h hx hy (epsLift _).symm b
    have et := ht.trans e.symm
    refine ⟨⟨t,?_⟩,Subtype.ext et⟩
    exact (rankMap i t).symm.trans ((congrArg (epsilonStar A) et).trans z.property)
  · rintro ⟨a,rfl⟩
    obtain ⟨n,x,hx,e⟩ := normalAux a
    apply Subtype.ext
    change gvMap (unitMap π) (gvMap (unitMap i) a.val) = 0
    rw [e,map_sub,gv_of,gv_of,map_sub,gv_of,gv_of,sub_eq_zero]
    exact congrArg of (vcongr _ _ (IndexRange.sameImage h (epsLift _).symm))

theorem exactSegment : Spec.exactSegment.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,@index,?_,?_,?_⟩
  · intro A E _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    exact (congrArg (gvMap (unitMap f)) e).trans
      ((map_sub _ _ _).trans (congrArg₂ (· - ·) (gv_of _ hx) (gv_of _ hy)))
  · intro A E _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro I A D _ _ _ i π h n x hx
    obtain ⟨l⟩ := liftExists h hx
    refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
    intro w hw e
    let k : IndexMap.Lift π x := ⟨w,hw,e⟩
    rw [q_eq,q_eq]
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,formula h hx k⟩
  · intro I A D I' A' D' _ _ _ _ _ _ i π j ρ h k a b c s t z
    exact natural h k a b c s t z
  · intro I A D _ _ _ i π h
    exact ⟨exactOne h,IndexKernel.kernelIff h,IndexRange.exactIndex h,exactZero h⟩

end IndexGeometry.AN10.D01.IndexBoundary
