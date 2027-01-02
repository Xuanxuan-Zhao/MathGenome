import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ProjectionNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.InvertiblePicture

noncomputable section
namespace IndexGeometry.AN10.D01.Basics
open StableData.Spec Star.Spec StableOperations Groups ProjectionNormal Algebra GrothendieckAddGroup
universe u
set_option maxHeartbeats 1200000

theorem pictures : Spec.pictures.{u} :=
  ⟨normalForm, stableEquality, stableConverse, InvertiblePicture.relative, InvertiblePicture.ordinary⟩

variable {C D : Type u} [CStarAlgebra C] [CStarAlgebra D] {m n : ℕ}

abbrev amp (f : C →⋆ₙₐ[ℂ] D) : M C n →⋆ₙₐ[ℂ] M D n := CStarMatrix.mapₙₐ f

lemma ampB (f : C →⋆ₙₐ[ℂ] D) (x : M C m) (y : M C n) :
    amp f (B x y) = B (amp f x) (amp f y) := by
  ext i j : 1
  change f (B x y i j) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp

lemma ampPad (f : C →⋆ₙₐ[ℂ] D) (h : m ≤ n) (x : M C m) :
    amp f (zeroPad C h x) = zeroPad D h (amp f x) := by
  have e := ampB f x (0 : M C (n-m))
  rw [map_zero] at e
  exact congrArg (trM (Nat.add_sub_of_le h)) e

lemma ampP (f : C →⋆ₙₐ[ℂ] D) {x : M C n} (hx : Projection C x) :
    Projection D (amp f x) :=
  ⟨by rw [← map_star,hx.1],by rw [← map_mul,hx.2]⟩

def sendP (f : C →⋆ₙₐ[ℂ] D) (x : Projections C) : Projections D :=
  ⟨_,_,ampP f x.2.property⟩

lemma sendEq (f : C →⋆ₙₐ[ℂ] D) (x y : Projections C) (a : StableEquivalent C x y) :
    StableEquivalent D (sendP f x) (sendP f y) := by
  obtain ⟨N,h,k,w,⟨b,c⟩,e,d⟩ := a
  refine ⟨N,h,k,?_⟩
  change Equivalent D (zeroPad D h (amp f x.2.val)) (zeroPad D k (amp f y.2.val))
  rw [← ampPad,← ampPad,← e,← d]
  exact eqOf (v:=amp f w) (ampP f b) (ampP f c)
    (by rw [map_mul,map_star]) (by rw [map_mul,map_star])

abbrev sendV (f : C →⋆ₙₐ[ℂ] D) : V C → V D :=
  Quot.map (sendP f) (sendEq f)

lemma vcongr {x y : M C n} (hx : Projection C x) (hy : Projection C y)
    (e : x = y) : v hx = v hy := by subst y; rfl

def vMap (f : C →⋆ₙₐ[ℂ] D) : V C →+ V D where
  toFun := sendV f
  map_zero' := by
    rw [← vz (C:=C) (n:=0),← vz (C:=D) (n:=0)]
    exact vcongr (ampP f pz) pz (map_zero _)
  map_add' a b := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
    change sendV f (v hx + v hy) = v (ampP f hx) + v (ampP f hy)
    rw [← vadd,← vadd]
    exact vcongr (ampP f (projB hx hy)) _ (ampB f x y)

def gvMap (f : C →⋆ₙₐ[ℂ] D) : GV C →+ GV D := lift (of.comp (vMap f))

lemma gv_of (f : C →⋆ₙₐ[ℂ] D) {x : M C n} (hx : Projection C x) :
    gvMap f (of (v hx)) = of (v (ampP f hx)) :=
  DFunLike.congr_fun (lift.symm_apply_apply (of.comp (vMap f))) (v hx)

lemma gv_ind {P : GV C → Prop} (z : GV C)
    (diff : ∀ {i j} {x : M C i} {y : M C j} (hx : Projection C x) (hy : Projection C y),
      P (of (v hx) - of (v hy))) : P z := by
  obtain ⟨a,b,rfl⟩ := diffOf (D:=V C) z
  obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
  exact diff hx hy

section Functor
variable {A E F : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra F]
abbrev unitMap (f : A →⋆ₙₐ[ℂ] E) := (Unitization.starMap f).toNonUnitalStarAlgHom

lemma epsAmp (f : A →⋆ₙₐ[ℂ] E) (x : AugMat A n) :
    eps (amp (unitMap f) x) = eps x := by
  ext i j : 1
  change (Unitization.starMap f (x i j)).fst = (x i j).fst
  simp [Unitization.starMap_apply]
  rfl

lemma rankAmp (f : A →⋆ₙₐ[ℂ] E) {x : AugMat A n} (hx : Projection (U A) x) :
    epsilonStar E (of (v (ampP (unitMap f) hx))) = epsilonStar A (of (v hx)) := by
  refine (epsilonStar_of E ⟨_,_,ampP (unitMap f) hx⟩).trans
    (Eq.trans ?_ (epsilonStar_of A ⟨_,_,hx⟩).symm)
  exact congrArg (fun z : M ℂ n => ((CStarMatrix.ofMatrix.symm z).rank : ℤ)) (epsAmp f x)

lemma rankMap (f : A →⋆ₙₐ[ℂ] E) (z : GV (U A)) :
    epsilonStar E (gvMap (unitMap f) z) = epsilonStar A z := by
  induction z using gv_ind with
  | diff hx hy => rw [map_sub,gv_of,gv_of,map_sub,map_sub,rankAmp,rankAmp]

def kZero (f : A →⋆ₙₐ[ℂ] E) : K0 A →+ K0 E where
  toFun z := ⟨gvMap (unitMap f) z.val, (rankMap f z.val).trans z.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)

lemma ampOne (f : A →⋆ₙₐ[ℂ] E) :
    amp (unitMap f) (1 : AugMat A n) = 1 := by
  ext i j : 1
  change Unitization.starMap f ((1 : AugMat A n) i j) = _
  simp [CStarMatrix.one_apply]

lemma ampU (f : A →⋆ₙₐ[ℂ] E) {x : AugMat A n} (h : Rel x) :
    Rel (amp (unitMap f) x) :=
  ⟨⟨by rw [← map_star,← map_mul,h.1.1,ampOne],
    by rw [← map_star,← map_mul,h.1.2,ampOne]⟩,(epsAmp f x).trans h.2⟩

lemma ampIdPad (f : A →⋆ₙₐ[ℂ] E) (h : m ≤ n) (x : AugMat A m) :
    amp (unitMap f) (identityPad (U A) h x) =
      identityPad (U E) h (amp (unitMap f) x) := by
  have e := ampB (unitMap f) x (1 : AugMat A (n-m))
  rw [ampOne] at e
  exact congrArg (trM (Nat.add_sub_of_le h)) e

def sendU (f : A →⋆ₙₐ[ℂ] E) (x : Unitaries A) : Unitaries E :=
  ⟨_,_,ampU f x.2.property⟩

lemma sendPath (f : A →⋆ₙₐ[ℂ] E) (x y : Unitaries A) (a : StableUnitaryPath A x y) :
    StableUnitaryPath E (sendU f x) (sendU f y) := by
  obtain ⟨N,h,k,w,c,b,d,e⟩ := a
  refine ⟨N,h,k,fun t => amp (unitMap f) (w t),?_,?_,?_,fun t => ampU f (e t)⟩
  · exact (map_continuous (amp (unitMap f))).comp c
  · exact (congrArg (amp (unitMap f)) b).trans (ampIdPad f h _)
  · exact (congrArg (amp (unitMap f)) d).trans (ampIdPad f k _)

open InvertiblePicture (uc)
lemma ucCongr {x y : AugMat A n} (a : Rel x) (b : Rel y) (h : x = y) :
    uc x a = uc y b := by subst y; rfl

lemma ucAdd {x : AugMat A m} {y : AugMat A n} (a : Rel x) (b : Rel y) :
    uc _ (rel_B a b) = uc x a + uc y b :=
  (Classical.choice (unitaryGroup A)).add ⟨_,_,a⟩ ⟨_,_,b⟩

lemma ucZero : uc (1 : AugMat A n) rel_one = 0 :=
  (Classical.choice (unitaryGroup A)).zero _ rel_one

abbrev sendK (f : A →⋆ₙₐ[ℂ] E) : K1 A → K1 E := Quot.map (sendU f) (sendPath f)

def kOne (f : A →⋆ₙₐ[ℂ] E) : K1 A →+ K1 E where
  toFun := sendK f
  map_zero' := by
    rw [← ucZero (A:=A) (n:=0),← ucZero (A:=E) (n:=0)]
    exact ucCongr (ampU f rel_one) rel_one (ampOne f)
  map_add' a b := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
    change sendK f (uc x hx + uc y hy) = uc _ (ampU f hx) + uc _ (ampU f hy)
    rw [← ucAdd,← ucAdd]
    exact ucCongr (ampU f (rel_B hx hy)) _ (ampB _ x y)

lemma gv_ext (a b : GV C →+ GV D)
    (h : ∀ {n} {x : M C n} (hx : Projection C x), a (of (v hx)) = b (of (v hx)))
    (z : GV C) : a z = b z := by
  induction z using gv_ind with
  | diff hx hy => rw [map_sub,map_sub,h hx,h hy]

lemma ampIdentity (x : AugMat A n) :
    amp (unitMap (NonUnitalStarAlgHom.id ℂ A)) x = x := by
  unfold unitMap
  rw [Unitization.starMap_id]
  rfl

lemma ampComp (f : A →⋆ₙₐ[ℂ] E) (g : E →⋆ₙₐ[ℂ] F) (x : AugMat A n) :
    amp (unitMap (g.comp f)) x = amp (unitMap g) (amp (unitMap f) x) := by
  unfold unitMap
  rw [Unitization.starMap_comp]
  rfl

lemma ampCont (f : unitInterval → A →⋆ₙₐ[ℂ] E) (c : ∀ a, Continuous fun t => f t a)
    (x : AugMat A n) : Continuous fun t => amp (unitMap (f t)) x := by
  change Continuous fun t i j => Unitization.starMap (f t) (x i j)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Unitization.starMap_apply]
  exact continuous_const.add (Unitization.continuous_inr.comp (c _))

lemma vPath {x y : M C n} (a : Projection C x) (b : Projection C y)
    (h : PathIn (Projection C) x y) : v a = v b := by
  apply Quot.sound
  apply (Frame.stableIff _ _).mpr
  refine ⟨n,le_rfl,le_rfl,?_⟩
  change PathIn (Projection C) ((projTheory C).pad (le_refl n) x) ((projTheory C).pad (le_refl n) y)
  rwa [Theory.pad_self,Theory.pad_self]

lemma ucPath {x y : AugMat A n} (a : Rel x) (b : Rel y) (h : H x y) :
    uc x a = uc y b := by
  apply Quot.sound
  refine ⟨n,le_rfl,le_rfl,?_⟩
  change H ((uTheory A).pad (le_refl n) x) ((uTheory A).pad (le_refl n) y)
  rwa [Theory.pad_self,Theory.pad_self]

theorem functors : Spec.functors.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,?_,?_,?_⟩
  · intro A E _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    change gvMap (unitMap f) z.val = of (v (ampP (unitMap f) hx)) - of (v (ampP (unitMap f) hy))
    change z.val = of (v hx) - of (v hy) at e
    rw [e,map_sub,gv_of,gv_of]
  · intro A E _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro A _
    let f := NonUnitalStarAlgHom.id ℂ A
    constructor
    · apply AddMonoidHom.ext
      intro z
      apply Subtype.ext
      refine gv_ext (gvMap (unitMap f)) (AddMonoidHom.id _) ?_ z.val
      intro n x hx
      rw [gv_of]
      exact congrArg of (vcongr _ hx (ampIdentity x))
    · apply AddMonoidHom.ext
      intro z
      obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
      exact ucCongr (ampU f hx) hx (ampIdentity x)
  · intro A E F _ _ _ f g
    constructor
    · apply AddMonoidHom.ext
      intro z
      apply Subtype.ext
      refine gv_ext (gvMap (unitMap (g.comp f)))
        ((gvMap (unitMap g)).comp (gvMap (unitMap f))) ?_ z.val
      intro n x hx
      rw [AddMonoidHom.comp_apply,gv_of,gv_of,gv_of]
      exact congrArg of (vcongr _ _ (ampComp f g x))
    · apply AddMonoidHom.ext
      intro z
      obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
      exact ucCongr (ampU (g.comp f) hx) (ampU g (ampU f hx)) (ampComp f g x)
  · intro A E _ _ f c
    constructor
    · apply AddMonoidHom.ext
      intro z
      apply Subtype.ext
      refine gv_ext (gvMap (unitMap (f 0))) (gvMap (unitMap (f 1))) ?_ z.val
      intro n x hx
      rw [gv_of,gv_of]
      exact congrArg of (vPath _ _ ⟨_,ampCont f c x,rfl,rfl,fun t => ampP (unitMap (f t)) hx⟩)
    · apply AddMonoidHom.ext
      intro z
      obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
      exact ucPath (ampU (f 0) hx) (ampU (f 1) hx)
        ⟨_,ampCont f c x,rfl,rfl,fun t => ampU (f t) hx⟩
end Functor

section Unital
open InvertiblePicture (coord coord_apply down split_ext ep dm ds)

def firstMap (C : Type u) [CStarAlgebra C] : U C →⋆ₙₐ[ℂ] C :=
  ((StarAlgHom.fst ℂ C ℂ).comp (coord C).toStarAlgHom).toNonUnitalStarAlgHom

lemma downInc (x : M C n) : down (amp (inclusion C) x) = x := by
  ext i j : 1
  change (coord C (Unitization.inr (x i j))).1 = _
  rw [coord_apply]
  change x i j + (0 : ℂ) • (1 : C) = x i j
  simp

lemma epsInc (x : M C n) : eps (amp (inclusion C) x) = 0 := rfl

def rest (x : AugMat C n) := x - amp (inclusion C) (down x)

lemma downRest (x : AugMat C n) : down (rest x) = 0 := by
  unfold rest
  change amp (firstMap C) (_ - _) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (downInc (down x)).symm

lemma epsRest (x : AugMat C n) : eps (rest x) = eps x := by
  unfold rest
  change ep C n (_ - _) = _
  rw [map_sub]
  change eps x - eps (amp (inclusion C) (down x)) = _
  rw [epsInc,sub_zero]

lemma restP {x : AugMat C n} (hx : Projection (U C) x) : Projection (U C) (rest x) := by
  constructor
  · apply split_ext
    · rw [ds,downRest,star_zero]
    · rw [eps_star,epsRest,(epsP hx).1]
  · apply split_ext
    · rw [dm,downRest,zero_mul]
    · rw [eps_mul,epsRest,(epsP hx).2]

lemma orthogonalSum {x a b : M C n} (hx : Projection C x)
    (ha : Projection C a) (hb : Projection C b) (hs : a + b = x) (hab : a*b = 0) :
    v hx = v ha + v hb := by
  have hba : b*a = 0 := by
    simpa only [star_mul,ha.1,hb.1,star_zero] using congrArg star hab
  rw [← vadd,← add_zero (v hx),← vz (C:=C) (n:=n),← vadd]
  symm
  apply veq
  apply eqOf (v:=quad a b 0 0) (projB ha hb) (projB hx pz)
  · rw [qstar,qmul,ha.1,hb.1,ha.2,hb.2,hab,hba]
    simp [quad,B,blockSum]
  · rw [qstar,qmul,ha.1,hb.1,ha.2,hb.2,hs]
    simp [quad,B,blockSum]

lemma splitV {x : AugMat C n} (hx : Projection (U C) x) :
    v hx = v (ampP (inclusion C) (ampP (firstMap C) hx)) + v (restP hx) := by
  apply orthogonalSum
  · exact add_sub_cancel _ _
  · change amp (inclusion C) (down x) * rest x = 0
    apply split_ext
    · rw [dm,downRest,mul_zero]
      exact (map_zero (amp (firstMap C))).symm
    · rw [eps_mul,epsInc,zero_mul,eps_zero]

lemma recover (z : K0 C) : gvMap (inclusion C) (gvMap (firstMap C) z.val) = z.val := by
  obtain ⟨n,x,hx,e⟩ := normalAux z
  have aux {y : AugMat C n} (hy : Projection (U C) y) (he : eps x = eps y) :
      gvMap (inclusion C) (gvMap (firstMap C) (of (v hx) - of (v hy))) =
        of (v hx) - of (v hy) := by
    have hr : rest x = rest y := split_ext (by rw [downRest,downRest])
      (by rw [epsRest,epsRest,he])
    rw [map_sub,gv_of,gv_of,map_sub,gv_of,gv_of,splitV hx,splitV hy,
      vcongr (restP hx) (restP hy) hr,map_add,map_add,add_sub_add_right_eq_sub]
  rw [e]
  exact aux _ rfl

lemma incRank {x : M C n} (hx : Projection C x) :
    epsilonStar C (of (v (ampP (inclusion C) hx))) = 0 := by
  refine (epsilonStar_of C ⟨_,_,ampP (inclusion C) hx⟩).trans ?_
  change ((0 : Matrix (Fin n) (Fin n) ℂ).rank : ℤ) = 0
  simp

lemma incKernel (z : GV C) : gvMap (inclusion C) z ∈ (epsilonStar C).ker := by
  change epsilonStar C (gvMap (inclusion C) z) = 0
  induction z using gv_ind with
  | diff hx hy => rw [map_sub,gv_of,gv_of,map_sub,incRank hx,incRank hy,sub_zero]

def kernelEquiv (C : Type u) [CStarAlgebra C] : K0 C ≃+ GV C where
  toFun z := gvMap (firstMap C) z.val
  invFun z := ⟨gvMap (inclusion C) z,incKernel z⟩
  left_inv z := Subtype.ext (recover z)
  right_inv z := by
    refine gv_ext ((gvMap (firstMap C)).comp (gvMap (inclusion C))) (AddMonoidHom.id _) ?_ z
    intro n x hx
    rw [AddMonoidHom.comp_apply,gv_of,gv_of]
    exact congrArg of (vcongr _ hx (downInc x))
  map_add' a b := map_add _ a.val b.val

theorem unital : Spec.unital.{u} := by
  refine ⟨projectionMonoid,scalarRank,?_⟩
  intro C _
  refine ⟨gvMap (firstMap C),?_,kernelEquiv C,fun _ => rfl⟩
  intro n x hx
  have e : amp (firstMap C) x = amplify (fun a : U C => a.snd + a.fst • (1 : C)) x := by
    ext i j : 1
    exact congrArg Prod.fst (coord_apply (x i j))
  have h := ampP (firstMap C) hx
  have h' := e ▸ h
  exact ⟨h',(gv_of (firstMap C) hx).trans (congrArg of (vcongr h h' e))⟩
end Unital
end IndexGeometry.AN10.D01.Basics
