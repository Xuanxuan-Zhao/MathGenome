import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Split
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.D01.Split
open StableData.Spec StableOperations Groups ProjectionNormal Algebra GrothendieckAddGroup Basics
open InvertiblePicture (uc)
universe u
set_option maxHeartbeats 1500000
variable {J A D : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {n m : ℕ}
  {i : J →⋆ₙₐ[ℂ] A} {q : A →⋆ₙₐ[ℂ] D} {s : D →⋆ₙₐ[ℂ] A}
abbrev F (f : J →⋆ₙₐ[ℂ] A) : AugMat J n →⋆ₙₐ[ℂ] AugMat A n := amp (unitMap f)

lemma sndF (f : J →⋆ₙₐ[ℂ] A) (x : U J) :
    (Unitization.starMap f x).snd = f x.snd := by
  simp [Unitization.starMap_apply, Unitization.algebraMap_eq_inl]

lemma FL (f : J →⋆ₙₐ[ℂ] A) (x : M ℂ n) : F f (liftM J x) = liftM A x := by
  ext a b : 1
  exact (Unitization.starMap f).commutes _

lemma Fsec (hs : Function.RightInverse s q) (x : AugMat D n) : F q (F s x) = x := by
  have e : q.comp s = NonUnitalStarAlgHom.id ℂ D := DFunLike.ext _ _ hs
  unfold F
  rw [← ampComp,e,ampIdentity]

variable (h : Suspension.Spec.IsExtension i q)
include h

lemma injF : Function.Injective (F (n:=n) i) := by
  intro x y e
  ext a b : 1
  exact Unitization.starMap_injective h.1 (congrArg (fun z : AugMat A n => z a b) e)

lemma kill (x : AugMat J n) : F q (F i x) = liftM D (eps x) := by
  ext a b : 1
  change Unitization.starMap q (Unitization.starMap i (x a b)) =
    algebraMap ℂ (U D) ((x a b).fst)
  ext
  · simp [Unitization.starMap_apply]
    rfl
  · rw [sndF,sndF,Unitization.algebraMap_eq_inl]
    have e : i (x a b).snd ∈ Set.range i := Set.mem_range_self _
    rw [h.2.1] at e
    exact e

lemma preimage {x : AugMat A n} (e : F q x = liftM D (eps x)) :
    ∃ y : AugMat J n, F i y = x := by
  have aux (a b : Fin n) : ∃ z : U J, Unitization.starMap i z = x a b := by
    have r : (x a b).snd ∈ Set.range i := by
      rw [h.2.1]
      change q (x a b).snd = 0
      rw [← sndF]
      change ((F q x) a b).snd = 0
      rw [e]
      rfl
    obtain ⟨z,hz⟩ := r
    refine ⟨Unitization.inl (x a b).fst + Unitization.inr z,?_⟩
    rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,hz]
    simp [Unitization.algebraMap_eq_inl]
    exact Unitization.inl_fst_add_inr_snd_eq _
  choose y hy using aux
  exact ⟨CStarMatrix.ofMatrix y, by ext a b : 1; exact hy a b⟩

lemma reflectU {x : AugMat J n} (a : F i x ∈ unitary _) : x ∈ unitary _ := by
  constructor
  · apply injF h
    rw [map_mul,map_star,a.1]
    exact (ampOne i).symm
  · apply injF h
    rw [map_mul,map_star,a.2]
    exact (ampOne i).symm

lemma killU {x : AugMat J n} (a : Rel x) : F q (F i x) = 1 := by
  rw [kill h, show eps x = 1 from a.2,liftOne]

lemma liftU {x : AugMat A n} (a : x ∈ unitary _) (e : F q x = 1) :
    ∃ y : AugMat J n, Rel y ∧ F i y = x := by
  have b : eps x = 1 := by rw [← epsAmp q]; exact (congrArg eps e).trans eps_one
  obtain ⟨y,rfl⟩ := preimage h (x:=x) (by rw [b,liftOne,e])
  exact ⟨y,⟨reflectU h a,(epsAmp i y).symm.trans b⟩,rfl⟩

omit h in
lemma ucMul {x y : AugMat A n} (a : Rel x) (b : Rel y) :
    uc _ (rel_mul a b) = uc x a + uc y b := by
  have e := ucPath (rel_B (rel_mul a b) (rel_one (n:=n))) (rel_B a b)
    ((Classical.choice (unitaryGroup A)).product a b)
  rwa [ucAdd (rel_mul a b) rel_one,ucAdd a b,ucZero,add_zero] at e

variable (hs : Function.RightInverse s q)
include hs
lemma oneInj : Function.Injective (kOne i) := by
  intro z z' e
  obtain ⟨⟨m,x,a⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨⟨l,y,b⟩,rfl⟩ := Quot.exists_rep z'
  have t : StableUnitaryPath A ⟨m,F i x,ampU i a⟩ ⟨l,F i y,ampU i b⟩ :=
    Quotient.exact (s:=⟨_,(Classical.choice (unitaryGroup A)).equiv⟩) e
  obtain ⟨N,r,d,w,c,w0,w1,hw⟩ := t
  change w 0 = identityPad (U A) r (F i x) at w0
  change w 1 = identityPad (U A) d (F i y) at w1
  let g := fun t => w t * star (F s (F q (w t)))
  have hg (t) : ∃ y : AugMat J N, Rel y ∧ F i y = g t := by
    apply liftU h (rel_mul (hw t) (rel_star (ampU s (ampU q (hw t))))).1
    rw [map_mul,map_star,Fsec hs,(ampU q (hw t)).1.2]
  choose f hf ef using hg
  have endpt {k} {z : AugMat J k} (az : Rel z) (p : k ≤ N) (t)
      (et : w t = identityPad (U A) p (F i z)) : f t = identityPad (U J) p z := by
    apply injF h
    rw [ef]
    change w t * star (F s (F q (w t))) = _
    have ep : w t = F i (identityPad (U J) p z) := et.trans (ampIdPad i p z).symm
    have u : Rel (identityPad (U J) p z) :=
      ((Classical.choice (unitaryGroup J)).pad ⟨k,z,az⟩ p).choose
    rw [ep,killU h u,show F s (1 : AugMat D N) = 1 from ampOne s,star_one,mul_one]
  apply Quot.sound
  refine ⟨N,r,d,f,?_,endpt a r 0 w0,endpt b d 1 w1,hf⟩
  apply (NonUnitalStarAlgHom.isometry _ (injF h (n:=N))).isEmbedding.continuous_iff.mpr
  change Continuous fun t => F i (f t)
  simp only [ef]
  exact c.mul (((map_continuous (F s)).comp ((map_continuous (F q)).comp c)).star)

lemma oneSplit : Spec.splitExact (kOne i) (kOne q) (kOne s) := by
  have right : Function.RightInverse (kOne s) (kOne q) := by
    intro z
    obtain ⟨⟨n,x,a⟩,rfl⟩ := Quot.exists_rep z
    exact ucCongr (ampU q (ampU s a)) a (Fsec hs x)
  refine ⟨oneInj h hs,?_,right.surjective,right⟩
  intro z
  constructor
  · intro e
    obtain ⟨⟨n,x,a⟩,rfl⟩ := Quot.exists_rep z
    have b := ampU s (ampU q a)
    obtain ⟨y,hy,ey⟩ := liftU h (rel_mul a (rel_star b)).1
      (by rw [map_mul,map_star,Fsec hs,(ampU q a).1.2])
    refine ⟨uc y hy,(ucCongr (ampU i hy) (rel_mul a (rel_star b)) ey).trans ?_⟩
    have neg : uc _ (rel_star b) = -uc _ b :=
      (Classical.choice (unitaryGroup A)).neg ⟨_,_,b⟩
    have zero : uc _ b = 0 := (congrArg (kOne s) e).trans (map_zero _)
    rw [ucMul a (rel_star b),neg,zero,neg_zero,add_zero]
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨n,y,a⟩,rfl⟩ := Quot.exists_rep x
    exact (ucCongr (ampU q (ampU i a)) rel_one (killU h a)).trans ucZero

omit h hs
lemma conjClass {x y w : AugMat A n} (a : Projection (U A) x)
    (b : Projection (U A) y) (c : w ∈ unitary _) (e : w*x*star w = y) :
    v a = v b := by
  apply veq a b
  apply eqOf (v:=w*x) a b
  · rw [star_mul,a.1,mul_assoc,← mul_assoc (star w),c.1,one_mul,a.2]
  · rw [star_mul,a.1,← mul_assoc,mul_assoc w,a.2,e]

lemma frameEq {x y : AugMat A n} (a : Projection (U A) x)
    (b : Projection (U A) y) (e : of (v a) = of (v b)) :
    ∃ k l : ℕ, ∃ w : AugMat A (n+k+l), w ∈ unitary _ ∧
      w * B (B x (1 : AugMat A k)) (0 : AugMat A l) * star w =
        B (B y (1 : AugMat A k)) (0 : AugMat A l) := by
  obtain ⟨k,ek⟩ := stabilize a b e
  obtain ⟨N,r,d,p,c,p0,p1,hp⟩ := stableOfEq (projB a (po (n:=k))) (projB b po) ek
  change n+k ≤ N at r
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le r
  obtain ⟨w,_,_,hw,_⟩ := FramePath.single.{u,0} _ p c (fun t => ⟨(hp t).2,(hp t).1⟩)
  refine ⟨k,l,w 1,(hw 1).1,?_⟩
  have eq := (hw 1).2
  rw [p0,p1] at eq
  change w 1 * (projTheory (U A)).pad r (B x (1 : AugMat A k)) * star (w 1) =
    (projTheory (U A)).pad r (B y (1 : AugMat A k)) at eq
  rwa [Theory.pad_add,Theory.pad_add] at eq

def enlarge (k l : ℕ) (x : AugMat A n) := B (B x (1 : AugMat A k)) (0 : AugMat A l)
lemma enlargeP (k l : ℕ) {x : AugMat A n} (a : Projection (U A) x) :
    Projection (U A) (enlarge k l x) := projB (projB a po) pz

lemma enlargeDiff (k l : ℕ) {x y : AugMat A n} (a : Projection (U A) x)
    (b : Projection (U A) y) :
    of (v (enlargeP k l a)) - of (v (enlargeP k l b)) = of (v a) - of (v b) := by
  change of (v (projB (projB a (po (n:=k))) (pz (n:=l)))) -
    of (v (projB (projB b (po (n:=k))) (pz (n:=l)))) = _
  rw [vadd (projB a (po (n:=k))) (pz (n:=l)), vadd (projB b (po (n:=k))) (pz (n:=l)),
    vadd a po,vadd b po,map_add,map_add,map_add,map_add,
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

lemma Fen (f : A →⋆ₙₐ[ℂ] D) (k l : ℕ) (x : AugMat A n) :
    F f (enlarge k l x) = enlarge k l (F f x) := by
  unfold enlarge F
  rw [ampB,ampB,ampOne,map_zero]

lemma FU (f : A →⋆ₙₐ[ℂ] D) {w : AugMat A n} (a : w ∈ unitary _) :
    F f w ∈ unitary _ :=
  ⟨by rw [← map_star,← map_mul,a.1]; exact ampOne f,
   by rw [← map_star,← map_mul,a.2]; exact ampOne f⟩

lemma adjU {w : AugMat A n} (a : w ∈ unitary _) : star w ∈ unitary _ :=
  ⟨by rw [star_star,a.2],by rw [star_star,a.1]⟩

lemma naturalFrame (f : A →⋆ₙₐ[ℂ] D) {x y w : AugMat A n} (e : w*x*star w = y) :
    F f w * F f x * star (F f w) = F f y := by
  rw [← map_star,← map_mul,← map_mul,e]

lemma inverseFrame {x y w : AugMat A n} (a : w ∈ unitary _) (e : w*x*star w = y) :
    star w*y*w = x := by
  rw [← e,← mul_assoc,← mul_assoc,a.1,one_mul,mul_assoc,a.1,mul_one]

include h hs
lemma reflectFrame {x y : AugMat J n} (a : Projection (U J) x)
    (b : Projection (U J) y) {w : AugMat A n} (hw : w ∈ unitary _)
    (e : w * F i x * star w = F i y)
    (xy : F q (F i x) = F q (F i y))
    (ey : F s (F q (F i y)) = F i y) : v a = v b := by
  let t := F s (F q w)
  have ht := FU s (FU q hw)
  have et : t * F i y * star t = F i y := by
    have d := naturalFrame s (naturalFrame q e)
    rw [xy,ey] at d
    exact d
  obtain ⟨u,hu,eu⟩ := liftU h (mul_mem (adjU ht) hw)
    (by rw [map_mul,map_star,Fsec hs,(FU q hw).1])
  apply conjClass a b hu.1
  apply injF h
  rw [map_mul,map_mul,map_star,eu,star_mul,star_star]
  change star t * w * F i x * (star w * t) = F i y
  rw [mul_assoc (star t),← mul_assoc,mul_assoc (star t),e,inverseFrame ht et]

lemma zeroInj : Function.Injective (kZero i) := by
  suffices ∀ z, kZero i z = 0 → z = 0 by
    intro x y e
    exact sub_eq_zero.mp (this _ (by rw [map_sub,e,sub_self]))
  intro z e
  obtain ⟨n,x,a,ez⟩ := normalAux z
  have b := liftP (A:=J) (epsP a)
  have g : gvMap (unitMap i) z.val = 0 := congrArg Subtype.val e
  rw [ez,map_sub,gv_of,gv_of] at g
  obtain ⟨k,l,w,hw,ew⟩ := frameEq (ampP (unitMap i) a) (ampP (unitMap i) b) (sub_eq_zero.mp g)
  have vxy : v (enlargeP k l a) = v (enlargeP k l b) := by
    apply reflectFrame h hs _ _ hw
    · rw [Fen,Fen]
      exact ew
    · rw [Fen,Fen,Fen,Fen,kill h,kill h,epsLift]
    · rw [Fen,Fen,Fen,FL,FL,FL]
  apply Subtype.ext
  change z.val = 0
  rw [ez,← enlargeDiff k l a b,vxy,sub_self]

omit hs
lemma liftClass {x : AugMat A n} {y : AugMat J n}
    (a : Projection (U A) x) (b : Projection (U J) y)
    (e : F q x = F q (F i y)) (z : K0 A)
    (ez : z.val = of (v a) - of (v (ampP (unitMap i) b))) :
    ∃ t, kZero i t = z := by
  have ex : eps x = eps y := by
    rw [← epsAmp q x]
    change eps (F q x) = _
    rw [e,kill h,epsLift]
  obtain ⟨u,rfl⟩ := preimage h (x:=x) (by rw [e,kill h,ex])
  have p : Projection (U J) u := by
    constructor
    · apply injF h
      rw [map_star,a.1]
    · apply injF h
      rw [map_mul,a.2]
  let t := of (v p) - of (v b)
  have et : gvMap (unitMap i) t = z.val := by
    unfold t
    rw [map_sub,gv_of,gv_of,ez]
  have ht : epsilonStar J t = 0 := by
    rw [← rankMap i,et]
    exact z.property
  exact ⟨⟨t,ht⟩,Subtype.ext et⟩

omit h
lemma conjugateP {x w : AugMat A n} (a : Projection (U A) x) (b : w ∈ unitary _) :
    Projection (U A) (w*x*star w) := by
  constructor
  · rw [star_mul,star_star,star_mul,a.1,mul_assoc]
  · rw [← mul_assoc,← mul_assoc,mul_assoc (w*x) (star w),b.1,mul_one,mul_assoc w x x,a.2]

include h hs
lemma zeroLift (z : K0 A) (e : kZero q z = 0) : ∃ t, kZero i t = z := by
  obtain ⟨n,x,a,ez⟩ := normalAux z
  have b := liftP (A:=A) (epsP a)
  have g : gvMap (unitMap q) z.val = 0 := congrArg Subtype.val e
  rw [ez,map_sub,gv_of,gv_of] at g
  obtain ⟨k,l,w,hw,ew⟩ := frameEq (ampP (unitMap q) a) (ampP (unitMap q) b) (sub_eq_zero.mp g)
  have p := enlargeP k l a
  have t := enlargeP k l (liftP (A:=J) (epsP a))
  have d := conjugateP p (FU s hw)
  apply liftClass h d t
  · rw [map_mul,map_mul,map_star,Fsec hs,Fen,Fen,Fen,FL,FL]
    change w * enlarge k l (F q x) * star w = enlarge k l (F q (liftM A (eps x))) at ew
    rwa [FL] at ew
  · have eq : v (ampP (unitMap i) t) = v (enlargeP k l b) :=
      vcongr _ _ (by change F i (enlarge k l (liftM J (eps x))) = _; rw [Fen,FL])
    rw [eq,← conjClass p d (FU s hw) rfl,ez]
    exact (enlargeDiff k l a b).symm

lemma zeroSplit : Spec.splitExact (kZero i) (kZero q) (kZero s) := by
  have right : Function.RightInverse (kZero s) (kZero q) := by
    intro z
    apply Subtype.ext
    change gvMap (unitMap q) (gvMap (unitMap s) z.val) = z.val
    refine gv_ext ((gvMap (unitMap q)).comp (gvMap (unitMap s))) (AddMonoidHom.id _) ?_ z.val
    intro n x a
    rw [AddMonoidHom.comp_apply,gv_of,gv_of]
    exact congrArg of (vcongr _ a (Fsec hs x))
  refine ⟨zeroInj h hs,fun z => ⟨zeroLift h hs z,?_⟩,right.surjective,right⟩
  rintro ⟨t,rfl⟩
  obtain ⟨n,x,a,et⟩ := normalAux t
  apply Subtype.ext
  change gvMap (unitMap q) (gvMap (unitMap i) t.val) = 0
  rw [et,map_sub,gv_of,gv_of,map_sub,gv_of,gv_of]
  apply sub_eq_zero.mpr
  apply congrArg of
  apply vcongr
  change F q (F i x) = F q (F i (liftM J (eps x)))
  rw [kill h,FL,FL]

omit h hs
theorem splitAdditivity : Spec.splitAdditivity.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,?_⟩
  · intro A D _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    change gvMap (unitMap f) z.val = _
    rw [e,map_sub]
    exact congrArg₂ (· - ·) (gv_of (unitMap f) hx) (gv_of (unitMap f) hy)
  · intro A D _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro J A D _ _ _ i q s h hs
    exact ⟨zeroSplit h hs,oneSplit h hs⟩

end IndexGeometry.AN10.D01.Split
