import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Clutching
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ClutchMap

noncomputable section
namespace IndexGeometry.AN10.D01.Clutching
open StableData.Spec Suspension.Spec StableOperations Groups Basics ProjectionNormal
open SuspendedMatrices ClutchMap Algebra GrothendieckAddGroup
open ClutchMap.Spec (Frame loopAt)
open InvertiblePicture (uc ueq ep)
open scoped CStarAlgebra ComplexOrder
universe u
set_option maxHeartbeats 900000
variable {A : Type u} [NonUnitalCStarAlgebra A] {m n : ℕ}
  {x : AugMat (SA A) n} {w : I → AugMat A n}

lemma splitEnd (a : AugMat A (m+n))
    (e : a * B (1 : AugMat A m) (0 : AugMat A n) = B (1 : AugMat A m) (0 : AugMat A n) * a) :
    ∃ (b : AugMat A m) (c : AugMat A n), a = blockSum b c := by
  refine ⟨CStarMatrix.ofMatrix (fun i j => a (i.castAdd n) (j.castAdd n)),
    CStarMatrix.ofMatrix (fun i j => a (i.natAdd m) (j.natAdd m)),?_⟩
  change a = B _ _
  ext i j : 1
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  have h := congrArg (fun z : AugMat A (m+n) => z (finSumFinEquiv i) (finSumFinEquiv j)) e
  cases i <;> cases j <;> simp [CStarMatrix.mul_apply,Fin.sum_univ_add,
    CStarMatrix.one_apply,ite_mul,mul_ite] at h ⊢ <;> first | rfl | exact h | exact h.symm

lemma liftLoop (f : I → AugMat A n) (c : Continuous f)
    (s : ∀ t, eps (f t) = eps (f 0)) (b : f 1 = f 0)
    (l : liftM A (eps (f 0)) = f 0) :
    ∃ y : AugMat (SA A) n, ∀ t, atTime n t y = f t := by
  obtain ⟨y,_,h⟩ := (fiber (eps (f 0)) (⟨f,c⟩ : C(I,AugMat A n))).mpr
    ⟨s,by
      intro t ht
      change f t = liftM A (eps (f 0))
      rw [l]
      rcases ht with rfl|ht
      · rfl
      · exact (congrArg f (show t = 1 from ht)).trans b⟩
  exact ⟨y,fun t => DFunLike.congr_fun h t⟩

lemma scalarBase (x : AugMat (SA A) n) : liftM A (eps (loopAt x 0)) = loopAt x 0 := by
  change liftM A (eps (atTime n 0 x)) = atTime n 0 x
  rw [scalarAt]
  exact (endpoint x 0 (by simp)).symm

lemma liftAt (p : Mat ℂ n) (t : I) :
    atTime n t (liftM (SA A) p) = liftM A p :=
  CStarMatrix.ext fun i j => (evU (A:=A) t).commutes (p i j)

def col (p : AugMat A n) := quad p 0 (1-p) 0

lemma scalarCol {p : AugMat A n} (h : liftM A (eps p) = p) :
    liftM A (eps (col p)) = col p := by
  have g : liftM A (eps (1-p)) = 1-p := by
    change liftM A (ep A n (1-p)) = _
    rw [map_sub,map_one,map_sub,liftOne,show liftM A (ep A n p) = p from h]
  have a (i j : Fin n) : algebraMap ℂ (U A) (Star.Spec.augmentation A (p i j)) = p i j :=
    congrArg (fun z : AugMat A n => z i j) h
  have b (i j : Fin n) : algebraMap ℂ (U A) (Star.Spec.augmentation A ((1-p) i j)) = (1-p) i j :=
    congrArg (fun z : AugMat A n => z i j) g
  ext i j : 1
  change algebraMap ℂ (U A) (Star.Spec.augmentation A (col p i j)) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [col,quad,blocks,CStarMatrix.ofMatrix_apply,
    Matrix.submatrix_apply,Equiv.symm_apply_apply] <;> first | apply a | apply b |
      exact map_zero (algebraMap ℂ (U A))

lemma initial {p : AugMat A n} (hp : Projection (U A) p) :
    star (col p) * col p = B (1 : AugMat A n) (0 : AugMat A n) := by
  unfold col
  rw [qstar,qmul,hp.1,(complP hp).1,hp.2,(complP hp).2]
  simp [B,blockSum,quad]

lemma finalProj {p : AugMat A n} (hp : Projection (U A) p) :
    col p * star (col p) = B p (1-p) := by
  unfold col
  rw [qstar,qmul,hp.1,(complP hp).1,hp.2,(complP hp).2]
  simp [mul_sub,sub_mul,hp.2,B,blockSum,quad]

lemma correctedEnd {p a : AugMat A n} (hp : Projection (U A) p)
    (ha : Rel a) (e : a*p*star a = p) :
    B a (1 : AugMat A n) * col p * B (cut p (star a)) (1 : AugMat A n) = col p := by
  have c : p*a = a*p := by
    calc
      _ = a*p*star a*a := congrArg (· * a) e.symm
      _ = _ := by rw [mul_assoc,ha.1.1,mul_one]
  have d : p*star a = star a*p := by simpa only [star_mul,hp.1] using congrArg star c.symm
  have l : a*p*cut p (star a) = p := by
    rw [cut,mul_add,← mul_assoc,e,hp.2,mul_sub,mul_one,mul_assoc,hp.2,sub_self,add_zero]
  have r : (1-p)*cut p (star a) = 1-p := by
    rw [cut,mul_add,← mul_assoc,sub_mul,one_mul,d,sub_mul,mul_assoc,hp.2,sub_self,zero_add,(complP hp).2]
  change quad a 0 0 1 * quad p 0 (1-p) 0 * quad (cut p (star a)) 0 0 1 = _
  simp only [qmul,zero_mul,mul_zero,add_zero,zero_add,one_mul,l,r]
  rfl

/-- The column (P, 1-P) has initial projection diag(1,0). Rotate its
range by the frame and correct its domain by the null-homotopy of the
inverse upper block extended by 1. The endpoints then agree, so the
column descends to the suspension. Cancel the common summand 1-P. -/
lemma cancelFrame (hx : Projection (U (SA A)) x) (hw : Frame x w)
    (path : H 1 (cut (loopAt x 0) (star (w 1)))) :
    of (v hx) = of (v (liftP (A:=SA A) (epsP hx))) := by
  obtain ⟨a,ca,a0,a1,ha⟩ := path
  let p := loopAt x 0
  have hp : Projection (U A) p := (projectionAt x).mp hx 0
  let L := fun t => B (w t) (1 : AugMat A n)
  let R := fun t => B (a t) (1 : AugMat A n)
  let f := fun t => L t * col p * R t
  have hl (t) : Rel (L t) := rel_B (hw.2.2 t).1 rel_one
  have hr (t) : Rel (R t) := rel_B (ha t) rel_one
  have c : Continuous f :=
    ((contB hw.1 continuous_const).mul continuous_const).mul (contB ca continuous_const)
  have b : f 0 = col p := by simp [f,L,R,hw.2.1,a0,Bone]
  have s (t) : eps (f t) = eps (f 0) := by
    rw [b]
    unfold f
    rw [eps_mul,eps_mul,show eps (L t) = 1 from (hl t).2,
      show eps (R t) = 1 from (hr t).2,one_mul,mul_one]
  have e : f 1 = f 0 := by
    rw [b]
    unfold f L R
    rw [a1]
    exact correctedEnd hp (hw.2.2 1).1 (stabilizes hw)
  obtain ⟨y,hy⟩ := liftLoop f c s e (by rw [b]; exact scalarCol (scalarBase x))
  have hP := liftP (A:=SA A) (epsP hx)
  have eq := veq (projB (po (C:=U (SA A)) (n:=n)) (pz (n:=n))) (projB hx (complP hP))
  have j : Equivalent (U (SA A)) (B (1 : AugMat (SA A) n) (0 : AugMat (SA A) n))
      (B x (1-liftM (SA A) (eps x))) := by
    apply eqOf (v:=y) (projB po pz) (projB hx (complP hP))
    · apply loopExt
      intro t
      rw [map_mul,map_star,hy]
      unfold f
      rw [star_mul,star_mul,mul_assoc,mul_assoc (star (col p)),mul_assoc (L t),
        ← mul_assoc (star (L t)) (L t),(hl t).1.1,one_mul,← mul_assoc (star (col p)),initial hp,← mul_assoc]
      change _ = loopAt (B _ _) t
      rw [loopB]
      unfold R
      simp only [Bstar,Bmul,mul_one,mul_zero,(ha t).1.1]
      exact congrArg₂ B (map_one (atTime n t)).symm (map_zero (atTime n t)).symm
    · apply loopExt
      intro t
      rw [map_mul,map_star,hy]
      unfold f
      rw [star_mul,mul_assoc,← mul_assoc (R t),(hr t).1.2,one_mul,star_mul,
        ← mul_assoc,mul_assoc (L t),finalProj hp]
      change _ = loopAt (B _ _) t
      rw [loopB]
      unfold L
      rw [Bstar,Bmul,Bmul,star_one,one_mul,mul_one]
      refine congrArg₂ B (hw.2.2 t).2 ?_
      change _ = atTime n t (1-liftM (SA A) (eps x))
      rw [map_sub,map_one,liftAt]
      exact congrArg (fun z => 1-z) (endpoint x 0 (by simp))
  have k := eq j
  rw [vadd (po (n:=n)) (pz (n:=n)),vadd hx (complP hP),vz,add_zero,← complement hP] at k
  exact add_right_cancel (show of (v hx) + of (v (complP hP)) =
    of (v hP) + of (v (complP hP)) by rw [← map_add,← map_add,k])

lemma liftBlock (p : Mat ℂ m) (q : Mat ℂ n) :
    liftM A (B p q) = B (liftM A p) (liftM A q) := by
  ext i j : 1
  change algebraMap ℂ (U A) (B p q i j) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp <;> rfl

/-- Zero padding the projection pads the extended inverse by identities,
so stable triviality suffices for the column construction. -/
lemma stableCancel (hx : Projection (U (SA A)) x) (hw : Frame x w)
    (h : uc _ (endRel hx hw) = 0) :
    of (v hx) = of (v (liftP (A:=SA A) (epsP hx))) := by
  have e := (ueq (rel_one (A:=A) (n:=n)) (endRel hx hw) (Classical.choice (unitaryGroup A))).mp
    (ucZero.trans h.symm)
  obtain ⟨N,i,j,path⟩ := e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le i
  change H ((uTheory A).pad i 1) ((uTheory A).pad i (cut (loopAt x 0) (star (w 1)))) at path
  rw [Theory.pad_add,Theory.pad_add] at path
  change H (B (1 : AugMat A n) (1 : AugMat A k))
    (B (cut (loopAt x 0) (star (w 1))) (1 : AugMat A k)) at path
  rw [Bone] at path
  let z := (0 : AugMat (SA A) k)
  have zero (t : I) : loopAt z t = 0 := map_zero (atTime k t)
  have g : Frame (B x z) (fun t => B (w t) (1 : AugMat A k)) := by
    refine ⟨contB hw.1 continuous_const,by simp [hw.2.1,Bone],
      fun t => ⟨rel_B (hw.2.2 t).1 rel_one,?_⟩⟩
    rw [loopB,loopB,Bstar,Bmul,Bmul,(hw.2.2 t).2,zero,zero,one_mul,zero_mul]
  have d := cancelFrame (projB hx (pz (n:=k))) g (by
    rw [loopB,Bstar,cutB,star_one,cut_one]
    exact path)
  have l : liftM (SA A) (eps (B x z)) =
      B (liftM (SA A) (eps x)) z := by
    rw [eps_B,liftBlock]
    rfl
  have hv : v (liftP (A:=SA A) (epsP (projB hx (pz (n:=k))))) =
      v (projB (liftP (A:=SA A) (epsP hx)) (pz (n:=k))) :=
    congrArg (Quot.mk (StableEquivalent (U (SA A))))
      (congrArg (Sigma.mk (n+k)) (Subtype.ext l))
  rw [hv,vadd hx (pz (n:=k)),vadd (liftP (A:=SA A) (epsP hx)) (pz (n:=k)),vz,
    add_zero,add_zero] at d
  exact d

lemma injective (A : Type u) [NonUnitalCStarAlgebra A] : Function.Injective (sigma A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,x,hx,e⟩ := normalAux z
  obtain ⟨w,hw⟩ := existsFrame hx
  rw [formula hx z (liftP (epsP hx)) e hw] at hz
  apply Subtype.ext
  exact e.trans (sub_eq_zero.mpr (stableCancel hx hw hz))

lemma realize {a : AugMat A n} (ha : Rel a) :
    ∃ z, sigma A z = uc a ha := by
  have path := product (rel_star ha) ha
  rw [ha.1.1,Bone] at path
  obtain ⟨w,c,w0,w1,h⟩ := path
  let p := B (1 : AugMat A n) (0 : AugMat A n)
  have hp : Projection (U A) p := projB po pz
  let f := fun t => w t * p * star (w t)
  have b : f 0 = p := by simp [f,w0]
  have e : f 1 = f 0 := by
    rw [b]
    unfold f p
    rw [w1,Bstar,Bmul,Bmul,star_star,mul_one,ha.1.1,mul_zero,zero_mul]
  have s (t) : eps (f t) = eps (f 0) := by
    rw [b]
    unfold f
    rw [eps_mul,eps_mul,show eps (w t) = 1 from (h t).2,
      show eps (star (w t)) = 1 from (rel_star (h t)).2,one_mul,mul_one]
  obtain ⟨x,hx⟩ := liftLoop f ((c.mul continuous_const).mul c.star) s e (by
    rw [b]
    unfold p
    rw [eps_B,eps_one,eps_zero,liftBlock,liftOne,map_zero])
  have px : Projection (U (SA A)) x := by
    apply (projectionAt x).mpr
    intro t
    rw [hx]
    unfold f
    exact ⟨by rw [star_mul,star_mul,star_star,hp.1,← mul_assoc],
      by rw [mul_assoc,← mul_assoc (star (w t)),← mul_assoc (star (w t)),
        (h t).1.1,one_mul,← mul_assoc,mul_assoc (w t),hp.2]⟩
  have hP := liftP (A:=SA A) (epsP px)
  let z : K0 (SA A) := ⟨of (v px) - of (v hP),by
    change epsilonStar (SA A) _ = 0
    rw [map_sub,sub_eq_zero]
    exact (epsilonStar_of _ ⟨_,_,px⟩).trans (epsilonStar_of _ ⟨_,_,hP⟩).symm⟩
  have d : loopAt x 0 = p := (hx 0).trans b
  have hw : Frame x w := ⟨c,w0,fun t => ⟨h t,by rw [d]; exact (hx t).symm⟩⟩
  obtain ⟨ha',eq⟩ := diagonal px z hP rfl d hw _ _ w1
  exact ⟨z,eq.trans (ucCongr ha' ha (star_star a))⟩

lemma surjective (A : Type u) [NonUnitalCStarAlgebra A] : Function.Surjective (sigma A) := by
  intro y
  obtain ⟨⟨n,a,ha⟩,rfl⟩ := Quot.exists_rep y
  exact realize ha

def suspensionIso (A : Type u) [NonUnitalCStarAlgebra A] : K0 (SA A) ≃+ K1 A :=
  AddEquiv.ofBijective (sigma A) ⟨injective A,surjective A⟩

theorem clutching : Spec.clutching.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,suspensionIso,?_,?_,?_⟩
  · intro A _ n x hx
    exact ⟨existsFrame hx,fun z hP e w h => ⟨endRel hx h,formula hx z hP e h⟩⟩
  · intro A _ i j x hx z hP e d w h
    refine ⟨splitEnd (m:=i) (n:=j) (w 1) ?_,fun a b hw => diagonal hx z hP e d h a b hw⟩
    change w 1 * blockSum _ _ = blockSum _ _ * w 1
    rw [← d]
    exact (show w 1 * loopAt x 0 * star (w 1) * w 1 = w 1 * loopAt x 0 by
      rw [mul_assoc,(h.2.2 1).1.1.1,mul_one]).symm.trans (congrArg (· * w 1) (stabilizes h))
  · intro A D _ _ f
    refine ⟨kZero (mapSA f),kOne f,?_,fun hx => ⟨ampU f hx,rfl⟩,natural f⟩
    intro z m n x y hx hy e
    let g := unitMap (mapSA f)
    refine ⟨ampP g hx,ampP g hy,?_⟩
    change gvMap g z.val = of (v (ampP g hx)) - of (v (ampP g hy))
    change z.val = of (v hx) - of (v hy) at e
    rw [e,map_sub,gv_of,gv_of]

end IndexGeometry.AN10.D01.Clutching
