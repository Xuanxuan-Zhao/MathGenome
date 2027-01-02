import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.SixTerm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.SuspendedBoundary
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D01.SixTerm
open StableData.Spec StableOperations ProjectionNormal Groups Basics
open Suspension.Spec SuspendedMatrices IndexMap SuspendedBoundary Algebra GrothendieckAddGroup
open ClutchMap.Spec (Frame loopAt)
open BottMap.Spec (phase circle)
open InvertiblePicture (uc)
open scoped CStarAlgebra ComplexConjugate
open private matrixHom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.PathLifting
universe u
set_option maxHeartbeats 3000000
variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D} {n : ℕ}

abbrev T := unitInterval

def angle (t : T) : ℂ := 2 * Real.pi * Complex.I * (t.val : ℂ)

lemma expProjection {x : AugMat D n} (hx : Projection (U D) x) (t : T) :
    NormedSpace.exp (angle t • x) = phase x t := by
  let : NormedAlgebra ℚ (AugMat D n) := .restrictScalars ℚ ℂ _
  have l : SemiconjBy (1-x) (angle t • x) 0 := by
    rw [SemiconjBy,mul_smul_comm,sub_mul,one_mul,hx.2,sub_self,smul_zero,zero_mul]
  have r : SemiconjBy x (angle t • x) (algebraMap ℂ (AugMat D n) (angle t)) := by
    rw [SemiconjBy,mul_smul_comm,hx.2,Algebra.smul_def]
  have e := congrArg₂ (· + ·) l.exp_right.eq r.exp_right.eq
  rw [← add_mul,sub_add_cancel,one_mul,NormedSpace.exp_zero,one_mul,
    ← NormedSpace.map_exp (algebraMap ℂ (AugMat D n)) (continuous_algebraMap _ _),
    ← Complex.exp_eq_exp_ℂ,← Algebra.smul_def] at e
  exact e

lemma expPush (π : A →⋆ₙₐ[ℂ] D) (a : AugMat A n) (z : ℂ) :
    push π (NormedSpace.exp (z • a)) = NormedSpace.exp (z • push π a) := by
  let : NormedAlgebra ℚ (AugMat A n) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (AugMat D n) := .restrictScalars ℚ ℂ _
  let f := matrixHom n (Unitization.starMap π)
  change f (NormedSpace.exp (z • a)) = NormedSpace.exp (z • f a)
  rw [NormedSpace.map_exp f (map_continuous f),map_smul]

def path (a : AugMat A n) (t : T) :=
  NormedSpace.exp (angle t • a) * star (phase (liftM A (eps a)) t)

lemma pathCont (a : AugMat A n) : Continuous (path a) := by
  let : NormedAlgebra ℚ (AugMat A n) := .restrictScalars ℚ ℂ _
  have c : Continuous angle := by unfold angle; fun_prop
  exact (NormedSpace.exp_continuous.comp (c.smul continuous_const)).mul
    ((continuous_const.sub continuous_const).add (circle.continuous.smul continuous_const)).star

lemma pathZero (a : AugMat A n) : path a 0 = 1 := by
  have e : circle 0 = 1 := by change Complex.exp (angle 0) = 1; simp [angle]
  simp [path,angle,phase,e]

lemma pathOne (a : AugMat A n) :
    path a 1 = NormedSpace.exp ((2 * Real.pi * Complex.I) • a) := by
  have e : circle 1 = 1 := by
    change Complex.exp (angle 1) = 1
    simp [angle,Complex.exp_two_pi_mul_I]
  simp [path,phase,e,angle]

lemma pathImage {x : AugMat D n} (hx : Projection (U D) x)
    (a : AugMat A n) (ha : push π a = x) (t : T) :
    push π (path a t) = atTime n t (BottMap.loop hx) := by
  have e : push π (liftM A (eps a)) = liftM D (eps a) :=
    CStarMatrix.ext fun i j => (Unitization.starMap π).commutes (eps a i j)
  have s : eps x = eps a := ha ▸ epsAmp π a
  rw [path,map_mul,map_star,expPush,ha,expProjection hx,BottMap.atLoop,BottMap.normalized,s]
  unfold phase
  rw [map_add,map_sub,map_smul,e,show push π (1 : AugMat A n) = 1 from ampOne π]

lemma pathRel {x : AugMat D n} (hx : Projection (U D) x)
    (a : AugMat A n) (sa : star a = a) (ha : push π a = x)
    (hs : eps a = eps x) (t : T) : Rel (path a t) := by
  let : NormedAlgebra ℚ (AugMat A n) := .restrictScalars ℚ ℂ _
  have p : Projection (U A) (liftM A (eps a)) := hs.symm ▸ liftP (A:=A) (epsP hx)
  have u := BottMap.phaseUnit p t
  refine ⟨mul_mem (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_)
    (show star (phase (liftM A (eps a)) t) ∈ unitary _ from
      ⟨by rw [star_star]; exact u.2,by rw [star_star]; exact u.1⟩),?_⟩
  · rw [skewAdjoint.mem_iff,star_smul,sa]
    simp [angle,map_ofNat]
  · have s := (epsAmp π (path a t)).symm
    change eps (path a t) = eps (push π (path a t)) at s
    rw [pathImage hx a ha,BottMap.atLoop] at s
    exact s.trans (BottMap.normalizedRel hx t).2

lemma pushOne (f : I →⋆ₙₐ[ℂ] A) : push f (1 : AugMat I n) = 1 := ampOne f

lemma down (h : IsExtension i π) {x : AugMat A n} (hx : Rel x) (e : push π x = 1) :
    ∃ z : AugMat I n, Rel z ∧ push i z = x := by
  obtain ⟨z,hz⟩ := descend h (y:=(1 : AugMat I n)) (x:=x) (by rw [e,pushOne,pushOne])
  refine ⟨z,⟨⟨inj h ?_,inj h ?_⟩,(epsAmp i z).symm.trans ?_⟩,hz⟩
  · rw [map_mul,map_star,hz,hx.1.1,pushOne]
  · rw [map_mul,map_star,hz,hx.1.2,pushOne]
  · change eps (push i z) = 1
    rw [hz]; exact hx.2

lemma based {x : AugMat (SA A) n} (hx : Rel x) (t : T) (ht : t ∈ ({0,1} : Set T)) :
    atTime n t x = 1 :=
  (endpoint x t ht).trans ((congrArg (liftM A) hx.2).trans liftOne)

lemma atPush (f : I →⋆ₙₐ[ℂ] A) (x : AugMat (SA I) n) (t : T) :
    atTime n t (push (mapSA f) x) = push f (atTime n t x) :=
  ClutchMap.loopMap f t x

lemma atB (x y : AugMat (SA A) n) (t : T) :
    atTime (n+n) t (B x y) = B (atTime n t x) (atTime n t y) :=
  ClutchMap.loopB x y t

lemma doubled (h : IsExtension i π) {b : AugMat (SA D) n}
    (v : T → AugMat A n) (c : Continuous v) (s : v 0 = 1)
    (r : ∀ t, Rel (v t)) (im : ∀ t, push π (v t) = atTime n t b)
    {e : AugMat I n} (he : Rel e) (en : push i e = v 1) :
    Nonempty (IndexMap.Lift (mapSA π) b) := by
  have rot := product he (rel_star he)
  rw [he.1.2,Bone] at rot
  obtain ⟨C,cC,sC,tC,rC⟩ := rot
  let W : C(T,AugMat A (n+n)) :=
    ⟨fun t => B (v t) (star (v t)) * star (push i (C t)),
      (contB c c.star).mul ((map_continuous (push i)).comp cC).star⟩
  have rw' (t : T) : Rel (W t) :=
    rel_mul (rel_B (r t) (rel_star (r t))) (rel_star (ampU i (rC t)))
  have ends (t : T) (ht : t ∈ ({0,1} : Set T)) : W t = scalarLift A 1 := by
    change B (v t) (star (v t)) * star (push i (C t)) = liftM A 1
    rw [liftOne]
    rcases ht with rfl|ht
    · rw [s,sC,pushOne,star_one,Bone,star_one,mul_one]
    · change t = 1 at ht
      rw [ht,tC,pushB,map_star,en]
      exact (rel_B (r 1) (rel_star (r 1))).1.2
  obtain ⟨w,_,hw⟩ := (fiber 1 W).mpr ⟨fun t => (rw' t).2,ends⟩
  have ew (t : T) : atTime (n+n) t w = W t := DFunLike.congr_fun hw t
  refine ⟨w,(unitaryAt w).mpr (fun t => by rw [ew]; exact rw' t),loopExt ?_⟩
  intro t
  have k : push π (push i (C t)) = 1 :=
    (IndexBoundary.throughIdeal h _).trans ((congrArg (liftM D) (rC t).2).trans liftOne)
  rw [atPush,ew,atB,map_star]
  change push π (B (v t) (star (v t)) * star (push i (C t))) = _
  rw [map_mul,map_star,k,star_one,mul_one,pushB,map_star,im]

lemma frameConj {a : AugMat A n} (ha : Rel a) (w : AugMat A (n+n)) :
    (w * B (star a) a) * q (U A) n * star (w * B (star a) a) =
      w * q (U A) n * star w := by
  have k : B (star a) a * q (U A) n * star (B (star a) a) = q (U A) n := by
    unfold q
    rw [Bstar,star_star,Bmul,Bmul,mul_one,mul_zero,zero_mul,ha.1.1]
  rw [star_mul,mul_assoc w,← mul_assoc,mul_assoc w,k]

lemma projectionTime (h : IsExtension i π) {b : AugMat (SA D) n}
    (hb : Rel b) (l : IndexMap.Lift (mapSA π) b) (t : T) :
    push i (atTime (n+n) t (projDown (suspension h) hb l)) =
      atTime (n+n) t l.w * q (U A) n * star (atTime (n+n) t l.w) := by
  rw [← atPush,projImage (suspension h) hb l,pair,map_mul,map_mul,map_star]
  exact congrArg (fun z => atTime (n+n) t l.w * z * star (atTime (n+n) t l.w))
    (pushQ (ev (A:=A) t))

lemma clutchLift (h : IsExtension i π) {b : AugMat (SA D) n}
    (hb : Rel b) (l : IndexMap.Lift (mapSA π) b)
    (f : T → AugMat A n) (c : Continuous f) (s : f 0 = 1)
    (r : ∀ t, Rel (f t)) (im : ∀ t, push π (f t) = atTime n t b)
    {e : AugMat I n} (he : Rel e) (en : push i e = f 1) :
    ClutchMap.sigma I (index (suspension h) (uc _ hb)) = uc _ he := by
  let y := projDown (suspension h) hb l
  have hy : Projection (U (SA I)) y := isProj (suspension h) hb l
  let W := fun t => atTime (n+n) t l.w
  have w0 : W 0 = 1 := based l.rel 0 (by simp)
  have w1 : W 1 = 1 := based l.rel 1 (by simp)
  have pt (t : T) : push i (atTime (n+n) t y) = W t * q (U A) n * star (W t) :=
    projectionTime h hb l t
  have start : atTime (n+n) 0 y = q (U I) n := by
    apply inj h
    rw [pt,w0,star_one,one_mul,mul_one,pushQ]
  let F := fun t => W t * B (star (f t)) (f t)
  have desc (t : T) : ∃ z, Rel z ∧ push i z = F t := by
    have wi : push π (W t) = B (push π (f t)) (star (push π (f t))) := by
      unfold W
      rw [← atPush,l.image,atB,map_star,im]
    apply down h (rel_mul ((unitaryAt _).mp l.rel t) (rel_B (rel_star (r t)) (r t)))
    rw [map_mul,wi,pushB,map_star,Bmul,(ampU π (r t)).1.2,(ampU π (r t)).1.1,Bone]
  choose w rw' ew using desc
  have cw : Continuous w := by
    apply (NonUnitalStarAlgHom.isometry (push i) (inj h)).isEmbedding.continuous_iff.mpr
    rw [show push i ∘ w = F from funext ew]
    have cw' : Continuous W := (loops (n+n) l.w).continuous
    exact cw'.mul (contB c.star c)
  have fr : Frame y w := by
    refine ⟨cw,inj h ?_,fun t => ⟨rw' t,inj h ?_⟩⟩
    · rw [ew,pushOne]
      unfold F
      rw [w0,s,star_one,Bone,one_mul]
    · change push i (w t * atTime (n+n) 0 y * star (w t)) = push i (atTime (n+n) t y)
      rw [start,map_mul,map_mul,map_star,ew,pushQ,pt]
      exact frameConj (r t) _
  have endw : w 1 = B (star e) e := by
    apply inj h
    rw [ew,pushB,map_star,en]
    unfold F
    rw [w1,one_mul]
  have eq : liftM (SA I) (eps y) = q (U (SA I)) n := by
    apply loopExt
    intro t
    have a : atTime (n+n) t (liftM (SA I) (eps y)) = liftM I (eps y) :=
      CStarMatrix.ext fun j k => (evU (A:=I) t).commutes (eps y j k)
    exact a.trans (((endpoint y 0 (by simp)).symm.trans start).trans
      (pushQ (ev (A:=I) t)).symm)
  have hp := liftP (A:=SA I) (epsP hy)
  have z : (index (suspension h) (uc _ hb)).val = of (v hy) - of (v hp) := by
    exact (IndexMap.formula (suspension h) hb l).trans
      (congrArg (fun a => of (v hy) - of a) (vcongr (pq _ _) hp eq.symm))
  obtain ⟨ha,ea⟩ := ClutchMap.diagonal hy _ hp z start fr _ _ endw
  exact ea.trans (ucCongr ha he (star_star e))

lemma exponential (h : IsExtension i π) (z : K0 D) {x : AugMat D n}
    (hx : Projection (U D) x)
    (hz : z.val = of (v hx) - of (v (liftP (A:=D) (epsP hx))))
    (a : AugMat A n) (sa : star a = a) (ha : push π a = x) (hs : eps a = eps x) :
    ∃ (e : AugMat I n) (he : Rel e),
      push i e = NormedSpace.exp ((2 * Real.pi * Complex.I) • a) ∧ delta h z = uc _ he := by
  have r := pathRel hx a sa ha hs
  have im := pathImage hx a ha
  obtain ⟨e,he,en⟩ := down h (r 1) ((im 1).trans (based (BottMap.loopRel hx) 1 (by simp)))
  obtain ⟨l⟩ := doubled h _ (pathCont a) (pathZero a) r im he en
  refine ⟨e,he,en.trans (pathOne a),?_⟩
  change ClutchMap.sigma I (index (suspension h) (BottMap.beta D z)) = _
  rw [BottMap.formula z hx hz]
  exact clutchLift h (BottMap.loopRel hx) l _ (pathCont a) (pathZero a) r im he en

lemma squares {E : Type u} [NonUnitalCStarAlgebra E]
    {f : I →⋆ₙₐ[ℂ] A} {g : A →⋆ₙₐ[ℂ] E}
    {j : I →⋆ₙₐ[ℂ] D} {k : D →⋆ₙₐ[ℂ] E}
    (s : g.comp f = k.comp j) :
    (∀ z, kZero g (kZero f z) = kZero k (kZero j z)) ∧
    (∀ z, kOne g (kOne f z) = kOne k (kOne j z)) := by
  have comm {n} (x : AugMat I n) : push g (push f x) = push k (push j x) := by
    exact (ampComp f g x).symm.trans (by rw [s]; exact ampComp j k x)
  constructor
  · intro z
    apply Subtype.ext
    refine gv_ext ((gvMap (unitMap g)).comp (gvMap (unitMap f)))
      ((gvMap (unitMap k)).comp (gvMap (unitMap j))) ?_ z.val
    intro m x hx
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,gv_of,gv_of,gv_of,gv_of]
    exact congrArg of (vcongr _ _ (comm x))
  · intro z
    obtain ⟨⟨m,x,hx⟩,rfl⟩ := Quot.exists_rep z
    exact ucCongr (ampU g (ampU f hx)) (ampU k (ampU j hx)) (comm x)

open Bott (bottIso)
open Clutching (suspensionIso)

theorem cyclic : Spec.cyclic.{u} := by
  refine ⟨suspension,projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,
    @index,?_,bottIso,suspensionIso,?_,?_,@delta,?_,?_⟩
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
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,IndexMap.formula h hx k⟩
  · intro A _ a n x hx hP e
    exact ⟨_,BottMap.loopRel hx,BottMap.formula a hx e,
      fun t => (BottMap.valueEq _ t).trans (BottMap.atLoop hx t)⟩
  · intro A _ n x hx
    exact ⟨ClutchMap.existsFrame hx,fun z hP e w hw =>
      ⟨ClutchMap.endRel hx hw,ClutchMap.formula hx z hP e hw⟩⟩
  · intro I A D I' A' D' _ _ _ _ _ _ i π j ρ h k a b c s t
    exact ⟨(squares s).1,(squares t).1,SuspendedBoundary.natural h k a b c s t,
      (squares s).2,(squares t).2,IndexMap.natural h k a b c s t⟩
  · intro I A D _ _ _ i π h
    refine ⟨fun _ => rfl,exactQuotient h,exactIdeal h,IndexBoundary.exactOne h,
      IndexKernel.kernelIff h,IndexRange.exactIndex h,IndexBoundary.exactZero h,?_⟩
    intro z n x hx hp hz a sa ha hs
    exact exponential h z hx hz a sa ha hs

end IndexGeometry.AN10.D01.SixTerm
