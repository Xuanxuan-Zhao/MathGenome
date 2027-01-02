import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ClutchMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.SuspendedMatrices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FramePath

noncomputable section
namespace IndexGeometry.AN10.ClutchMap
open StableData.Spec Suspension.Spec StableOperations D01.Groups D01.Basics
open ProjectionNormal InvertiblePicture SuspendedMatrices Algebra GrothendieckAddGroup
open Spec (Frame loopAt)
open scoped CStarAlgebra ComplexOrder
universe u
set_option maxHeartbeats 320000
abbrev I := unitInterval
variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] {m n : ℕ}
  {x : AugMat (SA A) n} {w : I → AugMat A n}

def cut {C : Type*} [Ring C] (p a : C) := a*p + (1-p)

lemma cut_one {C : Type*} [Ring C] (p : C) : cut p 1 = 1 := by
  rw [cut,one_mul,add_sub_cancel]

lemma cut_mul {C : Type*} [Ring C] {p b : C} (a : C) (hp : p*p = p)
    (hb : p*b = b*p) : cut p a * cut p b = cut p (a*b) := by
  have e : p*(b*p) = b*p := by rw [← mul_assoc,hb,mul_assoc,hp]
  simp only [cut,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,e,hp,
    sub_self,add_zero,add_sub_cancel_left]

lemma cutRel {p a : AugMat A n} (hp : Projection (U A) p) (ha : Rel a)
    (h : a*p*star a = p) : Rel (cut p (star a)) := by
  have e : p*a = a*p := by
    calc
      _ = a*p*star a*a := congrArg (· * a) h.symm
      _ = _ := by rw [mul_assoc,ha.1.1,mul_one]
  have d : p*star a = star a*p := by
    simpa only [star_mul,hp.1] using (congrArg star e.symm)
  have s : star (cut p (star a)) = cut p a := by
    rw [cut,star_add,star_mul,star_star,star_sub,star_one,hp.1,e,cut]
  refine ⟨⟨by rw [s,cut_mul _ hp.2 d,ha.1.2,cut_one],
    by rw [s,cut_mul _ hp.2 e,ha.1.1,cut_one]⟩,?_⟩
  change ep A n (star a*p + (1-p)) = 1
  rw [map_add,map_mul,map_sub,map_one,show ep A n (star a) = 1 from (rel_star ha).2]
  exact cut_one _

lemma endEq (x : AugMat (SA A) n) : loopAt x 1 = loopAt x 0 :=
  (endpoint x 1 (by simp)).trans (endpoint x 0 (by simp)).symm

lemma stabilizes (h : Frame x w) :
    w 1 * loopAt x 0 * star (w 1) = loopAt x 0 :=
  (h.2.2 1).2.trans (endEq x)

lemma endRel (hx : Projection (U (SA A)) x) (h : Frame x w) :
    Rel (cut (loopAt x 0) (star (w 1))) :=
  cutRel ((projectionAt x).mp hx 0) (h.2.2 1).1 (stabilizes h)

lemma family {f : I → AugMat (SA A) n} (hc : Continuous f)
    (hp : ∀ s, Projection (U (SA A)) (f s)) :
    ∃ W : I × I → AugMat A n, Continuous W ∧ ∀ s, Frame (f s) (fun t => W (t,s)) := by
  let q := fun y : I × I => loopAt (f y.2) y.1
  have cq : Continuous q :=
    ((iso A n).continuous.comp (hc.comp continuous_snd)).eval continuous_fst
  have pq (y : I × I) : IsStarProjection (q y) := by
    have h := (projectionAt (f y.2)).mp (hp y.2) y.1
    exact ⟨h.2,h.1⟩
  obtain ⟨W,cW,hW⟩ := FramePath.family.{u,0,0} _ I q cq pq
  refine ⟨W,cW,fun s => ⟨cW.comp (continuous_id.prodMk continuous_const),(hW s).1,?_⟩⟩
  intro t
  refine ⟨⟨((hW s).2.1 t).1,(hW s).2.2 (Mat ℂ n) (ep A n) (fun r => ?_) t⟩,((hW s).2.1 t).2⟩
  exact (scalarAt (f s) r).trans (scalarAt (f s) 0).symm

lemma existsFrame (hx : Projection (U (SA A)) x) : ∃ w, Frame x w := by
  obtain ⟨W,_,h⟩ := family (f:=fun _ => x) continuous_const (fun _ => hx)
  exact ⟨_,h 0⟩

def value (hx : Projection (U (SA A)) x) : K1 A :=
  uc _ (endRel hx (existsFrame hx).choose_spec)

lemma compareFrames (hx : Projection (U (SA A)) x) {v : I → AugMat A n}
    (h : Frame x w) (k : Frame x v) :
    uc _ (endRel hx h) = uc _ (endRel hx k) := by
  let a := fun t => w 1 * (star (w t) * v t)
  have ca : Continuous a := continuous_const.mul (h.1.star.mul k.1)
  have e (t : I) : a t * loopAt x 0 * star (a t) = loopAt x 0 := by
    have g : star (w t) * v t * loopAt x 0 * star (star (w t) * v t) = loopAt x 0 := by
      rw [star_mul,star_star,mul_assoc (star (w t)),mul_assoc (star (w t)),
        ← mul_assoc (v t * _), (k.2.2 t).2, ← (h.2.2 t).2,
        mul_assoc (w t * _), (h.2.2 t).1.1.1,mul_one,← mul_assoc,(h.2.2 t).1.1.1,one_mul]
    unfold a
    rw [star_mul,mul_assoc (w 1),mul_assoc (w 1),← mul_assoc (_ * loopAt x 0),g,← mul_assoc,stabilizes h]
  apply ucPath
  refine ⟨fun t => cut (loopAt x 0) (star (a t)),
    (ca.star.mul continuous_const).add continuous_const,?_,?_,fun t =>
    cutRel ((projectionAt x).mp hx 0) (rel_mul (h.2.2 1).1
      (rel_mul (rel_star (h.2.2 t).1) (k.2.2 t).1)) (e t)⟩
  · simp [a,h.2.1,k.2.1]
  · dsimp only [a]
    rw [← mul_assoc,(h.2.2 1).1.1.2,one_mul]

lemma value_eq (hx : Projection (U (SA A)) x) (h : Frame x w) :
    value hx = uc _ (endRel hx h) := compareFrames hx (existsFrame hx).choose_spec h

lemma contBase {f : I → AugMat (SA A) n} (c : Continuous f) :
    Continuous fun s => loopAt (f s) 0 :=
  (map_continuous (atTime n 0)).comp c

lemma endpoints {f : I → AugMat (SA A) n} (c : Continuous f)
    (p : ∀ t, Projection (U (SA A)) (f t))
    {W : I × I → AugMat A n} (cW : Continuous W)
    (hW : ∀ s, Frame (f s) (fun t => W (t,s))) :
    H (cut (loopAt (f 0) 0) (star (W (1,0)))) (cut (loopAt (f 1) 0) (star (W (1,1)))) := by
  have d : Continuous fun s : I => W (1,s) := cW.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun s => cut (loopAt (f s) 0) (star (W (1,s))),
    ?_,rfl,rfl,fun s => endRel (w:=fun t => W (t,s)) (p s) (hW s)⟩
  exact (d.star.mul (contBase c)).add (continuous_const.sub (contBase c))

lemma along {f : I → AugMat (SA A) n} (c : Continuous f)
    (p : ∀ t, Projection (U (SA A)) (f t)) : value (p 0) = value (p 1) := by
  obtain ⟨W,cW,hW⟩ := family c p
  exact (value_eq (p 0) (hW 0)).trans
    ((ucPath _ _ (endpoints c p cW hW)).trans (value_eq (p 1) (hW 1)).symm)

lemma valuePath {y : AugMat (SA A) n} (hx : Projection (U (SA A)) x)
    (hy : Projection (U (SA A)) y) (h : PathIn (Projection (U (SA A))) x y) :
    value hx = value hy := by
  obtain ⟨f,c,rfl,rfl,p⟩ := h
  exact along c p

lemma cutB {C : Type u} [CStarAlgebra C] (p a : M C m) (q b : M C n) :
    cut (B p q) (B a b) = B (cut p a) (cut q b) := by
  unfold cut
  rw [Bmul,← Bone (C:=C) (m:=m) (n:=n)]
  ext i j : 1
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp

lemma loopB (x : AugMat (SA A) m) (y : AugMat (SA A) n) (t : I) :
    loopAt (B x y) t = B (loopAt x t) (loopAt y t) :=
  ampB (unitMap (ev (A:=A) t)) x y

lemma valueB {y : AugMat (SA A) m} (hx : Projection (U (SA A)) x)
    (hy : Projection (U (SA A)) y) :
    value (projB hx hy) = value hx + value hy := by
  obtain ⟨w,h⟩ := existsFrame hx
  obtain ⟨v,k⟩ := existsFrame hy
  have a : Frame (B x y) (fun t => B (w t) (v t)) := by
    refine ⟨contB h.1 k.1,by dsimp only; rw [h.2.1,k.2.1,Bone],fun t =>
      ⟨rel_B (h.2.2 t).1 (k.2.2 t).1,?_⟩⟩
    rw [loopB,loopB,Bstar,Bmul,Bmul,(h.2.2 t).2,(k.2.2 t).2]
  rw [value_eq _ a,value_eq hx h,value_eq hy k,← ucAdd]
  apply ucCongr
  rw [loopB,Bstar,cutB]

lemma valueConst (hx : Projection (U (SA A)) x) (e : ∀ t, loopAt x t = loopAt x 0) :
    value hx = 0 := by
  have h : Frame x (fun _ => 1) :=
    ⟨continuous_const,rfl,fun t => ⟨rel_one,by simp [e t]⟩⟩
  rw [value_eq hx h,← ucZero (A:=A) (n:=n)]
  apply ucCongr
  simp only [star_one,cut_one]

lemma valueZero : value (pz (C:=U (SA A)) (n:=n)) = 0 :=
  valueConst _ fun t => (map_zero (atTime n t)).trans (map_zero (atTime n 0)).symm

lemma valuePad (hx : Projection (U (SA A)) x) (h : n ≤ m) :
    ∃ hp : Projection (U (SA A)) (zeroPad (U (SA A)) h x), value hp = value hx := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : zeroPad (U (SA A)) h x = B x (0 : AugMat (SA A) k) :=
    (projTheory (U (SA A))).pad_add x k
  rw [e]
  exact ⟨projB hx pz,by rw [valueB hx pz,valueZero,add_zero]⟩

def onV : V (U (SA A)) → K1 A :=
  Quot.lift (fun x => value x.2.property) (by
    intro x y h
    obtain ⟨N,a,b,c⟩ := (D01.Frame.stableIff x y).mp h
    obtain ⟨p,hp⟩ := valuePad x.2.property a
    obtain ⟨q,hq⟩ := valuePad y.2.property b
    exact hp.symm.trans ((valuePath p q c).trans hq))

def vHom (A : Type u) [NonUnitalCStarAlgebra A] : V (U (SA A)) →+ K1 A where
  toFun := onV
  map_zero' := by
    rw [← vz (n:=0)]
    exact valueZero
  map_add' a b := by
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨j,y,hy⟩,rfl⟩ := Quot.exists_rep b
    change onV (v hx + v hy) = _
    rw [← vadd]
    exact valueB hx hy

def extend (A : Type u) [NonUnitalCStarAlgebra A] : GV (U (SA A)) →+ K1 A :=
  lift (vHom A)

lemma extend_of (hx : Projection (U (SA A)) x) :
    extend A (of (v hx)) = value hx :=
  DFunLike.congr_fun (lift.symm_apply_apply (vHom A)) (v hx)

def sigma (A : Type u) [NonUnitalCStarAlgebra A] : K0 (SA A) →+ K1 A :=
  (extend A).comp (epsilonStar (SA A)).ker.subtype

lemma loopMap (f : A →⋆ₙₐ[ℂ] D) (t : I) (x : AugMat (SA A) n) :
    loopAt (amp (unitMap (mapSA f)) x) t = amp (unitMap f) (loopAt x t) :=
  (ampComp (mapSA f) (ev (A:=D) t) x).symm.trans (ampComp (ev (A:=A) t) f x)

lemma valueMap (f : A →⋆ₙₐ[ℂ] D) (hx : Projection (U (SA A)) x) :
    value (ampP (unitMap (mapSA f)) hx) = kOne f (value hx) := by
  obtain ⟨w,h⟩ := existsFrame hx
  have k : Frame (amp (unitMap (mapSA f)) x) (fun t => amp (unitMap f) (w t)) := by
    refine ⟨(map_continuous (amp (unitMap f))).comp h.1,
      by dsimp only; rw [h.2.1,ampOne],fun t => ⟨ampU f (h.2.2 t).1,?_⟩⟩
    rw [loopMap,loopMap,← map_star,← map_mul,← map_mul,(h.2.2 t).2]
  rw [value_eq _ k,value_eq hx h]
  change uc _ (endRel (ampP (unitMap (mapSA f)) hx) k) = uc _ (ampU f (endRel hx h))
  apply ucCongr
  simp only [cut,loopMap,map_add,map_mul,map_sub,map_star,ampOne]

theorem natural (f : A →⋆ₙₐ[ℂ] D) (z : K0 (SA A)) :
    sigma D (kZero (mapSA f) z) = kOne f (sigma A z) := by
  change extend D (gvMap (unitMap (mapSA f)) z.val) = kOne f (extend A z.val)
  generalize z.val = y
  induction y using gv_ind with
  | diff hx hy =>
    rw [map_sub,gv_of,gv_of,map_sub,extend_of,extend_of,map_sub,extend_of,extend_of,
      map_sub,valueMap,valueMap]

lemma formula (hx : Projection (U (SA A)) x) (z : K0 (SA A))
    (hP : Projection (U (SA A)) (scalarLift (SA A) (eps x)))
    (e : z.val = of (v hx) - of (v hP)) (h : Frame x w) :
    sigma A z = uc _ (endRel hx h) := by
  have c (t : I) : loopAt (scalarLift (SA A) (eps x)) t = scalarLift A (eps x) :=
    CStarMatrix.ext fun i j => (evU (A:=A) t).commutes (eps x i j)
  change extend A z.val = _
  rw [e,map_sub,extend_of,extend_of,valueConst hP (fun t => (c t).trans (c 0).symm),
    sub_zero,value_eq hx h]

lemma leftOne {C : Type u} [CStarAlgebra C] {a : M C m} {b : M C n}
    (h : B a b = 1) : a = 1 := by
  have e := h.trans (Bone (C:=C) (m:=m) (n:=n)).symm
  ext i j : 1
  simpa using congrArg (fun z : M C (m+n) => z (i.castAdd n) (j.castAdd n)) e

lemma leftRel {a : AugMat A m} {b : AugMat A n} (h : Rel (B a b)) : Rel a := by
  have l := h.1.1
  have r := h.1.2
  have s : eps (B a b) = 1 := h.2
  rw [Bstar,Bmul] at l r
  rw [eps_B] at s
  exact ⟨⟨leftOne l,leftOne r⟩,leftOne s⟩

lemma diagonal {x : AugMat (SA A) (m+n)} {w : I → AugMat A (m+n)}
    (hx : Projection (U (SA A)) x) (z : K0 (SA A))
    (hP : Projection (U (SA A)) (scalarLift (SA A) (eps x)))
    (e : z.val = of (v hx) - of (v hP))
    (d : loopAt x 0 = B (1 : AugMat A m) (0 : AugMat A n))
    (h : Frame x w) (a : AugMat A m) (b : AugMat A n) (hw : w 1 = B a b) :
    ∃ ha : Rel (star a), sigma A z = uc _ ha := by
  have ab : Rel (B a b) := hw ▸ (h.2.2 1).1
  have ha := rel_star (leftRel ab)
  refine ⟨ha,(formula hx z hP e h).trans ?_⟩
  calc
    _ = uc _ (rel_B ha (rel_one (n:=n) (A:=A))) := by
      apply ucCongr
      rw [d,hw,Bstar,cutB]
      simp [cut]
    _ = _ := by rw [ucAdd ha (rel_one (n:=n) (A:=A)),ucZero,add_zero]

theorem clutching : Spec.clutching.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,sigma,?_,?_,?_⟩
  · intro A _ n x hx
    exact ⟨existsFrame hx,fun z hP e w h => ⟨endRel hx h,formula hx z hP e h⟩⟩
  · intro A _ i j x hx z hP e d w h a b hw
    exact diagonal hx z hP e d h a b hw
  · intro A D _ _ f
    refine ⟨kZero (mapSA f),kOne f,?_,fun hx => ⟨ampU f hx,rfl⟩,natural f⟩
    intro z m n x y hx hy e
    let g := unitMap (mapSA f)
    refine ⟨ampP g hx,ampP g hy,?_⟩
    change gvMap g z.val = of (v (ampP g hx)) - of (v (ampP g hy))
    change z.val = of (v hx) - of (v hy) at e
    rw [e,map_sub,gv_of,gv_of]

/-- In particular this applies to any constant scalar change of coordinates. -/
lemma valueBasis {y : AugMat (SA A) n} (hx : Projection (U (SA A)) x)
    (hy : Projection (U (SA A)) y) {a : AugMat (SA A) n}
    (ha : a ∈ unitary _) (e : a*x*star a = y) : value hx = value hy := by
  refine congrArg (onV (A:=A)) (veq hx hy ?_)
  refine eqOf (v:=a*x) hx hy ?_ ?_
  · rw [star_mul,hx.1,mul_assoc,← mul_assoc (star a),ha.1,one_mul,hx.2]
  · rw [star_mul,hx.1,← mul_assoc,mul_assoc a,hx.2,e]

lemma valueStabilize (hx : Projection (U (SA A)) x) {p : Mat ℂ m} (hp : Projection ℂ p) :
    value (projB hx (liftP (A:=SA A) hp)) = value hx := by
  have c (t : I) : loopAt (liftM (SA A) p) t = scalarLift A p :=
    CStarMatrix.ext fun i j => (evU (A:=A) t).commutes (p i j)
  rw [valueB hx (liftP hp),valueConst (liftP hp) (fun t => (c t).trans (c 0).symm),add_zero]

end IndexGeometry.AN10.ClutchMap
