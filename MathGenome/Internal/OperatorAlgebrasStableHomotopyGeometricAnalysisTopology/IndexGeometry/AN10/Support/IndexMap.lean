import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IndexMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.PathLifting

noncomputable section
namespace IndexGeometry.AN10.IndexMap
open StableData.Spec StableOperations ProjectionNormal D01 D01.Groups D01.Basics
open Suspension.Spec Algebra GrothendieckAddGroup
open InvertiblePicture (uc)
universe u
set_option maxHeartbeats 1800000
variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D}
  {m n : ℕ}

abbrev push (f : I →⋆ₙₐ[ℂ] A) : AugMat I n →⋆ₙₐ[ℂ] AugMat A n := amp (unitMap f)
abbrev q (C : Type u) [CStarAlgebra C] (n : ℕ) :=
  B (1 : M C n) (0 : M C n)
lemma q_eq (C : Type u) [CStarAlgebra C] (n : ℕ) : Q C n = q C n := by
  ext a b : 1
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective b
  cases a <;> cases b <;> simp [q,-Fin.natAdd_eq_addNat] <;> simp [Matrix.diagonal_apply,CStarMatrix.one_apply,Fin.ext_iff]
  omega

lemma pq (C : Type u) [CStarAlgebra C] (n : ℕ) : Projection C (q C n) := projB po pz
lemma pushQ (f : I →⋆ₙₐ[ℂ] A) : push f (q (U I) n) = q (U A) n := by
  unfold push q
  rw [ampB, ampOne, map_zero]

lemma inj (h : IsExtension i π) : Function.Injective (push (n:=n) i) := by
  intro x y e
  ext a b : 1
  exact Unitization.starMap_injective h.1 (congrArg (fun z : AugMat A n => z a b) e)

lemma descend (h : IsExtension i π) {x : AugMat A n} {y : AugMat I n}
    (e : push π x = push π (push i y)) : ∃ z, push i z = x := by
  have hz : push π (x - push i y) = 0 := by rw [map_sub,e,sub_self]
  let w := x - push i y
  have ex (a b : Fin n) : ∃ z : U I, Unitization.starMap i z = w a b := by
    have t : Unitization.starMap π (w a b) = 0 :=
      congrArg (fun z : AugMat D n => z a b) hz
    have s : π (w a b).snd = 0 := by
      simpa [Unitization.starMap_apply,Unitization.algebraMap_eq_inl] using
        congrArg (fun z : U D => z.snd) t
    have r : (w a b).snd ∈ Set.range i := by rw [h.2.1]; exact s
    obtain ⟨z,hz'⟩ := r
    refine ⟨Unitization.inr z, ?_⟩
    rw [Unitization.starMap_inr,hz']
    apply Unitization.ext
    · simpa [Unitization.starMap_apply,Unitization.algebraMap_eq_inl] using
        congrArg (fun z : U D => z.fst) t.symm
    · rfl
  choose z ez using ex
  have eq : push i (CStarMatrix.ofMatrix z) = w := by ext a b : 1; exact ez a b
  exact ⟨CStarMatrix.ofMatrix z + y, by rw [map_add,eq]; exact sub_add_cancel _ _⟩

structure Lift (π : A →⋆ₙₐ[ℂ] D) (x : AugMat D n) where
  w : AugMat A (n+n)
  rel : Rel w
  image : push π w = B x (star x)

lemma liftExists (h : IsExtension i π) {x : AugMat D n} (hx : Rel x) :
    Nonempty (Lift π x) := by
  have a := product hx (rel_star hx)
  rw [hx.1.2,Bone] at a
  obtain ⟨f,c,s,t,p⟩ := a
  obtain ⟨g,_,_,r,e⟩ := PathLifting.unitaryPaths A D π h.2.2 _ f c p 1 rel_one
    ((ampOne π).trans s.symm)
  exact ⟨g 1,r 1,(e 1).trans t⟩

variable {x : AugMat D n}
def pair (l k : Lift π x) := l.w * q (U A) n * star k.w

lemma pairImage (hx : Rel x) (l k : Lift π x) :
    push π (pair l k) = q (U D) n := by
  unfold pair
  rw [map_mul,map_mul,map_star,l.image,k.image,pushQ]
  unfold q
  rw [Bstar,Bmul,Bmul,mul_one,mul_zero,zero_mul,hx.1.2]

lemma pairStar (l k : Lift π x) : star (pair l k) = pair k l := by
  unfold pair
  rw [star_mul,star_star,star_mul,(pq _ _).1,mul_assoc]

lemma pairMul (l k r : Lift π x) : pair l k * pair k r = pair l r := by
  unfold pair
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (star k.w),k.rel.1.1,mul_one,
    mul_assoc l.w (q _ _) (q _ _),(pq _ _).2]

variable (h : IsExtension i π)
include h in
lemma pairDown (hx : Rel x) (l k : Lift π x) : ∃ z, push i z = pair l k := by
  apply descend h (y:=q (U I) n)
  rw [pairImage hx,pushQ,pushQ]

def projDown (h : IsExtension i π) (hx : Rel x) (l : Lift π x) :=
  Classical.choose (pairDown h hx l l)

lemma projImage (hx : Rel x) (l : Lift π x) :
    push i (projDown h hx l) = pair l l := Classical.choose_spec (pairDown h hx l l)

lemma isProj (hx : Rel x) (l : Lift π x) : Projection (U I) (projDown h hx l) := by
  constructor <;> apply inj h
  · rw [map_star,projImage,pairStar]
  · rw [map_mul,projImage,pairMul]

lemma independent (hx : Rel x) (l k : Lift π x) :
    v (isProj h hx l) = v (isProj h hx k) := by
  obtain ⟨z,e⟩ := pairDown h hx k l
  apply veq
  apply eqOf (isProj h hx l) (isProj h hx k) (v:=z) <;> apply inj h <;>
    rw [map_mul,map_star,e,pairStar,pairMul,projImage]

def value (h : IsExtension i π) (hx : Rel x) : GV (U I) :=
  of (v (isProj h hx (Classical.choice (liftExists h hx)))) - of (v (pq (U I) n))

lemma formula (hx : Rel x) (l : Lift π x) :
    value h hx = of (v (isProj h hx l)) - of (v (pq (U I) n)) :=
  congrArg (fun z => of z - of (v (pq (U I) n))) (independent h hx _ l)

lemma valueCongr {y : AugMat D n} (hx : Rel x) (hy : Rel y) (e : x = y) :
    value h hx = value h hy := by subst y; rfl

lemma homotopy {y : AugMat D n} (hx : Rel x) (hy : Rel y) (a : H x y) :
    value h hx = value h hy := by
  obtain ⟨f,c,s,t,p⟩ := a
  have e (r : unitInterval) : value h (p 0) = value h (p r) := by
    obtain ⟨l⟩ := liftExists h (p 0)
    obtain ⟨g,cg,_,rg,eg⟩ := PathLifting.unitaryPaths A D π h.2.2 _
      (fun j => B (f j) (star (f j))) (contB c c.star)
      (fun j => rel_B (p j) (rel_star (p j))) l.w l.rel l.image
    let L (j : unitInterval) : Lift π (f j) := ⟨g j,rg j,eg j⟩
    let P (j : unitInterval) := projDown h (p j) (L j)
    have cp : Continuous P := by
      apply (NonUnitalStarAlgHom.isometry (push i) (inj h)).isEmbedding.continuous_iff.mpr
      have eq : (push i) ∘ P = fun j => g j * q (U A) n * star (g j) :=
        funext fun j => projImage h (p j) (L j)
      rw [eq]
      exact (cg.mul continuous_const).mul cg.star
    have vv (j : unitInterval) : v (isProj h (p 0) (L 0)) = v (isProj h (p j) (L j)) := by
      apply vPath
      exact ⟨fun z => P (z * j),cp.comp (continuous_id.mul continuous_const),
        by simp [P],by simp [P],fun z => isProj h _ _⟩
    rw [formula h (p 0) (L 0),formula h (p r) (L r),vv r]
  exact (valueCongr h (p 0) hx s).symm.trans ((e 1).trans (valueCongr h (p 1) hy t))

section Shuffle
variable {C : Type u} [CStarAlgebra C]
def four (a b c d : ℕ) : ((Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d)) ≃ Fin (a+b+(c+d)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

def perm (m n : ℕ) : Fin (m+n+(m+n)) ≃ Fin (m+m+(n+n)) :=
  (four m n m n).symm.trans ((Equiv.sumSumSumComm _ _ _ _).trans (four m m n n))

abbrev sh (C : Type u) [CStarAlgebra C] (m n : ℕ) :=
  CStarMatrix.reindexₐ ℂ C (perm m n).symm

lemma shuffle (a b : M C m) (c d : M C n) :
    sh C m n (B (B a b) (B c d)) = B (B a c) (B b d) := by
  ext i j : 1
  change B (B a b) (B c d) (perm m n i) (perm m n j) = _
  obtain ⟨i,rfl⟩ := (four m n m n).surjective i
  obtain ⟨j,rfl⟩ := (four m n m n).surjective j
  simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases i with ((i|i)|(i|i)) <;> rcases j with ((j|j)|(j|j)) <;>
    simp [-Fin.natAdd_eq_addNat,four,Equiv.sumSumSumComm_apply]

lemma shuffleQ : sh C m n (B (q C m) (q C n)) = q C (m+n) := by
  unfold q
  rw [shuffle,Bone,Bzero]

lemma shuffleV {a : M C (m+m)} {b : M C (n+n)} {z : M C (m+n+(m+n))}
    (ha : Projection C a) (hb : Projection C b) (hz : Projection C z)
    (e : sh C m n (B a b) = z) : v hz = v ha + v hb := by
  rw [← vadd]
  symm
  apply Quot.sound
  apply (projTheory C).reindex (x:=⟨_,_,projB ha hb⟩) (y:=⟨_,_,hz⟩) (perm m n)
  exact fun i j => congrArg (fun w : M C (m+n+(m+n)) => w i j) e.symm
end Shuffle

lemma pushSh (f : I →⋆ₙₐ[ℂ] A) (z : AugMat I (m+m+(n+n))) :
    push f (sh (U I) m n z) = sh (U A) m n (push f z) := rfl

lemma pushB (f : I →⋆ₙₐ[ℂ] A) (a : AugMat I m) (b : AugMat I n) :
    push f (B a b) = B (push f a) (push f b) := ampB _ _ _

variable {y : AugMat D m}

def combine (hy : Rel y) (hx : Rel x) (l : Lift π y) (k : Lift π x) :
    Lift π (B y x) := by
  let w := sh (U A) m n (B l.w k.w)
  have e : push π w = B (B y x) (star (B y x)) := by
    unfold w
    rw [pushSh,pushB,l.image,k.image,shuffle,Bstar]
  refine ⟨w,⟨?_,?_⟩,e⟩
  · have a := rel_B l.rel k.rel
    unfold w
    exact ⟨by rw [← map_star,← map_mul,a.1.1,map_one],
      by rw [← map_star,← map_mul,a.1.2,map_one]⟩
  · change eps w = 1
    rw [← epsAmp π w]
    change eps (push π w) = 1
    rw [e]
    exact (rel_B (rel_B hy hx) (rel_star (rel_B hy hx))).2

lemma addValue (hy : Rel y) (hx : Rel x) :
    value h (rel_B hy hx) = value h hy + value h hx := by
  obtain ⟨l⟩ := liftExists h hy
  obtain ⟨k⟩ := liftExists h hx
  let r := combine hy hx l k
  have e : sh (U I) m n (B (projDown h hy l) (projDown h hx k)) =
      projDown h (rel_B hy hx) r := by
    apply inj h
    rw [pushSh,pushB,projImage,projImage,projImage]
    unfold pair
    rw [← Bmul,← Bmul,← Bstar,map_mul,map_mul,map_star,shuffleQ]
    rfl
  rw [formula h _ r,formula h hy l,formula h hx k,
    shuffleV (isProj h hy l) (isProj h hx k) _ e,
    shuffleV (pq (U I) m) (pq (U I) n) _ shuffleQ,map_add,map_add]
  abel

lemma oneValue : value h (rel_one (A:=D) (n:=n)) = 0 := by
  let l : Lift π (1 : AugMat D n) :=
    ⟨1,rel_one,by rw [star_one,Bone]; exact ampOne π⟩
  have e : projDown h rel_one l = q (U I) n := by
    apply inj h
    rw [projImage,pushQ]
    change 1 * q (U A) n * star (1 : AugMat A (n+n)) = _
    rw [one_mul,star_one,mul_one]
  rw [formula h _ l,vcongr _ (pq (U I) n) e,sub_self]

lemma padValue (hx : Rel x) (a : n ≤ m) :
    ∃ hy : Rel (identityPad (U D) a x), value h hx = value h hy := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  change ∃ hy : Rel ((uTheory D).pad a x), value h hx = value h hy
  rw [Theory.pad_add]
  refine ⟨rel_B hx rel_one,?_⟩
  exact ((addValue h hx (rel_one (n:=j))).trans
    ((congrArg (value h hx + ·) (oneValue h (n:=j))).trans (add_zero _))).symm

lemma stable (a b : Unitaries D) (e : StableUnitaryPath D a b) :
    value h a.2.property = value h b.2.property := by
  obtain ⟨N,r,s,p⟩ := e
  obtain ⟨ha,ea⟩ := padValue h a.2.property r
  obtain ⟨hb,eb⟩ := padValue h b.2.property s
  exact ea.trans ((homotopy h ha hb p).trans eb.symm)

lemma kernel (hx : Rel x) : value h hx ∈ (epsilonStar I).ker := by
  obtain ⟨l⟩ := liftExists h hx
  have e : eps (projDown h hx l) = eps (q (U I) n) := by
    rw [← epsAmp i (projDown h hx l),← epsAmp i (q (U I) n)]
    change eps (push i _) = eps (push i _)
    rw [projImage,pushQ]
    unfold pair
    have a : eps l.w = 1 := l.rel.2
    rw [eps_mul,eps_mul,eps_star,a,one_mul,star_one,mul_one]
  change epsilonStar I (value h hx) = 0
  rw [formula h hx l,map_sub,sub_eq_zero]
  refine (epsilonStar_of I ⟨_,_,isProj h hx l⟩).trans
    (Eq.trans ?_ (epsilonStar_of I ⟨_,_,pq (U I) n⟩).symm)
  exact congrArg (fun z : M ℂ (n+n) => ((CStarMatrix.ofMatrix.symm z).rank : ℤ)) e

def index (h : IsExtension i π) : K1 D →+ K0 I where
  toFun := Quot.lift (fun a : Unitaries D => (⟨value h a.2.property,kernel h a.2.property⟩ : K0 I))
    (fun a b e => Subtype.ext (stable h a b e))
  map_zero' := by
    rw [← ucZero (A:=D) (n:=0)]
    exact Subtype.ext (oneValue h)
  map_add' a b := by
    obtain ⟨⟨m,y,hy⟩,rfl⟩ := Quot.exists_rep a
    obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep b
    have e := (ucAdd hy hx).symm
    rw [show Quot.mk (StableUnitaryPath D) ⟨m,y,hy⟩ + Quot.mk (StableUnitaryPath D) ⟨n,x,hx⟩ = _ from e]
    exact Subtype.ext (addValue h hy hx)

lemma natural {I' A' D' : Type u} [NonUnitalCStarAlgebra I'] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra D'] {j : I' →⋆ₙₐ[ℂ] A'} {ρ : A' →⋆ₙₐ[ℂ] D'}
    (k : IsExtension j ρ) (a : I →⋆ₙₐ[ℂ] I') (b : A →⋆ₙₐ[ℂ] A') (c : D →⋆ₙₐ[ℂ] D')
    (s : b.comp i = j.comp a) (t : c.comp π = ρ.comp b) (z : K1 D) :
    kZero a (index h z) = index k (kOne c z) := by
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨l⟩ := liftExists h hx
  have e : push ρ (push b l.w) = B (push c x) (star (push c x)) := by
    rw [show push ρ (push b l.w) = push c (push π l.w) from
      (ampComp b ρ l.w).symm.trans (by rw [← t]; exact ampComp _ _ _)]
    rw [l.image,pushB,map_star]
  let r : Lift ρ (push c x) := ⟨push b l.w,ampU b l.rel,e⟩
  have d : push a (projDown h hx l) = projDown k (ampU c hx) r := by
    apply inj k
    rw [show push j (push a (projDown h hx l)) = push b (push i (projDown h hx l)) from
      (ampComp a j _).symm.trans (by rw [← s]; exact ampComp _ _ _)]
    rw [projImage,projImage]
    unfold pair
    rw [map_mul,map_mul,map_star,pushQ]
  apply Subtype.ext
  change gvMap (unitMap a) (value h hx) = value k (ampU c hx)
  rw [formula h hx l,formula k _ r,map_sub,gv_of,gv_of,
    vcongr _ (isProj k _ r) d,vcongr _ (pq (U I') n) (pushQ a)]

theorem boundary : Spec.boundary.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,@index,?_,?_⟩
  · intro A E _ _ f z m n x y hx hy e
    refine ⟨ampP (unitMap f) hx,ampP (unitMap f) hy,?_⟩
    change gvMap (unitMap f) z.val = of (v (ampP (unitMap f) hx)) - of (v (ampP (unitMap f) hy))
    change z.val = of (v hx) - of (v hy) at e
    rw [e,map_sub,gv_of,gv_of]
  · intro A E _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro I A D _ _ _ i π h n x hx
    constructor
    · obtain ⟨l⟩ := liftExists h hx
      exact ⟨l.w,l.rel,l.image⟩
    · intro w hw e
      let l : Lift π x := ⟨w,hw,e⟩
      rw [q_eq,q_eq]
      exact ⟨_,isProj h hx l,pq _ _,projImage h hx l, formula h hx l⟩
  · intro I A D I' A' D' _ _ _ _ _ _ i π j ρ h k a b c s t z
    exact natural h k a b c s t z

end IndexGeometry.AN10.IndexMap
