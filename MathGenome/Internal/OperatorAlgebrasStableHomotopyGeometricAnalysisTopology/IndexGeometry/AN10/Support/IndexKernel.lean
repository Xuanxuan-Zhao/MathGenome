import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IndexKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IndexMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Frame

noncomputable section
namespace IndexGeometry.AN10.IndexKernel
open StableData.Spec StableOperations ProjectionNormal D01 D01.Groups D01.Basics
open Suspension.Spec Algebra GrothendieckAddGroup IndexMap
open InvertiblePicture (uc)
universe u
set_option maxHeartbeats 1800000
variable {C : Type u} [CStarAlgebra C] {m n : ℕ}

lemma leftBlock {a c : M C m} {b d : M C n} (e : B a b = B c d) : a = c := by
  ext i j : 1
  rw [← Bll a b i j,e,Bll]

lemma supported {z p : C} (hp : star p = p) (e : star z * z * p = star z * z) :
    z * p = z := by
  apply sub_eq_zero.mp
  apply star_mul_self_eq_zero.mp
  rw [star_sub,star_mul,hp,sub_mul,mul_assoc p,mul_sub,← mul_assoc (star z),e,sub_self,mul_zero,sub_self]

/-- A partial isometry with both supports in the first corner vanishes off that corner. -/
lemma compress {z : M C (m+n)} {a b : M C m}
    (s : star z * z = B a (0 : M C n)) (t : z * star z = B b (0 : M C n)) :
    ∃ y : M C m, z = B y (0 : M C n) := by
  letI := CStarAlgebra.spectralOrder C
  letI := CStarAlgebra.spectralOrderedRing C
  let P := B (1 : M C m) (0 : M C n)
  have hp : star P = P := by unfold P; rw [Bstar,star_one,star_zero]
  have r : z * P = z := supported (z:=z) (p:=P) hp (by unfold P; rw [s,Bmul,mul_one,zero_mul])
  have l : P * z = z := by
    have h : star z * P = star z :=
      supported (z:=star z) (p:=P) hp (by unfold P; rw [star_star,t,Bmul,mul_one,zero_mul])
    simpa only [star_mul,hp,star_star] using congrArg star h
  refine ⟨CStarMatrix.ofMatrix (fun i j => z (i.castAdd n) (j.castAdd n)),?_⟩
  have col (i : Fin (m+n)) (j : Fin n) : z i (j.natAdd m) = 0 := by
    rw [← r,CStarMatrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
    cases k <;> simp [P,-Fin.natAdd_eq_addNat]
  have row (i : Fin n) (j : Fin (m+n)) : z (i.natAdd m) j = 0 := by
    rw [← l,CStarMatrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
    cases k <;> simp [P,-Fin.natAdd_eq_addNat]
  ext i j : 1
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [col,row,-Fin.natAdd_eq_addNat] <;> rfl

lemma unpad {a b : M C n} (ha : Projection C a) (hb : Projection C b)
    (e : v ha = v hb) : Equivalent C a b := by
  have E : StableEquivalent C ⟨n,a,ha⟩ ⟨n,b,hb⟩ :=
    Quotient.exact (s:=⟨StableEquivalent C,(projTheory C).equiv⟩) e
  obtain ⟨N,h,g,f⟩ := E
  change n ≤ N at h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change Equivalent C ((projTheory C).pad h a) ((projTheory C).pad h b) at f
  rw [Theory.pad_add,Theory.pad_add] at f
  obtain ⟨z,_,s,t⟩ := f
  obtain ⟨y,rfl⟩ := compress (n:=k) s t
  rw [Bstar,Bmul] at s t
  exact eqOf ha hb (v:=y) (leftBlock s) (leftBlock t)

variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D}
  {x : AugMat D n}

lemma trivialImage {w : AugMat A n} (hw : Rel w) :
    push (0 : A →⋆ₙₐ[ℂ] D) w = 1 := by
  have e : eps w = 1 := hw.2
  rw [← liftOne (A:=D) (n:=n),← e]
  ext a b : 1
  change Unitization.starMap (0 : A →⋆ₙₐ[ℂ] D) (w a b) =
    algebraMap ℂ (U D) (w a b).fst
  simp [Unitization.starMap_apply]

/-- Remove the scalar unitary using the forced unitization of the zero map. -/
lemma normalize {y : AugMat A n} (hy : y ∈ unitary _) (hx : Rel x)
    (e : push π y = push (0 : A →⋆ₙₐ[ℂ] D) y * x) :
    ∃ w : AugMat A n, Rel w ∧ push π w = x := by
  let f : A →⋆ₙₐ[ℂ] A := 0
  have u : push f y ∈ unitary _ :=
    ⟨by rw [← map_star,← map_mul,hy.1]; exact ampOne f,
     by rw [← map_star,← map_mul,hy.2]; exact ampOne f⟩
  let w := star (push f y) * y
  have t : push π (push f y) = push (0 : A →⋆ₙₐ[ℂ] D) y := by
    have a : π.comp f = 0 := by ext; simp [f]
    exact (ampComp f π y).symm.trans (by rw [a])
  have a : push π w = x := by
    unfold w
    rw [map_mul,map_star,e,← t,← mul_assoc,← map_star,← map_mul,u.1,
      show push (n:=n) π 1 = 1 from ampOne π,one_mul]
  refine ⟨w,⟨mul_mem (Unitary.star_mem u) hy,?_⟩,a⟩
  change eps w = 1
  rw [← epsAmp π w]
  change eps (push π w) = _
  rw [a]
  exact hx.2

/-- A partial isometry from the descended projection to Q suffices: composing
with the doubled lift gives a unitary in the Q corner. -/
lemma extract (h : IsExtension i π) (hx : Rel x) (l : Lift π x)
    (e : v (isProj h hx l) = v (pq (U I) n)) :
    ∃ w : AugMat A n, Rel w ∧ push π w = x := by
  obtain ⟨a,_,s,t⟩ := unpad (isProj h hx l) (pq _ _) e
  let z := push i a * l.w
  have S : star z * z = q (U A) n := by
    unfold z
    rw [star_mul,mul_assoc,← mul_assoc (star (push i a)),← map_star,← map_mul,s,projImage]
    unfold pair
    simp only [← mul_assoc,l.rel.1.1,one_mul]
    rw [mul_assoc,l.rel.1.1,mul_one]
  have T : z * star z = q (U A) n := by
    unfold z
    rw [star_mul,mul_assoc,← mul_assoc l.w,l.rel.1.2,one_mul,← map_star,← map_mul,t,pushQ]
  obtain ⟨y,ey⟩ := compress (m:=n) (n:=n) S T
  rw [ey,Bstar,Bmul] at S T
  have hy : y ∈ unitary _ := ⟨leftBlock S,leftBlock T⟩
  apply normalize hy hx
  let f : A →⋆ₙₐ[ℂ] D := 0
  have c : π.comp i = f.comp i := by
    ext b
    have d : i b ∈ Set.range i := ⟨b,rfl⟩
    rw [h.2.1] at d
    exact d
  have d : push π (push i a) = push f (push i a) :=
    (ampComp i π a).symm.trans (by rw [c]; exact ampComp i f a)
  have g : push π z = push f z * B x (star x) := by
    unfold z f at *
    rw [map_mul,map_mul,l.image,trivialImage l.rel,mul_one,d]
  rw [ey,pushB,pushB,Bmul] at g
  exact leftBlock g

variable (h : IsExtension i π)

/-- Balance the common identity correction with zeros, then shuffle the blocks. -/
lemma stabilizedLift (hx : Rel x) (e : index h (uc x hx) = 0) :
    ∃ (k : ℕ) (y : AugMat A (n+k)), Rel y ∧ push π y = B x (1 : AugMat D k) := by
  obtain ⟨l⟩ := liftExists h hx
  have a : value h hx = 0 := congrArg Subtype.val e
  rw [formula h hx l,sub_eq_zero] at a
  obtain ⟨k,b⟩ := stabilize (isProj h hx l) (pq _ _) a
  rw [vadd (isProj h hx l) (po (n:=k)),vadd (pq (U I) n) (po (n:=k))] at b
  let j : Lift π (1 : AugMat D k) :=
    ⟨1,rel_one,by rw [star_one,Bone]; exact ampOne π⟩
  let r := combine hx rel_one l j
  have d : sh (U I) n k (B (projDown h hx l) (q (U I) k)) =
      projDown h (rel_B hx rel_one) r := by
    apply inj h
    rw [pushSh,pushB,projImage,pushQ,projImage]
    have t : q (U A) k = pair j j := by
      change _ = 1 * q (U A) k * star (1 : AugMat A (k+k))
      rw [one_mul,star_one,mul_one]
    rw [t]
    unfold pair
    rw [← Bmul,← Bmul,← Bstar,map_mul,map_mul,map_star,shuffleQ]
    rfl
  refine ⟨k,extract h (rel_B hx rel_one) r ?_⟩
  rw [shuffleV (isProj h hx l) (pq (U I) k) _ d,
    shuffleV (pq (U I) n) (pq (U I) k) _ shuffleQ]
  have eq : v (pq (U I) k) = v (po (C:=U I) (n:=k)) := by
    exact (vadd (po (C:=U I) (n:=k)) (pz (n:=k))).trans (by rw [vz,add_zero])
  rw [eq,b]

lemma imageZero (a : K1 A) : index h (kOne π a) = 0 := by
  obtain ⟨⟨n,y,hy⟩,rfl⟩ := Quot.exists_rep a
  let l : Lift π (push π y) :=
    ⟨B y (star y),rel_B hy (rel_star hy),by rw [pushB,map_star]⟩
  have t : projDown h (ampU π hy) l = q (U I) n := by
    apply inj h
    rw [projImage,pushQ]
    change B y (star y) * q (U A) n * star (B y (star y)) = _
    unfold q
    rw [Bstar,Bmul,Bmul,mul_one,mul_zero,zero_mul,hy.1.2]
  apply Subtype.ext
  change value h (ampU π hy) = 0
  rw [formula h _ l,vcongr _ (pq (U I) n) t,sub_self]

lemma inImage (hx : Rel x) (k : ℕ) (y : AugMat A (n+k)) (hy : Rel y)
    (e : push π y = B x (1 : AugMat D k)) : ∃ a, kOne π a = uc x hx := by
  refine ⟨uc y hy,(ucCongr (ampU π hy) (rel_B hx rel_one) e).trans ?_⟩
  rw [ucAdd hx (rel_one (n:=k)),ucZero,add_zero]

lemma kernelIff (z : K1 D) : index h z = 0 ↔ ∃ a, kOne π a = z := by
  constructor
  · obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
    intro e
    obtain ⟨k,y,hy,t⟩ := stabilizedLift h hx e
    exact inImage hx k y hy t
  · rintro ⟨a,rfl⟩
    exact imageZero h a

theorem exactness : Spec.exactness.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kOne,?_,@index,?_,?_⟩
  · intro A D _ _ f n x hx
    exact ⟨ampU f hx,rfl⟩
  · intro I A D _ _ _ i π h n x hx
    constructor
    · obtain ⟨l⟩ := liftExists h hx
      exact ⟨l.w,l.rel,l.image⟩
    · intro w hw e
      let l : Lift π x := ⟨w,hw,e⟩
      rw [q_eq,q_eq]
      exact ⟨_,isProj h hx l,pq _ _,projImage h hx l,formula h hx l⟩
  · intro I A D _ _ _ i π h
    refine ⟨kernelIff h,?_⟩
    intro n x hx
    refine ⟨stabilizedLift h hx,?_⟩
    rintro ⟨k,y,hy,t⟩
    exact (kernelIff h _).mpr (inImage hx k y hy t)

end IndexGeometry.AN10.IndexKernel
