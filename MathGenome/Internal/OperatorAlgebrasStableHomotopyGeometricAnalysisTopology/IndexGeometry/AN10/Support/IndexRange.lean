import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.IndexRange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IndexMap
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.IndexRange
open StableData.Spec StableOperations ProjectionNormal D01 D01.Groups D01.Basics IndexMap
open Suspension.Spec Algebra GrothendieckAddGroup
open private bm bs from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Frame
universe u
set_option maxHeartbeats 2000000
variable {I A D : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] D}
  {C : Type u} [CStarAlgebra C] {n : ℕ}

def swap (p : M C n) := blocks p (1-p) (1-p) p

lemma swapStar {p : M C n} (hp : Projection C p) : star (swap p) = swap p := by
  unfold swap
  rw [bs,star_sub,star_one,hp.1]

lemma swapUnit {p : M C n} (hp : Projection C p) : swap p ∈ unitary _ := by
  have e : swap p * swap p = 1 := by
    unfold swap
    rw [bm,(complP hp).2,hp.2,mul_sub,sub_mul,hp.2,mul_one,one_mul,sub_self,
      add_zero,add_sub_cancel,sub_add_cancel]
    exact Bone
  exact ⟨by rw [swapStar hp,e],by rw [swapStar hp,e]⟩

lemma swapQ {p : M C n} (hp : Projection C p) :
    swap p * q C n * star (swap p) = B p (1-p) := by
  rw [swapStar hp]
  unfold swap q B blockSum
  rw [bm,bm]
  simp only [mul_zero,zero_mul,add_zero,mul_one,(complP hp).2,hp.2]
  rw [mul_sub,sub_mul,mul_one,one_mul,hp.2,sub_self]

lemma pushSwap (f : I →⋆ₙₐ[ℂ] A) (p : AugMat I n) :
    push f (swap p) = swap (push f p) := by
  have a : push f (1-p) = 1-push f p := by rw [map_sub,show push f (1 : AugMat I n) = 1 from ampOne f]
  conv_rhs => unfold swap; rw [← a]
  ext r s : 1
  obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective s
  change unitMap f (swap p _ _) = _
  cases r <;> cases s <;> simp [swap,blocks,-Fin.natAdd_eq_addNat]

/-- Exchange the complementary corners so the second copy cancels the unwanted quotient block. -/
def doubled (p w : M C n) :=
  swap p * B w (1 : M C n) * star (swap p) * B (1 : M C n) (star w)

lemma doubledRel {p w : AugMat A n} (hp : Projection (U A) p) (hw : Rel w) :
    Rel (doubled p w) :=
  rel_mul (rel_conj (rel_B hw rel_one) (swapUnit hp)) (rel_B rel_one (rel_star hw))

def scalarHom (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) :
    AugMat A n →⋆ₐ[ℂ] M ℂ n where
  toFun := eps
  map_one' := eps_one
  map_mul' := eps_mul
  map_zero' := eps_zero
  map_add' := by intros; ext i j : 1; rfl
  map_star' := eps_star
  commutes' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change eps (z • (1 : AugMat A n)) = _
    rw [← eps_one (A:=A) (n:=n)]
    ext i j : 1
    rfl

lemma doubledImage {p w : M C n} (hp : Projection C p) (hw : w ∈ unitary _)
    (e : w*p*star w = p) :
    doubled p w = B (w*p+(1-p)) (star (w*p+(1-p))) := by
  have c : p*w = w*p := by
    conv_lhs => rw [← e,mul_assoc,hw.1,mul_one]
  have d : (1-p)*w = w*(1-p) := by rw [sub_mul,mul_sub,one_mul,mul_one,c]
  have a : p*(1-p) = 0 := by rw [mul_sub,mul_one,hp.2,sub_self]
  have b : (1-p)*p = 0 := by rw [sub_mul,one_mul,hp.2,sub_self]
  have t : swap p * B w (1 : M C n) * star (swap p) =
      B (w*p+(1-p)) (w*(1-p)+p) := by
    rw [swapStar hp]
    unfold swap B blockSum
    rw [bm,bm]
    simp only [mul_zero,add_zero,zero_add,mul_one,c,d,mul_assoc,hp.2,(complP hp).2,a,b]
  unfold doubled
  rw [t,Bmul,mul_one,add_mul,← d,mul_assoc,hw.2,mul_one,star_add,star_mul,
    star_sub,hp.1,star_one,add_comm (1-p)]

lemma doubledQ {p w : M C n} (hp : Projection C p) :
    doubled p w * q C n * star (doubled p w) =
      swap p * B (w*p*star w) (1-p) * star (swap p) := by
  have a : B (1 : M C n) (star w) * q C n * star (B (1 : M C n) (star w)) = q C n := by
    unfold q
    rw [Bstar,Bmul,Bmul,one_mul,star_one,mul_one,mul_zero,zero_mul]
  have b : star (swap p) * q C n * star (star (swap p)) = B p (1-p) := by
    rw [swapStar hp,swapQ hp]
  have c : B w (1 : M C n) * B p (1-p) * star (B w (1 : M C n)) =
      B (w*p*star w) (1-p) := by rw [Bstar,Bmul,Bmul,one_mul,star_one,mul_one]
  have step (x y z : M C (n+n)) :
      x*y*z*star (x*y) = x*(y*z*star y)*star x := by simp only [star_mul,mul_assoc]
  unfold doubled
  rw [step,a,step,b,step,c]

lemma left {F : Type*} [CStarAlgebra F] {a b : M F n} (e : B a b = 1) : a = 1 := by
    rw [← Bone (m:=n) (n:=n)] at e
    ext r s : 1
    simpa using congrArg (fun z : M F (n+n) => z (r.castAdd n) (s.castAdd n)) e

lemma relLeft {x y : AugMat A n} (h : Rel (B x y)) : Rel x := by
  obtain ⟨⟨a,b⟩,d⟩ := h
  change eps (B x y) = 1 at d
  rw [eps_B] at d
  rw [Bstar,Bmul] at a b
  exact ⟨⟨left a,left b⟩,left d⟩

lemma sameImage (h : IsExtension i π) {x p : AugMat I n} (e : eps x = eps p) :
    push π (push i x) = push π (push i p) := by
  have z : π.comp i = 0 := by
    ext a
    change π (i a) = 0
    change i a ∈ {b | π b = 0}
    rw [← h.2.1]
    exact ⟨a,rfl⟩
  refine (ampComp i π x).symm.trans (Eq.trans ?_ (ampComp i π p))
  rw [z]
  ext r s : 1
  have t : (x r s).fst = (p r s).fst := congrArg (fun m : M ℂ n => m r s) e
  change Unitization.starMap (0 : I →⋆ₙₐ[ℂ] D) (x r s) = Unitization.starMap _ (p r s)
  simp [Unitization.starMap_apply,t]

lemma conjClass {p x w : M C n} (hp : Projection C p) (hx : Projection C x)
    (hw : w ∈ unitary _) (e : w*p*star w = x) : v hx = v hp := by
  symm
  apply veq
  apply eqOf hp hx (v:=w*p)
  · rw [star_mul,hp.1,← mul_assoc,mul_assoc p,hw.1,mul_one,hp.2]
  · rw [star_mul,hp.1,← mul_assoc,mul_assoc w p p,hp.2,e]

lemma indexZero (h : IsExtension i π) (a : K1 D) : kZero i (index h a) = 0 := by
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep a
  obtain ⟨l⟩ := liftExists h hx
  apply Subtype.ext
  change gvMap (unitMap i) (value h hx) = 0
  rw [formula h hx l,map_sub,gv_of,gv_of,sub_eq_zero]
  exact congrArg of (conjClass _ _ l.rel.1 (by
    change l.w * push i (q (U I) n) * star l.w = push i (projDown h hx l)
    rw [pushQ,projImage]; rfl))

lemma frameRange (h : IsExtension i π) {x p : AugMat I n}
    (hx : Projection (U I) x) (hp : Projection (U I) p) (e : eps x = eps p)
    {w : AugMat A n} (hw : Rel w) (t : w * push i p * star w = push i x) :
    ∃ a : K1 D, (index h a).val = of (v hx) - of (v hp) := by
  have r := doubledRel (ampP (unitMap i) hp) hw
  let y := push π w * push π (push i p) + (1 - push π (push i p))
  have c := congrArg (push π) t
  rw [map_mul,map_mul,map_star,sameImage h e] at c
  have d : push π (doubled (push i p) w) = B y (star y) := by
    unfold doubled
    have o : push π (1 : AugMat A n) = 1 := ampOne π
    rw [map_mul,map_mul,map_mul,map_star,pushSwap,pushB,pushB,map_star,o]
    exact doubledImage (ampP (unitMap π) (ampP (unitMap i) hp)) (ampU π hw).1 c
  have hy : Rel y := relLeft (d ▸ (show Rel (push π (doubled (push i p) w)) from ampU π r))
  let l : Lift π y := ⟨_,r,d⟩
  refine ⟨Quot.mk (StableUnitaryPath D) ⟨n,y,hy⟩,?_⟩
  change value h hy = _
  have j : swap p * B x (1-p) * star (swap p) = projDown h hy l := by
    apply inj h
    have o : push i (1 : AugMat I n) = 1 := ampOne i
    rw [map_mul,map_mul,map_star,pushSwap,pushB,map_sub,o,projImage]
    exact (show doubled (push i p) w * q (U A) n * star (doubled (push i p) w) = _ by
      rw [doubledQ (ampP (unitMap i) hp),t]).symm
  rw [formula h hy l,conjClass (projB hx (complP hp)) _ (swapUnit hp) j,
    vadd hx (complP hp)]
  change _ - of (v (projB (po (n:=n)) (pz (n:=n)))) = _
  rw [vadd po pz,vz,add_zero,← complement hp,map_add,map_add]
  abel

open scoped ComplexOrder
lemma stableRange (h : IsExtension i π) {x p : AugMat I n}
    (hx : Projection (U I) x) (hp : Projection (U I) p) (e : eps x = eps p)
    (a : v (ampP (unitMap i) hp) = v (ampP (unitMap i) hx)) :
    ∃ b : K1 D, (index h b).val = of (v hx) - of (v hp) := by
  obtain ⟨N,hN,_,f⟩ := stableOfEq (ampP (unitMap i) hp) (ampP (unitMap i) hx) a
  change n ≤ N at hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
  change PathIn (Projection (U A))
    ((projTheory (U A)).pad (Nat.le_add_right n k) (push i p))
    ((projTheory (U A)).pad (Nat.le_add_right n k) (push i x)) at f
  rw [Theory.pad_add,Theory.pad_add] at f
  change PathIn (Projection (U A)) (B (push i p) (0 : AugMat A k))
    (B (push i x) (0 : AugMat A k)) at f
  have pad (z : AugMat I n) : push i (B z (0 : AugMat I k)) = B (push i z) (0 : AugMat A k) := by
    rw [pushB,map_zero]
  rw [← pad,← pad] at f
  have ep : eps (B x (0 : AugMat I k)) = eps (B p (0 : AugMat I k)) := by
    rw [eps_B,eps_B,e]
  obtain ⟨g,cg,g0,g1,hg⟩ := fixedPath
    ((epsAmp i _).trans (ep.symm.trans (epsAmp i _).symm)) f
  obtain ⟨w,_,_,hw,s⟩ := FramePath.single.{u,0} _ g cg (fun t =>
    ⟨(hg t).1.2,(hg t).1.1⟩)
  have hs := s (M ℂ (n+k)) (scalarHom A (n+k))
    (fun t => (hg t).2.trans (hg 0).2.symm) 1
  have r : Rel (w 1) := ⟨(hw 1).1,hs⟩
  have t := (hw 1).2
  rw [g0,g1] at t
  obtain ⟨b,hb⟩ := frameRange h (projB hx pz) (projB hp pz) ep r t
  rw [vadd hx pz,vadd hp pz,vz,add_zero,add_zero] at hb
  exact ⟨b,hb⟩

theorem exactIndex (h : IsExtension i π) (z : K0 I) :
    kZero i z = 0 ↔ ∃ a : K1 D, index h a = z := by
  constructor
  · intro hz
    obtain ⟨n,x,hx,e⟩ := normalAux z
    let p := liftM I (eps x)
    have hp : Projection (U I) p := liftP (epsP hx)
    have b : gvMap (unitMap i) z.val = 0 := congrArg Subtype.val hz
    rw [e,map_sub,gv_of,gv_of,sub_eq_zero] at b
    obtain ⟨k,t⟩ := stabilize (ampP (unitMap i) hp) (ampP (unitMap i) hx) b.symm
    have a (y : AugMat I n) (hy : Projection (U I) y) :
        v (ampP (unitMap i) (projB hy (po (n:=k)))) =
        v (projB (ampP (unitMap i) hy) (po (n:=k))) :=
      vcongr _ _ (by rw [ampB,ampOne])
    have d : eps (B x (1 : AugMat I k)) = eps (B p (1 : AugMat I k)) := by
      rw [eps_B,eps_B,show eps p = eps x from epsLift _]
    obtain ⟨u,hu⟩ := stableRange h (projB hx po) (projB hp po) d
      ((a p hp).trans (t.trans (a x hx).symm))
    refine ⟨u,Subtype.ext ?_⟩
    rw [hu,e,vadd hx po,vadd hp po,map_add,map_add,add_sub_add_right_eq_sub]
  · rintro ⟨a,rfl⟩
    exact indexZero h a

theorem exactAtIdeal : Spec.exactAtIdeal.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,@kZero,@kOne,?_,?_,@index,?_,@exactIndex⟩
  · intro I A _ _ i z m n x y hx hy he
    refine ⟨ampP (unitMap i) hx,ampP (unitMap i) hy,?_⟩
    change gvMap (unitMap i) z.val = _
    exact (congrArg (gvMap (unitMap i)) he).trans
      ((map_sub _ _ _).trans (congrArg₂ (· - ·) (gv_of _ hx) (gv_of _ hy)))
  · intro A D _ _ π n w hw
    exact ⟨ampU π hw,rfl⟩
  · intro I A D _ _ _ i π h n x hx
    obtain ⟨l⟩ := liftExists h hx
    refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
    intro w hw e
    let k : IndexMap.Lift π x := ⟨w,hw,e⟩
    rw [q_eq,q_eq]
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,formula h hx k⟩

end IndexGeometry.AN10.IndexRange
