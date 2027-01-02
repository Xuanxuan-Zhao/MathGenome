import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Stability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CornerFlip
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CornerApproximation

noncomputable section
namespace IndexGeometry.AN10.D01.Stability
open StableData.Spec StableOperations ProjectionNormal FiniteCorners CornerFlip
open Groups Basics Algebra GrothendieckAddGroup
open CornerFlip.Spec (first flattening)
open InvertiblePicture (ic uc inc ieq icU via)
open scoped ComplexOrder CStarAlgebra
universe u
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
variable {A : Type u} [NonUnitalCStarAlgebra A] {n m k : ℕ}
local notation "K" => Compacts.Spec.B
local notation "T" => targetMap
local notation "S" => sourceMap
local notation "pair" => finProdFinEquiv

open Compacts in
def inclusion (A : Type u) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] K A where
  toFun := corner A
  map_zero' := Subtype.ext ((corner_eq A 0).trans (block_zero A 0 0))
  map_add' x y := Subtype.ext (by
    change (corner A (x+y)).val = (corner A x).val + (corner A y).val
    rw [corner_eq,corner_eq,corner_eq]
    exact block_add A 0 0 x y)
  map_smul' z x := Subtype.ext (by
    change (corner A (z • x)).val = z • (corner A x).val
    rw [corner_eq,corner_eq]
    exact block_smul A z 0 0 x)
  map_mul' x y := Subtype.ext (by
    change (corner A (x*y)).val = (corner A x).val * (corner A y).val
    rw [corner_eq,corner_eq,corner_eq,block_mul]; simp)
  map_star' x := Subtype.ext (by
    change (corner A (star x)).val = star (corner A x).val
    rw [corner_eq,corner_eq,block_star])

abbrev send (x : AugMat A n) := amp (unitMap (inclusion A)) x

lemma send_eq (x : AugMat A n) : send x = first A x := by
  apply CStarMatrix.ext
  intro i j
  change Unitization.starMap (inclusion A) (x i j) = _
  apply Unitization.ext
  · simp; rfl
  · simp
    change (0 : K A) + inclusion A (x i j).snd = _
    rw [zero_add]; rfl

lemma flat_exists {x : AugMat (K A) n} (h : CornerApproximation.Spec.InCorner A m x) :
    ∃ y : AugMat A (n*m), flattening A x y := by
  have hr : ∃ z, S A n m z = x := (src_range A n m x).mpr h
  obtain ⟨z,rfl⟩ := hr
  refine ⟨T A n m z,fun i j => ⟨CStarMatrix.ofMatrix.symm (z i j).snd,?_,?_⟩⟩
  · rw [src_snd]; rfl
  · intro a b
    rw [tgt_apply,src_fst]
    rfl

def condition (b : Bool) (P : M ℂ n) (x : AugMat A n) := Good b x ∧ eps x = P

/-- Compress a path relative to its endpoints, then flatten the common finite corner.
The two predicates share the same isometric inverse on the source range. -/
lemma finitePath {b : Bool} {P : M ℂ n} (hp : b = false → P = 1)
    {x y : AugMat A n} (p : PathIn (condition b P) (send x) (send y)) :
    ∃ k : ℕ, PathIn (Good b) (T A n (k+1) (narrow (k+1) x))
      (T A n (k+1) (narrow (k+1) y)) ∧
      (b = false → PathIn (RelativeInvertible A) (T A n (k+1) (narrow (k+1) x))
        (T A n (k+1) (narrow (k+1) y))) := by
  have ap : CornerApproximation.Spec.Approx A (n:=n) (condition b P) := by
    cases b
    · rw [hp rfl]; exact CornerApproximation.invertibles A n
    · exact CornerApproximation.projections A n P
  rw [send_eq,send_eq] at p
  obtain ⟨f,c,f0,f1,hf⟩ := p
  have mem (z : AugMat A n) : CornerApproximation.Spec.InCorner A 1 (first A z) :=
    fun i j => ⟨fun _ _ => (z i j).snd,rfl⟩
  obtain ⟨m,hm,H,ch,r,_,hr,he⟩ := ap.2 f c hf 1 1 (f0.symm ▸ mem x) (f1.symm ▸ mem y)
  cases m with
  | zero => omega
  | succ k =>
    have ran (t) : ∃ z, S A n (k+1) z = H (1,t) :=
      (src_range A n _ _).mpr (hr t)
    choose g hg using ran
    have si := source_inj A n (k+1)
    have ti := tgt_inj A n _ hm
    have cg : Continuous g := (respects_of_injective _ si).1.isEmbedding.continuous_iff.mpr (by
      rw [show S A n (k+1) ∘ g = _ from funext hg]
      exact ch.comp (continuous_const.prodMk continuous_id))
    have ct := (respects_of_injective _ ti).1.continuous.comp cg
    have e0 := si ((hg 0).trans (((he 1).1.trans f0).trans (narrow_src (m:=k+1) x).symm))
    have e1 := si ((hg 1).trans (((he 1).2.trans f1).trans (narrow_src (m:=k+1) y).symm))
    have h (t) : Good b (T A n (k+1) (g t)) := by
      rw [good_map _ ti,← good_map _ si,hg]
      exact (r 1 t).1
    refine ⟨k,⟨_,ct,congrArg (T A n (k+1)) e0,congrArg (T A n (k+1)) e1,h⟩,fun hb =>
      ⟨_,ct,congrArg (T A n (k+1)) e0,congrArg (T A n (k+1)) e1,fun t => ⟨?_,?_⟩⟩⟩
    · subst b; exact h t
    · apply tgt_one
      rw [← eps_src,hg]
      exact (r 1 t).2.trans (hp hb)

/-- At an endpoint in the first corner, the remaining coordinates carry only the scalar part. -/
lemma regroup (x : AugMat A n) (r s : Fin (n*(k+1))) :
    T A _ _ (narrow (k+1) x) r s = B x (extra k x) (order r) (order s) := by
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,d⟩,rfl⟩ := finProdFinEquiv.surjective s
  have e : T A _ _ (narrow (k+1) x) (pair (i,a)) (pair (j,d)) =
      (⟨if a = d then (x i j).fst else 0,
        if a = 0 ∧ d = 0 then (x i j).snd else 0⟩ : U A) :=
    Unitization.ext (tgt_fst A _ i j a d) (tgt_snd A _ i j a d)
  rw [e]
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp only [order_zero,order_succ,Bll,Blr,Brl,Brr,extra_entry,Fin.succ_inj,
      Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),false_and,true_and,ite_true,ite_false] <;> rfl

/-- The permutation contributes the same extra projection to both endpoints.
Cancel only after passing to the Grothendieck group. -/
lemma reflectP {x y : AugMat A n} (hx : Projection (U A) x) (hy : Projection (U A) y)
    (e : eps x = eps y) {P : M ℂ n}
    (p : PathIn (condition true P) (send x) (send y)) :
    of (v hx) = of (v hy) := by
  obtain ⟨k,h,_⟩ := finitePath (by simp) p
  have d := extra_proj (k:=k) hx
  have a := regroup (k:=k) y
  have ex : extra k y = extra k x := by unfold extra; rw [e]
  rw [ex] at a
  obtain ⟨l,el⟩ := perm_proj (projB hx d) order (regroup x)
  obtain ⟨r,er⟩ := perm_proj (projB hy d) order a
  have q := el.trans ((vPath l r h).trans er.symm)
  rw [vadd hx d,vadd hy d] at q
  have g := congrArg (of (M:=V (U A))) q
  rw [map_add,map_add] at g
  exact add_right_cancel g

/-- Commute amplification past the identity and zero blocks from scalar stabilization. -/
lemma reflectStableP {x y : AugMat A n} (hx : Projection (U A) x) (hy : Projection (U A) y)
    (e : eps x = eps y)
    (h : of (v (ampP (unitMap (inclusion A)) hx)) =
         of (v (ampP (unitMap (inclusion A)) hy))) :
    of (v hx) = of (v hy) := by
  have ee : eps (send x) = eps (send y) :=
    (epsAmp _ x).trans (e.trans (epsAmp _ y).symm)
  obtain ⟨k,N,d,p⟩ := (stableEquality projectionMonoid (K A) n (send x) (send y)
    (ampP _ hx) (ampP _ hy) ee).mp h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le d
  let w := fun z : AugMat A n => B (B z (1 : AugMat A k)) (0 : AugMat A l)
  have eq (z : AugMat A n) :
      zeroPad (U (K A)) d (blockSum (send z) (1 : AugMat (K A) k)) = send (w z) := by
    change (projTheory (U (K A))).pad d (B (send z) (1 : AugMat (K A) k)) = _
    rw [Theory.pad_add]
    unfold send w
    rw [ampB,ampB,ampOne,map_zero]
    rfl
  change PathIn (condition true (eps (zeroPad (U (K A)) d
    (blockSum (send x) (1 : AugMat (K A) k)))))
    (zeroPad (U (K A)) d (blockSum (send x) (1 : AugMat (K A) k)))
    (zeroPad (U (K A)) d (blockSum (send y) (1 : AugMat (K A) k))) at p
  rw [eq,eq] at p
  have ew : eps (w x) = eps (w y) := by unfold w; rw [eps_B,eps_B,eps_B,eps_B,e]
  have q := reflectP (x:=w x) (y:=w y) (projB (projB hx po) pz)
    (projB (projB hy po) pz) ew p
  unfold w at q
  rw [vadd (projB hx po) pz,vadd (projB hy po) pz,vadd hx po,vadd hy po] at q
  simp only [map_add] at q
  exact add_right_cancel (add_right_cancel q)

lemma injectiveZero : Function.Injective (kZero (inclusion A)) := by
  suffices a : ∀ z : K0 A, kZero (inclusion A) z = 0 → z = 0 by
    intro x y h
    exact sub_eq_zero.mp (a (x-y) (by rw [map_sub,h,sub_self]))
  intro z hz
  obtain ⟨n,x,hx,e⟩ := normalAux z
  have h : gvMap (unitMap (inclusion A)) z.val = 0 := congrArg Subtype.val hz
  rw [e,map_sub,gv_of,gv_of,sub_eq_zero] at h
  apply Subtype.ext
  change z.val = 0
  rw [e,sub_eq_zero]
  exact reflectStableP hx (liftP (epsP hx)) (epsLift (A:=A) _).symm h

lemma diffMem {x : AugMat A n} (hx : Projection (U A) x) :
    of (v hx) - of (v (liftP (A:=A) (epsP hx))) ∈ (epsilonStar A).ker := by
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
  refine (epsilonStar_of A ⟨_,_,hx⟩).trans (Eq.trans ?_
    (epsilonStar_of A ⟨_,_,liftP (A:=A) (epsP hx)⟩).symm)
  exact congrArg (fun z : M ℂ n => ((CStarMatrix.ofMatrix.symm z).rank : ℤ))
    (epsLift (A:=A) (eps x)).symm

lemma ontoZero : Function.Surjective (kZero (inclusion A)) := by
  intro z
  obtain ⟨n,x,hx,e⟩ := normalAux z
  obtain ⟨m,hm,y,hy,f,c,f0,f1,hf⟩ :=
    (CornerApproximation.projections A n (eps x)).1 x ⟨hx,rfl⟩
  have yp : Projection (U (K A)) y := f1 ▸ (hf 1).1
  have ey : eps y = eps x := f1 ▸ (hf 1).2
  obtain ⟨w,hw⟩ := flat_exists hy
  obtain ⟨wp,s,a,b,q⟩ := CornerFlip.projection projectionMonoid A n m hm y w hw yp
  refine ⟨⟨_,diffMem wp⟩,Subtype.ext ?_⟩
  change gvMap (unitMap (inclusion A))
    (of (v wp) - of (v (liftP (A:=A) (epsP wp)))) = z.val
  change of (v yp) - of (v s) = of (v a) - of (v b) at q
  rw [map_sub,gv_of,gv_of,e]
  refine Eq.trans (b:=of (v a) - of (v b)) ?_ ?_
  · exact congrArg₂ (· - ·) (congrArg of (vcongr _ _ (send_eq w)))
      (congrArg of (vcongr _ _ (send_eq (liftM A (eps w)))))
  · rw [← q]
    exact congrArg₂ (· - ·)
      (congrArg of (vPath hx yp ⟨f,c,f0,f1,fun t => (hf t).1⟩).symm)
      (congrArg of (vcongr s _ (congrArg (liftM (K A)) ey)))

abbrev laws (A : Type u) [NonUnitalCStarAlgebra A] := Classical.choice (unitaryGroup A)

lemma icPath {x y : AugMat A n} (hx : RelativeInvertible A x) (hy : RelativeInvertible A y)
    (p : PathIn (RelativeInvertible A) x y) : ic x hx = ic y hy := by
  refine (ieq (laws A) hx hy).mpr ⟨n,le_rfl,le_rfl,?_⟩
  change PathIn (RelativeInvertible A) ((uTheory A).pad le_rfl x) ((uTheory A).pad le_rfl y)
  rwa [Theory.pad_self,Theory.pad_self]

/-- Regrouping an invertible leaves only identity blocks outside the first copy. -/
lemma regroupI {x : AugMat A n} (hx : RelativeInvertible A x) (k : ℕ) :
    ∃ h : RelativeInvertible A (T A n (k+1) (narrow (k+1) x)),
      ic x hx = ic _ h := by
  have d := regroup (k:=k) x
  rw [extra_one (show eps x = 1 from hx.2)] at d
  have he : eps (narrow (k+1) x) = 1 := hx.2
  obtain ⟨h,e⟩ := perm_inv (InvertiblePicture.iB hx (inc (rel_one (n:=n*k))))
    (tgt_one he) order d
  exact ⟨h,(ieq (laws A) hx h).mpr (e ⟨fun _ => _,continuous_const,rfl,rfl,fun _ => h⟩
    (Nat.le_add_right n (n*k)) x (InvertiblePicture.padB _ _))⟩

lemma injectiveOne : Function.Injective (kOne (inclusion A)) := by
  intro a b h
  obtain ⟨⟨m,x,hx⟩,rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨n,y,hy⟩,rfl⟩ := Quot.exists_rep b
  obtain ⟨N,d,e,p⟩ := (InvertiblePicture.ueq (ampU (inclusion A) hx)
    (ampU (inclusion A) hy) (laws (K A))).mp h
  rw [← ampIdPad,← ampIdPad] at p
  obtain ⟨k,_,q⟩ := finitePath (b:=false) (P:=(1 : M ℂ N)) (A:=A)
    (x:=identityPad (U A) d x) (y:=identityPad (U A) e y)
    (fun _ => rfl) (InvertiblePicture.lowerP p)
  obtain ⟨u,hu⟩ := (laws A).pad ⟨m,x,hx⟩ d
  obtain ⟨v,hv⟩ := (laws A).pad ⟨n,y,hy⟩ e
  have eu : uc x hx = uc _ u := (InvertiblePicture.ueq hx u (laws A)).mpr hu
  have ev : uc y hy = uc _ v := (InvertiblePicture.ueq hy v (laws A)).mpr hv
  obtain ⟨r,er⟩ := regroupI (inc u) k
  obtain ⟨s,es⟩ := regroupI (inc v) k
  exact eu.trans (((icU u (inc u)).symm.trans er).trans
    ((icPath r s (q rfl)).trans (es.symm.trans ((icU v _).trans ev.symm))))

lemma sendI {x : AugMat A n} (h : RelativeInvertible A x) :
    RelativeInvertible (K A) (send x) :=
  ⟨h.1.map (onMat n (Unitization.starMap (inclusion A))), (epsAmp _ _).trans h.2⟩

lemma ontoOne : Function.Surjective (kOne (inclusion A)) := by
  intro z
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨m,hm,y,hy,f,c,f0,f1,hf⟩ :=
    (CornerApproximation.invertibles A n).1 x (inc hx)
  have yi : RelativeInvertible (K A) y := f1 ▸ hf 1
  obtain ⟨w,hw⟩ := flat_exists hy
  obtain ⟨wi,_,q⟩ := CornerFlip.invertible A n m hm y w hw yi
  rw [← send_eq] at q
  obtain ⟨g,cg,g0,g1,hg⟩ := InvertiblePicture.deform wi
  have h := via (laws (K A)) (sendI wi) (ampU (inclusion A) (InvertiblePicture.pr wi))
    ⟨fun t => send (g t), (map_continuous (amp (unitMap (inclusion A)))).comp cg,
      congrArg send g0,congrArg send g1,fun t => sendI (hg t)⟩
  refine ⟨ic w wi,h.symm.trans ?_⟩
  exact ((ieq (laws (K A)) yi (sendI wi)).mpr q).symm.trans
    ((icPath (inc hx) yi ⟨f,c,f0,f1,hf⟩).symm.trans (icU hx _))

theorem stability : Spec.stability.{u} := by
  refine ⟨projectionMonoid,scalarRank,unitaryGroup,?_⟩
  intro A _
  refine ⟨AddEquiv.ofBijective (kZero (inclusion A)) ⟨injectiveZero,ontoZero⟩,
    AddEquiv.ofBijective (kOne (inclusion A)) ⟨injectiveOne,ontoOne⟩,?_,?_⟩
  · intro z m n x y hx hy e
    rw [← send_eq,← send_eq]
    refine ⟨ampP _ hx,ampP _ hy,?_⟩
    change gvMap (unitMap (inclusion A)) z.val =
      of (v (ampP (unitMap (inclusion A)) hx)) - of (v (ampP (unitMap (inclusion A)) hy))
    change z.val = of (v hx) - of (v hy) at e
    rw [e,map_sub,gv_of,gv_of]
  · intro n x hx
    rw [← send_eq]
    exact ⟨ampU (inclusion A) hx,rfl⟩

end IndexGeometry.AN10.D01.Stability
