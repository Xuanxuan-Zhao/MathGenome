import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottInjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.BottMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MonomialRank
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Linearize
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.BottInjective
open StableData.Spec StableOperations ProjectionNormal D01.Groups D01.Basics
open Algebra GrothendieckAddGroup D01.LinearLoop Riesz
open scoped Matrix.Norms.L2Operator CStarAlgebra
universe u
set_option maxHeartbeats 1200000
variable {C : Type u} [CStarAlgebra C] {n r N d m : ℕ}
abbrev S (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
variable (e : Fin r × Fin n ≃ Fin N)

def ins (p : M C n) : S r →L[ℂ] M C N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => CStarMatrix.ofMatrix (Matrix.of fun i j =>
      x (e.symm i).1 (e.symm j).1 • p (e.symm i).2 (e.symm j).2)
    map_add' := by intros; apply CStarMatrix.ext; intros; simp [add_smul]
    map_smul' := by intros; apply CStarMatrix.ext; intros; simp [smul_smul] }

lemma entry (p : M C n) (x : S r) (a b : Fin r) (i j : Fin n) :
    ins e p x (e (a,i)) (e (b,j)) = x a b • p i j := by
  change x (e.symm _).1 (e.symm _).1 • p (e.symm _).2 (e.symm _).2 = _
  simp

lemma prod (p q : M C n) (x y : S r) :
    ins e p x * ins e q y = ins e (p*q) (x*y) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  rw [CStarMatrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, entry,
    Matrix.mul_apply, CStarMatrix.mul_apply, Finset.sum_smul]
  simp only [entry, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [mul_comm (y _ _) (x _ _)]

lemma adj (p : M C n) (x : S r) :
    star (ins e p x) = ins e (star p) (star x) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  rw [CStarMatrix.star_apply,entry,entry,CStarMatrix.star_apply,star_smul]
  rfl

lemma iz (x : S r) : ins e (0 : M C n) x = 0 := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  simp [entry]

lemma iu (p : M C n) : ins e p 1 + ins e (1-p) 1 = 1 := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  by_cases h : a = b <;> simp [entry, CStarMatrix.one_apply,h]

variable {p : M C n}
lemma ip (hp : Projection C p) {x : S r} (hx : Projection ℂ (CStarMatrix.ofMatrix x)) :
    Projection C (ins e p x) := by
  have h : star x = x := hx.1
  have k : x * x = x := hx.2
  exact ⟨by rw [adj,hp.1,h], by rw [prod,hp.2,k]⟩

lemma ieq (hp : Projection C p) {x y : S r}
    (hx : Projection ℂ (CStarMatrix.ofMatrix x)) (hy : Projection ℂ (CStarMatrix.ofMatrix y))
    (h : x.rank = y.rank) : v (ip e hp hx) = v (ip e hp hy) := by
  obtain ⟨w,_,a,b⟩ := scalarEq hx hy h
  have a' : star (raw w) * raw w = x := a
  have b' : raw w * star (raw w) = y := b
  apply veq
  apply eqOf (v:=ins e p (raw w)) (ip e hp hx) (ip e hp hy) <;>
    rw [adj,prod,hp.1,hp.2] <;> simp only [a',b']


def diag (s : Finset (Fin r)) : S r := Matrix.diagonal fun i => if i ∈ s then 1 else 0

lemma dp (s : Finset (Fin r)) : Projection ℂ (CStarMatrix.ofMatrix (diag s)) := by
  change star (diag s) = diag s ∧ diag s * diag s = diag s
  constructor
  · ext i j
    by_cases h : i = j <;> simp [diag,Matrix.star_apply, Matrix.diagonal,h,Ne.symm]
  · unfold diag
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

lemma dr (s : Finset (Fin r)) : (diag s).rank = s.card := by
  classical
  rw [diag,Matrix.rank_diagonal]
  simp

lemma dclass (hp : Projection C p) (a : Fin r) (s : Finset (Fin r)) :
    v (ip e hp (dp s)) = s.card • v (ip e hp (dp {a})) := by
  induction s using Finset.induction_on with
  | empty =>
    have z : diag (∅ : Finset (Fin r)) = 0 := by simp [diag]
    rw [Finset.card_empty,zero_smul,← vz (C:=C) (n:=N)]
    apply vcongr
    rw [z,map_zero]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, add_smul,one_smul,← ih,
      ieq e hp (dp {a}) (dp {i}) (by simp [dr])]
    apply orthogonalSum
    · rw [← map_add]
      congr 1
      unfold diag
      rw [Matrix.diagonal_add]
      congr 1
      funext j
      by_cases h : j = i <;> simp [h,hi]
    · rw [prod,hp.2]
      have h : diag s * diag {i} = 0 := by
        unfold diag
        rw [Matrix.diagonal_mul_diagonal]
        ext j k
        by_cases h : j = i <;> simp [Matrix.diagonal,h,hi]
      rw [h,map_zero]

lemma iclass (hp : Projection C p) (a : Fin r) {x : S r}
    (hx : Projection ℂ (CStarMatrix.ofMatrix x)) :
    v (ip e hp hx) = x.rank • v (ip e hp (dp {a})) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (by simpa using Matrix.rank_le_card_width x :
      x.rank ≤ (Finset.univ : Finset (Fin r)).card)
  rw [ieq e hp hx (dp s) (by rw [dr,hs]),dclass e hp a s,hs]

def pair (p : M C n) (x y : S r) := ins e p x + ins e (1-p) y

lemma cp (hp : Projection C p) : Projection C (1-p) :=
  ⟨by rw [star_sub,star_one,hp.1],by rw [sub_mul,one_mul,mul_sub,mul_one,hp.2,sub_self,sub_zero]⟩

lemma pmul (hp : Projection C p) (x y a b : S r) :
    pair e p x y * pair e p a b = pair e p (x*a) (y*b) := by
  have pq : p * (1-p) = 0 := by rw [mul_sub,mul_one,hp.2,sub_self]
  have qp : (1-p) * p = 0 := by rw [sub_mul,one_mul,hp.2,sub_self]
  simp only [pair,add_mul,mul_add,prod,hp.2,pq,qp,(cp hp).2,iz,zero_add,add_zero]

lemma pinv (hp : Projection C p) {x y : S r} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (pair e p x y) = pair e p (Ring.inverse x) (Ring.inverse y) := by
  refine (show ∀ a b : M C N, a*b = 1 → b*a = 1 → Ring.inverse a = b from ?_) _ _ ?_ ?_
  · intro a b h k
    have u : IsUnit a := isUnit_iff_exists.mpr ⟨b,h,k⟩
    exact (u.mul_right_inj).mp ((Ring.mul_inverse_cancel _ u).trans h.symm)
  · rw [pmul e hp,Ring.mul_inverse_cancel _ hx,Ring.mul_inverse_cancel _ hy]; exact iu e p
  · rw [pmul e hp,Ring.inverse_mul_cancel _ hx,Ring.inverse_mul_cancel _ hy]; exact iu e p


open private hUnit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.LinearLoop
open scoped ComplexOrder
variable [PartialOrder C] [StarOrderedRing C]

lemma ppair (hp : Projection C p) {x y : S r} (hx : admissible x) (hy : admissible y)
    (hb : admissible (pair e p x y)) :
    projection (pair e p x y) = pair e p (projection x) (projection y) := by
  have gx := (gap_iff x).mp hx
  have gy := (gap_iff y).mp hy
  have gb := (gap_iff _).mp hb
  have pq : p * (1-p) = 0 := by rw [mul_sub,mul_one,hp.2,sub_self]
  have qp : (1-p) * p = 0 := by rw [sub_mul,one_mul,hp.2,sub_self]
  have ax := Riesz.blocks _ _ x _ (ins e p) gx gb (by
    intro a
    simp only [pair, add_mul, prod, hp.2, qp, iz, add_zero])
  have ay := Riesz.blocks _ _ y _ (ins e (1-p)) gy gb (by
    intro a
    simp only [pair, add_mul, prod, pq, (cp hp).2, iz, zero_add])
  have cutEq : cut (pair e p x y) = pair e p (cut x) (cut y) := by
    unfold pair at *
    rw [ax,ay,← mul_add,iu,mul_one]
  have h (a b : S r) : pair e p a b + star (pair e p a b) - 1 =
      pair e p (a + star a - 1) (b + star b - 1) := by
    simp only [pair,star_add,adj,hp.1,(cp hp).1,map_sub,map_add]
    nth_rw 1 [← iu e p]
    abel
  unfold projection
  rw [cutEq,h,pinv e hp (hUnit (splitting _ x gx).1) (hUnit (splitting _ y gy).1),pmul e hp]

lemma projP {b : M C N} (hb : admissible b) : Projection C (projection b) :=
  ⟨((linearLoop _).2 b hb).2.2.1, ((linearLoop _).2 b hb).2.1⟩

lemma scalarP {b : S r} (hb : admissible b) : Projection ℂ (CStarMatrix.ofMatrix (projection b)) :=
  ⟨((linearLoop _).2 b hb).2.2.1, ((linearLoop _).2 b hb).2.1⟩

lemma pairClass (hp : Projection C p) {x y : S r} (hx : admissible x) (hy : admissible y)
    (hb : admissible (pair e p x y)) (a : Fin r) :
    v (projP hb) = (projection x).rank • v (ip e hp (dp {a})) +
      (projection y).rank • v (ip e (cp hp) (dp {a})) := by
  rw [← iclass e hp a (scalarP hx), ← iclass e (cp hp) a (scalarP hy)]
  apply orthogonalSum
  · exact (ppair e hp hx hy hb).symm
  · rw [prod,mul_sub,mul_one,hp.2,sub_self,iz]


open Specs.IndexGeometry.AN10.CompanionLoop
open MonomialRank

def ix (d n : ℕ) := (splitIndex d n).trans finSumFinEquiv
def sx (d : ℕ) : Fin (d+1) ≃ Fin (1+d*1) :=
  (Equiv.prodUnique (Fin (d+1)) (Fin 1)).symm.trans (ix d 1)
def ex (d n : ℕ) := ((sx d).symm.prodCongr (Equiv.refl (Fin n))).trans (ix d n)

lemma exi (i : Fin (d+1)) (j : Fin n) :
    ex d n (sx d i,j) = ix d n (i,j) := by simp [ex]

lemma flat (a : ℕ → Matrix (Fin n) (Fin n) C) (z : ℂ) (i j : Fin (d+1)) (k l : Fin n) :
    companion d a z (ix d n (i,k)) (ix d n (j,l)) =
      Specs.IndexGeometry.AN10.CompanionLoop.blocks d a z i j k l := by
  let X := Specs.IndexGeometry.AN10.CompanionLoop.blocks d a z
  let f := ix d n
  change X (f.symm (f (i,k))).1 (f.symm (f (j,l))).1
    (f.symm (f (i,k))).2 (f.symm (f (j,l))).2 = _
  simp [X]

lemma first (p : M C n) :
    ins (ex d n) p (diag {sx d 0}) = B p (0 : M C (d*n)) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := (ix d n).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (ix d n).surjective j
  rw [← exi,← exi b, entry,exi,exi]
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [ix,splitIndex,diag,Matrix.diagonal,Ne.symm (Fin.succ_ne_zero _)]

abbrev R (C : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) C
def endCoeff (m : ℕ) (p : M C n) (j : ℕ) : R C n :=
  (if j = m+1 then CStarMatrix.ofMatrix.symm p else 0) +
  (if j = m then CStarMatrix.ofMatrix.symm (1-p) else 0)

lemma pencilPair (m d : ℕ) (p : M C n) (z : ℂ) :
    CStarMatrix.ofMatrix (companion d (endCoeff m p) z) =
      pair (ex d n) p (pencil d (m+1) z) (pencil d m z) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨⟨a,i⟩,rfl⟩ := (ix d n).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (ix d n).surjective j
  rw [CStarMatrix.ofMatrix_apply,flat,pair,CStarMatrix.add_apply,← exi a,← exi b,entry,entry]
  have s (a : Fin (d+1)) : sx d a = ix d 1 (a,0) := rfl
  rw [s,s,pencil,pencil,flat,flat]
  cases a using Fin.cases with
  | zero =>
    by_cases h : b.val = m+1 <;> by_cases g : b.val = m <;> simp [Specs.IndexGeometry.AN10.CompanionLoop.blocks,endCoeff,coeff,h,g]
  | succ k =>
    have h (l : Fin (d+1)) :
        (1 : Blocks C n d) l b i j =
          (1 : Blocks ℂ 1 d) l b 0 0 • p i j + (1 : Blocks ℂ 1 d) l b 0 0 • (1-p) i j := by
      by_cases u : l = b <;> simp [Matrix.one_apply,CStarMatrix.one_apply,u]
    simp only [Specs.IndexGeometry.AN10.CompanionLoop.blocks, Matrix.of_apply,
      Fin.cases_succ, Matrix.sub_apply,Matrix.smul_apply,h,sub_smul,smul_smul,smul_add]
    abel


def slp (d : ℕ) (a : ℕ → R C n) : M C (n+d*n) :=
  (CStarMatrix.ofMatrix (companion d a 1) - CStarMatrix.ofMatrix (companion d a 0)) *
    Ring.inverse (CStarMatrix.ofMatrix (companion d a 1))

lemma sPair (hp : Projection C p) (hm : m+1 ≤ d) :
    slp d (endCoeff m p) = pair (ex d n) p (slope d (m+1)) (slope d m) := by
  have u {k : ℕ} (h : k ≤ d) : IsUnit (pencil d k 1) := by
    rw [Matrix.isUnit_iff_isUnit_det,detPencil h,one_pow]
    exact isUnit_one
  have sub (x y a b : S (1+d*1)) : pair (ex d n) p x y - pair (ex d n) p a b =
      pair (ex d n) p (x-a) (y-b) := by simp only [pair,map_sub]; abel
  rw [slp,pencilPair,pencilPair,sub,pinv _ hp (u hm) (u (by omega)),pmul _ hp]
  rfl

lemma singleClass (hp : Projection C p) :
    v (ip (ex d n) hp (dp {sx d 0})) = v hp := by
  trans v (projB hp (pz (n:=d*n)))
  · exact vcongr _ _ (first p)
  · exact (vadd hp (pz (n:=d*n))).trans (by rw [vz,add_zero])

lemma endpointClass (hp : Projection C p) (hm : m+1 ≤ d)
    (hb : admissible (slp d (endCoeff m p))) :
    v (projP hb) = m • v (po (C:=C) (n:=n)) + v hp := by
  have k {k : ℕ} (h : k ≤ d) :
      admissible (slope d k) ∧ (projection (slope d k)).rank = k :=
    ⟨(monomialRank d k h).2.2.1,(monomialRank d k h).2.2.2.2.2.2⟩
  have a := k hm
  have b := k (show m ≤ d by omega)
  have u : admissible (pair (ex d n) p (slope d (m+1)) (slope d m)) :=
    (sPair hp hm) ▸ hb
  trans v (projP u)
  · exact vcongr _ _ (congrArg projection (sPair hp hm))
  rw [pairClass _ hp a.1 b.1 u (sx d 0),singleClass hp,singleClass (cp hp),a.2,b.2,
    orthogonalSum po hp (cp hp) (by abel) (by rw [mul_sub,mul_one,hp.2,sub_self]),
    smul_add,add_smul,one_smul]
  exact add_right_comm _ _ _

open private contFlat contBlocks rawUnit rawOne affine from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CompanionLoop
open Specs.IndexGeometry.AN10.BasedLoop hiding Mat

lemma goodUnit (a : Good C n d) (z : Circle) :
    IsUnit (CStarMatrix.ofMatrix (companion d a.val z)) := by
  rw [← rawOne]
  exact rawUnit a 1 z

lemma goodOne (a : Good C n d) :
    IsUnit (CStarMatrix.ofMatrix (companion d a.val 1)) := by
  simpa only [Circle.coe_one] using goodUnit a 1

lemma goodAdm (a : Good C n d) : admissible (slp d a.val) := by
  intro z
  have h := (goodUnit a z).mul (goodOne a).ringInverse
  rw [affine d a.val (z : ℂ)] at h
  let f : R C (n+d*n) ≃⋆ₐ[ℂ] M C (n+d*n) := CStarMatrix.ofMatrixStarAlgEquiv
  change IsUnit (f (_ + _ • (_ - _)) * Ring.inverse (f (companion d a.val 1))) at h
  have hu : IsUnit (f (companion d a.val 1)) := goodOne a
  rw [map_add,map_smul,map_sub,add_mul,smul_mul_assoc,Ring.mul_inverse_cancel _ hu] at h
  exact h

lemma goodCont : Continuous (fun a : Good C n d => slp d a.val) := by
  have hc (z : ℂ) : Continuous (fun a : Good C n d => CStarMatrix.ofMatrix (companion d a.val z)) :=
    (CStarMatrix.ofMatrixL.continuous.comp (contFlat (contBlocks continuous_subtype_val continuous_const)))
  apply ((hc 1).sub (hc 0)).mul
  apply continuous_iff_continuousAt.mpr
  intro a
  have hi : ContinuousAt Ring.inverse (CStarMatrix.ofMatrix (companion d a.val 1)) := NormedRing.inverse_continuousAt (goodOne a).unit
  exact hi.comp (f := fun a : Good C n d => CStarMatrix.ofMatrix (companion d a.val 1)) (hc 1).continuousAt


abbrev I := unitInterval
def idx (a : Good C n d) := v (projP (goodAdm a))

lemma idxPath (a : I → Good C n d) (ha : Continuous a) :
    idx (a 0) = idx (a 1) := by
  apply vPath
  exact ⟨fun t => projection (slp d (a t).val),
    (D01.LinearLoop.linearLoop _).1.comp_continuous (goodCont.comp ha) (fun t => goodAdm (a t)),
    rfl,rfl,fun t => projP (goodAdm (a t))⟩

open scoped Matrix.Norms.Operator in
lemma idxCongr (a b : Good C n d)
    (h : polynomialValue C n d a.val = polynomialValue C n d b.val) :
    idx a = idx b := by
  let f (t : I) (j : ℕ) := a.val j + (t.val : ℂ) • (b.val j - a.val j)
  have g (t : I) : polynomialValue C n d (f t) = polynomialValue C n d a.val := by
    funext z
    have u := congrFun h z
    unfold polynomialValue at *
    simp only [f,smul_add,smul_comm (_ ^ _ : ℂ) (t.val : ℂ),smul_sub,
      Finset.sum_add_distrib,← Finset.smul_sum,Finset.sum_sub_distrib,u,sub_self,
      add_zero]
  let F (t : I) : Good C n d := ⟨f t, by rw [g]; exact a.property⟩
  have z : F 0 = a := by apply Subtype.ext; funext j; simp [F,f]
  have o : F 1 = b := by apply Subtype.ext; funext j; simp [F,f]
  rw [← z,← o]
  apply idxPath
  apply Continuous.subtype_mk
  exact continuous_pi fun j => by unfold f; fun_prop

def phaseC (p : M C n) (z : Circle) : R C n :=
  CStarMatrix.ofMatrix.symm (1-p) + (z : ℂ) • CStarMatrix.ofMatrix.symm p

lemma endEval (p : M C n) (hm : m+1 ≤ d) (z : Circle) :
    polynomialValue C n d (endCoeff m p) z = (z : ℂ)^m • phaseC p z := by
  have h : m < d+1 := by omega
  have k : m+1 < d+1 := by omega
  simp only [polynomialValue,endCoeff,smul_add,smul_ite,smul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_range,h,k,ite_true,phaseC,pow_succ,smul_smul]
  exact add_comm _ _

def shift (m : ℕ) (a : ℤ → R C n) (j : ℕ) :=
  if j ≤ 2*m then a ((j : ℤ) - m) else 0

lemma shiftEval (m : ℕ) (a : ℤ → R C n) (z : Circle) :
    polynomialValue C n (2*m+1) (shift m a) z = (z : ℂ)^m • laurentValue C n m a z := by
  unfold polynomialValue laurentValue
  rw [Finset.sum_range_succ,show shift m a (2*m+1) = 0 by simp [shift],smul_zero,add_zero,
    Finset.smul_sum]
  apply Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ) - m)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intros; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨(j+m).toNat, Finset.mem_range.mpr (by omega),by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [shift,ite_eq_left (by omega),smul_smul,← zpow_natCast,← zpow_natCast,
      ← zpow_add₀ (Circle.coe_ne_zero z)]
    congr 2
    ring


open scoped Matrix.Norms.Operator in
lemma polyIdx (hp : Projection C p) (hm : m+1 ≤ d) (a : Good C n d)
    (h : ∀ z, polynomialValue C n d a.val z = (z : ℂ)^m • phaseC p z) :
    idx a = m • v (po (C:=C) (n:=n)) + v hp := by
  have he : polynomialValue C n d a.val = polynomialValue C n d (endCoeff m p) :=
    funext fun z => (h z).trans (endEval p hm z).symm
  let b : Good C n d := ⟨endCoeff m p, by rw [← he]; exact a.property⟩
  exact (idxCongr a b he).trans (endpointClass hp hm (goodAdm b))

open scoped Matrix.Norms.Operator in
lemma phasePoly (p : M C n) (h : IsLoop C n (phaseC p)) : IsPolynomialLoop C n (phaseC p) :=
  ⟨1,h,endCoeff 0 p,funext fun z => by simpa using (endEval p (m:=0) (d:=1) le_rfl z).symm⟩

open scoped Matrix.Norms.Operator in
lemma compare {q : M C n} (hp : Projection C p) (hq : Projection C q)
    (h : Homotopic C n (phaseC p) (phaseC q)) : of (v hp) = of (v hq) := by
  obtain ⟨H,hH⟩ := h
  have l := hH.2.2.2 0
  have r := hH.2.2.2 1
  rw [hH.2.1] at l
  rw [hH.2.2.1] at r
  obtain ⟨m,a,ca,ha,_⟩ := LaurentApprox.approximateHomotopy C n _ _ H
    (.inr (phasePoly p l)) (.inr (phasePoly q r)) hH 1 one_pos
  have hg (t : I) : IsLoop C n (polynomialValue C n (2*m+1) (shift m (a t))) := by
    have ht := ha.2.2.2 t
    rw [funext (shiftEval m (a t))]
    refine ⟨(continuous_subtype_val.pow m).smul ht.1,by simp [ht.2.1],fun z => ?_⟩
    change IsUnit ((z : ℂ)^m • laurentValue C n m (a t) z)
    rw [Algebra.smul_def]
    exact (((isUnit_iff_ne_zero.mpr (Circle.coe_ne_zero z)).pow m).map
      (algebraMap ℂ (R C n))).mul (ht.2.2 z)
  let f (t : I) : Good C n (2*m+1) := ⟨_,hg t⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    unfold shift
    split
    · exact ca _
    · exact continuous_const
  have h0 := polyIdx (m:=m) hp (by omega : m+1 ≤ 2*m+1) (f 0) (fun z =>
    (shiftEval m (a 0) z).trans (congrArg (fun g : Circle → R C n => (z : ℂ)^m • g z) ha.2.1))
  have h1 := polyIdx (m:=m) hq (by omega : m+1 ≤ 2*m+1) (f 1) (fun z =>
    (shiftEval m (a 1) z).trans (congrArg (fun g : Circle → R C n => (z : ℂ)^m • g z) ha.2.2.1))
  have eq := congrArg of (h0.symm.trans ((idxPath f cf).trans h1))
  rw [map_add,map_add] at eq
  exact add_left_cancel eq

open Real
def turn (t : I) := Circle.exp (2 * π * t.val)

lemma turnVal (t : I) : (turn t : ℂ) = BottMap.Spec.circle t := by
  change Complex.exp _ = Complex.exp (2 * π * Complex.I * (t.val : ℂ))
  congr 1
  push_cast
  ring

lemma turnZero : turn 0 = 1 := by simp [turn]
lemma turnOne : turn 1 = 1 := by simp [turn,Circle.exp_two_pi]

lemma onto : Function.Surjective turn := by
  intro z
  have h : z ∈ Circle.exp '' Set.Icc 0 (0+2*π) := by
    rw [Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
    trivial
  obtain ⟨x,⟨a,b⟩,rfl⟩ := h
  refine ⟨⟨x/(2*π),div_nonneg a two_pi_pos.le,(div_le_one two_pi_pos).mpr (by simpa using b)⟩,?_⟩
  change Circle.exp (2*π*(x/(2*π))) = _
  rw [mul_div_cancel₀ _ two_pi_pos.ne']

lemma turnFib {s t : I} (h : turn s = turn t) :
    s = t ∨ (s ∈ ({0,1} : Set I) ∧ t ∈ ({0,1} : Set I)) := by
  have aux (a b : I) (ha : a ≠ 1) (hb : b ≠ 1) (e : turn a = turn b) : a = b := by
    have mem (x : I) (hx : x ≠ 1) : 2*π*x.val ∈ Set.Ico 0 (2*π) :=
      ⟨mul_nonneg two_pi_pos.le x.property.1,
       mul_lt_of_lt_one_right two_pi_pos (lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h)))⟩
    exact Subtype.ext (mul_left_cancel₀ two_pi_pos.ne'
      (Circle.exp_injOn_Ico (by simp : 2*π-0 ≤ 2*π) (mem a ha) (mem b hb) e))
  by_cases hs : s = 1
  · subst s
    by_cases ht : t = 1
    · exact .inl ht.symm
    have z := aux t 0 ht zero_ne_one (h.symm.trans (turnOne.trans turnZero.symm))
    simp [z]
  by_cases ht : t = 1
  · subst t
    have z := aux s 0 hs zero_ne_one (h.trans (turnOne.trans turnZero.symm))
    simp [z]
  exact .inl (aux s t hs ht h)


open Suspension.Spec SuspendedMatrices BottMap.Spec
open InvertiblePicture (down downR d1 cdown db padB uc ueq coord_apply)
def evalLoop (x : AugMat (SA C) n) (t : I) := down (atTime n t x)

lemma evalEnds {x : AugMat (SA C) n} (hx : RelativeUnitary (SA C) x)
    (t : I) (ht : t ∈ ({0,1} : Set I)) : evalLoop x t = 1 := by
  unfold evalLoop
  rw [SuspendedMatrices.endpoint x t ht,show eps x = 1 from hx.2,
    show scalarLift C (1 : M ℂ n) = 1 from liftOne,d1]

lemma evalB (x : AugMat (SA C) n) (t : I) :
    evalLoop (B x (1 : AugMat (SA C) m)) t =
    B (evalLoop x t) (1 : M C m) := by
  have h : atTime (n+m) t (B x (1 : AugMat (SA C) m)) =
      B (atTime n t x) (atTime (A:=C) m t 1) :=
    ampB (C:=U (SA C)) (D:=U C) (unitMap (ev (A:=C) t)) x (1 : AugMat (SA C) m)
  unfold evalLoop
  rw [h,map_one,db,d1]

lemma padPhase {x : AugMat (SA C) n}
    (h : ∀ t, amplify (fun a : U C => a.snd + a.fst • (1 : C)) (value x t) = phase p t)
    (hp : Projection C p) (hn : n ≤ N) :
    ∃ (q : M C N) (hq : Projection C q), v hp = v hq ∧
      ∀ t, evalLoop (identityPad (U (SA C)) hn x) t = phase q t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,projB hp (pz (n:=k)),?_,?_⟩
  · rw [vadd hp (pz (n:=k)),vz,add_zero]
  intro t
  rw [padB,evalB,BottMap.phaseB,show phase (0 : M C k) t = 1 by simp [phase]]
  have he : evalLoop x t = phase p t := by
    rw [← h t,BottMap.valueEq]
    apply CStarMatrix.ext
    intro i j
    exact congrArg Prod.fst (coord_apply (atTime n t x i j))
  rw [he]

set_option maxHeartbeats 350000 in
lemma circlePath {q : M C n} {x y : AugMat (SA C) n}
    (hx : ∀ t, evalLoop x t = phase p t) (hy : ∀ t, evalLoop y t = phase q t)
    (h : PathIn (RelativeUnitary (SA C)) x y) :
    Homotopic C n (phaseC p) (phaseC q) := by
  obtain ⟨f,cf,rfl,rfl,hf⟩ := h
  let F (s t : I) := CStarMatrix.ofMatrix.symm (evalLoop (f s) t)
  have cf' : Continuous (Function.uncurry F) := by
    have c : Continuous (fun x : I × I => loops n (f x.1) x.2) :=
      (((iso C n).continuous.comp (cf.comp continuous_fst))).eval continuous_snd
    exact cdown.comp c
  let G (s : I) (z : Circle) := F s (onto z).choose
  have hg (s t : I) : G s (turn t) = F s t := by
    rcases turnFib (onto (turn t)).choose_spec with h|⟨a,b⟩
    · exact congrArg (F s) h
    · unfold G F
      rw [evalEnds (hf s) _ a,evalEnds (hf s) _ b]
  have cg : Continuous (Function.uncurry G) := by
    let L : I × I → I × Circle := fun x => (x.1,turn x.2)
    have cl : Continuous L := by unfold L turn; fun_prop
    have sur : Function.Surjective L := by
      rintro ⟨s,z⟩
      obtain ⟨t,rfl⟩ := onto z
      exact ⟨(s,t),rfl⟩
    apply (cl.isClosedMap.isQuotientMap cl sur).continuous_iff.mpr
    have e : Function.uncurry G ∘ L = Function.uncurry F := funext fun x => hg x.1 x.2
    rwa [e]
  refine ⟨G,cg,?_,?_,?_⟩
  · funext z
    obtain ⟨t,rfl⟩ := onto z
    rw [hg]; unfold F; rw [hx,phaseC,turnVal]
    rfl
  · funext z
    obtain ⟨t,rfl⟩ := onto z
    rw [hg]; unfold F; rw [hy,phaseC,turnVal]
    rfl
  · intro s
    have hc : Continuous (fun z : Circle => (s,z)) := continuous_const.prodMk continuous_id
    refine ⟨?_,?_,?_⟩
    · change Continuous (Function.uncurry G ∘ fun z : Circle => (s,z))
      exact cg.comp hc
    · rw [← turnZero,hg]; unfold F; rw [evalEnds (hf s) 0 (by simp)]
      rfl
    · intro z
      obtain ⟨t,rfl⟩ := onto z
      rw [hg]
      have hu := downR ((unitaryAt (f s)).mp (hf s) t)
      exact isUnit_iff_exists.mpr ⟨CStarMatrix.ofMatrix.symm (star (evalLoop (f s) t)),congrArg CStarMatrix.ofMatrix.symm hu.2,congrArg CStarMatrix.ofMatrix.symm hu.1⟩


theorem injective : Expected.{u} := by
  intro l g A inst β hβ
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  change GV A →+ K1 (SA A) at β
  have kernel (z : GV A) : β z = 0 → z = 0 := by
    induction z using gv_ind with
    | diff hp hq =>
      intro hz
      rw [map_sub,sub_eq_zero] at hz
      obtain ⟨x,hx,ex,hpx⟩ := hβ hp
      obtain ⟨y,hy,ey,hqy⟩ := hβ hq
      have eq : uc x hx = uc y hy := ex.symm.trans (hz.trans ey)
      obtain ⟨N,hn,hm,path⟩ := (ueq hx hy (Classical.choice (g (SA A)))).mp eq
      obtain ⟨a,ha,ea,fa⟩ := padPhase hpx hp hn
      obtain ⟨b,hb,eb,fb⟩ := padPhase hqy hq hm
      rw [sub_eq_zero,ea,eb]
      exact compare ha hb (circlePath fa fb path)
  intro x y h
  exact sub_eq_zero.mp (kernel (x-y) (by rw [map_sub,h,sub_self]))

end IndexGeometry.AN10.BottInjective

