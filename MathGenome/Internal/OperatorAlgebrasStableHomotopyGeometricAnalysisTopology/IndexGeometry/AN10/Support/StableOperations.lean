import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableOperations
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace IndexGeometry.AN10.StableOperations
open StableData.Spec Star.Spec Matrix
universe u
abbrev M (D : Type u) (r : ℕ) := CStarMatrix (Fin r) (Fin r) D
variable {C : Type u} [CStarAlgebra C] {m n k l : ℕ}
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

def B (x : M C m) (y : M C n) : M C (m+n) := blockSum x y

@[simp] lemma Bll (x : M C m) (y : M C n) (i j : Fin m) :
    B x y (i.castAdd n) (j.castAdd n) = x i j := by
  simp [B, blockSum, blocks]
@[simp] lemma Blr (x : M C m) (y : M C n) (i : Fin m) (j : Fin n) :
    B x y (i.castAdd n) (j.natAdd m) = 0 := by simp [B, blockSum, blocks]
@[simp] lemma Brl (x : M C m) (y : M C n) (i : Fin n) (j : Fin m) :
    B x y (i.natAdd m) (j.castAdd n) = 0 := by simp [B, blockSum, blocks]
@[simp] lemma Brr (x : M C m) (y : M C n) (i j : Fin n) :
    B x y (i.natAdd m) (j.natAdd m) = y i j := by simp [B, blockSum, blocks]

lemma Bmul (x x' : M C m) (y y' : M C n) :
    B x y * B x' y' = B (x*x') (y*y') := by
  apply CStarMatrix.ofMatrix.symm.injective
  change (fromBlocks (CStarMatrix.ofMatrix.symm x) 0 0 (CStarMatrix.ofMatrix.symm y)).submatrix
    ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm * (fromBlocks (CStarMatrix.ofMatrix.symm x') 0 0
    (CStarMatrix.ofMatrix.symm y')).submatrix ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm = _
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

lemma Bstar (x : M C m) (y : M C n) : star (B x y) = B (star x) (star y) := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [CStarMatrix.star_apply]

lemma Bone : B (1 : M C m) (1 : M C n) = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  change (fromBlocks (1 : Matrix (Fin m) (Fin m) C) 0 0 (1 : Matrix (Fin n) (Fin n) C)).submatrix
    ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm = 1
  rw [fromBlocks_one, submatrix_one_equiv]

lemma Bzero : B (0 : M C m) (0 : M C n) = 0 := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp

def trM (e : m = n) (x : M C m) : M C n := CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm x).submatrix (Fin.cast e.symm) (Fin.cast e.symm))

lemma tr_apply (e : m = n) (x : M C m) (i j : Fin m) :
    trM e x (i.cast e) (j.cast e) = x i j := by subst n; rfl

lemma Bassoc (x : M C m) (y : M C n) (z : M C k) :
    trM (Nat.add_assoc m n k) (B (B x y) z) = B x (B y z) := by
  ext i j
  let e := Nat.add_assoc m n k
  obtain ⟨i,rfl⟩ := (finCongr e).surjective i
  obtain ⟨j,rfl⟩ := (finCongr e).surjective j
  change trM e _ (i.cast e) (j.cast e) = _
  rw [tr_apply]
  have a (i : Fin m) : ((i.castAdd n).castAdd k).cast e = i.castAdd (n+k) := rfl
  have b (i : Fin n) : ((i.natAdd m).castAdd k).cast e = (i.castAdd k).natAdd m := rfl
  have c (i : Fin k) : (i.natAdd (m+n)).cast e = (i.natAdd n).natAdd m := by
    ext; simp [Nat.add_assoc]
  obtain ⟨i,rfl⟩ := ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))).trans
    finSumFinEquiv).surjective i
  obtain ⟨j,rfl⟩ := ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))).trans
    finSumFinEquiv).surjective j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [a,b,c,finCongr_apply]

/- Both stable relations admit the same quotient argument. The last field allows
   an extra block when implementing a permutation. This lets the unitary case
   use a rotation even when the two summands have different sizes. -/
structure Theory (C : Type u) [CStarAlgebra C] where
  P : {n : ℕ} → M C n → Prop
  d : (n : ℕ) → M C n
  R : {n : ℕ} → M C n → M C n → Prop
  pd : ∀ n, P (d n)
  dd : ∀ m n, B (d m) (d n) = d (m+n)
  pb : ∀ {m n} {x : M C m} {y : M C n}, P x → P y → P (B x y)
  refl : ∀ {n} {x : M C n}, P x → R x x
  symm : ∀ {n} {x y : M C n}, R x y → R y x
  trans : ∀ {n} {x y z : M C n}, R x y → R y z → R x z
  rb : ∀ {m n} {x y : M C m} {z w : M C n}, R x y → R z w → R (B x z) (B y w)
  perm : ∀ {n} {x y : M C n}, P x → (e : Equiv.Perm (Fin n)) →
    (∀ i j, y i j = x (e i) (e j)) → R (B x (d n)) (B y (d n))

namespace Theory
variable (T : Theory C)
abbrev Rep := Σ n, {x : M C n // T.P x}
def sum (x y : T.Rep) : T.Rep := ⟨_, B x.2.val y.2.val, T.pb x.2.property y.2.property⟩
def neutral (n : ℕ) : T.Rep := ⟨n, T.d n, T.pd n⟩
def pad (h : m ≤ n) (x : M C m) := trM (Nat.add_sub_of_le h) (B x (T.d (n-m)))
def S (x y : T.Rep) := ∃ (N : ℕ) (h : x.1 ≤ N) (g : y.1 ≤ N),
  T.R (T.pad h x.2.val) (T.pad g y.2.val)

lemma pad_add (x : M C m) (k : ℕ) :
    T.pad (Nat.le_add_right m k) x = B x (T.d k) := by
  have aux (l : ℕ) (e : m+l = m+k) : trM e (B x (T.d l)) = B x (T.d k) := by
    have := Nat.add_left_cancel e
    subst l; rfl
  exact aux _ _

lemma pad_self (x : M C m) : T.pad (le_refl m) x = x := by
  rw [T.pad_add (m:=m) x 0]
  ext i j
  exact Bll x (T.d 0) i j

lemma pad_pad (h : m ≤ n) (g : n ≤ k) (x : M C m) :
    T.pad g (T.pad h x) = T.pad (h.trans g) x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [T.pad_add, T.pad_add]
  have aux {r s : ℕ} (e : r = s) (h : m ≤ r) (v : M C r)
      (w : trM e v = T.pad (h.trans e.le) x) : v = T.pad h x := by subst s; exact w
  apply aux (Nat.add_assoc m a b)
  rw [Bassoc, T.dd, T.pad_add]

lemma rpad (h : m ≤ n) {x y : M C m} (a : T.R x y) :
    T.R (T.pad h x) (T.pad h y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [T.pad_add, T.pad_add]
  exact T.rb a (T.refl (T.pd _))

lemma common {x y : T.Rep} (e : x.1 = y.1) (a : T.R (trM e x.2.val) y.2.val) :
    T.S x y := by
  rcases x with ⟨m,x,h⟩
  rcases y with ⟨n,y,g⟩
  change m = n at e
  subst n
  refine ⟨m,le_rfl,le_rfl,?_⟩
  rw [T.pad_self, T.pad_self]
  exact a

lemma equiv : Equivalence T.S where
  refl x := T.common rfl (T.refl x.2.property)
  symm := by
    rintro x y ⟨k,h,g,a⟩
    exact ⟨k,g,h,T.symm a⟩
  trans := by
    rintro x y z ⟨k,h,g,a⟩ ⟨l,i,j,b⟩
    have u := T.rpad (le_max_left k l) a
    have v := T.rpad (le_max_right k l) b
    rw [T.pad_pad, T.pad_pad] at u v
    exact ⟨_,_,_,T.trans u v⟩

lemma left_pad (x : M C k) (y : M C m) (h : m ≤ n) :
    T.pad (Nat.add_le_add_left h k) (B x y) = B x (T.pad h y) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  have aux {r s : ℕ} (e : r = s) (h : k+m ≤ r) :
      T.pad (h.trans e.le) (B x y) = trM e (T.pad h (B x y)) := by subst s; rfl
  rw [aux (Nat.add_assoc k m a) (Nat.le_add_right _ _), T.pad_add, T.pad_add, Bassoc]

lemma left (x : T.Rep) {y z : T.Rep} (a : T.S y z) : T.S (T.sum x y) (T.sum x z) := by
  obtain ⟨N,h,g,a⟩ := a
  refine ⟨x.1+N,Nat.add_le_add_left h _,Nat.add_le_add_left g _,?_⟩
  unfold sum
  dsimp only
  rw [T.left_pad _ _ h,T.left_pad _ _ g]
  exact T.rb (T.refl x.2.property) a

lemma reindex {x y : T.Rep} (e : Fin y.1 ≃ Fin x.1)
    (a : ∀ i j, y.2.val i j = x.2.val (e i) (e j)) : T.S x y := by
  rcases x with ⟨m,x,h⟩
  rcases y with ⟨n,y,g⟩
  change Fin n ≃ Fin m at e
  have en : n = m := by simpa using Fintype.card_congr e
  subst n
  refine ⟨m+m,Nat.le_add_right _ _,Nat.le_add_right _ _,?_⟩
  rw [T.pad_add,T.pad_add]
  exact T.perm h e a

lemma comm (x y : T.Rep) : T.S (T.sum x y) (T.sum y x) := by
  apply T.reindex (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=y.1) (n:=x.1)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=y.1) (n:=x.1)).surjective j
  change B y.2.val x.2.val _ _ = B x.2.val y.2.val (finSumFinEquiv ((Equiv.sumComm _ _) (finSumFinEquiv.symm (finSumFinEquiv i)))) (finSumFinEquiv ((Equiv.sumComm _ _) (finSumFinEquiv.symm (finSumFinEquiv j))))
  cases i <;> cases j <;> simp

lemma compat {x y z w : T.Rep} (a : T.S x y) (b : T.S z w) :
    T.S (T.sum x z) (T.sum y w) :=
  T.equiv.trans (T.left x b) (T.equiv.trans (T.comm x w)
    (T.equiv.trans (T.left w a) (T.comm w y)))

lemma right_zero (x : T.Rep) (n : ℕ) : T.S (T.sum x (T.neutral n)) x := by
  refine ⟨x.1+n,le_rfl,Nat.le_add_right _ _,?_⟩
  dsimp only [sum,neutral]
  rw [T.pad_self,T.pad_add]
  exact T.refl (T.pb x.2.property (T.pd n))

lemma assoc (x y z : T.Rep) : T.S (T.sum (T.sum x y) z) (T.sum x (T.sum y z)) := by
  apply T.common (Nat.add_assoc x.1 y.1 z.1)
  dsimp only [sum]
  rw [Bassoc]
  exact T.refl (T.pb x.2.property (T.pb y.2.property z.2.property))

abbrev Q := Quot T.S
abbrev q (x : T.Rep) : T.Q := Quot.mk _ x

def plus : T.Q → T.Q → T.Q :=
  Quot.lift (fun x => Quot.lift (fun y => T.q (T.sum x y))
    (fun _ _ b => Quot.sound (T.left x b))) (by
      intro x y a
      funext z
      induction z using Quot.inductionOn with
      | _ z => exact Quot.sound (T.compat a (T.equiv.refl z)))

@[instance_reducible] def mon : AddCommMonoid T.Q where
  add := T.plus
  zero := T.q (T.neutral 0)
  nsmul := @nsmulRec T.Q ⟨T.q (T.neutral 0)⟩ ⟨T.plus⟩
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact Quot.sound (T.assoc x y z)
  add_comm := by
    rintro ⟨x⟩ ⟨y⟩
    exact Quot.sound (T.comm x y)
  add_zero := by
    rintro ⟨x⟩
    exact Quot.sound (T.right_zero x 0)
  zero_add := by
    rintro ⟨x⟩
    exact Quot.sound (T.equiv.trans (T.comm _ _) (T.right_zero x 0))

lemma neutral_zero (n : ℕ) : T.q (T.neutral n) = T.q (T.neutral 0) := by
  exact Quot.sound (T.equiv.trans (T.equiv.symm (T.right_zero _ 0))
    (T.equiv.trans (T.comm _ _) (T.right_zero _ n)))
end Theory

lemma perm_unit (e : Equiv.Perm (Fin n)) {x y : M C n}
    (a : ∀ i j, y i j = x (e i) (e j)) :
    ∃ w : M C n, w ∈ unitary (M C n) ∧ w * x * star w = y := by
  let I : Matrix (Fin n) (Fin n) C := 1
  let w := I.submatrix e id
  have h : wᴴ = I.submatrix id e := by simp [w,I]
  refine ⟨CStarMatrix.ofMatrix w, ⟨?_,?_⟩,?_⟩
  · change wᴴ * w = 1
    rw [h, show w = _ from (rfl : w = I.submatrix e id), submatrix_mul_equiv]
    simp [I]
  · change w * wᴴ = 1
    rw [h, show w = _ from (rfl : w = I.submatrix e id),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp [I]
  · let X := CStarMatrix.ofMatrix.symm x
    change w * X * wᴴ = CStarMatrix.ofMatrix.symm y
    have hx : w * X = X.submatrix e id := by
      simpa [I,w] using (Matrix.submatrix_mul I X e id id Function.bijective_id).symm
    rw [hx,h,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    simp only [I,Matrix.mul_one]
    ext i j
    exact (a i j).symm

lemma projB {x : M C m} {y : M C n} (hx : Projection C x) (hy : Projection C y) :
    Projection C (B x y) :=
  ⟨by rw [Bstar,hx.1,hy.1], by rw [Bmul,hx.2,hy.2]⟩

lemma eqOf {x y v : M C n} (hx : Projection C x) (hy : Projection C y)
    (a : star v * v = x) (b : v * star v = y) : Equivalent C x y :=
  ⟨v, ⟨a.symm ▸ hx,b.symm ▸ hy⟩,a,b⟩

lemma projTrans {x y z : M C n} (a : Equivalent C x y) (b : Equivalent C y z) :
    Equivalent C x z := by
  obtain ⟨v,⟨hv,hv'⟩,rfl,rfl⟩ := a
  obtain ⟨w,⟨hw,hw'⟩,e,rfl⟩ := b
  refine eqOf (v:=w*v) hv hw' ?_ ?_
  · rw [star_mul,← mul_assoc,mul_assoc (star v),e,← mul_assoc (star v),mul_assoc,hv.2]
  · rw [star_mul,mul_assoc,← mul_assoc v,← e,← mul_assoc w, ← mul_assoc w (star w),mul_assoc (w * star w),hw'.2]

lemma eqB {x y : M C m} {z w : M C n} (a : Equivalent C x y) (b : Equivalent C z w) :
    Equivalent C (B x z) (B y w) := by
  obtain ⟨v,⟨hv,hv'⟩,rfl,rfl⟩ := a
  obtain ⟨u,⟨hu,hu'⟩,rfl,rfl⟩ := b
  exact eqOf (v:=B v u) (projB hv hu) (projB hv' hu') (by rw [Bstar,Bmul]) (by rw [Bstar,Bmul])

lemma eqRefl {x : M C m} (h : Projection C x) : Equivalent C x x :=
  eqOf (v:=x) h h (by rw [h.1,h.2]) (by rw [h.1,h.2])

def projTheory (C : Type u) [CStarAlgebra C] : Theory C where
  P := Projection C
  d := fun _ => 0
  R := Equivalent C
  pd := fun _ => ⟨star_zero _,zero_mul _⟩
  dd := fun _ _ => Bzero
  pb := projB
  refl := eqRefl
  symm := by
    rintro _ _ _ ⟨v,⟨h,g⟩,rfl,rfl⟩
    exact eqOf (v:=star v) g h (by rw [star_star]) (by rw [star_star])
  trans := projTrans
  rb := eqB
  perm := by
    intro n x y hx e a
    obtain ⟨w,⟨h,g⟩,rfl⟩ := perm_unit e a
    apply eqB _ (eqRefl ⟨star_zero _,zero_mul _⟩)
    have hy : Projection C (w*x*star w) := by
      constructor
      · rw [star_mul,star_mul,star_star,hx.1,mul_assoc]
      · simp only [mul_assoc]
        rw [← mul_assoc (star w) w,h,one_mul,← mul_assoc x,hx.2]
    exact eqOf (v:=w*x) hx hy (by rw [star_mul,← mul_assoc,mul_assoc (star x),h,mul_one,hx.1,hx.2])
      (by rw [star_mul,hx.1,← mul_assoc, mul_assoc w x x,hx.2])

theorem projectionMonoid : Spec.projectionMonoid.{u} := by
  intro C _
  let T := projTheory C
  exact ⟨⟨T.equiv,T.mon,fun x y => projB x.2.property y.2.property,
    fun _ _ => rfl, fun n _ => T.neutral_zero n⟩⟩

variable {A : Type u} [NonUnitalCStarAlgebra A]
abbrev U (A : Type u) [NonUnitalCStarAlgebra A] := ForcedUnitization A
def eps (x : M (U A) n) : M ℂ n := scalarPart A x

lemma eps_mul (x y : M (U A) n) : eps (x*y) = eps x * eps y := by
  ext i j
  change Unitization.fstHom ℂ A ((x*y) i j) = _
  rw [CStarMatrix.mul_apply,map_sum,CStarMatrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => map_mul (Unitization.fstHom ℂ A) _ _

lemma eps_star (x : M (U A) n) : eps (star x) = star (eps x) := by
  ext i j; rfl

@[simp] lemma eps_one : eps (1 : M (U A) n) = 1 := by
  ext i j
  change Unitization.fstHom ℂ A ((1 : M (U A) n) i j) = _
  simp [CStarMatrix.one_apply]

@[simp] lemma eps_zero : eps (0 : M (U A) n) = 0 := rfl

lemma eps_B (x : M (U A) m) (y : M (U A) n) : eps (B x y) = B (eps x) (eps y) := by
  ext i j
  change Unitization.fstHom ℂ A (B x y i j) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp <;> rfl

def τ (x : M (U A) n) := (CStarMatrix.ofMatrix.symm (eps x)).trace

lemma traceB (x : M (U A) m) (y : M (U A) n) : τ (B x y) = τ x + τ y := by
  change ∑ i, eps (B x y) i i = (∑ i, eps x i i) + ∑ i, eps y i i
  rw [eps_B,← Equiv.sum_comp finSumFinEquiv (fun i => B (eps x) (eps y) i i),
    Fintype.sum_sum_type]
  simp

@[simp] lemma traceZ : τ (0 : M (U A) n) = 0 := by
  change (0 : Matrix (Fin n) (Fin n) ℂ).trace = 0
  simp

lemma tracePad (x : M (U A) m) (h : m ≤ n) : τ (zeroPad (U A) h x) = τ x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change τ ((projTheory (U A)).pad h x) = _
  rw [Theory.pad_add,traceB]
  change τ x + τ (0 : M (U A) k) = _
  rw [traceZ,add_zero]

/- On the scalar image of a projection the trace is its rank. Cyclicity then
   gives invariance without choosing bases for the two equivalent ranges. -/
lemma traceRank (x : M (U A) m) (h : Projection (U A) x) :
    τ x = ((CStarMatrix.ofMatrix.symm (eps x)).rank : ℂ) := by
  let X := CStarMatrix.ofMatrix.symm (eps x)
  let b := Pi.basisFun ℂ (Fin m)
  have i : X * X = X := show eps x * eps x = eps x by rw [← eps_mul,h.2]
  have t : IsIdempotentElem (Matrix.toLin b b X) := by
    change (Matrix.toLin b b X).comp (Matrix.toLin b b X) = _
    rw [← Matrix.toLin_mul,i]
  change X.trace = (X.rank : ℂ)
  rw [← Matrix.trace_toLin_eq X b, Matrix.rank_eq_finrank_range_toLin X b b]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr t).trace

def rk (x : Projections (U A)) := (CStarMatrix.ofMatrix.symm (eps x.2.val)).rank

lemma rk_sound (x y : Projections (U A)) (a : StableEquivalent (U A) x y) :
    rk x = rk y := by
  apply (Nat.cast_injective (R:=ℂ))
  unfold rk
  rw [← traceRank _ x.2.property,← traceRank _ y.2.property]
  obtain ⟨N,h,g,v,_,e,f⟩ := a
  rw [← tracePad _ h,← tracePad _ g,← e,← f]
  unfold τ
  rw [eps_mul,eps_mul]
  exact Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm (eps (star v)))
    (CStarMatrix.ofMatrix.symm (eps v))

theorem scalarRank : Spec.scalarRank.{u} := by
  intro A _ L
  let _ := L.monoid
  let r := Quot.lift (rk (A:=A)) rk_sound
  refine ⟨⟨⟨r,?_⟩,?_⟩,fun _ => rfl⟩
  · rw [← L.zero 0 ⟨star_zero _,zero_mul _⟩]
    apply (Nat.cast_injective (R:=ℂ))
    rw [Nat.cast_zero]
    exact (traceRank (0 : M (U A) 0) ⟨star_zero _,zero_mul _⟩).symm.trans traceZ
  · rintro ⟨x⟩ ⟨y⟩
    rw [← L.add]
    apply (Nat.cast_injective (R:=ℂ))
    rw [Nat.cast_add]
    exact (traceRank _ (L.closed x y)).symm.trans ((traceB x.2.val y.2.val).trans
      (congrArg₂ (· + ·) (traceRank _ x.2.property) (traceRank _ y.2.property)))

abbrev Rel (x : M (U A) n) := RelativeUnitary A x
abbrev H (x y : M (U A) n) := PathIn (RelativeUnitary A) x y

lemma rel_one : Rel (1 : M (U A) n) := ⟨one_mem _,eps_one⟩
lemma rel_star {x : M (U A) n} (a : Rel x) : Rel (star x) := by
  have h : eps x = 1 := a.2
  exact ⟨⟨by rw [star_star,a.1.2],by rw [star_star,a.1.1]⟩,show eps (star x) = 1 by
    rw [eps_star,h,star_one]⟩

lemma rel_mul {x y : M (U A) n} (a : Rel x) (b : Rel y) : Rel (x*y) :=
  ⟨mul_mem a.1 b.1,show eps (x*y) = 1 by rw [eps_mul,show eps x = 1 from a.2,
    show eps y = 1 from b.2,one_mul]⟩

lemma uB {x : M C m} {y : M C n} (a : x ∈ unitary _) (b : y ∈ unitary _) :
    B x y ∈ unitary (M C (m+n)) :=
  ⟨by rw [Bstar,Bmul,a.1,b.1,Bone],by rw [Bstar,Bmul,a.2,b.2,Bone]⟩

lemma rel_B {x : M (U A) m} {y : M (U A) n} (a : Rel x) (b : Rel y) : Rel (B x y) :=
  ⟨uB a.1 b.1,show eps (B x y) = 1 by rw [eps_B,show eps x = 1 from a.2,
    show eps y = 1 from b.2,Bone]⟩

lemma rel_conj {x w : M (U A) n} (a : Rel x) (b : w ∈ unitary _) :
    Rel (w*x*star w) := by
  refine ⟨mul_mem (mul_mem b a.1) (show star w ∈ unitary _ from
    ⟨by rw [star_star,b.2],by rw [star_star,b.1]⟩),?_⟩
  change eps (w*x*star w) = 1
  rw [eps_mul,eps_mul,show eps x = 1 from a.2,mul_one,← eps_mul,b.2,eps_one]

lemma h_join {x y : M (U A) n} : H x y ↔ JoinedIn {z | Rel z} x y := by
  constructor
  · rintro ⟨f,c,r,s,p⟩
    exact ⟨⟨⟨f,c⟩,r,s⟩,p⟩
  · rintro ⟨f,p⟩
    exact ⟨f,f.continuous,f.source,f.target,p⟩

lemma h_refl {x : M (U A) n} (a : Rel x) : H x x :=
  ⟨fun _ => x,continuous_const,rfl,rfl,fun _ => a⟩
lemma h_symm {x y : M (U A) n} (a : H x y) : H y x := h_join.mpr (h_join.mp a).symm
lemma h_trans {x y z : M (U A) n} (a : H x y) (b : H y z) : H x z :=
  h_join.mpr ((h_join.mp a).trans (h_join.mp b))

lemma contB {X : Type*} [TopologicalSpace X] {x : X → M C m} {y : X → M C n}
    (a : Continuous x) (b : Continuous y) : Continuous (fun t => B (x t) (y t)) := by
  change Continuous (fun t => (fun i j => B (x t) (y t) i j))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  have hx : Continuous (fun t i j => x t i j) := a
  have hy : Continuous (fun t i j => y t i j) := b
  cases i <;> cases j <;> simp <;> fun_prop

lemma h_B {x y : M (U A) m} {z w : M (U A) n} (a : H x y) (b : H z w) :
    H (B x z) (B y w) := by
  obtain ⟨f,c,rfl,rfl,p⟩ := a
  obtain ⟨g,d,rfl,rfl,q⟩ := b
  exact ⟨_,contB c d,rfl,rfl,fun t => rel_B (p t) (q t)⟩

def quad (a b c d : M C n) : M C (n+n) := blocks a b c d
lemma qmul (a b c d e f g h : M C n) :
    quad a b c d * quad e f g h =
    quad (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  let F := @CStarMatrix.ofMatrix (Fin n) (Fin n) C
  apply CStarMatrix.ofMatrix.symm.injective
  change (fromBlocks (F.symm a) (F.symm b) (F.symm c) (F.symm d)).submatrix
    ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm * (fromBlocks (F.symm e) (F.symm f) (F.symm g)
    (F.symm h)).submatrix ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm = _
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  rfl

lemma qstar (a b c d : M C n) : star (quad a b c d) = quad (star a) (star c) (star b) (star d) := by
  let F := @CStarMatrix.ofMatrix (Fin n) (Fin n) C
  apply CStarMatrix.ofMatrix.symm.injective
  change ((fromBlocks (F.symm a) (F.symm b) (F.symm c) (F.symm d)).submatrix
    ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm)ᴴ = _
  rw [conjTranspose_submatrix,fromBlocks_conjTranspose]
  rfl

def J (C : Type u) [CStarAlgebra C] (n : ℕ) : M C (n+n) := quad 0 (-1) 1 0

lemma Jconj (x y : M C n) : J C n * B x y * star (J C n) = B y x := by
  change quad 0 (-1) 1 0 * quad x 0 0 y * star (quad 0 (-1) 1 0) = quad y 0 0 x
  simp [qmul,qstar]

lemma Jstar : star (J C n) = -J C n := by
  unfold J
  rw [qstar]
  simp only [star_neg,star_one,star_zero]
  ext i j
  simp only [quad,blocks,CStarMatrix.ofMatrix_apply,Matrix.submatrix_apply,CStarMatrix.neg_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

lemma Jsq : J C n * J C n = -1 := by
  have h := Jconj (1 : M C n) 1
  rw [Bone, mul_one, Jstar,mul_neg] at h
  simpa using congrArg Neg.neg h

def rot (C : Type u) [CStarAlgebra C] (n : ℕ) (t : unitInterval) : M C (n+n) :=
  Real.cos (t.val * (Real.pi/2)) • (1 : M C (n+n)) +
    Real.sin (t.val * (Real.pi/2)) • J C n

lemma contRot : Continuous (rot C n) := by unfold rot; fun_prop
@[simp] lemma rot0 : rot C n 0 = 1 := by simp [rot]
@[simp] lemma rot1 : rot C n 1 = J C n := by simp [rot]

lemma uRot (t : unitInterval) : rot C n t ∈ unitary _ := by
  let a := t.val * (Real.pi/2)
  let c := Real.cos a
  let s := Real.sin a
  have h : c*c + s*s = 1 := by simpa [c,s,sq] using Real.cos_sq_add_sin_sq a
  change c • (1 : M C (n+n)) + s • J C n ∈ unitary _
  constructor <;>
    simp only [star_add,star_smul,star_trivial,star_one,Jstar,smul_neg,add_mul,mul_add,
      neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,Jsq,smul_add,smul_smul,neg_neg,
      mul_comm s c] <;>
    have hh := congrArg (fun r : ℝ => r • (1 : M C (n+n))) h <;>
    simp only [add_smul,one_smul] at hh <;> apply Eq.trans _ hh <;> abel

lemma exchange {x y : M (U A) n} (a : Rel x) (b : Rel y) : H (B x y) (B y x) := by
  refine ⟨fun t => rot (U A) n t * B x y * star (rot (U A) n t),
    (contRot.mul continuous_const).mul (contRot (C:=U A) (n:=n)).star,by simp,by simp [Jconj],?_⟩
  exact fun t => rel_conj (rel_B a b) (uRot t)

lemma product {x y : M (U A) n} (a : Rel x) (b : Rel y) :
    H (B (x*y) (1 : M (U A) n)) (B x y) := by
  obtain ⟨f,c,s,t,p⟩ := exchange b (rel_one (n:=n))
  refine ⟨fun r => B x (1 : M (U A) n) * f r,continuous_const.mul c,?_,?_,
    fun r => rel_mul (rel_B a rel_one) (p r)⟩
  · dsimp only; rw [s,Bmul,one_mul]
  · dsimp only; rw [t,Bmul,one_mul,mul_one]

/- The path ends at diag(w,w*). Conjugation by this path stays relative
   even though the permutation matrix w need not be relative. -/
lemma perm_path {x y : M (U A) n} (a : Rel x) (e : Equiv.Perm (Fin n))
    (b : ∀ i j, y i j = x (e i) (e j)) : H (B x (1 : M (U A) n)) (B y (1 : M (U A) n)) := by
  obtain ⟨w,hw,rfl⟩ := perm_unit e b
  let I : M (U A) n := 1
  let F := fun t => B w I * (rot (U A) n t * B (star w) I * star (rot (U A) n t))
  have c : Continuous F := continuous_const.mul ((contRot.mul continuous_const).mul (contRot (C:=U A) (n:=n)).star)
  have h (t) : F t ∈ unitary _ := by
    have sw : star w ∈ unitary _ := ⟨by rw [star_star,hw.2],by rw [star_star,hw.1]⟩
    have sr : star (rot (U A) n t) ∈ unitary _ :=
      ⟨by rw [star_star,(uRot t).2],by rw [star_star,(uRot t).1]⟩
    exact mul_mem (uB hw (one_mem _))
      (mul_mem (mul_mem (uRot t) (uB sw (one_mem _))) sr)
  refine ⟨fun t => F t * B x I * star (F t),(c.mul continuous_const).mul c.star,?_,?_,
    fun t => rel_conj (rel_B a rel_one) (h t)⟩
  · simp [F,I,Bmul,hw.2,Bone]
  · simp [F,I,Jconj,Bmul,Bstar,hw.1]

def uTheory (A : Type u) [NonUnitalCStarAlgebra A] : Theory (U A) where
  P := Rel
  d := fun _ => 1
  R := H
  pd := fun _ => rel_one
  dd := fun _ _ => Bone
  pb := rel_B
  refl := h_refl
  symm := h_symm
  trans := h_trans
  rb := h_B
  perm := perm_path

def adjoint (x : (uTheory A).Rep) : (uTheory A).Rep :=
  ⟨x.1,star x.2.val,rel_star x.2.property⟩

lemma inv_add (x : (uTheory A).Rep) :
    (uTheory A).plus ((uTheory A).q (adjoint x)) ((uTheory A).q x) =
      (uTheory A).q ((uTheory A).neutral 0) := by
  let T := uTheory A
  have h := product (rel_star (A:=A) (x:=x.2.val) x.2.property) x.2.property
  have a : star x.2.val * x.2.val = 1 := x.2.property.1.1
  rw [a,Bone] at h
  exact (Quot.sound (T.common (x:=T.sum (adjoint x) x) (y:=T.neutral (x.1+x.1)) rfl
    (h_symm h))).trans (T.neutral_zero _)

lemma inverse_exists (x : (uTheory A).Q) : ∃ y, (uTheory A).plus y x =
    (uTheory A).q ((uTheory A).neutral 0) := by
  obtain ⟨x⟩ := x
  exact ⟨_,inv_add x⟩

@[instance_reducible] def uGroup (A : Type u) [NonUnitalCStarAlgebra A] :
    AddCommGroup (uTheory A).Q := by
  letI := (uTheory A).mon
  letI : Neg (uTheory A).Q := ⟨fun x => (inverse_exists x).choose⟩
  exact { (uTheory A).mon with
    neg := Neg.neg
    zsmul := zsmulRec
    neg_add_cancel := fun x => (inverse_exists x).choose_spec }

lemma adj_neg (x : (uTheory A).Rep) : letI := uGroup A
    (uTheory A).q (adjoint x) = -(uTheory A).q x := by
  let _ := uGroup A
  exact eq_neg_of_add_eq_zero_left (inv_add x)

lemma u_pad (x : (uTheory A).Rep) (h : x.1 ≤ n) :
    ∃ hy : Rel ((uTheory A).pad h x.2.val),
      (uTheory A).S x ⟨n, _, hy⟩ := by
  let T := uTheory A
  have p : Rel (T.pad h x.2.val) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [T.pad_add]
    exact T.pb x.2.property (T.pd _)
  refine ⟨p,n,h,le_rfl,?_⟩
  dsimp only
  rw [Theory.pad_self]
  exact h_refl p

theorem unitaryGroup : Spec.unitaryGroup.{u} := by
  intro A _
  let T := uTheory A
  exact ⟨⟨T.equiv,uGroup A,fun x y => rel_B x.2.property y.2.property,
    fun _ _ => rfl, fun n _ => T.neutral_zero n, fun x => rel_star x.2.property,
    adj_neg, product, exchange, fun x _ h => u_pad x h⟩⟩

end IndexGeometry.AN10.StableOperations
