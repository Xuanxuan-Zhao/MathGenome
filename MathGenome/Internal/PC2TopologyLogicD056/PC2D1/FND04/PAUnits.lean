import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PAUnits
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase
import Mathlib.Tactic.Ring

namespace PC2D1.FND04.PAUnits
open Arithmetic HilbertSyntax PABase Function FirstOrder.Language
set_option maxHeartbeats 2000000
attribute [local simp] ez es ea eb ev eqn impn alln exn conjn len ltn
variable {M : Type} [(lang []).Structure M] [Nonempty M] [hm : Fact (Hilbert.Models PA M)]
include hm
local instance modelRing : CommSemiring M where
  add := A
  mul := B
  zero := Z
  one := S Z
  add_assoc := aa
  add_comm := ac
  zero_add := za
  add_zero := az
  mul_assoc := ba
  mul_comm := bc
  zero_mul := zb
  mul_zero := bz
  one_mul x := show B (S Z) x = x by rw [sb,zb,za]
  mul_one x := show B x (S Z) = x by rw [bsu,bz,za]
  left_distrib := dist
  right_distrib x y z := distR x y z
  nsmul := @nsmulRec M ⟨Z⟩ ⟨A⟩

def DivBy (g a : M) := ∃ q, a = q*g
def Cop (a b : M) := ∀ g, DivBy g a → DivBy g b → g = 1
def Comb (a b g : M) := ∃ u v w t : M, u*a + v*b = g + (w*a + t*b)
def Cong (a c b : M) := ∃ x y : M, a+x*b = c+y*b
def UnitM (a b : M) := ∃ x, Cong (x*a) 1 b
def LargeM (l k d : M) := R k d ∧ ∀ t, R Z t → D t l → DivBy t d
def ModM (i d : M) := 1 + (i+1)*d

variable {a b c g k l d i j : M}
theorem remComb {q r : M} (hg : Comb a b g) (hc : Comb a b c)
    (e : c = q*g+r) : Comb a b r := by
  obtain ⟨u,v,w,t,h⟩ := hg
  obtain ⟨x,y,z,s,f⟩ := hc
  refine ⟨x+q*w,y+q*t,z+q*u,s+q*v,?_⟩
  calc
    _ = x*a+y*b + q*(w*a+t*b) := by ring
    _ = r + (z*a+s*b) + q*(u*a+v*b) := by rw [h,f,e]; ring
    _ = _ := by ring

theorem positive (h : a ≠ Z) : R Z a :=
  (splitD (botD a)).resolve_right (Ne.symm h)

theorem bezoutM (ha : R Z a) (hc : Cop a b) : Comb a b 1 := by
  have ca : Comb a b a := ⟨1,0,0,0,by simp⟩
  have cb : Comb a b b := ⟨0,1,0,0,by simp⟩
  let f := Formula.conj (Arithmetic.lt zero (v 2)) (combination (v 0) (v 1) (v 2))
  let y := max 2 (f.fv.sup id) + 1
  have hy : y ∉ f.fv := by
    intro h
    exact Nat.not_succ_le_self _ (le_trans (Finset.le_sup (f := id) h) (le_max_right 2 _))
  obtain ⟨g,⟨pg,cg⟩,minimal⟩ := minimumWitness f 2 y hy
    (Nat.ne_of_lt (Nat.lt_succ_of_le (le_max_left _ _))) (update (fun _ => a) 1 b)
    (fun m => R Z m ∧ Comb a b m) (by intro m; simp [f,combination,Comb]; intro; rfl)
    a ⟨ha,ca⟩
  have dvdC (m : M) (cm : Comb a b m) : DivBy g m := by
    obtain ⟨q,_,r,_,e,lt⟩ := hasDiv g pg m
    have hr : r = Z := by
      by_contra hn
      exact minimal r lt ⟨positive hn,remComb cg cm e⟩
    exact ⟨q,by rw [hr,az] at e; exact e⟩
  exact hc g (dvdC a ca) (dvdC b cb) ▸ cg

theorem inverseM (ha : R Z a) (hb : R Z b) (hc : Cop a b) :
    ∃ r, R r b ∧ Cong (r*a) 1 b := by
  obtain ⟨u,v,w,t,e⟩ := bezoutM ha hc
  have h : D w (u+w*b) := by
    have h' : D (1*w) (b*w) := timesD w hb
    rw [one_mul,mul_comm] at h'
    exact transD h' ⟨u,rfl⟩
  obtain ⟨n,hn⟩ := h
  change n+w = u+w*b at hn
  obtain ⟨q,_,r,_,eqr,lt⟩ := hasDiv b hb n
  change n = q*b+r at eqr
  refine ⟨r,lt,v+q*a,t+w*a,?_⟩
  apply cancel _ _ (w*a)
  change r*a+(v+q*a)*b+w*a = 1+(t+w*a)*b+w*a
  calc
    _ = (n+w)*a+v*b := by rw [eqr]; ring
    _ = u*a+v*b+w*a*b := by rw [hn]; ring
    _ = _ := by rw [e]; ring

theorem productM (h : UnitM a b) (h' : UnitM c b) : UnitM (a*c) b := by
  obtain ⟨x,u,v,e⟩ := h
  obtain ⟨y,s,t,f⟩ := h'
  refine ⟨x*y,u*(y*c)+s,v*(y*c)+t,?_⟩
  calc
    _ = (x*a+u*b)*(y*c)+s*b := by ring
    _ = y*c+s*b+v*(y*c)*b := by rw [e]; ring
    _ = _ := by rw [f]; ring

theorem largeM (k : M) : ∀ l, ∃ d, LargeM l k d := by
  refine ind largeBody 0 (fun _ => k) (fun l => ∃ d, LargeM l k d)
    (by intro m; simp [largeBody,large,divides]; rfl) ?_ ?_
  · exact ⟨S k,reflD _,fun t ht ht' => (excl ht ht').elim⟩
  intro l ih
  obtain ⟨d,hd,h⟩ := ih
  refine ⟨B d (S l),transD hd ?_,?_⟩
  · rw [bsu]
    exact ⟨_,rfl⟩
  intro t ht htl
  rcases splitD htl with lt|eq
  · obtain ⟨q,e⟩ := h t ht (succD.mp lt)
    refine ⟨q*S l,?_⟩
    change d*S l = _
    rw [e]; ring
  · exact ⟨d,by rw [eq]; rfl⟩

theorem dvdDiff (h : DivBy g (a+b)) (k : DivBy g b) : DivBy g a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  rcases totalD q p with ⟨t,ht⟩|le
  · refine ⟨t,cancel _ _ b ?_⟩
    change t+q = p at ht
    change a+b = t*g+b
    rw [hp,← ht,add_mul,← hq]
  · have hle : D (a+b) b := by rw [hp,hq]; exact timesD g le
    have e : a = Z := anti ((plusD a Z b).mp (by rw [za]; exact hle)) (botD _)
    exact ⟨0,by rw [zero_mul]; exact e⟩

theorem dvdScale (t : M) (h : DivBy g a) : DivBy g (t*a) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨t*q,(mul_assoc _ _ _).symm⟩

theorem dvdOne (h : DivBy g 1) : g = 1 := by
  obtain ⟨q,e⟩ := h
  have hq : R Z q := positive (by
    intro h
    rw [show q = 0 from h,zero_mul] at e
    exact nz Z e)
  have hg : R Z g := positive (by
    intro h
    rw [show g = 0 from h,mul_zero] at e
    exact nz Z e)
  apply anti _ hg
  have le : D (1*g) (q*g) := timesD g hq
  rwa [one_mul,← e] at le

theorem pairM (hl : LargeM l k d) (hij : R i j) (hj : R j l) :
    Cop (ModM i d) (ModM j d) := by
  intro g hi h
  obtain ⟨n,en⟩ := weakR hij
  change n+i = j at en
  have pn : R Z n := positive (by
    intro hn
    have e : i = j := by rw [hn] at en; exact (za i).symm.trans en
    exact excl hij (e ▸ reflD _))
  have nl : D n l := transD (y := j) ⟨i,by rw [ac]; exact en⟩ (weakR hj)
  have nd : DivBy g (n*d) := by
    apply dvdDiff _ hi
    rw [show n*d+ModM i d = ModM j d by unfold ModM; rw [← en]; ring]
    exact h
  obtain ⟨t,et⟩ := hl.2 n pn nl
  have dd : DivBy g (d*d) := by
    have f := dvdScale t nd
    rwa [← mul_assoc,← et] at f
  have gd : DivBy g d := by
    apply dvdDiff _ (dvdScale (i+1) dd)
    rw [show d+(i+1)*(d*d) = d*ModM i d by unfold ModM; ring]
    exact dvdScale d hi
  exact dvdOne (dvdDiff hi (dvdScale (i+1) gd))

omit hm in
theorem bezout : Expected.bezout := by
  apply prove
  intro N _ _ h η
  simp [-forall_exists_index, -and_imp, bezoutBody,primeTo,divides,one,combination]
  exact fun ha _ hc => bezoutM ha hc

omit hm in
theorem inverse : Expected.inverse := by
  apply prove
  intro N _ _ h η
  simp [-forall_exists_index, -and_imp, inverseBody,primeTo,divides,one,congruent]
  exact fun ha hb hc => inverseM ha hb hc

omit hm in
theorem product : Expected.product := by
  apply prove
  intro N _ _ h η
  simp [-forall_exists_index, -and_imp, productBody,unitMod,congruent,one]
  exact fun hu hv => productM hu hv

omit hm in
theorem largeExists : Expected.largeExists := by
  apply prove
  intro N _ _ h η
  simp [-forall_exists_index, -and_imp, largeBody,large,divides]
  exact largeM (η 1) (η 0)

omit hm in
theorem pairwise : Expected.pairwise := by
  apply prove
  intro N _ _ h η
  simp [-forall_exists_index, -and_imp, pairBody,large,divides,modAt,one,primeTo]
  exact fun hk hl hi hj => pairM (l := η 0) (k := η 1) (d := η 2) ⟨hk,hl⟩ hi hj

end PC2D1.FND04.PAUnits
