import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation
noncomputable section
open CategoryTheory P202Specs.SingularChains
universe w
namespace IndexGeometry.TOP05.OddDescent
open ProductSpec OddDiagonalSpec OddDiagonal OddEvaluation OddDescentSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n : ℕ} {X Y : TopCat.{w}} [Fact p.Prime]

variable (a : Co X n (ZMod p))
abbrev V (F : Functional X p) (l : Word X) := F (pureWord l)
/-- Every slot separately lies in the span of a and da. -/
def Nice (F : Functional X p) : Prop :=
  ∀ l r : Word X, ∃ x y : ZMod p, ∀ c : Cell X,
    V F (l ++ c :: r) = evalCell a c * x + evalCell (d a) c * y

def R (F : Functional X p) := F.comp (t X)
def D (F : Functional X p) := F.comp (t X - 1)
def N (F : Functional X p) := F.comp (∑ i ∈ Finset.range p, t X ^ i)

lemma rot (F : Functional X p) (c : Cell X) (l : Word X) :
    V (R F) (c :: l) = (-1 : ZMod p)^(c.1 * degree l) * V F (l ++ [c]) := by
  simp only [V,R,LinearMap.comp_apply,t,pureWord,extend_single,rotateWord,map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma degree_of {c : Cell X} (h : evalCell a c ≠ 0) : c.1 = n := by
  by_contra e
  simp [evalCell,e] at h

lemma niceR {F : Functional X p} (h : Nice a F) : Nice a (R F) := by
  rintro (_ | ⟨b,l⟩) r
  · obtain ⟨x,y,e⟩ := h r []
    refine ⟨(-1)^(n * degree r)*x,(-1)^((n+1)*degree r)*y,fun c => ?_⟩
    rw [List.nil_append,rot,e]
    by_cases u : evalCell a c = 0
    · by_cases v : evalCell (d a) c = 0
      · simp [u,v]
      rw [degree_of _ v,u]; ring
    have v : evalCell (d a) c = 0 := by simp [evalCell,degree_of _ u]
    rw [degree_of _ u,v]; ring
  · obtain ⟨x,y,e⟩ := h l (r ++ [b])
    let s := fun k => (-1 : ZMod p)^(b.1 * (degree l + (k + degree r)))
    refine ⟨s n*x,s (n+1)*y,fun c => ?_⟩
    rw [List.cons_append,rot,List.append_assoc,List.cons_append,e,degree_append,degree_cons]
    change s c.1 * _ = _
    by_cases u : evalCell a c = 0
    · by_cases v : evalCell (d a) c = 0
      · simp [u,v]
      rw [degree_of _ v,u]; ring
    have v : evalCell (d a) c = 0 := by simp [evalCell,degree_of _ u]
    rw [degree_of _ u,v]; ring

lemma niceD {F : Functional X p} (h : Nice a F) : Nice a (D F) := by
  intro l r
  obtain ⟨x,y,e⟩ := niceR a h l r
  obtain ⟨u,v,g⟩ := h l r
  refine ⟨x-u,y-v,fun c => ?_⟩
  have eq : D F = R F - F := by ext; simp [D,R]
  rw [eq,show V (R F - F) _ = V (R F) (l ++ c::r) - V F (l ++ c::r) from rfl,e,g]
  ring

lemma niceN {F : Functional X p} (h : Nice a F) : Nice a (N F) := by
  intro l r
  have H (i : ℕ) : Nice a (F.comp (t X ^ i)) := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ]; exact niceR a ih
  choose x y e using fun i => H i l r
  refine ⟨∑ i ∈ Finset.range p, x i,∑ i ∈ Finset.range p, y i,fun c => ?_⟩
  simp only [V,LinearMap.comp_apply] at e
  simp only [N,V,LinearMap.comp_apply,LinearMap.sum_apply,map_sum,e,Finset.sum_add_distrib,
    Finset.mul_sum]

variable (s : Simplex X (n+1))
def B : Cell X := ⟨n+1,s⟩
def β := (evalCell (d a) (B s))⁻¹
@[simp] lemma aB : evalCell a (B s) = 0 := by simp [B,evalCell]
/-- Contract the first slot using the simplex s, normalized by the inverse of da(s). -/
def H (F : Functional X p) : Functional X p :=
  extend fun l => match l with
    | [] => 0
    | c::r => evalCell a c * β a s * V F (B s :: r)

@[simp] lemma Hcons (F : Functional X p) (c : Cell X) (l : Word X) :
    V (H a s F) (c::l) = evalCell a c * β a s * V F (B s::l) := by
  simp [V,H,pureWord]

lemma niceH {F : Functional X p} (h : Nice a F) : Nice a (H a s F) := by
  rintro (_ | ⟨b,l⟩) r
  · exact ⟨β a s * V F (B s::r),0,fun c => by simp [mul_assoc]⟩
  obtain ⟨x,y,e⟩ := h (B s::l) r
  refine ⟨evalCell a b * β a s * x,evalCell a b * β a s * y,fun c => ?_⟩
  rw [List.cons_append,Hcons,← List.cons_append,e]; ring

/-- G k is the cyclic sum of the functional at index p − 1 − 2k.
The two successive contractions below use the difference and then the norm. -/
def G : ℕ → Functional X p
  | 0 => N (H a s (evaluate (d a)))
  | k+1 => N (H a s (D (H a s (G k))))

lemma niceBase : Nice a (evaluate (d a)) := by
  intro l r
  refine ⟨0,(l.map (evalCell (d a))).prod * (r.map (evalCell (d a))).prod,fun c => ?_⟩
  simp [evaluate,V,pureWord]; ring

lemma niceG (k : ℕ) : Nice a (G a s k) := by
  induction k with
  | zero => exact niceN a (niceH a s (niceBase a))
  | succ k ih => exact niceN a (niceH a s (niceD a (niceH a s ih)))

lemma firstEval {F : Functional X p} {l : Word X} {x y : ZMod p}
    (e : ∀ c, V F (c::l) = evalCell a c*x + evalCell (d a) c*y) (c : Cell X) :
    F (firstD l c) = evalCell (d a) c * x := by
  rcases c with ⟨_|j,u⟩
  · simp [firstD,evalCell]
  rw [first_front]
  have E : F.comp ((front j).flip (pureWord l)) =
      x • (extend fun v => evalCell a ⟨j,v⟩) +
      y • (extend fun v => evalCell (d a) ⟨j,v⟩) := by
    apply on_basis
    intro v
    change F (front j (gen v) _) = _
    rw [front_gen,prepend_pure]
    simpa [V,mul_comm] using e ⟨j,v⟩
  change (F.comp ((front j).flip (pureWord l))) _ = _
  rw [E,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have K {i : ℕ} (b : Co X i (ZMod p)) :
      (extend fun v => evalCell b ⟨j,v⟩) (OddDiagonal.bd X j (gen u)) = evalCell (d b) ⟨j+1,u⟩ := by
    by_cases ej : j = i
    · subst j
      have U : (extend fun v => evalCell b ⟨i,v⟩) = b := by
        apply on_basis; intro v; simp [evalCell]
      rw [U]; simp [evalCell,ProductSpec.d,OddDiagonal.bd,gen]
    have U : (extend fun v => evalCell b ⟨j,v⟩) = 0 := by
      apply on_basis; intro v; simp [evalCell,ej]
    rw [U]; simp [evalCell,ej]
  have hc : d (d a) = 0 := by
    unfold ProductSpec.d
    rw [LinearMap.comp_assoc,P202.SingularChains.boundary_squared,LinearMap.comp_zero]
  rw [K,K,hc]
  simp [evalCell,mul_comm]

def Closed (F : Functional X p) : Prop :=
  ∀ l : Word X, l.length = p → F (dT X (pureWord l)) = 0

lemma Hprepend (F : Functional X p) (c : Cell X) (z : Tensor X) :
    H a s F (prepend c z) = evalCell a c * β a s * F (prepend (B s) z) := by
  suffices h : (H a s F).comp (prepend c) =
      (evalCell a c * β a s) • F.comp (prepend (B s)) from DFunLike.congr_fun h z
  apply on_basis
  intro l
  change H a s F (prepend c (pureWord l)) = _ * F (prepend _ (pureWord l))
  rw [prepend_pure,prepend_pure]; exact Hcons a s F c l

/-- On a closed functional in the two-letter span, H is a right inverse to coboundary. -/
lemma primitive (hs : evalCell (d a) (B s) ≠ 0) {F : Functional X p}
    (h : Nice a F) (hc : Closed F) {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) :
    H a s F (dT X z) = F z := by
  refine piece_induction hz (P := fun v => H a s F (dT X v) = F v)
    (by simp) ?_ (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])
  rintro (_ | ⟨c,l⟩) hl _
  · have := (Fact.out : p.Prime).pos; simp at hl; omega
  obtain ⟨x,y,e⟩ := h [] l
  simp only [List.nil_append] at e
  have e' := hc (B s :: l) hl
  rw [d_pure,boundaryWord,map_add,firstEval a e,map_zsmul] at e'
  have he : ∀ b, V (H a s F) (b::l) =
      evalCell a b * (β a s * V F (B s::l)) + evalCell (d a) b * 0 := by
    intro b; simp [mul_assoc]
  change H a s F _ = V F (c::l)
  rw [d_pure,boundaryWord,map_add,firstEval a he,map_zsmul,Hprepend,e,e,aB]
  simp only [B, pow_succ,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at e' ⊢
  by_cases g : evalCell a c = 0
  · simp only [g,β,B,zero_mul,zero_add]
    have hi := inv_mul_cancel₀ hs
    unfold B at hi
    linear_combination (evalCell (d a) c * y) * hi
  rw [degree_of _ g]
  unfold β B
  have hi := inv_mul_cancel₀ hs
  unfold B at hi
  linear_combination
    -(evalCell a c * (evalCell (d a) (⟨n+1,s⟩ : Cell X))⁻¹) * e' +
      (evalCell a c * x + evalCell (d a) c * y) * hi


def C : ZMod p := (-1)^(n+1) * β a s ^ 2

/-- Sum over adjacent pairs on a line. Replace the pair by two copies of B,
weighting by the two evaluations and the signed normalization C. -/
def Q (f : Word X → ZMod p) : Word X → ZMod p
  | [] => 0
  | c::l => (match l with
    | [] => 0
    | b::r => C a s * evalCell a c * evalCell a b * f (B s::B s::r)) +
    Q (fun r => f (c::r)) l

lemma Qcons (f : Word X → ZMod p) (c : Cell X) (l : Word X) :
    Q a s f (c::l) = (match l with
    | [] => 0
    | b::r => C a s * evalCell a c * evalCell a b * f (B s::B s::r)) +
    Q a s (fun r => f (c::r)) l := by cases l <;> rfl

def P (f : Word X → ZMod p) : ℕ → Word X → ZMod p
  | 0 => f
  | k+1 => Q a s (P f k)

lemma Qadd (f g : Word X → ZMod p) (x : ZMod p) (l : Word X) :
    Q a s (fun r => f r + x*g r) l = Q a s f l + x * Q a s g l := by
  induction l generalizing f g with
  | nil => simp [Q]
  | cons c l ih =>
    rw [Qcons,Qcons a s f,Qcons a s g,ih (fun r => f (c::r)) (fun r => g (c::r))]
    cases l <;> dsimp <;> ring

lemma Qzero (l : Word X) : Q a s (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [Qcons,ih]; cases l <;> simp

lemma PB (f : Word X → ZMod p) (k : ℕ) (l : Word X) :
    P a s f k (B s::l) = P a s (fun r => f (B s::r)) k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [P,Qcons,show (fun r => P a s f k (B s::r)) = _ from funext ih]
    cases l <;> simp only [aB,mul_zero,zero_mul,zero_add,P]

def edge (f : Word X → ZMod p) : Word X → ZMod p
  | [] => 0
  | c::r => evalCell a c * f r

lemma Qedge (f : Word X → ZMod p) (l : Word X) :
    Q a s (edge a f) l = edge a (Q a s f) l := by
  cases l with
  | nil => rfl
  | cons c l =>
    rw [Qcons,edge]
    have e := Qadd a s (fun _ => 0) f (evalCell a c) l
    simp only [Qzero,zero_add] at e
    simp only [edge,e]
    cases l <;> simp

/-- Separate the first edge. If it is used, it can occur in any of k+1 positions
in the ordered selection. Repeated and overlapping edges vanish since a(B) = 0. -/
lemma Pcons (f : Word X → ZMod p) (k : ℕ) (c : Cell X) (l : Word X) :
    P a s f (k+1) (c::l) = P a s (fun r => f (c::r)) (k+1) l +
      ((k+1 : ℕ) : ZMod p) * C a s * evalCell a c *
        edge a (P a s (fun r => f (B s::B s::r)) k) l := by
  induction k generalizing l with
  | zero =>
    cases l <;> simp [P,edge,Q]; ring
  | succ k ih =>
    rw [P,Qcons,funext ih,Qadd,Qedge]
    simp only [← P.eq_2]
    cases l with
    | nil => simp [edge]
    | cons b l =>
      simp only [edge,PB,Nat.cast_add,Nat.cast_one]
      ring

lemma Pshort (f : Word X → ZMod p) (k : ℕ) (l : Word X) (h : l.length < 2*k) :
    P a s f k l = 0 := by
  induction l using List.twoStepInduction generalizing f k with
  | nil => cases k with
    | zero => omega
    | succ k => rfl
  | singleton c =>
    cases k with
    | zero => omega
    | succ k => simp [P,Q]
  | cons_cons c b l ih ih' =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [Pcons,edge,ih _ k (by omega),ih' b _ (k+1) (by simp; omega)]
      ring

lemma Pfull (f : Word X → ZMod p) (k : ℕ) (l : Word X) (h : l.length = 2*k) :
    P a s f k l = k.factorial * C a s ^ k * (l.map (evalCell a)).prod *
      f (List.replicate (2*k) (B s)) := by
  induction k generalizing l f with
  | zero =>
    simp at h
    simp [P,h]
  | succ k ih =>
    rcases l with _ | ⟨c, _ | ⟨b,l⟩⟩
    · simp at h
    · simp at h; omega
    simp only [List.length_cons] at h
    rw [Pcons,Pshort _ _ _ _ _ (by simp; omega),edge,ih _ _ (by omega),
      Nat.factorial_succ,Nat.cast_mul,pow_succ,show 2*(k+1)=2*k+2 by omega]
    simp only [List.map_cons,List.prod_cons,List.replicate_succ]
    ring


omit [Fact p.Prime] in
lemma powPiece {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) (i : ℕ) :
    (t X ^ i) z ∈ piece X p m := by
  induction i with
  | zero => exact hz
  | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_piece ih

lemma fixedG (_ho : Odd p) (k : ℕ) {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) :
    G a s k (t X z) = G a s k z := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  cases k with
  | zero =>
    rw [G,N,LinearMap.comp_apply]
    change H a s (evaluate (d a)) (((∑ i ∈ Finset.range p, t X ^ i) * (t X - 1)) z) = 0
    rw [geom_sum_mul,LinearMap.sub_apply,period hz,Module.End.one_apply,sub_self,map_zero]
  | succ k =>
    rw [G,N,LinearMap.comp_apply]
    change H a s (D (H a s (G a s k))) (((∑ i ∈ Finset.range p, t X ^ i) * (t X - 1)) z) = 0
    rw [geom_sum_mul,LinearMap.sub_apply,period hz,Module.End.one_apply,sub_self,map_zero]

lemma fixedPow (ho : Odd p) (k : ℕ) {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) (i : ℕ) :
    G a s k ((t X ^ i) z) = G a s k z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',Module.End.mul_apply,fixedG a s ho k (powPiece hz i),ih]

lemma dPow (z : Tensor X) (i : ℕ) :
    (t X ^ i) (dT X z) = dT X ((t X ^ i) z) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,d_rotate]

lemma closedD (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0)
    (k : ℕ) (hc : Closed (G a s k)) : Closed (D (H a s (G a s k))) := by
  intro l hl
  have hz := piece_pure l hl rfl
  rw [D,LinearMap.comp_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,← d_rotate,
    primitive a s hs (niceG a s k) hc (rotate_piece hz),primitive a s hs (niceG a s k) hc hz,
    fixedG a s ho _ hz,sub_self]

lemma closedBase : Closed (evaluate (d a)) := by
  intro l _
  apply eval_d
  unfold ProductSpec.d
  rw [LinearMap.comp_assoc,P202.SingularChains.boundary_squared,LinearMap.comp_zero]

lemma closedG (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0)
    (k : ℕ) : Closed (G a s k) := by
  induction k with
  | zero =>
    intro l hl
    have hz := piece_pure l hl rfl
    rw [G,N,LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
    simp only [dPow,fun i => primitive a s hs (niceBase a) (closedBase a) (powPiece hz i)]
    rw [← map_sum,← LinearMap.sum_apply]
    exact eval_step ho (d a) 1 hz
  | succ k ih =>
    intro l hl
    have hz := piece_pure l hl rfl
    have h := closedD a s ho hs k ih
    have u := niceD a (niceH a s (niceG a s k))
    rw [G,N,LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
    simp only [dPow,fun i => primitive a s hs u h (powPiece hz i)]
    rw [← map_sum,← LinearMap.sum_apply,D,LinearMap.comp_apply]
    change H a s (G a s k) (((t X - 1) * (∑ i ∈ Finset.range p, t X ^ i)) (pureWord l)) = 0
    rw [mul_geom_sum,LinearMap.sub_apply,period hz,Module.End.one_apply,sub_self,map_zero]

def O (k : ℕ) := H a s (D (H a s (G a s k)))

/-- Two contractions across the signed cyclic difference give the first edge. -/
lemma pair (ho : Odd p) (k : ℕ) (c b : Cell X) (l : Word X)
    (hl : (c::b::l).length = p) :
    V (O a s k) (c::b::l) = C a s * evalCell a c * evalCell a b *
      V (G a s k) (B s::B s::l) := by
  have eq (F : Functional X p) (w : Word X) : V (D F) w = V (R F) w - V F w := by
    simp [V,D,R]
  rw [O,Hcons,eq,rot,Hcons,aB,zero_mul,zero_mul,sub_zero,List.cons_append,Hcons]
  by_cases h : evalCell a b = 0
  · simp [h]
  have e : V (G a s k) (B s::B s::l) = V (R (G a s k)) (B s::B s::l) :=
    (fixedG a s ho k (piece_pure (B s::B s::l) hl rfl)).symm
  rw [e,rot,List.cons_append,degree_cons,degree_cons,degree_of _ h]
  have sign : (-1 : ZMod p)^((n+1)*(n+degree l)) =
      (-1)^(n+1) * (-1)^((n+1)*(n+1+degree l)) := by
    rw [← pow_add,show n+1+(n+1)*(n+1+degree l) = (n+1)*(n+degree l)+2*(n+1) by ring,
      pow_add,pow_mul _ 2,neg_one_sq,one_pow,mul_one]
  change _ * ((-1 : ZMod p)^((n+1)*(n+degree l)) * _) = _
  rw [sign,C]
  unfold B
  ring


lemma splitPair (ho : Odd p) (k : ℕ) (w : Word X) (c b : Cell X) (l : Word X)
    (hl : (w ++ c::b::l).length = p) :
    O a s k ((t X ^ w.length) (pureWord (w ++ c::b::l))) =
      C a s * evalCell a c * evalCell a b * V (G a s k) (w ++ B s::B s::l) := by
  rw [t_block,map_zsmul,zsmul_eq_mul]
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,List.cons_append]
  change _ * V (O a s k) _ = _
  rw [pair a s ho _ _ _ _ (by simp at hl ⊢; omega)]
  by_cases hc : evalCell a c = 0
  · simp [hc]
  by_cases hb : evalCell a b = 0
  · simp [hb]
  have e := fixedPow a s ho k (piece_pure (w ++ B s::B s::l)
    (show (w ++ B s::B s::l).length = p by simpa using hl) rfl) w.length
  rw [t_block,map_zsmul,zsmul_eq_mul] at e
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,List.cons_append] at e
  unfold V
  rw [← e,degree_cons,degree_cons,degree_of _ hc,degree_of _ hb]
  have g : degree (B s::B s::l) = n+(n+degree l)+2 := by simp [B]; omega
  rw [g,Nat.mul_add _ _ 2,pow_add,pow_mul _ _ 2]
  rw [← pow_mul,Nat.mul_comm _ 2,pow_mul _ 2,neg_one_sq,one_pow]
  ring

/-- The initial B breaks the cycle into a line, since edges incident to B vanish. -/
lemma line (ho : Odd p) (k : ℕ) (w l : Word X) (hl : (B s :: w ++ l).length = p) :
    (∑ i ∈ Finset.range l.length,
      O a s k ((t X ^ ((B s::w).length+i)) (pureWord ((B s::w) ++ l)))) =
    Q a s (fun r => V (G a s k) ((B s::w) ++ r)) l := by
  induction l generalizing w with
  | nil => simp [Q]
  | cons c l ih =>
    rw [List.length_cons,Finset.sum_range_succ',Qcons]
    have g := ih (w ++ [c]) (by simpa using hl)
    simp only [List.cons_append,List.append_assoc,List.length_append,
      List.length_cons,List.length_nil,Nat.add_succ,Nat.succ_add,Nat.add_zero,List.nil_append] at g ⊢
    rw [g,add_comm]
    congr 1
    cases l with
    | nil =>
      have u := t_block (B s::w) [c]
      rw [List.cons_append,List.length_cons] at u
      rw [u,map_zsmul,List.singleton_append]
      have v := pair a s ho k c (B s) w (by simpa using hl)
      simp [V,aB] at v
      rw [v,smul_zero]
    | cons b l =>
      exact splitPair a s ho k (B s::w) c b l hl

lemma Qcongr {f g : Word X → ZMod p} (l : Word X)
    (e : ∀ r : Word X, r.length = l.length → f r = g r) :
    Q a s f l = Q a s g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons c l ih =>
    rw [Qcons,Qcons,ih (f := fun r => f (c::r)) (g := fun r => g (c::r))
      (fun r hr => e _ (by simp [hr]))]
    cases l with
    | nil => rfl
    | cons b l => dsimp only; rw [e (B s::B s::l) (by simp)]

lemma Gline (ho : Odd p) (k : ℕ) (l : Word X) (hl : l.length+1 = p) :
    V (G a s k) (B s::l) =
      P a s (fun r => V (G a s 0) (B s::r)) k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [P]
    have e := line a s ho k [] l hl
    have eq : V (O a s k) (B s::l) = 0 := by simp [O]
    change N (O a s k) (pureWord (B s::l)) = _
    rw [N,LinearMap.comp_apply,LinearMap.sum_apply,map_sum,show Finset.range p = Finset.range (l.length+1) by rw [hl],Finset.sum_range_succ',
      pow_zero,Module.End.one_apply,show O a s k (pureWord (B s::l)) = 0 from eq,add_zero]
    simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,zero_add,
      Nat.add_comm 1] at e
    rw [e]
    exact Qcongr a s l fun r hr => ih r (hr ▸ hl)


lemma top (hs : evalCell (d a) (B s) ≠ 0) :
    H a s (evaluate (d a)) = firstPrimitive a := by
  apply on_basis
  intro l
  cases l with
  | nil => simp [H,firstPrimitive]
  | cons c l =>
    simp only [H,extend_single,firstPrimitive,V,pureWord,evaluate,List.map_cons,List.prod_cons,β]
    have hi := inv_mul_cancel₀ hs
    linear_combination (evalCell a c * (l.map (evalCell (d a))).prod) * hi

lemma singleHead (hs : evalCell (d a) (B s) ≠ 0) (c : Cell X) (q : ℕ) (hq : q+1=p) :
    V (G a s 0) (c :: List.replicate q (B s)) =
      evalCell a c * evalCell (d a) (B s) ^ q := by
  rw [V,G,top a s hs,N,LinearMap.comp_apply,LinearMap.sum_apply,map_sum,
    show Finset.range p = Finset.range (q+1) by rw [hq],Finset.sum_range_succ']
  have g (i : ℕ) (hi : i ∈ Finset.range q) :
      firstPrimitive a ((t X ^ (i+1)) (pureWord (c :: List.replicate q (B s)))) = 0 := by
    rw [Finset.mem_range] at hi
    have u := t_block (c :: List.replicate i (B s)) (B s :: List.replicate (q-i-1) (B s))
    rw [List.length_cons,List.length_replicate,List.cons_append,← List.replicate_succ,
      ← List.replicate_add,show i+(q-i-1+1)=q by omega] at u
    rw [u,map_zsmul,List.replicate_succ,List.cons_append]
    simp [firstPrimitive,pureWord]
  rw [Finset.sum_eq_zero g,zero_add,pow_zero,Module.End.one_apply]
  simp [firstPrimitive,evaluate,pureWord]

lemma single (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0) (c : Cell X)
    (i q : ℕ) (h : 2*i+q+1=p) :
    V (G a s 0) (List.replicate (2*i) (B s) ++ c :: List.replicate q (B s)) =
      evalCell a c * evalCell (d a) (B s) ^ (p-1) := by
  let w := List.replicate (2*i) (B s)
  let l := c :: List.replicate q (B s)
  have e := fixedPow a s ho 0 (piece_pure (w ++ l)
    (show (w ++ l).length = p by simp [w,l]; omega) rfl) w.length
  rw [t_block,map_zsmul,zsmul_eq_mul] at e
  have g : degree w = 2*(i*(n+1)) := by simp [w,degree,B,mul_assoc]
  rw [g,mul_assoc,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_mul,neg_one_sq,one_pow,one_mul] at e
  change V _ (w ++ l) = _
  rw [V,← e]
  unfold w l
  rw [List.cons_append,← List.replicate_add,show q+2*i = p-1 by omega]
  exact singleHead a s hs c _ (by omega)

/-- After k pairs there is one singleton. Separating the first edge gives
the factorial by induction, using the full tiling when the first slot is single. -/
lemma almost (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0) (i k : ℕ)
    (h : 2*i+2*k+1=p) (l : Word X) (hl : l.length=2*k+1) :
    P a s (fun r => V (G a s 0) (List.replicate (2*i) (B s) ++ r)) k l =
      (k+1).factorial * C a s ^ k * (l.map (evalCell a)).prod *
      evalCell (d a) (B s) ^ (p-1) := by
  induction k generalizing i l with
  | zero =>
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
    rw [P,show [c] = c::List.replicate 0 (B s) from rfl,
      single a s ho hs c i 0 (by omega)]
    simp
  | succ k ih =>
    rcases l with _ | ⟨c, _ | ⟨b,l⟩⟩
    · simp at hl
    · simp at hl
    simp only [List.length_cons] at hl
    have e : (fun r : Word X => V (G a s 0) (List.replicate (2*i) (B s) ++ B s::B s::r)) =
        (fun r => V (G a s 0) (List.replicate (2*(i+1)) (B s) ++ r)) := by
      funext r
      rw [Nat.mul_add,List.replicate_add,List.append_assoc]; rfl
    rw [Pcons,Pfull a s _ (k+1) (b::l) (by simp; omega),
      single a s ho hs c i _ h,edge,e,ih (i+1) (by omega) l (by omega),
      Nat.factorial_succ (k+1),pow_succ]
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

lemma bottom (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0)
    (k : ℕ) (hk : p = 2*k+3) (l : Word X) (hl : l.length = p) :
    V (O a s k) l = V (factor p n • evaluate a) l := by
  rcases l with _ | ⟨c, _ | ⟨b,l⟩⟩
  · simp at hl; omega
  · simp at hl; omega
  rw [pair a s ho k c b l hl,Gline a s ho k (B s::l) hl,PB]
  simp only [List.length_cons] at hl
  have e := almost a s ho hs 1 k (by omega) l (by omega)
  simp only [Nat.reduceMul,List.replicate_succ,List.replicate_zero,List.cons_append,
    List.nil_append] at e
  rw [e]
  simp only [V,evaluate,pureWord,extend_single,List.map_cons,List.prod_cons,
    LinearMap.smul_apply,smul_eq_mul,factor,show (p-1)/2=k+1 by omega]
  have h : β a s * evalCell (d a) (B s) = 1 := inv_mul_cancel₀ hs
  have h' : C a s ^ (k+1) * evalCell (d a) (B s) ^ (p-1) = (-1)^((n+1)*(k+1)) := by
    rw [C,show p-1=2*(k+1) by omega,pow_mul _ 2,mul_pow,mul_assoc,← mul_pow,← mul_pow _ _ 2,h,
      one_pow,one_pow,mul_one,pow_mul]
  rw [pow_succ] at h'
  linear_combination
    ((k+1).factorial : ZMod p) * evalCell a c * evalCell a b * (l.map (evalCell a)).prod * h'

/-- Count the slots on which da can contribute. -/
def mass (l : Word X) := (l.map fun c => if evalCell (d a) c = 0 then 0 else 1 : List ℕ).sum

def Bound (k : ℕ) (F : Functional X p) : Prop :=
  ∀ l : Word X, l.length = p → mass a l + k < p → V F l = 0

lemma boundH {k : ℕ} {F : Functional X p} (h : Bound a k F) :
    Bound a (k+1) (H a s F) := by
  rintro (_ | ⟨c,l⟩) hl hm
  · simp [V,H,pureWord]
  rw [Hcons,h (B s::l) hl,mul_zero]
  simp only [mass,List.map_cons,List.sum_cons] at hm ⊢
  split <;> omega

lemma boundR {k : ℕ} {F : Functional X p} (h : Bound a k F) :
    Bound a k (R F) := by
  rintro (_ | ⟨c,l⟩) hl hm
  · have := (Fact.out : p.Prime).pos; simp at hl; omega
  rw [rot,h _ (by simpa using hl) (by simpa [mass,add_comm,add_left_comm,add_assoc] using hm),
    mul_zero]

lemma boundO_aux {k : ℕ} {F : Functional X p} (h : Bound a k F) :
    Bound a (k+2) (H a s (D (H a s F))) := by
  apply boundH
  intro l hl hm
  have e : V (D (H a s F)) l = V (R (H a s F)) l - V (H a s F) l := by simp [V,D,R]
  rw [e,boundR a (boundH a s h) _ hl hm,boundH a s h _ hl hm,sub_zero]

lemma boundN {k : ℕ} {F : Functional X p} (h : Bound a k F) : Bound a k (N F) := by
  have u (i : ℕ) : Bound a k (F.comp (t X ^ i)) := by
    induction i with
    | zero => rw [pow_zero]; exact h
    | succ i hi => rw [pow_succ]; exact boundR a hi
  intro l hl hm
  change N F (pureWord l) = _
  rw [N,LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun i _ => u i l hl hm

lemma boundBase : Bound a 0 (evaluate (d a)) := by
    intro l hl hm
    have e : ∃ c ∈ l, evalCell (d a) c = 0 := by
      by_contra! g
      have u : mass a l = l.length := by
        unfold mass
        rw [List.map_congr_left (g := fun _ => (1 : ℕ)) (fun c hc => ite_eq_right (g c hc))]
        simp
      omega
    obtain ⟨c,hc,ec⟩ := e
    simp only [V,evaluate,pureWord,extend_single]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨c,hc,ec⟩)
lemma boundG (k : ℕ) : Bound a (2*k+1) (G a s k) := by
  induction k with
  | zero => exact boundN a (boundH a s (boundBase a))
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact boundN a (boundO_aux a s ih)

/-- Descend from the top, alternating the norm and the cyclic difference. -/
def rawF (j : ℕ) : Functional X p :=
  if j = p-1 then H a s (evaluate (d a))
  else if j % 2 = 0 then O a s ((p-3-j)/2) else H a s (G a s ((p-2-j)/2))

lemma rawRel (ho : Odd p) (f : Y ⟶ X) (hf : pull f (d a) = 0)
    (j : ℕ) (hj : j < p) (hj' : j ≠ 0)
    {m : ℕ} {z : Tensor Y} (hz : z ∈ piece Y p m) :
    rawF a s j (OddDiagonalSpec.push f z) = 0 := by
  refine piece_induction hz (P := fun v => rawF a s j (OddDiagonalSpec.push f v) = 0)
    (by simp) ?_ (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])
  intro l hl _
  have g (c : Cell Y) : evalCell (d a) (transport f c) = 0 := by
    have e : evalCell (d a) (transport f c) = evalCell (pull f (d a)) c := by
      rcases c with ⟨i,c⟩
      by_cases h : i = n+1
      · subst i
        simp [evalCell,transport,RelativeLaws.pull_single]
      simp [evalCell,transport,h]
    rw [e,hf]
    simp [evalCell]
  have u : mass a (l.map (transport f)) = 0 := by simp [mass,List.map_map,Function.comp_def,g]
  rw [push_pure,rawF]
  obtain ⟨r,hr⟩ := ho
  split_ifs
  · exact boundH a s (boundBase a) _ (by simpa) (by omega)
  · exact boundO_aux a s (boundG a s _) _ (by simpa) (by omega)
  · exact boundH a s (boundG a s _) _ (by simpa) (by omega)

lemma rawStep (ho : Odd p) (hs : evalCell (d a) (B s) ≠ 0)
    (j : ℕ) (hj : j < p-1) {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) :
    rawF a s (j+1) (step p j (t X) z) = rawF a s j (dT X z) := by
  have hp := ho
  obtain ⟨r,hr⟩ := hp
  by_cases h : j % 2 = 0
  · rw [rawF,ite_eq_right (by omega),ite_eq_right (by omega),rawF,ite_eq_right (by omega),ite_eq_left h,
      step,ite_eq_left h,show (p-2-(j+1))/2 = (p-3-j)/2 by omega,O,
      primitive a s hs (niceD a (niceH a s (niceG a s _)))
        (closedD a s ho hs _ (closedG a s ho hs _)) hz]
    rfl
  rw [show rawF a s j = H a s (G a s ((p-2-j)/2)) by rw [rawF,ite_eq_right (by omega),ite_eq_right h],step,ite_eq_right h,
    primitive a s hs (niceG a s _) (closedG a s ho hs _) hz]
  by_cases e : j+1 = p-1
  · rw [rawF,ite_eq_left e,show (p-2-j)/2 = 0 by omega]
    rfl
  rw [rawF,ite_eq_right e,ite_eq_left (by omega),show (p-2-j)/2 = (p-3-(j+1))/2+1 by omega]
  rfl

lemma onPiece {F J : Functional X p}
    (h : ∀ l : Word X, l.length = p → V F l = V J l)
    {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) : F z = J z := by
  refine piece_induction hz (P := fun v => F v = J v) (by simp)
    (fun l hl _ => h l hl) (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])

lemma onBoundary {F J : Functional X p}
    (h : ∀ l : Word X, l.length = p → V F l = V J l)
    {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) : F (dT X z) = J (dT X z) := by
  refine piece_induction hz (P := fun v => F (dT X v) = J (dT X v)) (by simp)
    ?_ (fun _ _ u v => by simp [u,v]) (fun _ _ u => by simp [u])
  intro l hl hd
  rw [d_pure]
  cases m with
  | zero => rw [boundary_zero l hd,map_zero,map_zero]
  | succ m =>
    have g := boundary_piece l m hd
    rw [hl] at g
    exact onPiece h g

omit [Fact p.Prime] in
lemma stepPiece (j : ℕ) {m : ℕ} {z : Tensor X} (hz : z ∈ piece X p m) :
    step p j (t X) z ∈ piece X p m := by
  unfold step
  split
  · exact sub_mem (rotate_piece hz) hz
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => powPiece hz i

theorem descent : OddDescentSpec.result.{w} := by
  intro p hp ho n X a
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have odd := ho
  obtain ⟨m,hm⟩ := odd
  by_cases ha : d a = 0
  · let F : ℕ → Functional X p := fun j =>
      if j = 0 then factor p n • evaluate a else if j = p-1 then firstPrimitive a else 0
    have van (j : ℕ) (hj : j ≠ 0) {u : ℕ} {z : Tensor X} (hz : z ∈ piece X p u) :
        F j z = 0 := by
      change F j z = (0 : Functional X p) z
      apply onPiece _ hz
      intro l hl
      rcases l with _ | ⟨c,_ | ⟨b,l⟩⟩
      · simp at hl; omega
      · simp at hl; omega
      simp [F,hj,V,firstPrimitive,pureWord,ha,evaluate,evalCell]
      split <;> simp [evalCell]
    refine ⟨F,by simp [F],by simp [F,show p-1 ≠ 0 by omega],?_,?_⟩
    · intro j hj u z hz
      rw [van _ (by omega) (stepPiece j hz)]
      by_cases he : j = 0
      · subst j
        simp [F,eval_d a ha]
      simp [F,he,show j ≠ p-1 by omega]
    · intro Y f hf j hj hj' u z hz
      exact van _ hj' (push_piece f hz)
  have hex : ∃ s : Simplex X (n+1), evalCell (d a) (B s) ≠ 0 := by
    by_contra! h
    apply ha
    apply on_basis
    intro s
    simpa [evalCell,B] using h s
  obtain ⟨s,hs⟩ := hex
  let F : ℕ → Functional X p := fun j =>
    if j = 0 then factor p n • evaluate a else rawF a s j
  refine ⟨F,by simp [F],?_,?_,?_⟩
  · simp [F,show p-1 ≠ 0 by omega,rawF,top a s hs]
  · intro j hj u z hz
    rw [show F (j+1) = rawF a s (j+1) by simp [F],rawStep a s ho hs j hj hz]
    apply onBoundary _ hz
    intro l hl
    by_cases e : j = 0
    · subst j
      obtain _ | k := m
      · omega
      simpa [F,rawF,show 0 ≠ p-1 by omega,show (p-3)/2=k by omega] using
        bottom a s ho hs k (by omega) l hl
    simp [F,e]
  · intro Y f hf j hj hj' u z hz
    rw [show F j = rawF a s j by simp [F,hj']]
    exact rawRel a s ho f hf j (by simp at hj; omega) hj' hz

end IndexGeometry.TOP05.OddDescent

