import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalCyclicBase
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein

/-!
# The cyclic base of the universal cohomology calculation

We use the unnormalized bar complex. The two-step sum in `Bar.reduce` detects
cohomology by explicit integration, and concatenation computes cup products.
`Circle.pack` identifies tuples with simplices of the reduced linearization.
`Transport.comparison_exists` realizes this calculation on singular cochains
of the specified pair. The coefficient argument uses only representability
and the connecting-map formula, independently of the stable operations.
-/

noncomputable section
namespace IndexGeometry.TOP05.UniversalCyclicBase
open UniversalHomologySpec OddPowerSpec EMRepresentSpec
set_option maxHeartbeats 1000000
variable {p d : ℕ}

namespace Bar
open Finset
abbrev Tuple (p : ℕ) := List (ZMod p)
abbrev Co (p : ℕ) := Tuple p → ZMod p

def merge (a : ZMod p) : Tuple p → Tuple p
  | [] => []
  | b :: t => (a+b) :: t

def fixFirst (f : Co p) (a : ZMod p) : Co p := fun t => f (a :: t)

/-- Alternating sum of every face except the initial one, starting with sign +. -/
def rest (f : Co p) : Co p
  | [] => 0
  | a :: t => f (merge a t) - rest (fixFirst f a) t

def delta (f : Co p) : Co p
  | [] => 0
  | a :: t => f t - rest f (a :: t)

lemma rest_sub (f g : Co p) (l : Tuple p) :
    rest (f-g) l = rest f l - rest g l := by
  induction l generalizing f g with
  | nil => simp [rest]
  | cons a t ih =>
    rw [rest,rest,rest,show fixFirst (f-g) a = fixFirst f a - fixFirst g a from rfl,ih]
    simp only [Pi.sub_apply]
    abel

lemma delta_sub (f g : Co p) (l : Tuple p) :
    delta (f-g) l = delta f l - delta g l := by
  cases l <;> simp only [delta,rest_sub,Pi.sub_apply] <;> abel

lemma rest_merge (f : Co p) (a : ZMod p) (t : Tuple p) :
    rest (f ∘ merge a) t = rest f (merge a t) := by
  cases t with
  | nil => rfl
  | cons b t =>
    rw [merge,rest,rest,show fixFirst (f ∘ merge a) b = fixFirst f (a+b) from rfl]
    cases t <;> simp [merge,add_assoc]

lemma rest_sq (f : Co p) (l : Tuple p) : rest (rest f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a t ih =>
    have e : fixFirst (rest f) a = f ∘ merge a - rest (fixFirst f a) := by
      funext u; simp [fixFirst,rest]
    rw [rest,e,rest_sub,rest_merge,ih,sub_zero,sub_self]

lemma delta_sq (f : Co p) (l : Tuple p) : delta (delta f) l = 0 := by
  cases l with
  | nil => rfl
  | cons a t =>
    have e : fixFirst (delta f) a = f - fixFirst (rest f) a := by
      funext u; simp [fixFirst,delta]
    rw [delta,rest,e,rest_sub]
    have h := rest_sq f (a::t)
    rw [rest,sub_eq_zero] at h
    rw [← h]
    cases t <;> simp [delta,merge]

def traceSum (g : ZMod p → ZMod p) := ∑ i ∈ range p, g i

variable [NeZero p]

lemma translate (g : ZMod p → ZMod p) (a : ZMod p) :
    traceSum (fun i => g (a+i)) = traceSum g := by
  suffices ∀ k : ℕ, traceSum (fun i => g (k+i)) = traceSum g by
    simpa using this a.val
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let h (j : ℕ) := g (k + (j : ZMod p))
    have e := sum_range_sub h p
    have he : h p = h 0 := by simp [h]
    rw [he,sub_self, sum_sub_distrib,sub_eq_zero] at e
    rw [← ih]
    unfold traceSum
    simpa only [h,Nat.cast_succ,add_assoc,add_comm (1 : ZMod p)] using e

/-- Sum over the second entry after inserting the generator in the first slot. -/
def reduce (f : Co p) : Co p := fun t => traceSum fun i => f (1::i::t)

omit [NeZero p] in
lemma rest_sum (f : ZMod p → Co p) (t : Tuple p) :
    traceSum (fun i => rest (f i) t) = rest (fun u => traceSum fun i => f i u) t := by
  induction t generalizing f with
  | nil => simp [traceSum,rest]
  | cons a t ih =>
    simp only [rest,traceSum,sum_sub_distrib]
    exact congrArg (_ - ·) (ih fun i => fixFirst (f i) a)

lemma reduce_delta (f : Co p) (t : Tuple p) : reduce (delta f) t = delta (reduce f) t := by
  let g := fixFirst f 1
  have e : reduce (delta f) t = traceSum (fun i => f (i::t)) -
      traceSum (fun i => f ((1+i)::t)) + traceSum (fun i => rest g (i::t)) := by
    simp only [reduce,delta,rest,merge,g,sub_sub_eq_add_sub,traceSum,sum_sub_distrib,
      sum_add_distrib]
    abel
  rw [e,translate (fun i => f (i::t)) 1,sub_self,zero_add]
  cases t with
  | nil => simp [traceSum,rest,merge,delta,nsmul_eq_mul]
  | cons a t =>
    have h := translate (fun i => g (i::t)) a
    simp only [add_comm a] at h
    rw [delta,show reduce f = (fun u => traceSum fun i => fixFirst g i u) from rfl,
      ← rest_sum (fun i => fixFirst g i)]
    simp only [rest,merge,traceSum,sum_sub_distrib] at h ⊢
    rw [h]; rfl

def integral (g : ZMod p → ZMod p) (a : ZMod p) :=
  g 0 - ∑ i ∈ range a.val, g i

lemma integral_step (g : ZMod p → ZMod p) (hg : traceSum g = 0) (a : ZMod p) :
    integral g (1+a) = integral g a - g a := by
  have h : ∑ i ∈ range (1+a).val, g i = ∑ i ∈ range (a.val+1), g i := by
    rw [add_comm,← ZMod.natCast_zmod_val a,← Nat.cast_succ,ZMod.natCast_zmod_val]
    rcases (Nat.succ_le_of_lt a.val_lt).eq_or_lt with he|he
    · rw [he,ZMod.natCast_self,ZMod.val_zero,range_zero,sum_empty]
      rw [← Nat.succ_eq_add_one,he]
      exact hg.symm
    · rw [ZMod.val_cast_of_lt he]
  unfold integral
  rw [h,sum_range_succ,ZMod.natCast_zmod_val,sub_add_eq_sub_sub]

def Closed (n : ℕ) (f : Co p) := ∀ t : Tuple p, t.length = n+1 → delta f t = 0
def Exact (n : ℕ) (f : Co p) := ∃ g : Co p, ∀ t : Tuple p, t.length = n → f t = delta g t

omit [NeZero p] in
lemma rest_zero (f : Co p) (l : Tuple p)
    (h : ∀ t : Tuple p, t.length + 1 = l.length → f t = 0) : rest f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a t ih =>
    rw [rest,h _ (by cases t <;> simp [merge]),ih,sub_zero]
    intro u hu
    exact h (a::u) (by simp [hu])

lemma zero_of_first (f : Co p) (hf : Closed (d+2) f)
    (h : ∀ t : Tuple p, t.length = d+1 → f (1::t) = 0)
    (l : Tuple p) (hl : l.length = d+2) : f l = 0 := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ht : t.length = d+1 := by simpa using hl
    have step (b : ZMod p) : f (b::t) = f ((1+b)::t) := by
      have e := hf (1::b::t) (by simp [ht])
      rw [delta,rest,merge,rest_zero (fixFirst f 1),sub_zero,sub_eq_zero] at e
      · exact e
      · intro u hu
        exact h u (by simpa [ht] using hu)
    suffices ∀ k : ℕ, f (k::t) = 0 by simpa using this a.val
    intro k
    induction k with
    | zero => simpa using (step 0).trans (by simpa using h t ht)
    | succ k ih => rw [Nat.cast_succ,add_comm,← step,ih]

def primitive (f : Co p) : Co p
  | [] => 0
  | a :: t => integral (fun i => f (1::i::t)) a

/-- When the sum vanishes, integration produces a primitive on all tuples
starting in 1. Closedness then extends this identity to every first entry. -/
lemma kernel_exact (f : Co p) (hf : Closed (d+2) f)
    (hz : ∀ t : Tuple p, t.length = d → reduce f t = 0) : Exact (d+2) f := by
  refine ⟨primitive f, fun l hl => sub_eq_zero.mp
    (zero_of_first (d := d) (f - delta (primitive f)) ?_ ?_ l hl)⟩
  · intro t ht
    rw [delta_sub,hf t ht,delta_sq,sub_zero]
  · rintro (_|⟨b,t⟩) ht
    · simp at ht
    have ht' : t.length = d := by simpa [Nat.add_assoc] using ht
    rw [Pi.sub_apply,delta,rest,merge,rest_zero (fixFirst (primitive f) 1),sub_zero,
      primitive,primitive,integral_step _ (hz t ht')]
    · abel
    · intro u hu
      change integral (fun i => f (1::i::u)) 1 = 0
      have e := integral_step (fun i => f (1::i::u)) (hz u (by simpa [ht'] using hu)) 0
      simpa [integral] using e

def sectionCo (g : Co p) : Co p
  | _ :: i :: t => if i = 0 then g t else 0
  | _ => 0

lemma reduce_section (g : Co p) : reduce (sectionCo g) = g := by
  funext t
  unfold reduce traceSum
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos p))]
  · simp [sectionCo]
  · intro b hb hne
    have h : (b : ZMod p) ≠ 0 := fun e => hne (by
      simpa [ZMod.val_cast_of_lt (mem_range.mp hb)] using congrArg ZMod.val e)
    simp [sectionCo,h]

omit [NeZero p] in
lemma reduce_sub (f g : Co p) : reduce (f-g) = reduce f - reduce g := by
  funext t
  simp [reduce,traceSum,sum_sub_distrib]

theorem exact_of_reduce (f : Co p) (hf : Closed (d+2) f)
    (he : Exact d (reduce f)) : Exact (d+2) f := by
  obtain ⟨g,hg⟩ := he
  have h : Exact (d+2) (f - delta (sectionCo g)) := by
    apply kernel_exact
    · intro t ht
      rw [delta_sub,hf t ht,delta_sq,sub_zero]
    · intro t ht
      rw [reduce_sub,Pi.sub_apply,reduce_delta,reduce_section,hg t ht,sub_self]
  obtain ⟨u,hu⟩ := h
  refine ⟨u - (0 - sectionCo g), fun t ht => ?_⟩
  have e := hu t ht
  have z : delta (0 : Co p) t = 0 := by
    simpa using delta_sub (0 : Co p) 0 t
  rw [delta_sub,delta_sub,z]
  simp only [Pi.sub_apply] at e
  rw [zero_sub,sub_neg_eq_add,← e,sub_add_cancel]

/-- Evaluation on the periodic chain, ending in a single 1 in odd degrees. -/
def period : ℕ → Co p → ZMod p
  | 0, f => f []
  | 1, f => f [1]
  | n+2, f => period n (reduce f)

omit [NeZero p] in
lemma period_sub (n : ℕ) (f g : Co p) :
    period n (f-g) = period n f - period n g := by
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [period,period,period,reduce_sub,period_sub n]

lemma closed_reduce (f : Co p) (hf : Closed (d+2) f) : Closed d (reduce f) := by
  intro t ht
  rw [← reduce_delta]
  unfold reduce traceSum
  exact sum_eq_zero fun i _ => hf (1::i::t) (by simp [ht])

lemma exact_reduce (f : Co p) (hf : Exact (d+2) f) : Exact d (reduce f) := by
  obtain ⟨g,hg⟩ := hf
  refine ⟨reduce g, fun l hl => ?_⟩
  rw [← reduce_delta]
  unfold reduce traceSum
  exact sum_congr rfl fun i _ => hg (1::i::l) (by simp [hl])

lemma exact_period (n : ℕ) (f : Co p) (hf : Exact n f) : period n f = 0 := by
  match n with
  | 0 =>
    obtain ⟨g,hg⟩ := hf
    exact hg [] rfl
  | 1 =>
    obtain ⟨g,hg⟩ := hf
    rw [period,hg [1] rfl]
    simp [delta,rest,merge]
  | n+2 => exact exact_period n (reduce f) (exact_reduce f hf)

lemma period_exact (n : ℕ) (f : Co p) (hf : Closed n f)
    (hz : period n f = 0) : Exact n f := by
  match n with
  | 0 =>
    refine ⟨0, fun l hl => ?_⟩
    rw [List.length_eq_zero_iff.mp hl]
    exact hz
  | 1 =>
    refine ⟨0, fun l hl => ?_⟩
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    have hz' : f [1] = 0 := hz
    have e (b : ZMod p) : f [b] = f [b+1] := by
      have h := hf [b,1] rfl
      simpa [delta,rest,merge,fixFirst,hz',sub_eq_zero] using h
    suffices ∀ k : ℕ, f [k] = 0 by simpa [delta,rest,merge] using this a.val
    intro k
    induction k with
    | zero => simpa using (e 0).trans (by simpa using hz')
    | succ k ih => rw [Nat.cast_succ,← e,ih]
  | n+2 => exact exact_of_reduce f hf (period_exact n (reduce f) (closed_reduce f hf) hz)

theorem period_eq_iff (f g : Co p) (hf : Closed d f) (hg : Closed d g) :
    period d f = period d g ↔ Exact d (f-g) := by
  rw [← sub_eq_zero,← period_sub]
  exact ⟨period_exact d _ (fun t ht => by rw [delta_sub,hf t ht,hg t ht,sub_zero]),
    exact_period d _⟩

lemma symmetry_sum (g : Co p) (hg : Closed 2 g) :
    traceSum (fun i => g [i,1]) = period 2 g := by
  change _ = traceSum (fun i => g [1,i])
  have e (i : ZMod p) :
      g [i,1] = g [1+i,1] - g [1,i+1] + g [1,i] := by
    have h := hg [1,i,1] rfl
    simp only [delta,rest,merge,fixFirst,sub_zero] at h
    linear_combination h
  have h (i : ZMod p) : g [i,1] = g [1,i] := by
    suffices ∀ k : ℕ, g [k,1] = g [1,k] by simpa using this i.val
    intro k
    induction k with
    | zero =>
      have r := e 0
      simp only [zero_add,add_zero] at r
      simpa using r
    | succ k ih =>
      have r := e k
      rw [add_comm (1 : ZMod p),ih] at r
      rw [Nat.cast_succ]
      linear_combination -r
  exact sum_congr rfl fun i _ => h i

omit [NeZero p] in
lemma period_mul (n : ℕ) (f g : Co p) (a : ZMod p)
    (h : ∀ t : Tuple p, t.length = n → f t = a * g t) :
    period n f = a * period n g := by
  match n with
  | 0 => exact h [] rfl
  | 1 => exact h [1] rfl
  | n+2 =>
    refine period_mul n (reduce f) (reduce g) a ?_
    intro t ht
    unfold reduce traceSum
    rw [mul_sum]
    exact sum_congr rfl fun i _ => h (1::i::t) (by simp [ht])

omit [NeZero p] in
lemma period_two (n : ℕ) (f g u : Co p)
    (h : ∀ a b (t : Tuple p), t.length = n → f (a::b::t) = g [a,b] * u t) :
    period (n+2) f = period 2 g * period n u := by
  refine period_mul n (reduce f) u (period 2 g) ?_
  intro t ht
  change traceSum _ = traceSum (fun i => g [1,i]) * u t
  unfold traceSum
  rw [sum_mul]
  exact sum_congr rfl fun i _ => h 1 i t ht


/- For odd total degree the periodic chain begins with the generator 1. -/
omit [NeZero p] in
lemma odd_period_mul (k : ℕ) (f g : Co p) (a : ZMod p)
    (h : ∀ t : Tuple p, t.length = 2*k → f (1::t) = a * g (1::t)) :
    period (2*k+1) f = a * period (2*k+1) g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,period,period]
    apply ih
    intro t ht
    unfold reduce traceSum
    rw [mul_sum]
    exact sum_congr rfl fun i _ => h (i::1::t) (by simp [ht]; omega)

def shifted (f : Co p) : Co p := fun t => f t.tail

lemma shifted_two (k : ℕ) (f g u : Co p) (hg : Closed 2 g)
    (h : ∀ a b (t : Tuple p), t.length = 2*k → f (a::b::t) = g [a,b] * u t) :
    period (2*(k+1)+1) (shifted f) = period 2 g * period (2*k+1) (shifted u) := by
  rw [show 2*(k+1)+1 = 2*k+1+2 by omega,period,← symmetry_sum g hg]
  apply odd_period_mul
  intro t ht
  unfold reduce traceSum
  rw [sum_mul]
  exact sum_congr rfl fun i _ => h i 1 t ht

omit [NeZero p] in
lemma shifted_one (k : ℕ) (f u : Co p) (x : ZMod p)
    (h : ∀ t : Tuple p, t.length = 2*k → f (1::t) = x * u t) :
    period (2*k+1) f = x * period (2*k+1) (shifted u) :=
  odd_period_mul k _ _ _ h

end Bar

theorem word_one (w : Word) (ha : admissible p w) (hs : strict p 1 w) :
    w = [] ∨ (p ≠ 2 ∧ w = [0]) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons i t ih =>
    rw [admissible] at ha
    rw [strict] at hs
    rcases ih ha.2 hs.2 with rfl|⟨hp,rfl⟩
    · have h := hs.1
      rw [weight] at h
      have hi : i = 0 := by split at h <;> omega
      subst i
      simp only [ite_true] at ha
      exact Or.inr ⟨ha.1.1,rfl⟩
    · have h := hs.1
      simp [weight,shift,hp] at h
      have hi : i = 0 := by omega
      subst i
      simp at ha

lemma total_replicate (p k : ℕ) (w : Word) :
    total p 1 (List.replicate k w) = k * degree p 1 w := by
  simp [total]

lemma square_shape (m : Monomial 2 1 d) : m.val = List.replicate d [] := by
  have h : m.val = List.replicate m.val.length [] := by
    apply (List.eq_replicate_iff).mpr
    refine ⟨rfl,fun w hw => ?_⟩
    obtain ⟨ha,hs⟩ := m.property.2.1 w hw
    simpa using word_one w ha hs
  have he := m.property.2.2.2
  rw [h,total_replicate] at he
  simp [degree,weight] at he
  exact h.trans (by rw [he])

lemma odd_shape (hp : p ≠ 2) (m : Monomial p 1 d) :
    (∃ k, d = 2*k ∧ m.val = List.replicate k [0]) ∨
    (∃ k, d = 2*k+1 ∧ m.val = [] :: List.replicate k [0]) := by
  rcases m with ⟨_|⟨w,l⟩,hne,ha,ho,hd⟩
  · contradiction
  simp only [List.pairwise_cons] at ho
  have hl : l = List.replicate l.length [0] := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl,fun v hv => ?_⟩
    obtain ⟨a,s⟩ := ha v (List.mem_cons_of_mem _ hv)
    rcases word_one v a s with rfl|h
    · have he := ho.1 _ hv
      rcases he with h|⟨rfl,h|h⟩
      · exact False.elim (by simp at h)
      · contradiction
      · simp [degree,weight] at h
    · exact h.2
  obtain ⟨a,s⟩ := ha w (by simp)
  rw [hl,show ∀ u, total p 1 (u :: List.replicate l.length [0]) =
    degree p 1 u + total p 1 (List.replicate l.length [0]) from fun _ => rfl,
    total_replicate] at hd
  rcases word_one w a s with rfl|⟨_,rfl⟩
  · refine Or.inr ⟨l.length,?_,by simp [hl.symm]⟩
    simp [degree,weight,shift,hp] at hd
    omega
  · refine Or.inl ⟨l.length+1,?_,by simp [List.replicate_succ,hl.symm]⟩
    simp [degree,weight,shift,hp] at hd
    omega


theorem unique_index (p d : ℕ) : Subsingleton (Monomial p 1 d) := by
  constructor
  intro x y
  apply Subtype.ext
  by_cases hp : p = 2
  · subst p
    rw [square_shape x,square_shape y]
  rcases odd_shape hp x with ⟨i,hi,hx⟩|⟨i,hi,hx⟩ <;>
    rcases odd_shape hp y with ⟨j,hj,hy⟩|⟨j,hj,hy⟩ <;>
    first | omega | rw [hx,hy,show i = j by omega]

def squareIndex (hd : 0 < d) : Monomial 2 1 d :=
  ⟨List.replicate d [],by
    simp [List.pairwise_replicate,ordered,admissible,strict,total_replicate,
      degree,weight,hd.ne']⟩

def evenIndex (hp : p ≠ 2) (k : ℕ) (hk : 0 < k) : Monomial p 1 (2*k) :=
  ⟨List.replicate k [0],by
    simp [List.pairwise_replicate,ordered,admissible,strict,total_replicate,
      degree,weight,shift,hp,hk.ne',Nat.mul_comm k]⟩

def oddIndex (hp : p ≠ 2) (k : ℕ) : Monomial p 1 (2*k+1) :=
  ⟨[] :: List.replicate k [0],by
    simp [List.pairwise_replicate,ordered,admissible,strict,total,degree,weight,
      shift,hp,Nat.mul_comm k,Nat.add_comm]⟩


open Bar

/-- Data for comparing singular classes with their restrictions to bar simplices.
Representatives may be changed outside the indicated tuple length. -/
structure Comparison (p : ℕ) (c : Cups p (space p 1)) where
  rep : ∀ n, Group p 1 n → Co p → Prop
  existsRep : ∀ n x, ∃ f, rep n x f
  closed : ∀ {n x f}, rep n x f → Closed n f
  exact_iff : ∀ {n x y f g}, rep n x f → rep n y g → (Exact n (f-g) ↔ x = y)
  sub : ∀ {n x y f g}, rep n x f → rep n y g → rep n (x-y) (f-g)
  cup : ∀ {m n x y f g}, rep m x f → rep n y g →
    ∃ u, rep (m+n) (c m n x y) u ∧ ∀ a b : Tuple p, a.length = m → b.length = n →
      u (a ++ b) = f a * g b

namespace Comparison
variable {c : Cups p (space p 1)} (C : Comparison p c)
variable [NeZero p]

def coord (n : ℕ) (x : Group p 1 n) := period n (C.existsRep n x).choose

lemma coord_eq {x : Group p 1 d} {f : Co p} (hf : C.rep d x f) :
    C.coord d x = period d f := by
  have h := (C.existsRep d x).choose_spec
  exact (period_eq_iff _ _ (C.closed h) (C.closed hf)).mpr ((C.exact_iff h hf).mpr rfl)

lemma coord_inj (n : ℕ) : Function.Injective (C.coord n) := by
  intro x y e
  have h := (C.existsRep n x).choose_spec
  have k := (C.existsRep n y).choose_spec
  exact (C.exact_iff h k).mp ((period_eq_iff _ _ (C.closed h) (C.closed k)).mp e)

def evaluation (n : ℕ) : Group p 1 n →+ ZMod p :=
  AddMonoidHom.mk' (C.coord n) (by
    intro x y
    have h := (C.existsRep n (x+y)).choose_spec
    have k := (C.existsRep n y).choose_spec
    have e := C.coord_eq (C.sub h k)
    rw [add_sub_cancel_right,period_sub] at e
    exact (sub_eq_iff_eq_add.mp e.symm))

lemma basis [Fact p.Prime] {v : Monomial p 1 d → Group p 1 d}
    (m : Monomial p 1 d) (h : C.coord d (v m) ≠ 0) : BasisAt v := by
  classical
  let e := C.evaluation d
  have he : Function.Injective e := C.coord_inj d
  have h0 : e (v m) ≠ 0 := h
  refine ⟨fun y => he ?_,?_⟩
  · rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  let L := fun a : Monomial p 1 d →₀ ZMod p => a.sum fun i r => r.val • v i
  have ev (a : Monomial p 1 d →₀ ZMod p) : e (L a) = a m * e (v m) := by
    have ha : a = Finsupp.single m (a m) := by
      ext i
      rw [(unique_index p d).elim i m,Finsupp.single_eq_same]
    unfold L
    conv_lhs => rw [ha]
    rw [Finsupp.sum_single_index (by simp),map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  change Function.Bijective L
  constructor
  · intro a b hab
    have eq := congrArg e hab
    rw [ev,ev] at eq
    ext i
    rw [(unique_index p d).elim i m]
    exact mul_right_cancel₀ h0 eq
  · intro x
    refine ⟨Finsupp.single m (e x / e (v m)),he ?_⟩
    rw [ev,Finsupp.single_eq_same,div_mul_cancel₀ _ h0]

omit [NeZero p] in
lemma castRep {n : ℕ} (h : d = n) {x : Group p 1 d} {f : Co p} (hx : C.rep d x f) :
    C.rep n (ProductSpec.regrade h x) f := by
  subst n
  exact hx

variable (A : Action p 1) (x : Group p 1 1)

/-- Simultaneously evaluate the even power and the remaining factors
when a degree-one class is placed on its left. -/
lemma repeat_two [Fact p.Prime] (hp : p ≠ 2)
    (hb : act A x [0] ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ f, C.rep (total p 1 (List.replicate k [0])) (UniversalHomologySpec.product c A x (List.replicate k [0])) f ∧
      period (2*k) f ≠ 0 ∧ period (2*k+1) (shifted f) ≠ 0 := by
  have hd : degree p 1 [0] = 2 := by simp [degree,weight,shift,hp]
  obtain ⟨g,hg⟩ := C.existsRep _ (act A x [0])
  have h2 := C.castRep hd hg
  have nz : period 2 g ≠ 0 := by
    rw [← C.coord_eq h2]
    intro hz
    have h := C.coord_inj 2 (hz.trans (map_zero (C.evaluation 2)).symm)
    apply hb
    exact (show ∀ {i j : ℕ} (e : i = j) (u : Group p 1 i),
        ProductSpec.regrade e u = 0 → u = 0 from by intros i j e u; subst j; exact id) hd _ h
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨g,C.castRep _ hg,nz,?_⟩
      rw [show 2*1+1 = 2*(0+1)+1 by rfl,
        shifted_two 0 g g (fun _ => 1) (C.closed h2) (by
          intro a b t ht
          rw [List.length_eq_zero_iff.mp ht,mul_one])]
      simpa [period,shifted] using nz
    | succ k =>
      obtain ⟨f,hf,h1,h2'⟩ := ih (by omega)
      obtain ⟨u,hu,eq⟩ := C.cup hg hf
      have ht : total p 1 (List.replicate (k+1) [0]) = 2*(k+1) := by
        rw [total_replicate,hd,mul_comm]
      have e : ∀ a b (t : Tuple p), t.length = 2*(k+1) →
          u (a::b::t) = g [a,b] * f t :=
        fun a b t h => eq [a,b] t hd.symm (h.trans ht.symm)
      refine ⟨u,?_,?_,?_⟩
      · rw [List.replicate_succ,List.replicate_succ]
        rw [List.replicate_succ] at hu
        exact hu
      · rw [show 2*(k+1+1) = 2*(k+1)+2 by omega,period_two _ _ _ _ e]
        exact mul_ne_zero nz h1
      · rw [shifted_two _ _ _ _ (C.closed h2) e]
        exact mul_ne_zero nz h2'


lemma nonzero_period {y : Group p 1 d} (hy : y ≠ 0) {f : Co p} (hf : C.rep d y f) :
    period d f ≠ 0 := by
  rw [← C.coord_eq hf]
  intro hz
  exact hy (C.coord_inj d (hz.trans (map_zero (C.evaluation d)).symm))

include C in
theorem odd_basis [Fact p.Prime] (hp : p ≠ 2) (hx : x ≠ 0)
    (hb : act A x [0] ≠ 0) (hd : 2 < d) :
    BasisAt (monomialValue (d := d) c A x) := by
  obtain ⟨k,hk⟩ : ∃ k, d = 2*k ∨ d = 2*k+1 := ⟨d/2,by omega⟩
  have hpos : 0 < k := by omega
  obtain ⟨f,hf,h1,h2⟩ := C.repeat_two A x hp hb k hpos
  rcases hk with rfl|rfl
  · apply C.basis (evenIndex hp k hpos)
    exact ne_of_eq_of_ne (C.coord_eq (C.castRep (evenIndex hp k hpos).property.2.2.2 hf)) h1
  · obtain ⟨g,hg⟩ := C.existsRep _ x
    obtain ⟨u,hu,e⟩ := C.cup hg hf
    have hr : C.rep _ (monomialValue c A x (oddIndex hp k)) u := by
      apply C.castRep
      change C.rep _ (UniversalHomologySpec.product c A x ([] :: List.replicate k [0])) u
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ] at hu ⊢
        exact hu
    apply C.basis (oddIndex hp k)
    rw [C.coord_eq hr,shifted_one k _ f (g [1])]
    · exact mul_ne_zero (C.nonzero_period hx hg) h2
    · intro t ht
      exact e [1] t rfl (by rw [total_replicate,ht,mul_comm]; simp [degree,weight,shift,hp])

end Comparison

namespace Binary
variable {c : Cups 2 (space 2 1)} (C : Comparison 2 c)
variable (A : Action 2 1) (x : Group 2 1 1)

abbrev series (n : ℕ) := UniversalHomologySpec.product c A x (List.replicate n [])

lemma step (n : ℕ) (hn : 0 < n) {g f : Co 2} (hg : C.rep 1 x g)
    (hf : C.rep _ (series (c := c) A x n) f) :
    ∃ u, C.rep _ (series (c := c) A x (n+1)) u ∧
      ∀ a (t : Tuple 2), t.length = n → u (a::t) = g [a] * f t := by
  obtain ⟨u,hu,e⟩ := C.cup hg hf
  refine ⟨u,?_,fun a t ht => e [a] t rfl (by simp [total_replicate,degree,weight,ht])⟩
  cases n with
  | zero => omega
  | succ n =>
    unfold series at *
    rw [List.replicate_succ,List.replicate_succ]
    rw [List.replicate_succ] at hu
    exact hu

lemma repeat_one (hx : x ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ f, C.rep _ (series (c := c) A x n) f ∧ period n f ≠ 0 := by
  obtain ⟨g,hg⟩ := C.existsRep _ x
  have h1 : g [1] ≠ 0 := C.nonzero_period hx hg
  have h0 : g [0] = 0 := by
    have h := C.closed hg [0,0] rfl
    simpa [delta,rest,merge,fixFirst] using h
  have hs : C.rep _ (series (c := c) A x 1) g := C.castRep _ hg
  match n with
  | 0 => omega
  | 1 => exact ⟨g,hs,h1⟩
  | 2 =>
    obtain ⟨u,hu,e⟩ := step C A x 1 (by decide) hg hs
    refine ⟨u,hu,?_⟩
    change (∑ i ∈ Finset.range 2, u [1,i]) ≠ 0
    simpa [Finset.sum_range_succ,e 1 [0] rfl,e 1 [1] rfl,h0] using
      (show u [1,0] + u [1,1] ≠ 0 by rw [e 1 [0] rfl,e 1 [1] rfl,h0,mul_zero,zero_add]; exact mul_ne_zero h1 h1)
  | n+3 =>
    obtain ⟨f,hf,hz⟩ := repeat_one hx (n+1) (by omega)
    obtain ⟨u,hu,e⟩ := step C A x (n+1) (by omega) hg hf
    obtain ⟨v,hv,r⟩ := step C A x (n+2) (by omega) hg hu
    refine ⟨v,hv,?_⟩
    have he : period (n+1) (reduce v) = (g [1]*g [1]) * period (n+1) f := by
      apply period_mul
      intro t ht
      simp [reduce,traceSum,Finset.sum_range_succ,r 1 (0::t) (by simp [ht]),
        r 1 (1::t) (by simp [ht]),e _ t ht,h0,mul_assoc]
    rw [period,he]
    exact mul_ne_zero (mul_ne_zero h1 h1) hz

include C in
theorem square_basis (hx : x ≠ 0) (hd : 0 < d) :
    BasisAt (monomialValue (d := d) c A x) := by
  obtain ⟨f,hf,h⟩ := repeat_one C A x hx d hd
  apply C.basis (squareIndex hd)
  exact ne_of_eq_of_ne (C.coord_eq (C.castRep (squareIndex hd).property.2.2.2 hf)) h

end Binary

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

lemma universal_ne_zero {ι : Family.{0}} (hr : Represents ι) (p : ℕ) [Fact p.Prime] :
    ι (ZMod p) 1 ≠ 0 := by
  intro h
  apply (one_ne_zero : (1 : ZMod p) ≠ 0)
  apply (EMNormalization.raw hr (ZMod p) 1).injective
  rw [map_zero]
  change pullH (EMNormalization.letter 1 (1 : ZMod p)) _ _ (ι (ZMod p) 1) = 0
  rw [h,map_zero]

-- The following coefficient argument adapts the split handoff to this namespace.
open JointGeometry.Spectra.Specs (BasedMap mapLoop mapLoop_transAt mapLoop_homotopic)
open EMNormalization (letter letter_cube letter_eq raw desc)
open Linearize (characteristic detecting fundamental orientedCube)

section Bottom
variable {ι : Family.{0}} (hr : Represents ι)
include hr

/-- A map between representing spaces acts additively on spherical restrictions. -/
lemma spherical_action {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) (f : BasedMap (K A (k+1)) (K B (k+1))) :
    ∃ g : A →+ B, ∀ a : A,
      pullH (letter (k+1) a) B (k+1) (ev ι f) = raw hr _ (k+1) (g a) := by
  let h := (Linearize.sphere_groups B k).1
  let g := fun a : A => detecting h ⟦mapLoop f (characteristic a (k+1))⟧
  have add : ∀ a b, g (a+b) = g a + g b := by
    intro a b
    have ht := Quotient.exact (Linearize.fundamental_trans (0 : Fin (k+1)) a b)
    have he := mapLoop_homotopic f ht
    rw [mapLoop_transAt] at he
    exact (congrArg (detecting h) (Quotient.sound he)).trans
      (Linearize.detecting_pi h 0 _ _)
  refine ⟨AddMonoidHom.mk' g add,fun a => ?_⟩
  change _ = ev ι (letter (k+1) (g a))
  unfold ev
  rw [← EMNormalization.pull_comp]
  obtain ⟨e,he,_⟩ := hr B (k+1) _ (Linearize.sphere_cells (k+1))
  refine (he _).symm.trans ((congrArg e (desc ?_)).trans (he _))
  change GenLoop.Homotopic (mapLoop f (mapLoop (letter _ a) (orientedCube _))) _
  rw [letter_cube,letter_cube]
  exact Quotient.exact ((detecting h).symm_apply_apply
    ⟦mapLoop f (characteristic a (k+1))⟧).symm
end Bottom
section Beta
open HomologicalComplex
open EMNormalization (coeffCochains coeff_natural)
open JointGeometry.Spectra.Specs (BasedSpace)
open BocksteinSpec (Sequence Formula C Op valZ)
open Bockstein (reps zero_iff makeZ)
open OrdinarySpec (red)

lemma lift_of_zero {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    {X : BasedSpace.{0}} {s : Sequence B D A}
    {δ : Op (red X) A B n ((n+1 : ℕ) : ℤ)} (hd : Formula s _ _ _ δ)
    (x : H X A n) (hx : δ x = 0) :
    ∃ y : H X D n, homologyMap (coeffCochains s.proj X) (n : ℤ) y = x := by
  let L := red X
  obtain ⟨a,ha⟩ := reps L A n x
  obtain ⟨⟨l,hl⟩,h⟩ := hd a
  obtain ⟨b,⟨hb,he⟩,_⟩ := h l hl
  have hz : Bockstein.cl L B ((n+1 : ℕ) : ℤ) b = 0 :=
    he.symm.trans ((congrArg δ ha).trans hx)
  obtain ⟨u,hu⟩ := (zero_iff (i := n) (by simp) b).mp hz
  let v := l - s.inc.comp u
  have hv : v.comp (L.d ((n : ℤ)+1) n).hom = 0 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    unfold v
    rw [LinearMap.sub_comp,LinearMap.comp_assoc,hu,hb,sub_self]
  obtain ⟨z,hz'⟩ := makeZ (K := L) (j := n) v hv
  have hc : cyclesMap (coeffCochains s.proj X) (n : ℤ) z = a := by
    apply (ModuleCat.mono_iff_injective ((C L A).iCycles (n : ℤ))).mp inferInstance
    have eq := ConcreteCategory.congr_hom (cyclesMap_i (coeffCochains s.proj X) (n : ℤ)) z
    refine eq.trans ?_
    change s.proj.comp (valZ L D n z) = valZ L A n a
    rw [hz']
    have zer : s.proj.comp s.inc = 0 := by
      ext b
      change s.proj (s.inc b) = 0
      apply LinearMap.mem_ker.mp
      rw [← s.exactness]
      exact LinearMap.mem_range_self s.inc b
    unfold v
    rw [LinearMap.comp_sub,← LinearMap.comp_assoc,zer,LinearMap.zero_comp,sub_zero,hl]
  refine ⟨(C L D).homologyπ (n : ℤ) z,?_⟩
  exact (ConcreteCategory.congr_hom (homologyπ_naturality (coeffCochains s.proj X) (n : ℤ)) z).trans
    ((congrArg ((C L A).homologyπ (n : ℤ)) hc).trans ha)

lemma killed_is_multiple [NeZero p] (b : ZMod (p^2)) (hb : p • b = 0) :
    ∃ t : ZMod (p^2), p • t = b := by
  have h : (p^2) ∣ p * b.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact hb
  conv_lhs at h => rw [sq]
  obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p) h
  refine ⟨u,?_⟩
  rw [nsmul_eq_mul,← Nat.cast_mul,← hu,ZMod.natCast_zmod_val]

variable {ι : Family.{0}} (hr : Represents ι)
include hr

/-- The degree-n coefficient map from p² to p vanishes on the universal space.
On each test sphere the restriction is p-torsion, hence divisible by p. -/
theorem reduction_zero [NeZero p] (hn : 0 < n) (m : ZMod (p^2) →ₗ[ℤ] ZMod p)
    (y : H (K (ZMod p) n) (ZMod (p^2)) n) :
    homologyMap (coeffCochains m (K (ZMod p) n)) (n : ℤ) y = 0 := by
  cases n with
  | zero => contradiction
  | succ k =>
    obtain ⟨e,he,_⟩ := hr (ZMod (p^2)) (k+1) _ (EMLetters.cells (ZMod p) (k+1))
    obtain ⟨⟨f⟩,hf⟩ := e.surjective y
    have hy : y = ev ι f := hf.symm.trans (he f)
    obtain ⟨g,hg⟩ := spherical_action hr k f
    apply EMLetters.detect (ZMod p) (ZMod p) (k+1)
    intro a j hj
    rw [letter_eq hj,map_zero,← coeff_natural,hy,hg]
    have ha : p • g a = 0 := by
      rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
    obtain ⟨t,ht⟩ := killed_is_multiple (g a) ha
    rw [← ht,map_nsmul,map_nsmul]
    let E := raw hr (ZMod p) (k+1)
    apply E.symm.injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem bockstein_injective [NeZero p] (hn : 0 < n)
    {s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    {δ : Op (red (K (ZMod p) n)) (ZMod p) (ZMod p) n ((n+1 : ℕ) : ℤ)}
    (hd : Formula s _ _ _ δ) : Function.Injective δ := by
  apply (injective_iff_map_eq_zero δ).mpr
  intro x hx
  obtain ⟨y,hy⟩ := lift_of_zero hd x hx
  exact hy.symm.trans (reduction_zero hr hn s.proj y)

theorem beta_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (P : Powers.{0} p)
    {B : Beta.{0} p} (hb : IsBeta B) :
    act (powers P B 1 hp) (ι (ZMod p) 1) [0] ≠ 0 := by
  obtain ⟨s,_,_,hd⟩ := hb
  have h := bockstein_injective hr (by decide : 0 < 1) (hd (space p 1) 1)
  have move {i j : ℕ} (e : i = j) (x : Group p 1 i) (hx : x ≠ 0) :
      ProductSpec.regrade e x ≠ 0 := by subst j; exact hx
  rw [act]
  apply move
  unfold powers
  rw [dite_eq_left rfl]
  apply move
  intro hz
  exact universal_ne_zero hr p (h (hz.trans (map_zero _).symm))

end Beta

theorem basis_of_comparison
    (compare : ∀ (p : ℕ), Nat.Prime p → ∀ c : Cups p (space p 1),
      IsCup c → Nonempty (Comparison p c)) :
    UniversalCyclicBaseSpec.cyclicBasis := by
  intro ι hr
  constructor
  · intro S d hd c hc
    obtain ⟨C⟩ := compare 2 Nat.prime_two c hc
    exact Binary.square_basis C _ _ (universal_ne_zero hr 2) (by omega)
  · intro p hp ho P B _ hb d hd c hc
    obtain ⟨C⟩ := compare p hp c hc
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : p ≠ 2 := by obtain ⟨k,hk⟩ := ho; omega
    exact C.odd_basis _ _ hn (universal_ne_zero hr p) (beta_one hr p hn P hb) hd

-- Tuple faces and the corresponding alternating sum.

namespace Bar
def innerFace : ℕ → Tuple p → Tuple p
  | _, [] => []
  | 0, a::t => merge a t
  | i+1, a::t => a :: innerFace i t

def barFace : ℕ → Tuple p → Tuple p
  | 0, l => l.tail
  | i+1, l => innerFace i l

lemma rest_eq (f : Co p) (l : Tuple p) (n : ℕ) (hn : l.length = n) :
    rest f l = ∑ i : Fin n, (-1 : ℤ) ^ i.val • f (innerFace i.val l) := by
  induction l generalizing f n with
  | nil => subst n; simp [rest]
  | cons a t ih =>
    subst n
    rw [List.length_cons,Fin.sum_univ_succ,rest,ih _ _ rfl]
    simp [innerFace,pow_succ,fixFirst,sub_eq_add_neg]

lemma delta_eq (f : Co p) (l : Tuple p) (n : ℕ) (hn : l.length = n+1) :
    delta f l = ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • f (barFace i.val l) := by
  cases l with
  | nil => simp at hn
  | cons a t =>
    rw [delta,rest_eq _ _ _ hn,Fin.sum_univ_succ (n := n+1)]
    simp [barFace,pow_succ,sub_eq_add_neg]

lemma inner_length (i : ℕ) (t : Tuple p) (hi : i < t.length) :
    (innerFace i t).length + 1 = t.length := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => cases t <;> simp [innerFace,merge]
    | succ i =>
      simp only [innerFace,List.length_cons]
      rw [ih i (by simpa using hi)]

lemma face_length (i : ℕ) (t : Tuple p) (h : t.length = n+1) (hi : i ≤ n+1) :
    (barFace i t).length = n := by
  cases i with
  | zero => simp [barFace,h]
  | succ i =>
    have e := inner_length i t (by omega)
    rw [barFace]
    omega
end Bar
namespace Circle
open scoped Simplicial
open LinearizeSpec (pt star SumAt symbol push)
variable {U : SSet.{0}} (o : pt ⟶ U)
abbrev V (p : ℕ) := Linearize.simplicialSums (ZMod p) o
abbrev L (p n : ℕ) := SumAt (ZMod p) (star o (.op ⦋n⦌))
def face (i : Fin (n+2)) : L o p (n+1) →+ L o p n :=
  push (ZMod p) _ _ (U.δ i)
def degenerate (i : Fin (n+1)) : L o p n →+ L o p (n+1) :=
  push (ZMod p) _ _ (U.σ i)

def edge (x : U _⦋1⦌) : ZMod p →+ L o p 1 := symbol (ZMod p) _ x

lemma edge_bij (x : U _⦋1⦌) (hx : x ≠ star o _) (h : ∀ y : U _⦋1⦌, y = star o _ ∨ y = x) :
    Function.Bijective (edge (p := p) o x) := by
  let i : {y : U _⦋1⦌ // y ≠ star o _} := ⟨x,hx⟩
  constructor
  · intro a b e
    unfold edge at e
    rw [Linearize.symbol_ne _ _ _ hx,Linearize.symbol_ne _ _ _ hx] at e
    simpa only [i,Finsupp.single_eq_same] using congrArg (fun f : L o p 1 => f i) e
  · intro z
    refine ⟨z i,?_⟩
    unfold edge
    rw [Linearize.symbol_ne _ _ _ hx]
    ext j
    have hj : j = i := Subtype.ext ((h j.val).resolve_left j.property)
    subst j
    exact Finsupp.single_eq_same

structure Data (x : U _⦋1⦌) : Prop where
  vertex : ∀ y : U _⦋0⦌, y = star o _
  ne : x ≠ star o _
  edges : ∀ y : U _⦋1⦌, y = star o _ ∨ y = x
  degen : ∀ k, ∀ y : U _⦋k+2⦌, ∃ i z, U.σ i z = y

variable (x : U _⦋1⦌)

def initial (x : U _⦋1⦌) (n : ℕ) : ZMod p →+ L o p (n+1) :=
  Nat.rec (motive := fun k => ZMod p →+ L o p (k+1)) (edge o x)
    (fun k a => (degenerate o (Fin.last (k+1))).comp a) n

lemma initial_degen (i : Fin (n+1)) (a : ZMod p) :
    degenerate o i.succ (initial o x n a) = initial o x (n+1) a := by
  induction n with
  | zero =>
    have e : i = Fin.last 0 := by omega
    subst i
    rfl
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have e : degenerate o j.succ.castSucc
          (degenerate o (Fin.last (n+1)) (initial o x n a)) =
          degenerate o (Fin.last (n+1)).succ (degenerate o j.succ (initial o x n a)) :=
        ConcreteCategory.congr_hom ((V o p).σ_comp_σ (Fin.le_last j.succ)) _
      rw [ih] at e
      exact e

lemma initial_face (i : Fin (n+2)) (a : ZMod p) :
    face o i.succ (initial o x (n+1) a) = initial o x n a := by
  induction i using Fin.cases with
  | zero =>
    rw [← initial_degen o x (0 : Fin (n+1))]
    exact ConcreteCategory.congr_hom ((V o p).δ_comp_σ_self (i := (0 : Fin (n+1)).succ)) _
  | succ i =>
    rw [← initial_degen o x i]
    exact ConcreteCategory.congr_hom ((V o p).δ_comp_σ_succ (i := i.succ)) _

variable {o x} (h : Data o x)
include h

lemma vertex_zero (z : L o p 0) : z = 0 := by
  ext j
  exact (j.property (h.vertex _)).elim

lemma initial_zero (n : ℕ) (a : ZMod p) : face o 0 (initial o x n a) = 0 := by
  induction n with
  | zero => exact vertex_zero h _
  | succ n ih =>
    have e : face o 0 (degenerate o (Fin.last n).succ (initial o x n a)) =
        degenerate o (Fin.last n) (face o 0 (initial o x n a)) :=
      ConcreteCategory.congr_hom ((V o p).δ_comp_σ_of_le (Fin.zero_le (Fin.last n).castSucc)) _
    rw [ih,map_zero] at e
    exact e

lemma initial_inj (n : ℕ) : Function.Injective (initial (p := p) o x n) := by
  induction n with
  | zero => exact (edge_bij o x h.ne h.edges).1
  | succ n ih =>
    intro a b e
    apply ih
    rw [← initial_face o x (0 : Fin (n+2)),e,initial_face]

omit h in
lemma face_tail (z : L o p n) : face o 0 (degenerate o 0 z) = z :=
  ConcreteCategory.congr_hom ((V o p).δ_comp_σ_self (i := (0 : Fin (n+1)))) _

lemma split_onto (n : ℕ) (z : L o p (n+1)) :
    ∃ a b, initial o x n a + degenerate o 0 b = z := by
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := (edge_bij o x h.ne h.edges).2 z
    exact ⟨a,0,by rw [map_zero,add_zero]; exact ha⟩
  | succ n ih =>
    induction z using Finsupp.induction with
    | zero => exact ⟨0,0,by simp⟩
    | single_add i c z _ _ hz =>
      obtain ⟨a,b,rfl⟩ := hz
      obtain ⟨j,y,hj⟩ := h.degen n i.val
      let v := symbol (ZMod p) (star o _) y c
      have e : degenerate o j v = Finsupp.single i c := by
        refine (Linearize.push_symbol (ZMod p) _ _ _ (Linearize.star_map o (SimplexCategory.σ j).op) y c).trans ?_
        change symbol (ZMod p) _ (U.σ j y) c = _
        rw [hj,Linearize.symbol_ne _ _ _ i.property]
      rw [← e]
      clear hj
      induction j using Fin.cases with
      | zero => exact ⟨a,v+b,by rw [map_add]; abel⟩
      | succ j =>
        obtain ⟨r,s,hs⟩ := ih v
        have he : degenerate o j.succ (degenerate o 0 s) = degenerate o 0 (degenerate o j s) :=
          (ConcreteCategory.congr_hom ((V o p).σ_comp_σ (Fin.zero_le j)) _).symm
        refine ⟨r+a,degenerate o j s + b,?_⟩
        rw [← hs,map_add,map_add,map_add,initial_degen,he]
        abel


/-- A tuple is the sum of its prolonged first edge and the zeroth
degeneracy of its tail. -/
def pack (o : pt ⟶ U) (x : U _⦋1⦌) (n : ℕ) : Tuple p → L o p n :=
  Nat.rec (motive := fun k => Tuple p → L o p k) (fun _ => 0)
    (fun k f l => initial o x k (l.headD 0) + degenerate o 0 (f l.tail)) n

omit h in
lemma pack_cons (a : ZMod p) (t : Tuple p) :
    pack o x (n+1) (a::t) = initial o x n a + degenerate o 0 (pack o x n t) := by
  rfl

lemma pack_zero (a : ZMod p) (t : Tuple p) :
    face o 0 (pack o x (n+1) (a::t)) = pack o x n t := by
  rw [pack_cons,map_add,initial_zero h,face_tail,zero_add]

lemma pack_onto (n : ℕ) (v : L o p n) :
    ∃ t : Tuple p, t.length = n ∧ pack o x n t = v := by
  induction n with
  | zero => exact ⟨[],rfl,(vertex_zero h v).symm⟩
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ := split_onto h n v
    obtain ⟨t,ht,rfl⟩ := ih b
    exact ⟨a::t,by simp [ht],pack_cons a t⟩

lemma pack_inj (n : ℕ) (t u : Tuple p) (ht : t.length = n) (hu : u.length = n)
    (e : pack o x n t = pack o x n u) : t = u := by
  induction n generalizing t u with
  | zero => simp_all
  | succ n ih =>
    cases t with
    | nil => simp at ht
    | cons a t =>
      cases u with
      | nil => simp at hu
      | cons b u =>
        have et := congrArg (face o 0) e
        rw [pack_zero h,pack_zero h] at et
        rw [pack_cons,pack_cons,et] at e
        rw [initial_inj h n (add_right_cancel e),ih t u (by simpa using ht) (by simpa using hu) et]

lemma pack_face (n : ℕ) (t : Tuple p) (ht : t.length = n+1) (i : Fin (n+2)) :
    face o i (pack o x (n+1) t) = pack o x n (barFace i.val t) := by
  induction n generalizing t with
  | zero => exact vertex_zero h _
  | succ n ih =>
    obtain _|⟨a,_|⟨b,t⟩⟩ := t
    · simp at ht
    · simp at ht
    induction i using Fin.cases with
    | zero => exact pack_zero h a (b::t)
    | succ i =>
      rw [pack_cons,map_add,initial_face]
      induction i using Fin.cases with
      | zero =>
        have e : face o (0 : Fin (n+2)).succ (degenerate o 0 (pack o x (n+1) (b::t))) =
            pack o x (n+1) (b::t) :=
          ConcreteCategory.congr_hom ((V o p).δ_comp_σ_succ (i := (0 : Fin (n+2)))) _
        rw [e,pack_cons,← add_assoc,← map_add]
        exact (pack_cons (a+b) t).symm
      | succ j =>
        have e : face o j.succ.succ (degenerate o 0 (pack o x (n+1) (b::t))) =
            degenerate o 0 (face o j.succ (pack o x (n+1) (b::t))) :=
          ConcreteCategory.congr_hom ((V o p).δ_comp_σ_of_gt
            (i := j.succ) (j := (0 : Fin (n+1))) (by simp)) _
        rw [e,ih _ (by simpa using ht)]
        exact (pack_cons a (barFace j.succ.val (b::t))).symm


open P202Specs.AlexanderWhitney (intervalInclusion)

omit h in
lemma inner_last (l : Tuple p) (a : ZMod p) :
    innerFace l.length (l ++ [a]) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [innerFace,ih]

omit h in
lemma full_interval (n : ℕ) :
    intervalInclusion 0 n n (by omega) = 𝟙 _ := by
  ext i
  change 0 + i.val = i.val
  omega

lemma front (l r : Tuple p) (hl : l.length = n) (ht : (l++r).length = d)
    (le : 0+n ≤ d) :
    (V o p).map (intervalInclusion 0 n d le).op (pack o x d (l++r)) = pack o x n l := by
  induction r using List.reverseRecOn generalizing d with
  | nil =>
    simp only [List.append_nil,hl] at ht
    subst d
    rw [full_interval,op_id,(V o p).map_id,List.append_nil]
    rfl
  | append_singleton r a ih =>
    rw [← List.append_assoc] at ht ⊢
    have hlr : (l++r).length + 1 = d := by simpa [Nat.add_assoc] using ht
    clear ht
    subst d
    have he : 0+n ≤ (l++r).length := by simp [hl]
    have eq : intervalInclusion 0 n ((l++r).length+1) le =
        intervalInclusion 0 n (l++r).length he ≫ SimplexCategory.δ (Fin.last ((l++r).length+1)) := by
      ext k
      change 0 + k.val = ((Fin.last ((l++r).length+1)).succAbove
        (⟨0+k.val,by have hk : k.val < n+1 := k.isLt; omega⟩ : Fin ((l++r).length+1))).val
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change 0+k.val < (l++r).length+1; have hk : k.val < n+1 := k.isLt; omega)]
      rfl
    rw [eq,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    have ef := pack_face h _ ((l++r)++[a]) (by simp [Nat.add_assoc]) (Fin.last ((l++r).length+1))
    rw [Fin.val_last,barFace,inner_last] at ef
    exact (congrArg ((V o p).map (intervalInclusion 0 n _ he).op) ef).trans (ih rfl he)

lemma back {k : ℕ} (l r : Tuple p) (hl : l.length = n) (hr : r.length = d)
    (ht : (l++r).length = k) (le : n+d ≤ k) :
    (V o p).map (intervalInclusion n d k le).op (pack o x k (l++r)) = pack o x d r := by
  subst n d k
  induction l with
  | nil =>
    simp only [List.length_nil,List.nil_append,full_interval,op_id,(V o p).map_id]
    rfl
  | cons a l ih =>
    simp only [List.cons_append,List.length_cons] at le ⊢
    have he : l.length + r.length ≤ (l++r).length := by simp
    have eq : intervalInclusion (l.length+1) r.length ((l++r).length+1) le =
        intervalInclusion l.length r.length (l++r).length he ≫ SimplexCategory.δ 0 := by
      ext i
      change l.length + 1 + i.val = ((0 : Fin ((l++r).length+2)).succAbove
        (⟨l.length+i.val,by have hi : i.val < r.length+1 := i.isLt; omega⟩ : Fin ((l++r).length+1))).val
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _)]
      simp
      omega
    rw [eq,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    exact (congrArg ((V o p).map (intervalInclusion _ _ _ he).op)
      (pack_zero h (n := (l++r).length) a (l++r))).trans (ih he)

end Circle
namespace Transport
section Raw
open HomologicalComplex P202Specs.SingularChains AlgebraicTopology
open scoped Simplicial

abbrev rawCh (T : SSet.{0}) := (Ordinary.R.obj T).extend (degreeEmbedding 0)

def rawIso (T : SSet.{0}) (n : ℕ) :
    (rawCh T).X (n : ℤ) ≅ ModuleCat.of ℤ (T _⦋n⦌ →₀ ℤ) :=
  (Ordinary.R.obj T).extendXIso (degreeEmbedding 0)
    (show (degreeEmbedding 0).f n = (n : ℤ) by change (0 : ℤ) + n = n; omega)

def unitChain (T : SSet.{0}) (n : ℕ) (v : T _⦋n⦌) : (rawCh T).X (n : ℤ) :=
  (rawIso T n).inv (Finsupp.single v 1)

lemma raw_d (T : SSet.{0}) (n : ℕ) (v : T _⦋n+1⦌) :
    (rawCh T).d ((n+1 : ℕ) : ℤ) n (unitChain T (n+1) v) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • unitChain T n (T.δ i v) := by
  have he (i : ℕ) : (degreeEmbedding 0).f i = (i : ℤ) := by change (0 : ℤ) + i = i; omega
  let e := rawIso T (n+1)
  change (e.inv ≫ (rawCh T).d ((n+1 : ℕ) : ℤ) n) (Finsupp.single v 1) = _
  rw [show (rawCh T).d ((n+1 : ℕ) : ℤ) n =
      e.hom ≫ (Ordinary.R.obj T).d (n+1) n ≫ (rawIso T n).inv from
      extend_d_eq _ _ (he (n+1)) (he n),Iso.inv_hom_id_assoc,ConcreteCategory.comp_apply]
  change (rawIso T n).inv (((alternatingFaceMapComplex _).obj (Ordinary.L.obj T)).d (n+1) n
    (Finsupp.single v 1)) = _
  rw [alternatingFaceMapComplex_obj_d,AlternatingFaceMapComplex.objD]
  let φ : ((Ordinary.L.obj T) _⦋n+1⦌ ⟶ (Ordinary.L.obj T) _⦋n⦌) →+
      (rawCh T).X (n : ℤ) :=
    AddMonoidHom.mk' (fun f => (rawIso T n).inv (f (Finsupp.single v 1)))
      (by intro f g; exact map_add (rawIso T n).inv.hom _ _)
  change φ _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change _ • (rawIso T n).inv (Finsupp.mapDomain (T.δ i) (Finsupp.single v 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

def cochain (T : SSet.{0}) (n : ℕ) (f : T _⦋n⦌ → ZMod p) :
    (rawCh T).X (n : ℤ) →ₗ[ℤ] ZMod p :=
  (Finsupp.linearCombination ℤ f).comp (rawIso T n).hom.hom

lemma unit_eval (T : SSet.{0}) (n : ℕ) (f : T _⦋n⦌ → ZMod p) (v : T _⦋n⦌) :
    cochain T n f (unitChain T n v) = f v := by
  change Finsupp.linearCombination ℤ f (((rawIso T n).inv ≫ (rawIso T n).hom)
    (Finsupp.single v 1)) = _
  rw [Iso.inv_hom_id,ConcreteCategory.id_apply,Finsupp.linearCombination_single,one_smul]

lemma raw_ext (T : SSet.{0}) (n : ℕ)
    {f g : (rawCh T).X (n : ℤ) →ₗ[ℤ] ZMod p}
    (h : ∀ v, f (unitChain T n v) = g (unitChain T n v)) : f = g := by
  have eq : f.comp (rawIso T n).inv.hom = g.comp (rawIso T n).inv.hom := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (T _⦋n⦌ →₀ ℤ)).ext
    exact h
  ext z
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective (rawIso T n).inv).mp inferInstance z
  exact DFunLike.congr_fun eq v

variable {U : SSet.{0}} {o : LinearizeSpec.pt ⟶ U} {x : U _⦋1⦌}

open IndexGeometry.TOP05.UniversalCyclicBase.Circle
open BocksteinSpec (valZ C)
open Bockstein (cl zero_iff closed)
variable (h : Data o x)

abbrev R (o : LinearizeSpec.pt ⟶ U) (p : ℕ) := rawCh (Circle.V o p)
abbrev rawCo (o : LinearizeSpec.pt ⟶ U) (p n : ℕ) :=
  (R o p).X (n : ℤ) →ₗ[ℤ] ZMod p

def table (x : U _⦋1⦌) (n : ℕ) (f : rawCo o p n) : Bar.Co p :=
  fun t => f (unitChain (V o p) n (pack o x n t))

include h

lemma table_d (f : rawCo o p n) (t : Tuple p) (ht : t.length = n+1) :
    delta (table x n f) t =
      table x (n+1) (f.comp ((R o p).d ((n+1 : ℕ) : ℤ) n).hom) t := by
  rw [delta_eq _ _ _ ht]
  change _ = f ((rawCh (V o p)).d ((n+1 : ℕ) : ℤ) n (unitChain _ _ (pack o x (n+1) t)))
  rw [raw_d,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have e : (V o p).δ i (pack o x (n+1) t) = pack o x n (barFace i.val t) :=
    pack_face h n t ht i
  rw [e]
  rfl

lemma table_closed (a : (C (R o p) (ZMod p)).cycles (n : ℤ)) :
    Closed n (table x n (valZ _ _ _ a)) := by
  intro t ht
  rw [table_d h _ t ht,closed]
  rfl

lemma table_boundary (a : (C (R o p) (ZMod p)).cycles (n : ℤ)) :
    Exact n (table x n (valZ _ _ _ a)) ↔ cl _ _ _ a = 0 := by
  cases n with
  | zero =>
    have hd : (R o p).d ((0 : ℕ) : ℤ) (-1) = 0 :=
      (isZero_extend_X (Ordinary.R.obj (V o p)) (degreeEmbedding 0) (-1)
        (by intro k; change (0 : ℤ) + k ≠ -1; omega)).eq_of_tgt _ _
    rw [zero_iff (i := -1) (by simp)]
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨0,raw_ext _ 0 ?_⟩
      intro v
      obtain ⟨t,ht,rfl⟩ := pack_onto h 0 (p := p) v
      rw [List.length_eq_zero_iff.mp ht]
      exact (hg [] rfl).symm
    · rintro ⟨g,hg⟩
      refine ⟨0,fun t ht => ?_⟩
      rw [List.length_eq_zero_iff.mp ht,← hg,hd,ModuleCat.hom_zero,LinearMap.comp_zero]
      rfl
  | succ n =>
    rw [zero_iff (i := (n : ℤ)) (by simp)]
    constructor
    · rintro ⟨g,hg⟩
      choose l hl hv using (pack_onto (p := p) h n)
      let b : rawCo o p n := cochain (V o p) n (fun v => g (l v))
      have hb (u : Tuple p) (hu : u.length = n) : table x n b u = g u := by
        unfold table b
        rw [unit_eval,pack_inj h n _ u (hl _) hu (hv _)]
      refine ⟨b,raw_ext _ (n+1) ?_⟩
      intro v
      obtain ⟨t,ht,rfl⟩ := pack_onto h (n+1) (p := p) v
      refine (table_d h b t ht).symm.trans (Eq.trans ?_ (hg t ht).symm)
      rw [delta_eq _ _ _ ht,delta_eq _ _ _ ht]
      apply Finset.sum_congr rfl
      intro i _
      rw [hb _ (face_length _ _ ht (by omega))]
    · rintro ⟨b,hb⟩
      exact ⟨table x n b,fun t ht => by rw [table_d h _ t ht,hb]⟩


open OrdinarySpec (red sing)
open EMLetters (pre pr raw cmp cmp_iso inject_pr)
open ProductSpec (RC rClass rVal)
open P202Specs.AlexanderWhitney (interval intervalInclusion)
open Opposite

variable (j : V o p ⟶ TopCat.toSSet.obj (K (ZMod p) 1).space)
abbrev chainRestriction : R o p ⟶ red (K (ZMod p) 1) :=
  raw.map j ≫ pr (K (ZMod p) 1)

abbrev Z (p n : ℕ) := (RC (space p 1) (ZMod p)).cycles (n : ℤ)

def readCycle (x : U _⦋1⦌) (n : ℕ) (a : Z p n) : Bar.Co p :=
  table x n (valZ _ _ _ (cyclesMap (pre (chainRestriction j) (ZMod p)) (n : ℤ) a))

omit h in
lemma unit_map (n : ℕ) (v : (V o p) _⦋n⦌) :
    (raw.map j).f (n : ℤ) (unitChain _ n v) =
      (ordinaryNonnegativeIso ℤ ℤ (K (ZMod p) 1).space n).inv
        (Finsupp.single (j.app _ v) 1) := by
  let e := rawIso (V o p) n
  change (e.inv ≫ (extendMap (Ordinary.R.map j) (degreeEmbedding 0)).f (n : ℤ))
    (Finsupp.single v 1) = _
  rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) from zero_add _)]
  change (e.inv ≫ e.hom ≫ _ ≫ _) _ = _
  rw [Iso.inv_hom_id_assoc,ConcreteCategory.comp_apply]
  change (ordinaryNonnegativeIso ℤ ℤ (K (ZMod p) 1).space n).inv
    (Finsupp.mapDomain (j.app _ ) (Finsupp.single v 1)) = _
  rw [Finsupp.mapDomain_single]

omit h in
lemma read_eval (a : Z p n) (l : Tuple p) :
    readCycle j x n a l = rVal _ _ n a
      (Finsupp.single (j.app _ (pack o x n l)) 1) := by
  have e := ConcreteCategory.congr_hom
    (cyclesMap_i (pre (chainRestriction j) (ZMod p)) (n : ℤ)) a
  unfold readCycle table
  unfold valZ
  rw [show (C (R o p) (ZMod p)).iCycles (n : ℤ)
      (cyclesMap (pre (chainRestriction j) (ZMod p)) (n : ℤ) a) = _ from e]
  change valZ _ _ _ a ((pr (K (ZMod p) 1)).f (n : ℤ) ((raw.map j).f (n : ℤ) (unitChain _ n (pack o x n l)))) = _
  rw [unit_map]
  rfl

omit h in
lemma read_sub (a b : Z p n) :
    readCycle j x n (a-b) = readCycle j x n a - readCycle j x n b := by
  ext t
  simp only [Pi.sub_apply,read_eval,map_sub,LinearMap.sub_apply]

lemma read_cup {m : ℕ} (a : Z p m) (b : Z p n) (z : Z p (m+n))
    (he : rVal _ _ _ z = ProductSpec.cup (LinearMap.mul ℤ (ZMod p)) rfl
      (rVal _ _ m a) (rVal _ _ n b)) (l r : Tuple p) (hl : l.length = m) (hr : r.length = n) :
    readCycle j x (m+n) z (l++r) = readCycle j x m a l * readCycle j x n b r := by
  rw [read_eval,he,RelativeLaws.cup_single,read_eval,read_eval]
  have ht : (l++r).length = m+n := by simp [hl,hr]
  have nat (i k : ℕ) (hi : i+k ≤ m+n) :
      interval (j.app _ (pack o x (m+n) (l++r))) i k hi =
        j.app _ ((V o p).map (intervalInclusion i k (m+n) hi).op (pack o x (m+n) (l++r))) :=
    (ConcreteCategory.congr_hom (j.naturality (intervalInclusion i k (m+n) hi).op) _).symm
  rw [nat,nat,front h _ _ hl ht,back h _ _ hl hr ht]
  rfl


variable (hj : QuasiIso (pre (raw.map j) (ZMod p)))
include hj

lemma read_exact (a : Z p n) :
    Exact n (readCycle j x n a) ↔ rClass _ _ n a = 0 := by
  let q := pre (chainRestriction j) (ZMod p)
  let i := (n : ℤ)
  have inj : Function.Injective (homologyMap q i) := by
    have hi := (quasiIsoAt_iff_isIso_homologyMap (pre (raw.map j) (ZMod p)) i).mp
      (hj.quasiIsoAt i)
    unfold q pre chainRestriction
    rw [op_comp,CategoryTheory.Functor.map_comp,homologyMap_comp]
    exact ((ModuleCat.mono_iff_injective (homologyMap (pre (raw.map j) (ZMod p)) i)).mp
      inferInstance).comp (inject_pr _ i (ZMod p))
  unfold readCycle
  rw [table_boundary h]
  have e : cl (R o p) (ZMod p) i (cyclesMap q i a) = homologyMap q i (rClass _ _ n a) :=
    (ConcreteCategory.congr_hom (homologyπ_naturality q i) a).symm
  rw [e,← map_zero (homologyMap q i).hom,inj.eq_iff]

def relation (x : U _⦋1⦌) (n : ℕ) (y : Group p 1 n) (f : Bar.Co p) : Prop :=
  ∃ a : Z p n, rClass _ _ n a = y ∧ readCycle j x n a = f

theorem comparison (c : Cups p (space p 1)) (hc : IsCup c) :
    Nonempty (Comparison p c) := by
  refine ⟨⟨relation j x,?_,?_,?_,?_,?_⟩⟩
  · intro n y
    obtain ⟨a,ha⟩ := Bockstein.reps _ _ _ y
    exact ⟨_,a,ha,rfl⟩
  · rintro n _ _ ⟨a,rfl,rfl⟩
    exact table_closed h _
  · rintro n _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    rw [← read_sub,read_exact h j hj,map_sub,sub_eq_zero]
  · rintro n _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a-b,map_sub _ _ _,read_sub j a b⟩
  · rintro m n _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    obtain ⟨z,hz,he⟩ := hc m n a b
    exact ⟨_,⟨z,he,rfl⟩,read_cup h j a b z hz⟩

open Linearize (sphereHomeo sphereStep orientedCube)
omit h hj in
theorem comparison_exists (p : ℕ) (c : Cups p (space p 1)) (hc : IsCup c) :
    Nonempty (Comparison p c) := by
  obtain ⟨U,o,t,ht,_,hl,hm,hd,e,he,_⟩ :=
    OrientedSphereModel.model sphereHomeo.{0} (fun k => (sphereStep k).point_eq)
      orientedCube (fun _ => rfl) (fun _ _ => rfl)
      0 (Linearize.Simplex.chart 1) Linearize.Simplex.chart_boundary
  have h : Data o t := ⟨hl 0 (by decide),ht,hm,fun k => hd (k+1) (by omega)⟩
  let T := V o p
  let b : SSet.toTop.obj T ≅ (K (ZMod p) 1).space :=
    TopCat.isoOfHomeo (EMLetters.modelHomeo (ZMod p) o e he)
  let f := sSetTopAdj.unit.app T ≫ TopCat.toSSet.map b.hom
  refine comparison h f ?_ c hc
  have eq : raw.map f = cmp T ≫ sing.map b.hom := raw.map_comp _ _
  have hi := cmp_iso T (ZMod p)
  rw [eq]
  unfold pre at *
  rw [op_comp,CategoryTheory.Functor.map_comp]
  infer_instance

end Raw
end Transport

/-- All degrees above two in the cyclic case, for every representing
family and every cup operation satisfying the cochain formula. -/
theorem cyclicBasis : UniversalCyclicBaseSpec.cyclicBasis :=
  basis_of_comparison fun p _ c hc => Transport.comparison_exists p c hc

end IndexGeometry.TOP05.UniversalCyclicBase
