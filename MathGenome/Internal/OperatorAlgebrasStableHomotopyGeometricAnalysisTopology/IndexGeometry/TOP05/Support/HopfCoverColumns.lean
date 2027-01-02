import Mathlib.Data.Nat.Prime.Factorial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverColumns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfShuffleData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfShuffleChain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfShuffleKernel

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Columns
open HopfRestrictionSpec Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (A : Tables p I) {U V : SpaceLetter p I}

lemma leibniz (s : ℕ) (x y : List I → ZMod p) (w : List I) :
    differential A (cup s x y) w =
      cup (s+1) (differential A x) y w + (-1)^s * cup s x (differential A y) w := by
  induction s generalizing x w with
  | zero =>
    have h : differential A x (w.take 1) = 0 := by cases w <;> simp [differential]
    simp [cup, h]
    exact differential_scalar A (x []) y w
  | succ s ih =>
    match w with
    | [] => simp [cup, differential]
    | [i] => simp [cup, differential]
    | i :: j :: w =>
      rw [differential]
      have e : (fun l => cup (s+1) x y (i :: l)) = cup s (fun l => x (i :: l)) y := by
        funext l
        simp [cup]
      rw [e, ih]
      simp only [cup, List.take_succ_cons, List.drop_succ_cons, differential, pow_succ,
        sub_mul, Finset.sum_mul, mul_assoc]
      ring
variable {A}
variable {G : Generator A U V} {i j s t n : ℕ} {x y z : Co p I}

lemma d_empty : differential A emptyWord = 0 := by
  funext w
  match w with
  | [] | [_] => rfl
  | i::j::w =>
    have h : differential A (0 : Co p I) = 0 := (diffEnd A).map_zero
    rw [differential, show (fun l : List I => emptyWord (p := p) (i::l)) = 0 from rfl, h]
    simp [emptyWord]

def letter (G : Generator A U V) := prepend A G.a emptyWord

lemma letter_lower [Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (G : Generator A U V) (hh : 2 ≤ G.h) :
    differential A (letter G) ∈ E G 0 2 := by
  have h : delta A G.a ∈ (E G 0 2).comap (Chain.pref A emptyWord) := by
    apply delta_gen ha ex.small G
    · intro b hb c hc
      exact pair_prepend (pair_mem (mono_zero ha G hb) (mono_zero ha G hc) le_rfl)
        (show 0 < G.h by omega) le_rfl (pure_mem (Pure.nil 0))
    all_goals
      change prefixPair A emptyWord _ ∈ E G 0 2
      convert (E G 0 2).zero_mem using 1
      funext w
      match w with
      | [] | [_] => rfl
      | i::j::w =>
        by_cases hi : i = A.e <;> by_cases hj : j = A.e <;>
          simp [prefixPair,outer,pick,hi,hj]
  refine of_agree (inv_le G 0 2) (show prefixPair A emptyWord (delta A G.a) ∈ E G 0 2 from h) ?_
  intro w hw
  rw [letter, diff_prefix ha _ _ _ hw,d_empty,Pi.sub_apply]
  cases w <;> simp [prepend]

lemma invF (G : Generator A U V) (i n : ℕ) : Invisible A ≤ F G i n := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact inv_le _ _ _

lemma mul_lower (P : Filtration G) (hx : x ∈ F G i s) (hy : y ∈ F G (j+1) t) :
    cup s x y ∈ F G (i+j) (s+t) := by
  cases i with
  | zero => exact invF _ _ _ (inv_cup_left (A := A) hx _ y)
  | succ i =>
    rw [Nat.succ_add]
    exact P.mul i j s t x y hx hy

lemma lower_mul (P : Filtration G) (hx : x ∈ F G (i+1) s) (hy : y ∈ F G j t) :
    cup s x y ∈ F G (i+j) (s+t) := by
  cases j with
  | zero => exact invF _ _ _ (inv_cup_right (A := A) hy _ x)
  | succ j => exact P.mul i j s t x y hx hy

def Leading (G : Generator A U V) (i n : ℕ) (x : Co p I) :=
  x ∈ F G (i+1) n ∧ differential A x ∈ F G i (n+1)

lemma Leading.mul (P : Filtration G) (hx : Leading G i s x) (hy : Leading G j t y) :
    Leading G (i+j) (s+t) (cup s x y) := by
  refine ⟨P.mul _ _ _ _ _ _ hx.1 hy.1, ?_⟩
  rw [show differential A (cup s x y) =
      cup (s+1) (differential A x) y + ((-1 : ZMod p)^s) • cup s x (differential A y)
      from funext (leibniz A _ _ _)]
  exact Submodule.add_mem _ (by simpa [Nat.add_right_comm] using mul_lower P hx.2 hy.1)
    (Submodule.smul_mem _ _ (lower_mul P hx.1 hy.2))

def block (G : Generator A U V) (z : Co p I) :=
  if G.h = 2 then cup 1 z z else z

def rep (G : Generator A U V) (z : Co p I) : ℕ → Co p I
  | 0 => emptyWord
  | 1 => if G.h = 2 then z else letter G
  | i+2 => cup 2 (block G z) (rep G z i)

lemma leading_rep [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (P : Filtration G) (hz : Principal G z (l G))
    (dz : differential A z ∈ Forms A U (l G+1)) (i : ℕ) :
    Leading G i i (rep G z i) := by
  have hh := height_ge ha G hp.out
  have h : Leading G (l G) (l G) z := by
    refine ⟨hz.2.1, P.mono (show 1 ≤ l G by unfold l; split <;> decide) _ ?_⟩
    rwa [P.base]
  have hb : Leading G 2 2 (block G z) := by
    by_cases e : G.h = 2
    · have h1 : Leading G 1 1 z := by simpa only [l,ite_eq_left e] using h
      simp only [block, ite_eq_left e]
      have h2 := Leading.mul P h1 h1
      simpa only [Nat.reduceAdd] using h2
    · simpa [block,l,e] using h
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [rep]
    refine ⟨pure_mem (Pure.nil _), ?_⟩
    rw [d_empty]; exact Submodule.zero_mem _
  | one =>
    rw [rep]; split
    · rename_i e; simpa [l,e] using h
    refine ⟨?_,letter_lower ha ex G hh⟩
    have hm := prepend_mem (G := G) ex.small.unit (show 1 < G.h from hh)
      (show 1+0 ≤ 1 from le_rfl) (pure_mem (Pure.nil 0))
    have e : power A G.a 1 = G.a := lp ha _
    rw [lp ha, e] at hm
    exact hm
  | more i ih _ =>
    rw [rep, Nat.add_comm i 2]
    exact hb.mul P ih

/-- The raw leading-term calculation before compressing the exponent filtration. -/
def GapExact (G : Generator A U V) : Prop :=
  ∀ r, (∀ j, ord G j ≠ r+1) → ∀ n y, y ∈ E G (r+1) n →
    differential A y ∈ E G r (n+1) → RawRem G r n y

lemma rem_add_boundary (_P : Filtration G) (hx : x ∈ F G (i+1) n)
    (hy : ColumnRem G i (n+1) (y - differential A x)) : ColumnRem G i (n+1) y := by
  rcases hy with h | ⟨t,b,e,hb,h⟩
  · exact Or.inr ⟨n,x,rfl,hx,h⟩
  cases e
  refine Or.inr ⟨n,x+b,rfl,Submodule.add_mem _ hx hb,?_⟩
  rwa [show differential A (x+b) = differential A x + differential A b from
    (diffEnd A).map_add _ _, ← sub_sub]

lemma ord_succ (hh : 2 ≤ G.h) (i : ℕ) : ord G i + 1 ≤ ord G (i+1) :=
  ord_add hh i 1

lemma compress (ha : Hopf A) (P : Filtration G) (hh : 2 ≤ G.h) (gap : GapExact G)
    {r : ℕ} (hr : r < ord G (i+1)) (hy : y ∈ E G r n)
    (dy : differential A y ∈ F G (i+1) (n+1)) : ColumnRem G (i+1) n y := by
  induction r generalizing y n with
  | zero => exact Or.inl (Submodule.mem_sup_left (P.rawMono (Nat.zero_le (ord G i)) n hy))
  | succ r ih =>
    by_cases h : r+1 ≤ ord G i
    · exact Or.inl (Submodule.mem_sup_left (P.rawMono h n hy))
    have hg : ∀ j, ord G j ≠ r+1 := by
      intro j
      rcases le_or_gt j i with hji|hji
      · exact ne_of_lt (lt_of_le_of_lt (ord_mono hh hji) (lt_of_not_ge h))
      · exact ne_of_gt (lt_of_lt_of_le hr (ord_mono hh hji))
    rcases gap r hg n y hy (P.rawMono (show ord G i ≤ r by omega) _ dy) with h'|⟨t,b,e,hb,h'⟩
    · exact ih (by omega) h' dy
    subst n
    apply rem_add_boundary P (P.rawMono hr.le t hb)
    apply ih (by omega) h'
    rwa [show differential A (y - differential A b) =
      differential A y - differential A (differential A b) from (diffEnd A).map_sub _ _,
      show differential A (differential A b) = 0 from funext (Kernel.diff_diff ha b),sub_zero]

lemma from_raw (ha : Hopf A) (P : Filtration G) (hh : 2 ≤ G.h) (gap : GapExact G)
    (hi : 0 < i) (hy : RawRem G (ord G i - 1) n y)
    (dy : differential A y ∈ F G i (n+1)) : ColumnRem G i n y := by
  cases i with
  | zero => omega
  | succ i =>
    have ho := ord_succ (G := G) hh i
    have h : ord G (i+1) - 1 < ord G (i+1) := by omega
    rcases hy with h'|⟨t,b,e,hb,h'⟩
    · exact compress ha P hh gap h h' dy
    subst n
    rw [Nat.sub_add_cancel (by omega)] at hb
    apply rem_add_boundary P hb
    apply compress ha P hh gap h h'
    rwa [show differential A (y - differential A b) =
      differential A y - differential A (differential A b) from (diffEnd A).map_sub _ _,
      show differential A (differential A b) = 0 from funext (Kernel.diff_diff ha b),sub_zero]

lemma cup_unit (hx : x ∈ Forms A U s) :
    x - cup s x emptyWord ∈ Invisible A := by
  intro w hw
  rw [Pi.sub_apply,cup]
  by_cases e : w.length ≤ s
  · simp [List.take_of_length_le e,List.drop_eq_nil_of_le e,emptyWord]
  have h : x w = 0 := by by_contra hn; exact e (hx.2 w hw hn).le
  have h' : w.drop s ≠ [] := by simp [e]
  rw [h]
  cases hd : w.drop s <;> simp_all [emptyWord]

def RawSpan (G : Generator A U V) (v : ℕ → Co p I) :=
  ∀ i, 0 < i → ∀ n y, y ∈ E G (ord G i) n → differential A y ∈ Invisible A →
    RawRem G (ord G i - 1) n y ∨
    ∃ s x, n = s+i ∧ x ∈ Forms A U s ∧ differential A x ∈ Invisible A ∧
      RawRem G (ord G i - 1) n (y - cup s x (v i))

def RawShift (G : Generator A U V) (v : ℕ → Co p I) :=
  ∀ k, Even k → 0 < k → ∀ w, Principal G w k → differential A w ∈ Invisible A →
    ∀ i s x, x ∈ Forms A U s → differential A x ∈ Invisible A →
      RawRem G (ord G (k+i) - 1) (s+(k+i)) (cup k w (cup s x (v i)) - cup s x (v (k+i)))

lemma base_mul (P : Filtration G) (hx : x ∈ Forms A U s) (dx : differential A x ∈ Invisible A)
    (hy : Leading G i t y) : Leading G i (s+t) (cup s x y) := by
  have hx' : Leading G 0 s x := ⟨by rwa [P.base],dx⟩
  simpa using hx'.mul P hy

lemma assemble [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (P : Filtration G) (hz : Principal G z (l G))
    (dz : differential A z ∈ Forms A U (l G+1))
    (gap : GapExact G) (span : RawSpan G (rep G z)) (shift : RawShift G (rep G z)) :
    ColumnLaws G (rep G z) := by
  have hv := leading_rep ha ex P hz dz
  have hh := height_ge ha G hp.out
  refine ⟨fun i => (hv i).1,fun i => (hv i).2,?_,?_⟩
  · intro i n y hy dy
    by_cases e : i = 0
    · subst i
      rw [P.base] at hy
      exact Or.inr ⟨n,y,rfl,hy,dy,Or.inl (Submodule.mem_sup_right (cup_unit hy))⟩
    have hi := Nat.pos_of_ne_zero e
    rcases span i hi n y hy dy with h|⟨s,x,rfl,hx,dx,h⟩
    · exact Or.inl (from_raw ha P hh gap hi h (invF _ _ _ dy))
    refine Or.inr ⟨s,x,rfl,hx,dx,from_raw ha P hh gap hi h ?_⟩
    change diffEnd A (_ - _) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (invF _ _ _ dy) (base_mul P hx dx (hv i)).2
  · intro k he hk w hw dw i s x hx dx
    refine from_raw ha P hh gap (by omega) (shift k he hk w hw dw i s x hx dx) ?_
    have hw' : Leading G k k w := ⟨hw.2.1,invF _ _ _ dw⟩
    have left := (hw'.mul P (base_mul P hx dx (hv i))).2
    rw [show k+(s+i) = s+(k+i) by omega] at left
    change diffEnd A (_ - _) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ left (base_mul P hx dx (hv (k+i))).2

/- Vertical bar calculation in the monomial basis of k[t]/t^h. -/
namespace Vertical

variable (h : ℕ)

def cut (f : Words p) : Words p := fun w => f (1::(h-1)::w)

def hom (f : Words p) : Words p
  | [] => 0
  | [a] => if 1 < a then f [1,a-1] else 0
  | a::b::w => (if 1 < a then f (1::(a-1)::b::w) else 0) +
      if a+b = h then hom (cut h f) w else 0

def normal (f : Words p) : Words p
  | [] => f []
  | [a] => if a = 1 then f [1] else 0
  | a::b::w => if a+b = h then normal (cut h f) w else 0

lemma d_add (f g : Words p) (w) : d h (f+g) w = d h f w + d h g w := by
  induction w generalizing f g with
  | nil => simp [d]
  | cons a w ih =>
    cases w with
    | nil => simp [d]
    | cons b w =>
      rw [d,d,d,show (fun u => (f+g) (a::u)) =
        (fun u => f (a::u)) + (fun u => g (a::u)) from rfl, ih]
      simp only [Pi.add_apply]; split <;> ring

lemma d_zero (w) : d h (0 : Words p) w = 0 := by
  have e := d_add h (0 : Words p) 0 w
  simpa using e.symm

def pair (g : Words p) : Words p
  | a::b::w => if a+b = h then g w else 0
  | _ => 0

lemma d_pair (g : Words p) (a b : ℕ) (w) (hw : Valid h (a::b::w)) :
    d h (pair h g) (a::b::w) = if a+b = h then d h g w else 0 := by
  cases w with
  | nil => simp [d,pair]
  | cons c w =>
    simp only [valid_cons] at hw
    rw [d,d]
    have e : (fun u => pair h g (a::b::u)) = if a+b = h then g else 0 := by
      split <;> funext u <;> simp_all [pair]
    rw [e]
    simp only [pair]
    split_ifs <;> simp_all only [d_zero] <;> first | ring1 | omega

def first (f : Words p) : Words p
  | [] => 0
  | a::w => if 1 < a then f (1::(a-1)::w) else 0

lemma hom_split (f : Words p) : hom h f = first f + pair h (hom h (cut h f)) := by
  funext w
  match w with
  | [] | [_] => simp [hom, first,pair]
  | a::b::w => simp [hom, first,pair]

lemma first_step (f : Words p) (a b : ℕ) (w) (hw : Valid h (a::b::w)) :
    d h (first f) (a::b::w) + first (d h f) (a::b::w) =
      f (a::b::w) - if a+b = h then cut h f w else 0 := by
  simp only [valid_cons] at hw
  rw [d,first,first]
  have e : (fun u => first f (a::u)) =
      if 1 < a then (fun u => f (1::(a-1)::u)) else 0 := by
    split <;> funext u <;> simp_all [first]
  rw [e,ite_eq_left (show 1 < a+b by omega)]
  by_cases ha : 1 < a
  · rw [ite_eq_left ha,ite_eq_left ha,d,d,
      ite_eq_left (show 1+(a-1) < h by omega),show 1+(a-1) = a by omega,
      show a+b-1 = a-1+b by omega]
    by_cases hab : a+b = h
    · rw [ite_eq_left hab,cut,show a-1+b = h-1 by omega]
      split_ifs <;> first | omega | ring
    split_ifs <;> first | omega | ring
  · rw [ite_eq_right ha, ite_eq_right ha, d_zero, show a = 1 by omega]
    by_cases hab : 1+b = h
    · simp [hab,cut,show h-1=b by omega]
    simp [hab,show 1+b<h by omega]

lemma cut_d (hh : 2 ≤ h) (f : Words p) (w) (hw : Valid h w) :
    cut h (d h f) w = d h (cut h f) w := by
  unfold cut
  rw [d,ite_eq_right (by omega)]
  cases w with
  | nil => simp [d]
  | cons a w =>
    simp only [valid_cons] at hw
    rw [d,ite_eq_right (by omega),zero_sub,zero_sub,neg_neg]

lemma hom_congr (hh : 2 ≤ h) (f g : Words p) (e : ∀ v, Valid h v → f v = g v)
    (w) (hw : Valid h w) : hom h f w = hom h g w := by
  match w with
  | [] => rfl
  | [a] =>
    simp only [valid_cons] at hw
    rw [hom,hom]; split
    · exact e _ (by simp [valid_cons,show Valid h [] by simp [Valid]]; omega)
    · rfl
  | a::b::w =>
    simp only [valid_cons] at hw
    rw [hom,hom]
    congr 1
    · split
      · exact e _ (by simp only [valid_cons]; exact ⟨by omega,by constructor <;> omega,hw.2⟩)
      · rfl
    · split
      · exact hom_congr hh _ _ (fun v hv => e _ (by simp only [valid_cons]; exact
          ⟨by omega,by constructor <;> omega,hv⟩)) w hw.2.2
      · rfl

lemma contraction (hh : 2 ≤ h) (f : Words p) (w) (hw : Valid h w) :
    d h (hom h f) w + hom h (d h f) w = f w - normal h f w := by
  match w with
  | [] => simp [d,hom,normal]
  | [a] =>
    simp only [valid_cons] at hw
    by_cases ha : a = 1
    · simp [ha,d,hom,normal]
    rw [d,hom,ite_eq_left (by omega),d,ite_eq_left (by omega),d,normal,ite_eq_right ha,
      show 1+(a-1) = a by omega]
    ring
  | a::b::w =>
    have t := first_step h f a b w hw
    rw [hom_split h f,d_add,d_pair _ _ _ _ _ hw,hom_split h (d h f),Pi.add_apply,pair,normal]
    by_cases e : a+b = h
    · simp only [ite_eq_left e] at t ⊢
      have hv := ((valid_cons _ _ _).mp ((valid_cons _ _ _).mp hw).2).2
      rw [hom_congr h hh _ _ (cut_d h hh f) w hv]
      have ih := contraction hh (cut h f) w hv
      rw [add_add_add_comm, t, ih]; ring
    · simp [e] at t ⊢; exact t

def alt : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n+2 => 1::(h-1)::alt n

def pattern : List ℕ → Prop
  | [] => True
  | [a] => a = 1
  | a::b::w => a+b = h ∧ pattern w

instance (w : List ℕ) : Decidable (pattern h w) := Classical.propDecidable _

lemma alt_valid (hh : 2 ≤ h) (n : ℕ) :
    Valid h (alt h n) ∧ (alt h n).length = n ∧ pattern h (alt h n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [alt,pattern,Valid]
  | one => simp [alt,pattern,Valid,show 1<h by omega]
  | more n ih _ =>
    simp only [alt,valid_cons,List.length_cons,pattern,ih.1,ih.2.1,ih.2.2,and_true,true_and]
    omega

lemma pattern_weight (w) (hw : pattern h w) :
    w.sum = h * (w.length / 2) + w.length % 2 := by
  match w with
  | [] => simp
  | [a] => simpa [pattern] using hw
  | a::b::w =>
    rw [pattern] at hw
    rw [List.sum_cons,List.sum_cons,← Nat.add_assoc,hw.1,pattern_weight w hw.2,
      List.length_cons,List.length_cons,show (w.length+1+1)/2 = w.length/2+1 by omega,
      Nat.mul_succ]
    omega

lemma normal_eq (f : Words p) (w) :
    normal h f w = if pattern h w then f (alt h w.length) else 0 := by
  match w with
  | [] => simp [normal,pattern,alt]
  | [a] => simp [normal,pattern,alt]
  | a::b::w =>
    rw [normal,normal_eq (cut h f) w,List.length_cons,List.length_cons,alt]
    by_cases e : a+b=h <;> simp [pattern,e,cut]

lemma hom_support (hh : 2 ≤ h) (f : Words p) (w) (hw : Valid h w)
    (hf : ∀ u, Valid h u → u.length = w.length+1 → u.sum = w.sum → f u = 0) :
    hom h f w = 0 := by
  match w with
  | [] => rfl
  | [a] =>
    simp only [valid_cons] at hw
    rw [hom]; split
    · apply hf
      · simp [Valid]; omega
      · rfl
      · simp; omega
    · rfl
  | a::b::w =>
    simp only [valid_cons] at hw
    rw [hom]
    have e : hom h (cut h f) w = 0 ∨ a+b ≠ h := by
      by_cases he : a+b=h
      · left
        apply hom_support hh _ _ hw.2.2
        intro u hu hlen hsum
        apply hf
        · simp only [valid_cons]; exact ⟨by omega,by omega,hu⟩
        · simp [hlen]
        · simp only [List.sum_cons]; omega
      · exact Or.inr he
    rw [show (if a+b = h then hom h (cut h f) w else 0) = 0 by split <;> tauto, add_zero]
    split
    · apply hf
      · simp only [valid_cons]; exact ⟨by omega,by omega,hw.2⟩
      · rfl
      · simp only [List.sum_cons]; omega
    · rfl

lemma classify (hh : 2 ≤ h) (f : Words p) (w) (hw : Valid h w)
    (hf : ∀ u, Valid h u → u.length = w.length+1 → u.sum = w.sum → d h f u = 0) :
    f w = d h (hom h f) w + if pattern h w then f (alt h w.length) else 0 := by
  have e := contraction h hh f w hw
  rw [hom_support h hh _ _ hw hf,add_zero,normal_eq] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

lemma gap_exact (hh : 2 ≤ h) (f : Words p) (w) (hw : Valid h w)
    (hf : ∀ u, Valid h u → u.length = w.length+1 → u.sum = w.sum → d h f u = 0)
    (hg : w.sum ≠ h * (w.length / 2) + w.length % 2) :
    f w = d h (hom h f) w := by
  simpa [show ¬ pattern h w from fun e => hg (pattern_weight h w e)] using classify h hh f w hw hf

lemma alt_boundary (hh : 2 ≤ h) (f : Words p) (n : ℕ) : d h f (alt h n) = 0 := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero | one => simp [alt,d]
  | more n ih _ =>
    rw [alt]
    exact (cut_d h hh f _ (alt_valid h hh n).1).trans (ih _)

lemma normal_closed (f : Words p) (w) (hw : Valid h w) : d h (normal h f) w = 0 := by
  match w with
  | [] | [_] => rfl
  | a::b::[] =>
    simp only [valid_cons] at hw
    simp [d,normal,show a+b ≠ 1 by omega]
  | a::b::c::w =>
    have e := d_pair h (normal h (cut h f)) a b (c::w) hw
    simp only [valid_cons] at hw
    rw [normal_closed (cut h f) (c::w) ((valid_cons _ _ _).mpr hw.2.2),ite_self] at e
    rw [d,d] at e ⊢
    simpa only [pair,normal] using e


def H (f : TensorCo p I) (w : List ℕ) : Co p I :=
  fun u => hom h (fun v => f v u) w

lemma H_pair (f : TensorCo p I) (a b : ℕ) (w : List ℕ) :
    H h f (a::b::w) = (if 1 < a then f (1::(a-1)::b::w) else 0) +
      if a+b = h then H h (fun v => f (1::(h-1)::v)) w else 0 := by
  funext u
  simp only [H,hom,Pi.add_apply]
  split_ifs <;> rfl

lemma H_one (f : TensorCo p I) (a : ℕ) :
    H h f [a] = if 1 < a then f [1,a-1] else 0 := by
  funext u
  simp only [H,hom]; split <;> rfl

lemma H_rel (hh : 2 ≤ h) (f g : TensorCo p I) (w) (hw : Valid h w)
    (R : Co p I → Co p I → Prop) (rz : R 0 0)
    (ra : ∀ a b c d, R a b → R c d → R (a+c) (b+d))
    (hf : ∀ v, Valid h v → v.length = w.length+1 → v.sum = w.sum → R (f v) (g v)) :
    R (H h f w) (H h g w) := by
  match w with
  | [] => exact rz
  | [a] =>
    simp only [valid_cons] at hw
    rw [H_one,H_one]; split
    · apply hf
      · simp [Valid]; omega
      · rfl
      · simp; omega
    · exact rz
  | a::b::w =>
    simp only [valid_cons] at hw
    rw [H_pair,H_pair]
    apply ra
    · split
      · apply hf
        · simp only [valid_cons]; exact ⟨by omega,by omega,hw.2⟩
        · rfl
        · simp only [List.sum_cons]; omega
      · exact rz
    · split
      · apply H_rel hh _ _ w hw.2.2 R rz ra
        intro v hv hlen hsum
        apply hf
        · simp only [valid_cons]; exact ⟨by omega,by omega,hv⟩
        · simp [hlen]
        · simp only [List.sum_cons]; omega
      · exact rz

def vert (f : TensorCo p I) (w : List ℕ) (u : List I) := d h (fun v => f v u) w

lemma tensor_contraction (hh : 2 ≤ h) (A : Tables p I) (f : TensorCo p I) (w)
    (hw : Valid h w) (u : List I) :
    total h A (H h f) w u + H h (total h A f) w u =
      f w u - if pattern h w then f (alt h w.length) u else 0 := by
  have e := H_rel h hh (total h A f - vert h f) f w hw
    (fun a b => a = ((-1 : ZMod p)^(w.length+1)) • diffEnd A b)
    (by simp) (by intro a b c d hab hcd; rw [hab,hcd,map_add,smul_add])
    (by
      intro v _ hv _
      funext l
      simp [total,vert,hv,diffEnd])
  have hs : ∀ (x y : Words p) (v), hom h (x-y) v = hom h x v - hom h y v := by
    intro x y v
    induction v using List.twoStepInduction generalizing x y with
    | nil => simp [hom]
    | singleton a => simp only [hom,Pi.sub_apply]; split <;> simp
    | cons_cons a b v ih =>
      rw [hom,hom,hom,show cut h (x-y) = cut h x - cut h y from rfl,ih]
      simp only [Pi.sub_apply]; split_ifs <;> ring
  have he := congrFun e u
  change hom h ((fun v => total h A f v u) - (fun v => vert h f v u)) w =
    (-1 : ZMod p)^(w.length+1) * differential A (H h f w) u at he
  rw [hs,pow_succ] at he
  have hc := contraction h hh (fun v => f v u) w hw
  rw [normal_eq] at hc
  change d h (fun v => H h f v u) w + hom h (fun v => vert h f v u) w = _ at hc
  unfold total
  rw [← hc]
  change _ + hom h (fun v => total h A f v u) w = _
  rw [sub_eq_iff_eq_add.mp he]
  ring

def TensorForm (A : Tables p I) (U : SpaceLetter p I) (r n : ℕ) (f : TensorCo p I) :=
  ∀ w, Valid h w → w.sum = r →
    f w ∈ Forms A U (n-w.length) ∧ (n < w.length → f w ∈ Invisible A)

def TensorCycle (A : Tables p I) (r : ℕ) (f : TensorCo p I) :=
  ∀ w, Valid h w → w.sum = r → total h A f w ∈ Invisible A

def TensorExact (A : Tables p I) (U : SpaceLetter p I) (r n : ℕ) (f : TensorCo p I) :=
  ∃ b, TensorForm h A U r (n-1) b ∧
    ∀ w, Valid h w → w.sum = r → f w - total h A b w ∈ Invisible A

variable {r : ℕ} {f : TensorCo p I}
lemma H_form (hh : 2 ≤ h) (hf : TensorForm h A U r n f) :
    TensorForm h A U r (n-1) (H h f) := by
  intro w hw hr
  constructor
  · refine H_rel h hh f f w hw (fun a _ => a ∈ Forms A U (n-1-w.length))
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) ?_
    intro v hv hl hs
    rw [show n-1-w.length = n-v.length by omega]
    exact (hf v hv (hs.trans hr)).1
  · intro hn
    exact H_rel h hh f f w hw (fun a _ => a ∈ Invisible A) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun v hv hl hs => (hf v hv (hs.trans hr)).2 (by omega))

lemma alt_closed (hh : 2 ≤ h) (hc : TensorCycle h A r f)
    (hr : h * (i/2) + i%2 = r) :
    differential A (f (alt h i)) ∈ Invisible A := by
  obtain ⟨hv,hl,hp⟩ := alt_valid h hh i
  have e := pattern_weight h _ hp
  rw [hl,hr] at e
  intro u hu
  have hd := hc _ hv e u hu
  rw [total,alt_boundary h hh,zero_add,hl] at hd
  have hu' : IsUnit ((-1 : ZMod p)^i) := (isUnit_one.neg).pow _
  exact hu'.mul_right_eq_zero.mp hd

lemma tensor_exact (hh : 2 ≤ h) (hf : TensorForm h A U r n f)
    (hc : TensorCycle h A r f)
    (he : ∀ i, i ≤ n → h * (i/2) + i%2 = r → f (alt h i) ∈ Invisible A) :
    TensorExact h A U r n f := by
  refine ⟨H h f,H_form h hh hf,?_⟩
  intro w hw hr u hu
  have e := tensor_contraction h hh A f w hw u
  have hz : H h (total h A f) w u = 0 :=
    hom_support h hh _ w hw (fun v hv _ hs => hc v hv (hs.trans hr) u hu)
  rw [hz,add_zero] at e
  rw [Pi.sub_apply,e]
  by_cases hp : pattern h w
  · rw [ite_eq_left hp]
    have hsum := (pattern_weight h w hp).symm.trans hr
    have ha : f (alt h w.length) ∈ Invisible A := by
      rcases le_or_gt w.length n with hle|hlt
      · exact he _ hle hsum
      obtain ⟨hv,hl,hp'⟩ := alt_valid h hh w.length
      have hs := pattern_weight h _ hp'
      rw [hl,hsum] at hs
      exact (hf _ hv hs).2 (hl.symm ▸ hlt)
    rw [ha _ hu,sub_zero,sub_self]
  · simp [hp]

end Vertical

open Vertical

/-- Properties needed of the signed shuffle comparison to the tensor complex.
The normalization can be rescaled separately in each weight and total length. -/
structure Comparison (G : Generator A U V) (v : ℕ → Co p I) where
  project : ℕ → ℕ → Co p I →ₗ[ZMod p] TensorCo p I
  form : ∀ r n y, y ∈ E G (r+1) n →
    TensorForm G.h A U (r+1) n (project (r+1) n y)
  cycle : ∀ r n y, y ∈ E G (r+1) n → differential A y ∈ E G r (n+1) →
    TensorCycle G.h A (r+1) (project (r+1) n y)
  reflect : ∀ r n y, y ∈ E G (r+1) n → differential A y ∈ E G r (n+1) →
    TensorExact G.h A U (r+1) n (project (r+1) n y) → RawRem G r n y
  eval : ∀ i s x, 0 < i → x ∈ Forms A U s → differential A x ∈ Invisible A →
    project (ord G i) (s+i) (cup s x (v i)) (alt G.h i) - x ∈ Invisible A
  eval_mul : ∀ k, Even k → 0 < k → ∀ w, Principal G w k → differential A w ∈ Invisible A →
    ∀ i s x, x ∈ Forms A U s → differential A x ∈ Invisible A →
      project (ord G (k+i)) (s+(k+i)) (cup k w (cup s x (v i))) (alt G.h (k+i)) - x ∈ Invisible A

variable {v : ℕ → Co p I} (C : Comparison G v)
include C

lemma Comparison.gaps (hh : 2 ≤ G.h) : GapExact G := by
  intro r hg n y hy dy
  exact C.reflect r n y hy dy (tensor_exact G.h hh (C.form r n y hy) (C.cycle r n y hy dy)
    (fun j _ he => (hg j he).elim))

lemma Comparison.detect (P : Filtration G) (hh : 2 ≤ G.h) (hi : 0 < i)
    (hy : Leading G i n y)
    (he : i ≤ n → C.project (ord G i) n y (alt G.h i) ∈ Invisible A) :
    RawRem G (ord G i - 1) n y := by
  have ho : 1 ≤ ord G i := ord_mono hh (show 1 ≤ i from hi)
  have hm : y ∈ E G (ord G i - 1 + 1) n := by rw [Nat.sub_add_cancel ho]; exact hy.1
  have hd : differential A y ∈ E G (ord G i - 1) (n+1) := by
    cases i with
    | zero => omega
    | succ j =>
      have e := ord_succ (G := G) hh j
      exact P.rawMono (show ord G j ≤ ord G (j+1) - 1 by omega) _ hy.2
  refine C.reflect _ _ _ hm hd (tensor_exact G.h hh (C.form _ _ _ hm) (C.cycle _ _ _ hm hd) ?_)
  rw [Nat.sub_add_cancel ho]
  intro j hj e
  have hs : StrictMono (ord G) := strictMono_nat_of_lt_succ (fun a => ord_succ hh a)
  obtain rfl : j = i := hs.injective e
  exact he hj

lemma Comparison.span (P : Filtration G) (hh : 2 ≤ G.h)
    (hv : ∀ i, Leading G i i (v i)) : RawSpan G v := by
  intro i hi n y hy dy
  have h : Leading G i n y := ⟨hy,invF _ _ _ dy⟩
  by_cases e : i ≤ n
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' e
    have ho : 1 ≤ ord G i := ord_mono hh (show 1 ≤ i from hi)
    have hm : y ∈ E G (ord G i - 1 + 1) (s+i) := by rwa [Nat.sub_add_cancel ho]
    have hf := C.form _ _ _ hm
    have hc := C.cycle _ _ _ hm (inv_le _ _ _ dy)
    rw [Nat.sub_add_cancel ho] at hf hc
    let x := C.project (ord G i) (s+i) y (alt G.h i)
    obtain ⟨ha,hl,hp⟩ := alt_valid G.h hh i
    have hs := pattern_weight G.h _ hp
    rw [hl] at hs
    have hx : x ∈ Forms A U s := by simpa [hl] using (hf _ ha hs).1
    have dx : differential A x ∈ Invisible A := alt_closed G.h hh hc (i := i) rfl
    have hm' := base_mul P hx dx (hv i)
    refine Or.inr ⟨s,x,rfl,hx,dx,C.detect P hh hi ⟨Submodule.sub_mem _ hy hm'.1,?_⟩ ?_⟩
    · change diffEnd A (_ - _) ∈ _
      rw [map_sub]
      exact Submodule.sub_mem _ h.2 hm'.2
    · intro _
      rw [map_sub,Pi.sub_apply,← neg_sub]
      exact Submodule.neg_mem _ (C.eval i s x hi hx dx)
  exact Or.inl (C.detect P hh hi h (fun hn => (e hn).elim))

lemma Comparison.shift (P : Filtration G) (hh : 2 ≤ G.h)
    (hv : ∀ i, Leading G i i (v i)) : RawShift G v := by
  intro k he hk w hw dw i s x hx dx
  have hw' : Leading G k k w := ⟨hw.2.1,invF _ _ _ dw⟩
  have left := hw'.mul P (base_mul P hx dx (hv i))
  rw [show k+(s+i) = s+(k+i) by omega] at left
  have right := base_mul P hx dx (hv (k+i))
  have hi : 0 < k+i := by omega
  refine C.detect P hh hi ⟨Submodule.sub_mem _ left.1 right.1,?_⟩ ?_
  · change diffEnd A (_ - _) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ left.2 right.2
  · intro _
    rw [map_sub,Pi.sub_apply]
    simpa using (Invisible A).sub_mem (C.eval_mul k he hk w hw dw i s x hx dx)
      (C.eval (k+i) s x hi hx dx)

omit C in
theorem of_comparison (hp : p.Prime) (ha : Hopf A) (ex : Extension A U V)
    (hz : Principal G z (l G)) (dz : differential A z ∈ Forms A U (l G+1))
    (comp : Comparison G (rep G z)) : ∃ v, ColumnLaws G v := by
  let _ : Fact p.Prime := ⟨hp⟩
  have P := (coverFiltration p hp I A ha U V ex G).2.2
  have hh := height_ge ha G hp
  have hv := leading_rep ha ex P hz dz
  exact ⟨_,assemble ha ex P hz dz (comp.gaps hh) (comp.span P hh hv) (comp.shift P hh hv)⟩

omit C
variable {L : Readers p I}

variable (ha : Hopf A) (ex : Extension A U V) (hL : Reads G L)
include ha ex hL

def Blocked (h : ℕ) : List ℕ → Prop
  | [] | [_] => True
  | a::b::w => h ≤ a+b ∧ Blocked h (b::w)

omit ha ex hL in
lemma alt_blocked (h : ℕ) (hh : 2 ≤ h) (n : ℕ) : Blocked h (alt h n) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [alt,Blocked]
  | more n ih _ =>
    rw [alt,Blocked]
    refine ⟨by omega,?_⟩
    match n with
    | 0 => simp [alt,Blocked]
    | 1 =>
      rw [alt,Blocked]
      exact ⟨by omega,trivial⟩
    | k+2 =>
      rw [alt,Blocked]
      exact ⟨by omega,ih⟩

omit ha ex hL in
lemma split_prefix (A : Tables p I) (z : Arr p I) (x : Co p I) :
    prefixPair A x z = cup 2 (prefixPair A emptyWord z) x := by
  funext w
  match w with
  | [] | [_] => simp [prefixPair,cup]
  | a::b::w => simp [prefixPair,cup,emptyWord,ite_mul]

lemma read_boundary [Fact p.Prime] {r w} (hw : Valid G.h w) (hb : Blocked G.h w)
    (hlen : w.length = n+1) (hx : x ∈ E G r n) :
    readWord L w (differential A x) = 0 := by
  refine E_ind (P := fun y => readWord L w (diffEnd A y) = 0) hx
    (fun _ h => read_inv ha ex hL hw (inv_diff ha h)) ?_ ?_ ?_
  · intro y hy
    change readWord L w (differential A y) = 0
    clear hx
    induction hy generalizing w with
    | nil => rw [d_empty,map_zero]
    | @cons r n j t x b hu hj ht hx ih =>
      match w with
      | [] | [_] => simp at hlen
      | a::c::w =>
        have htail := ((valid_cons _ _ _).mp hw).2
        have hh := ((valid_cons _ _ _).mp hw).1
        rw [Blocked] at hb
        let f := dualProduct A b (power A G.a j)
        have hi : differential A (prepend A f x) -
            (prefixPair A x (delta A f) - prepend A f (differential A x)) ∈ Invisible A :=
          fun u h => sub_eq_zero.mpr (diff_prefix ha _ _ u h)
        have e := read_inv ha ex hL hw hi
        rw [map_sub,sub_eq_zero,map_sub,read_prepend hL ha ex hh.1 hh.2,
          ih htail hb.2 (by simpa using hlen),mul_zero,sub_zero,split_prefix] at e
        erw [e,show a::c::w = [a,c]++w from rfl,read_mul]
        have hp : prefixPair A emptyWord (delta A f) ∈ E G j 2 :=
          pair_prepend (delta_monomial ha ex.small G hu j) hj le_rfl (pure_mem (Pure.nil 0))
        have hv : Valid G.h [a,c] := by simp only [valid_cons] at hw ⊢; exact
          ⟨hw.1,hw.2.1,by simp [Valid]⟩
        rw [read_lower ha ex hL hv (by simp; omega) hp,zero_mul]
  · intro a b h₁ h₂; rw [map_add,map_add,h₁,h₂,add_zero]
  · intro a b h₁; rw [map_smul,map_smul,h₁,smul_zero]

def coeff (G : Generator A U V) : ZMod p := (G.h-1).factorial

lemma read_letter (hh : 2 ≤ G.h) : readWord L [1] (letter G) = 1 := by
  rw [letter,read_prepend hL ha ex (by decide) hh]
  have e := read_power ha ex hL (by decide : 0 < 1) hh hh
  have hp : power A G.a 1 = G.a := lp ha _
  rw [hp] at e
  rw [e]
  change (if (1 : ℕ) = 1 then (Nat.factorial 1 : ZMod p) else 0) * 1 = 1
  simp

lemma read_seed (hh : 2 ≤ G.h) (he : G.h ≠ 2) :
    readWord L [1,G.h-1] (Seed G) = coeff G := by
  have eh : G.h = p := by rw [G.height] at *; split_ifs at * <;> simp_all
  rw [Seed,ite_eq_right he,map_sum,sum_eq_single 1]
  · rw [ite_eq_right (by decide),map_smul,read_prepend hL ha ex (by decide) hh,
      read_prepend hL ha ex (by omega) (by omega),
      read_power ha ex hL (by decide) hh hh,read_power ha ex hL (by omega) (by omega) (by omega)]
    have e : readWord L [] emptyWord = 1 := rfl
    simp [e,coeff,eh,Nat.div_self (show 0 < p by omega)]
  · intro j hj hj'
    rw [mem_range] at hj
    by_cases e : j = 0
    · simp [e]
    rw [ite_eq_right e,map_smul,read_prepend hL ha ex (by decide) hh,
      read_power ha ex hL (by decide) hh (by omega),ite_eq_right (Ne.symm hj'),zero_mul,smul_zero]
  · simp [show 1 < p by omega]

lemma principal_eval [hp : Fact p.Prime] (hy : Principal G y i) (hi : 0 < i) :
    readWord L (alt G.h i) y = readWord L (alt G.h i) (cupPower (l G) (Seed G) (i/l G)) := by
  have hh := height_ge ha G hp.out
  obtain ⟨hv,hl,ht⟩ := alt_valid G.h hh i
  obtain ⟨b,hb,h⟩ := hy.2.2 hi
  have hw := pattern_weight G.h _ ht
  rw [hl] at hw
  have ho : 1 ≤ ord G i := ord_mono hh (show 1 ≤ i from hi)
  have hr := read_lower ha ex hL hv (show ord G i - 1 < _ by rw [hw]; exact Nat.sub_lt ho (by decide)) h
  rw [map_sub,map_sub,read_boundary ha ex hL hv (alt_blocked _ hh _) (by omega) hb,
    sub_zero,sub_eq_zero] at hr
  exact hr

omit ha ex hL in
lemma read_cup (L : Readers p I) {m} (v w : List ℕ) (hv : v.length = m) (x y : Co p I) :
    readWord L (v++w) (cup m x y) = readWord L v x * readWord L w y := by
  subst m; exact read_mul _ _ _ _ _

lemma eval_small [hp : Fact p.Prime] (hz : Principal G z (l G)) (he : G.h = 2) :
    readWord L [1] z = 1 := by
  have h := principal_eval ha ex hL hz (by simp [l,he])
  have e : Seed G = letter G := by simp [Seed,letter,he]
  erw [e,show l G = 1 by simp [l,he],alt,Nat.div_one,cupPower,cupPower,
    read_cup L [1] [] rfl] at h
  rw [h,read_letter ha ex hL he.ge]
  exact one_mul _ |>.trans rfl

lemma eval_large [hp : Fact p.Prime] (hz : Principal G z (l G)) (he : G.h ≠ 2) :
    readWord L [1,G.h-1] z = coeff G := by
  have h := principal_eval ha ex hL hz (by simp [l,he])
  erw [show l G = 2 by simp [l,he],alt,alt,show 2/2=1 from rfl,cupPower,cupPower,
    read_cup L [1,G.h-1] [] rfl] at h
  rw [h,read_seed ha ex hL (height_ge ha G hp.out) he]
  exact mul_one _

lemma eval_rep [hp : Fact p.Prime] (hz : Principal G z (l G)) (i : ℕ) :
    readWord L (alt G.h i) (rep G z i) = coeff G ^ (i/2) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [rep,alt,show 0/2=0 from rfl,pow_zero]; rfl
  | one =>
    rw [rep,alt,show 1/2=0 from rfl,pow_zero]
    split
    · exact eval_small ha ex hL hz ‹_›
    · exact read_letter ha ex hL (height_ge ha G hp.out)
  | more i ih _ =>
    rw [rep,alt,show 1::(G.h-1)::alt G.h i = [1,G.h-1] ++ alt G.h i from rfl,
      read_cup L (m := 2) [1,G.h-1] _ rfl,ih,show (i+2)/2=i/2+1 by omega,pow_succ']
    congr 1
    rw [block]
    split
    · rename_i he
      have e := eval_small ha ex hL hz he
      rw [show [1,G.h-1]=[1]++[1] by simp [he],read_cup L (m := 1) [1] _ rfl,e]
      simp [coeff,he]
    · exact eval_large ha ex hL hz ‹_›

lemma eval_even [hp : Fact p.Prime] (hy : Principal G y i) (hi : 0 < i) (he : Even i) :
    readWord L (alt G.h i) y = coeff G ^ (i/2) := by
  rw [principal_eval ha ex hL hy hi]
  obtain ⟨n,rfl⟩ := he
  clear hy hi
  induction n with
  | zero =>
    rw [Nat.zero_add,alt,Nat.zero_div,cupPower,Nat.zero_div,pow_zero]; rfl
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+2 by omega,alt,show (n+n+2)/2=(n+n)/2+1 by omega,pow_succ']
    by_cases e : G.h = 2
    · rw [show l G = 1 by simp [l,e],Nat.div_one] at ih ⊢
      rw [cupPower,cupPower,show G.h-1 = 1 by omega]
      have h : readWord L [1] (Seed G) = 1 := by
        rw [show Seed G = letter G by simp [Seed,letter,e]]
        exact read_letter ha ex hL e.ge
      rw [show 1::1::alt G.h (n+n) = [1]++([1]++alt G.h (n+n)) from rfl,
        read_cup L (m := 1) [1] _ rfl,read_cup L (m := 1) [1] _ rfl,h,ih]
      simp [coeff,e]
    · rw [show l G = 2 by simp [l,e]] at ih ⊢
      rw [show (n+n+2)/2=(n+n)/2+1 by omega,cupPower,
        show 1::(G.h-1)::alt G.h (n+n) = [1,G.h-1]++alt G.h (n+n) from rfl,
        read_cup L (m := 2) [1,G.h-1] _ rfl,ih,read_seed ha ex hL (height_ge ha G hp.out) e]

omit ha ex hL in
lemma slice_cup (i : I) (s : ℕ) (x y : Co p I) :
    slice i (cup (s+1) x y) = cup s (slice i x) y := rfl

omit ha ex hL in
lemma pull_cup (L : Readers p I) (a s : ℕ) (x y : Co p I) :
    pull L a (cup (s+1) x y) = cup s (pull L a x) y := by
  funext u
  rw [pull_apply,cup,pull_apply]
  have e : (fun i => cup (s+1) x y (i::u)) =
      y (u.drop s) • (fun i => x (i::u.take s)) := by funext i; simp [cup,mul_comm]
  rw [e,map_smul,smul_eq_mul,mul_comm]

lemma shuffle_base {v u} (hv : Valid G.h v) (hu : A.e ∉ u) (hle : u.length ≤ s)
    (hx : x ∈ Forms A U s) (y : Co p I) :
    shuffle G L v u (cup s x y) = (-1)^(v.length*s) * x u * readWord L v y := by
  induction s generalizing x u with
  | zero =>
    have e : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst u
    rw [shuffle_nil]
    change readWord L v (x [] • y) = _
    simp
  | succ s ih =>
    cases v with
    | nil =>
      rw [shuffle]
      change cup (s+1) x y u = _ * _ * y []
      simp [cup,List.take_of_length_le hle,List.drop_eq_nil_of_le hle]
    | cons a v =>
      have ht := (valid_cons _ _ _).mp hv
      have hz := pull_base ha ex hL ht.1 hx y
      cases u with
      | nil =>
        have h : x [] = 0 := by by_contra hn; have := hx.2 [] hu hn; simp at this
        rw [shuffle_nil,← read_pull,read_inv ha ex hL ht.2 hz,h,mul_zero,zero_mul]
      | cons i u =>
        rw [shuffle_cons,shuffle_inv ha ex hL ht.2 hu hz,slice_cup]
        simp only [List.mem_cons,not_or] at hu
        rw [ih hu.2 (by simpa using hle) (slice_base (Ne.symm hu.1) hx),
          Nat.mul_succ,pow_add,show slice i x u = x (i::u) from rfl]
        ring

lemma shuffle_short {u : List I} (hu : A.e ∉ u) (hle : u.length < s)
    (hx : x ∈ Forms A U s) (y : Co p I) (k) (z : Co p I) {v} (hv : Valid G.h v)
    (hk : k ≤ v.length) :
    shuffle G L v u (cup k z (cup s x y)) = 0 := by
  induction k generalizing u v z with
  | zero =>
    change shuffle G L v u (z [] • cup s x y) = _
    have e : x u = 0 := by by_contra hn; exact hle.ne (hx.2 _ hu hn)
    rw [map_smul,shuffle_base ha ex hL hv hu hle.le hx,e,mul_zero,zero_mul,smul_zero]
  | succ k ih =>
    cases v with
    | nil => simp at hk
    | cons a v =>
      have ht := (valid_cons _ _ _).mp hv
      simp at hk
      cases u with
      | nil =>
        rw [shuffle_nil,← read_pull,pull_cup,← shuffle_nil G]
        exact ih hu hle _ ht.2 hk
      | cons i u =>
        rw [shuffle_cons,pull_cup,slice_cup,ih hu hle _ ht.2 hk,
          ih (fun h => hu (List.mem_cons_of_mem _ h)) (by simp at hle; omega) _ hv (by simp; omega)]
        simp

lemma shuffle_sandwich {v t : List ℕ} {u : List I} (hv : Valid G.h v) (ht : Valid G.h t)
    (hu : A.e ∉ u) (hl : u.length = s) (hx : x ∈ Forms A U s) (y z : Co p I) :
    shuffle G L (v++t) u (cup v.length z (cup s x y)) =
      signV G v.sum u * readWord L v z * ((-1)^(t.length*s) * x u * readWord L t y) := by
  induction v generalizing z with
  | nil =>
    change shuffle G L t u (z [] • cup s x y) = _ * z [] * _
    rw [map_smul,shuffle_base ha ex hL ht hu hl.le hx]
    simp [signV]
  | cons a v ih =>
    have hv' := ((valid_cons _ _ _).mp hv).2
    have hp : Valid G.h (a::v++t) := by
      intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact hv _ h
      · exact ht _ h
    rw [List.cons_append,List.length_cons]
    have e : shuffle G L (a::(v++t)) u (cup (v.length+1) z (cup s x y)) =
        signV G a u * shuffle G L (v++t) u (cup v.length (pull L a z) (cup s x y)) := by
      cases u with
      | nil => rw [shuffle_nil,← read_pull,pull_cup,shuffle_nil]; simp [signV]
      | cons i u =>
        have h := shuffle_short ha ex hL (u := u) (fun h => hu (List.mem_cons_of_mem _ h))
          (by simp at hl; omega : u.length < s) hx y v.length (slice i z) hp (by simp; omega)
        erw [shuffle_cons,slice_cup,h,pull_cup,mul_zero,add_zero]
    rw [e,ih hv',read_pull,List.sum_cons]
    simp only [signV,Nat.mul_add,Nat.add_mul,pow_add]
    ring

omit ha ex hL

lemma alt_add (h k i : ℕ) (he : Even k) : alt h (k+i) = alt h k ++ alt h i := by
  obtain ⟨n,rfl⟩ := he
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+2 by omega,show n+n+2+i=n+n+i+2 by omega,alt,alt,ih]
    rfl

lemma even_sign (G : Generator A U V) (k : ℕ) (he : Even k) (u : List I) :
    signV G (ord G k) u = 1 := by
  have e : Even (G.D * ord G k) := by
    by_cases hh : G.h = 2
    · have ho : ord G k = k := by unfold ord; rw [hh]; omega
      rw [ho]; exact he.mul_left _
    · have hd : Even G.D := by
        rw [Nat.even_iff]
        have h := G.height
        split at h <;> omega
      exact hd.mul_right _
  exact (e.mul_right _).neg_one_pow

def scale (G : Generator A U V) (r n : ℕ) : ZMod p :=
  let i := Function.invFun (ord G) r
  (-1)^(i * (n-i)) * (coeff G ^ (i/2))⁻¹

def project (G : Generator A U V) (L : Readers p I) (r n : ℕ) :
    Co p I →ₗ[ZMod p] TensorCo p I :=
  LinearMap.pi fun v => LinearMap.pi fun u => scale G r n • shuffle G L v u

lemma coeff_unit (hp : p.Prime) (G : Generator A U V) : IsUnit (coeff G) := by
  have h : G.h-1 < p := by
    have he := G.height
    have := hp.two_le
    split at he <;> omega
  exact ⟨ZMod.unitOfCoprime _ (hp.coprime_factorial_of_lt h).symm,rfl⟩

lemma scaled [Fact p.Prime] (hp : p.Prime) (hh : 2 ≤ G.h) (s i : ℕ) (b : ZMod p) :
    scale G (ord G i) (s+i) * ((-1)^(i*s) * b * coeff G^(i/2)) = b := by
  have hs : StrictMono (ord G) := strictMono_nat_of_lt_succ (fun a => ord_succ hh a)
  simp only [scale, Function.leftInverse_invFun hs.injective i,Nat.add_sub_cancel]
  have e := (coeff_unit hp G).pow (i/2)
  have t : (-1 : ZMod p)^(i*s) * (-1)^(i*s) = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  calc
    _ = ((-1 : ZMod p)^(i*s) * (-1)^(i*s)) * b * ((coeff G^(i/2))⁻¹ * coeff G^(i/2)) := by ring
    _ = b := by rw [t,e.inv_mul_cancel,one_mul,mul_one]

include ha ex hL

lemma project_form {r} (hy : y ∈ E G r n) :
    TensorForm G.h A U r n (project G L r n y) := by
  intro w hw hr
  have h : project G L r n y w ∈ output A U r n w :=
    Submodule.smul_mem _ (scale G r n) (image_mem ha ex hL hy hw hr.ge)
  rw [output] at h
  split at h
  · exact ⟨Invisible_Forms _ _ _ h,fun _ => h⟩
  · exact ⟨h,fun hn => by omega⟩

lemma alt_form [hp : Fact p.Prime] (hy : y ∈ E G (ord G i) (s+i)) :
    project G L (ord G i) (s+i) y (alt G.h i) ∈ Forms A U s := by
  obtain ⟨hv,hl,ht⟩ := alt_valid G.h (height_ge ha G hp.out) i
  have e := pattern_weight G.h _ ht
  rw [hl] at e
  simpa [hl] using (project_form ha ex hL hy _ hv e).1

omit ha ex hL in
lemma inv_of_length (hx : x ∈ Forms A U s) (hy : y ∈ Forms A U s)
    (he : ∀ w, A.e ∉ w → w.length = s → x w = y w) : x - y ∈ Invisible A := by
  intro u hu
  apply sub_eq_zero.mpr
  by_cases e : u.length = s
  · exact he u hu e
  have h₁ : x u = 0 := by by_contra hn; exact e (hx.2 _ hu hn)
  have h₂ : y u = 0 := by by_contra hn; exact e (hy.2 _ hu hn)
  exact h₁.trans h₂.symm

lemma project_eval [hp : Fact p.Prime] (P : Filtration G) (hz : Principal G z (l G))
    (dz : differential A z ∈ Forms A U (l G+1)) (i s : ℕ) (hx : x ∈ Forms A U s)
    (dx : differential A x ∈ Invisible A) :
    project G L (ord G i) (s+i) (cup s x (rep G z i)) (alt G.h i) - x ∈ Invisible A := by
  have hh := height_ge ha G hp.out
  have h := base_mul P hx dx (leading_rep ha ex P hz dz i)
  apply inv_of_length (alt_form ha ex hL (i := i) (s := s) h.1) hx
  intro u hu hl
  obtain ⟨hv,he,_⟩ := alt_valid G.h hh i
  change scale G (ord G i) (s+i) * shuffle G L (alt G.h i) u _ = _
  rw [shuffle_base ha ex hL hv hu hl.le hx,he,eval_rep ha ex hL hz,scaled hp.out hh]

lemma project_shift [hp : Fact p.Prime] (P : Filtration G) (hz : Principal G z (l G))
    (dz : differential A z ∈ Forms A U (l G+1))
    {k} (he : Even k) (hk : 0 < k) {w} (hw : Principal G w k)
    (dw : differential A w ∈ Invisible A) (i s : ℕ) (hx : x ∈ Forms A U s)
    (dx : differential A x ∈ Invisible A) :
    project G L (ord G (k+i)) (s+(k+i)) (cup k w (cup s x (rep G z i))) (alt G.h (k+i)) -
      x ∈ Invisible A := by
  have hh := height_ge ha G hp.out
  have hw' : Leading G k k w := ⟨hw.2.1,invF _ _ _ dw⟩
  have h := hw'.mul P (base_mul P hx dx (leading_rep ha ex P hz dz i))
  rw [show k+(s+i)=s+(k+i) by omega] at h
  apply inv_of_length (alt_form ha ex hL (i := k+i) (s := s) h.1) hx
  intro u hu hl
  obtain ⟨hv,hlv,ht⟩ := alt_valid G.h hh k
  obtain ⟨hv',hlv',_⟩ := alt_valid G.h hh i
  have e := pattern_weight G.h _ ht
  rw [hlv] at e
  change (alt G.h k).sum = ord G k at e
  have hs := shuffle_sandwich ha ex hL hv hv' hu hl hx (rep G z i) w
  rw [hlv,hlv',e,even_sign G k he,one_mul,eval_even ha ex hL hw hk he,eval_rep ha ex hL hz] at hs
  change scale G _ _ * shuffle G L (alt G.h (k+i)) u _ = _
  rw [alt_add _ _ _ he,hs]
  have es : (-1 : ZMod p)^((k+i)*s) = (-1)^(i*s) := by
    rw [Nat.add_mul,pow_add,(he.mul_right s).neg_one_pow,one_mul]
  have hs' := scaled hp.out hh s (k+i) (x u)
  rw [es,show (k+i)/2=k/2+i/2 by obtain ⟨m,hm⟩ := he; omega,pow_add] at hs'
  exact Eq.trans (by ring) hs'

omit ha ex hL

def ShuffleCycle (G : Generator A U V) (L : Readers p I) :=
  ∀ r n y, y ∈ E G (r+1) n → differential A y ∈ E G r (n+1) →
    TensorCycle G.h A (r+1) (project G L (r+1) n y)

def ShuffleReflect (G : Generator A U V) (L : Readers p I) :=
  ∀ r n y, y ∈ E G (r+1) n → differential A y ∈ E G r (n+1) →
    TensorExact G.h A U (r+1) n (project G L (r+1) n y) → RawRem G r n y

theorem of_shuffle (hp : p.Prime) (ha : Hopf A) (ex : Extension A U V)
    (hz : Principal G z (l G)) (dz : differential A z ∈ Forms A U (l G+1))
    (hL : Reads G L) (hc : ShuffleCycle G L) (hr : ShuffleReflect G L) :
    ∃ v, ColumnLaws G v := by
  let _ : Fact p.Prime := ⟨hp⟩
  have P := (coverFiltration p hp I A ha U V ex G).2.2
  apply of_comparison hp ha ex hz dz
  exact ⟨project G L,fun _ _ _ h => project_form ha ex hL h,hc,hr,
    fun i s x _ hx dx => project_eval ha ex hL P hz dz i s hx dx,
    fun k he hk w hw dw i s x hx dx => project_shift ha ex hL P hz dz he hk hw dw i s hx dx⟩

def monomial (G : Generator A U V) : List ℕ → Co p I
  | [] => emptyWord
  | a::v => prepend A (power A G.a a) (monomial G v)

def factor (p : ℕ) (v : List ℕ) : ZMod p := (v.map (fun j => (j.factorial : ZMod p))).prod

lemma factor_unit (hp : p.Prime) (G : Generator A U V) {v} (hv : Valid G.h v) :
    IsUnit (factor p v) := by
  induction v with
  | nil => simp [factor]
  | cons a v ih =>
    rw [valid_cons] at hv
    have hh : G.h ≤ p := by
      have e := G.height; have := hp.two_le; split at e <;> omega
    exact IsUnit.mul (show IsUnit (a.factorial : ZMod p) from
      ⟨ZMod.unitOfCoprime _ (hp.coprime_factorial_of_lt (by omega : a < p)).symm,rfl⟩) (ih hv.2)

include ha ex
lemma monomial_mem {v} (hv : Valid G.h v) :
    monomial G v ∈ E G v.sum v.length := by
  induction v with
  | nil => exact pure_mem (Pure.nil 0)
  | cons a v ih =>
    rw [valid_cons] at hv
    have h := prepend_mem ex.small.unit hv.1.2 le_rfl (ih hv.2)
    rw [lp ha] at h
    exact h

include hL

lemma read_monomial {v w} (hv : Valid G.h v) (hw : Valid G.h w) (hl : v.length = w.length) :
    readWord L v (monomial G w) = if v = w then factor p w else 0 := by
  induction w generalizing v with
  | nil =>
    have e : v = [] := List.eq_nil_of_length_eq_zero hl
    subst v
    rw [ite_eq_left rfl]
    rfl
  | cons b w ih =>
    cases v with
    | nil => simp at hl
    | cons a v =>
      rw [valid_cons] at hv hw
      rw [monomial,read_prepend hL ha ex hv.1.1 hv.1.2,read_power ha ex hL hv.1.1 hv.1.2 hw.1.2,
        ih hv.2 hw.2 (by simpa using hl)]
      by_cases e : a = b <;> by_cases h : v = w <;> simp [e,h,factor]

lemma image_short {v w} (hv : Valid G.h v) (hw : Valid G.h w) (hs : v.sum = w.sum)
    (hl : v.length < w.length) : imageWord G L v (monomial G w) ∈ Invisible A := by
  induction w generalizing v with
  | nil => simp at hl
  | cons b w ih =>
    rw [valid_cons] at hw
    rw [List.sum_cons] at hs
    rw [List.length_cons] at hl
    cases v with
    | nil => simp at hs; omega
    | cons a v =>
      have hv' := (valid_cons _ _ _).mp hv
      rw [List.sum_cons] at hs
      rw [List.length_cons] at hl
      have h := image_under ha ex hL (monomial_mem ha ex hw.2) hv
        (by rw [List.sum_cons]; omega)
      rw [monomial,image_prepend,hL.strip_eq ha ex hv'.1.1 hv'.1.2,
        read_power ha ex hL hv'.1.1 hv'.1.2 hw.1.2]
      apply Submodule.add_mem
      · split
        · apply Submodule.smul_mem
          intro u hu
          simp [tint,ih hv'.2 hw.2 (by omega) (by omega) u hu]
        · rw [zero_smul]; exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        rintro (_|⟨i,u⟩) hu
        · rfl
        simp [prepend,h _ (fun e => hu (List.mem_cons_of_mem _ e) : A.e ∉ u)]

lemma shuffle_base_long {v u} (hv : Valid G.h v) (hu : A.e ∉ u) (hle : s < u.length)
    (hx : x ∈ Forms A U s) (hy : imageWord G L v y ∈ Invisible A) :
    shuffle G L v u (cup s x y) = 0 := by
  induction s generalizing x u with
  | zero =>
    change shuffle G L v u (x [] • y) = _
    rw [map_smul,show shuffle G L v u y = 0 from hy u hu,smul_zero]
  | succ s ih =>
    cases v with
    | nil =>
      have h : y (u.drop (s+1)) = 0 := by
        have e := hy (u.drop (s+1)) (fun h => hu (List.mem_of_mem_drop h))
        change shuffle G L [] _ y = 0 at e
        rw [shuffle] at e
        exact e
      rw [shuffle]
      change cup (s+1) x y u = 0
      simp [cup,h]
    | cons a v =>
      have ht := (valid_cons _ _ _).mp hv
      have hz := pull_base ha ex hL ht.1 hx y
      cases u with
      | nil => simp at hle
      | cons i u =>
        rw [shuffle_cons,shuffle_inv ha ex hL ht.2 hu hz,slice_cup]
        simp only [List.mem_cons,not_or] at hu
        rw [ih hu.2 (by simpa using hle) (slice_base (Ne.symm hu.1) hx)]
        simp

lemma diagonal {v w u} (hv : Valid G.h v) (hw : Valid G.h w) (hs : v.sum = w.sum)
    (hu : A.e ∉ u) (hl : u.length + v.length = s + w.length) (hx : x ∈ Forms A U s) :
    shuffle G L v u (cup s x (monomial G w)) =
      if v = w then (-1)^(w.length*s) * x u * factor p w else 0 := by
  rcases lt_trichotomy v.length w.length with h|h|h
  · rw [ite_eq_right (by rintro rfl; omega)]
    exact shuffle_base_long ha ex hL hv hu (by omega) hx (image_short ha ex hL hv hw hs h)
  · rw [shuffle_base ha ex hL hv hu (by omega) hx,read_monomial ha ex hL hv hw h]
    split <;> simp_all only [mul_zero]
  · have he : x u = 0 := by by_contra hn; have := hx.2 _ hu hn; omega
    rw [ite_eq_right (by rintro rfl; omega),shuffle_base ha ex hL hv hu (by omega) hx,he,
      mul_zero,zero_mul]

omit ha ex hL in
def words (h : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] ((range h).biUnion fun a => (words h n).image (List.cons a))

omit ha ex hL in
lemma mem_words {h v} (hv : Valid h v) (hl : v.length ≤ n) : v ∈ words h n := by
  induction n generalizing v with
  | zero => simp [words,List.eq_nil_of_length_eq_zero (by omega : v.length = 0)]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons a v =>
      rw [valid_cons] at hv
      rw [words]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_range.mpr hv.1.2,
        mem_image_of_mem _ (ih hv.2 (by simpa using hl))⟩)

lemma single_lift [hp : Fact p.Prime] (P : Filtration G) {α : ZMod p} (hα : IsUnit α)
    {r} {f : TensorCo p I} (hf : TensorForm G.h A U r n f)
    {w} (hw : Valid G.h w) (hs : w.sum = r) (hl : w.length ≤ n) :
    ∃ y ∈ E G r n, ∀ v, Valid G.h v → v.sum = r → ∀ u, A.e ∉ u →
      α * shuffle G L v u y = if v = w then f w u else 0 := by
  let s := n-w.length
  have he : s+w.length = n := Nat.sub_add_cancel hl
  have hx : f w ∈ Forms A U s := (hf _ hw hs).1
  have hm := P.rawMul 0 w.sum s w.length (f w) (monomial G w)
    (by rwa [E_base ha G ex]) (monomial_mem ha ex hw)
  rw [Nat.zero_add,hs,he] at hm
  let β := α * (-1)^(w.length*s) * factor p w
  have hb : IsUnit β := (hα.mul (isUnit_one.neg.pow _)).mul (factor_unit hp.out G hw)
  refine ⟨β⁻¹ • cup s (f w) (monomial G w),Submodule.smul_mem _ _ hm,?_⟩
  intro v hv hr u hu
  rw [map_smul,smul_eq_mul]
  by_cases e : u.length + v.length = n
  · rw [diagonal ha ex hL hv hw (hr.trans hs.symm) hu (e.trans he.symm) hx]
    split
    · calc
        _ = (β⁻¹ * β) * f w u := by unfold β; ring
        _ = f w u := by rw [hb.inv_mul_cancel,one_mul]
    · simp
  have hz : shuffle G L v u (cup s (f w) (monomial G w)) = 0 := by
    have h := image_mem ha ex hL hm hv hr.ge
    rw [output] at h
    split at h
    · exact h u hu
    · by_contra hn
      have ht := h.2 u hu hn
      omega
  rw [hz,mul_zero,mul_zero]
  split
  · subst v
    by_contra hn; exact e ((congrArg (· + w.length) (hx.2 _ hu (Ne.symm hn))).trans he)
  · rfl

lemma lift_tensor [hp : Fact p.Prime] (P : Filtration G) {α : ZMod p} (hα : IsUnit α)
    {r} {f : TensorCo p I} (hf : TensorForm G.h A U r n f) :
    ∃ y ∈ E G r n, ∀ v, Valid G.h v → v.sum = r → ∀ u, A.e ∉ u →
      α * shuffle G L v u y = f v u := by
  classical
  let S := (words G.h n).filter (fun w => Valid G.h w ∧ w.sum = r ∧ w.length ≤ n)
  have he : ∀ w : S, ∃ y ∈ E G r n, ∀ v, Valid G.h v → v.sum = r → ∀ u, A.e ∉ u →
      α * shuffle G L v u y = if v = w.val then f w.val u else 0 := by
    intro w
    obtain ⟨hw,hs,hl⟩ := (mem_filter.mp w.property).2
    exact single_lift ha ex hL P hα hf hw hs hl
  choose b hb eb using he
  refine ⟨∑ w : S, b w,Submodule.sum_mem _ (fun w _ => hb w),?_⟩
  intro v hv hr u hu
  rw [map_sum,mul_sum]
  simp_rw [fun w => eb w v hv hr u hu]
  by_cases h : v.length ≤ n
  · have hv' : v ∈ S := mem_filter.mpr ⟨mem_words hv h,hv,hr,h⟩
    rw [sum_eq_single (⟨v,hv'⟩ : S)]
    · simp
    · intro w _ hw
      exact ite_eq_right (fun e => hw (Subtype.ext e.symm))
    · simp
  rw [(hf v hv hr).2 (by omega) u hu]
  refine sum_eq_zero fun w _ => ite_eq_right ?_
  intro e
  exact h (e.symm ▸ (mem_filter.mp w.property).2.2.2)

omit ha ex hL

lemma d_scaled {h} {f g : Words p} (α : ZMod p) (v) (hv : Valid h v)
    (he : ∀ w, Valid h w → w.sum = v.sum → α * f w = g w) :
    α * d h f v = d h g v := by
  induction v generalizing f g with
  | nil => simp [d]
  | cons a v ih =>
    cases v with
    | nil => simp [d]
    | cons b w =>
      have ht := (valid_cons _ _ _).mp hv
      rw [d,d,mul_sub,ih (f := fun v => f (a::v)) (g := fun v => g (a::v)) ht.2
        (fun v hv hs => he _ ((valid_cons _ _ _).mpr ⟨ht.1,hv⟩) (by simp [hs]))]
      split
      · rw [he _ (by simp only [valid_cons] at hv ⊢; exact ⟨by omega,hv.2.2⟩)
          (by simp [Nat.add_assoc])]
      · simp

lemma scaled_chain (ha : Hopf A) (hc : ShuffleChain G L) {r}
    (hy : y ∈ E G r n) (α : ZMod p) {f : TensorCo p I}
    (hf : ∀ v, Valid G.h v → v.sum = r → ∀ u, A.e ∉ u → α * shuffle G L v u y = f v u)
    (v) (hv : Valid G.h v) (hr : v.sum = r) (u) (hu : A.e ∉ u) :
    α * shuffle G L v u (differential A y) = total G.h A f v u := by
  have he : α • unscaled G L y v - f v ∈ Invisible A :=
    fun w hw => sub_eq_zero.mpr (hf v hv hr w hw)
  have e := inv_diff ha he u hu
  change differential A (fun w => α * unscaled G L y v w - f v w) u = 0 at e
  rw [diff_sub,differential_scalar,sub_eq_zero] at e
  rw [hc _ _ _ hy v hv hr u hu,total,total,mul_add,
    d_scaled (f := fun w => unscaled G L y w u) (g := fun w => f w u) α v hv
      (fun w hw hs => hf w hw (hs.trans hr) u hu),mul_left_comm α,e]

include ha ex hL
lemma cycles_of_chain (hc : ShuffleChain G L) : ShuffleCycle G L := by
  intro r n y hy dy v hv hr u hu
  rw [← scaled_chain ha hc hy (scale G (r+1) n) (f := project G L (r+1) n y)
    (by intros; rfl) v hv hr u hu,show shuffle G L v u (differential A y) = 0 from
      image_under ha ex hL dy hv (by omega) u hu,mul_zero]

lemma reflect_of_kernel [hp : Fact p.Prime] (P : Filtration G) (hc : ShuffleChain G L)
    (hk : ShuffleKernel G L) : ShuffleReflect G L := by
  rintro r n y hy dy ⟨b,hb,he⟩
  cases n with
  | zero =>
    left
    refine E_ind (P := fun x => x ∈ E G r 0) hy (fun _ h => inv_le _ _ _ h) ?_
      (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
    intro x hx; cases hx; exact pure_mem (Pure.nil r)
  | succ n =>
    let α := scale G (r+1) (n+1)
    have hu : IsUnit α := (isUnit_one.neg.pow _).mul ((coeff_unit hp.out G).pow _).inv
    obtain ⟨z,hz,h⟩ := lift_tensor ha ex hL P hu hb
    have hm : y - differential A z ∈ E G (r+1) (n+1) :=
      Submodule.sub_mem _ hy (P.rawDiff r.succ n z hz)
    have hd : differential A (y - differential A z) ∈ E G r (n+1+1) := by
      change diffEnd A (_ - _) ∈ _
      rwa [map_sub,show diffEnd A (differential A z) = 0 from funext (Kernel.diff_diff ha z),sub_zero]
    have hi : ∀ v, Valid G.h v → v.sum = r+1 →
        imageWord G L v (y - differential A z) ∈ Invisible A := by
      intro v hv hr u hu'
      change shuffle G L v u (y - differential A z) = 0
      rw [map_sub,sub_eq_zero]
      apply hu.mul_right_inj.mp
      rw [scaled_chain ha hc hz α h v hv hr u hu']
      exact sub_eq_zero.mp (he v hv hr u hu')
    rcases hk r (n+1) _ hm hd hi with h'|⟨t,c,e,hc',h'⟩
    · exact Or.inr ⟨n,z,rfl,hz,h'⟩
    · cases e
      refine Or.inr ⟨n,z+c,rfl,Submodule.add_mem _ hz hc',?_⟩
      rwa [show differential A (z+c) = differential A z + differential A c from
        (diffEnd A).map_add _ _,← sub_sub]

omit ha ex hL
theorem of_chain_kernel (hp : p.Prime) (ha : Hopf A) (ex : Extension A U V)
    (hz : Principal G z (l G)) (dz : differential A z ∈ Forms A U (l G+1))
    (hL : Reads G L) (hc : ShuffleChain G L) (hk : ShuffleKernel G L) :
    ∃ v, ColumnLaws G v := by
  let _ : Fact p.Prime := ⟨hp⟩
  have P := (coverFiltration p hp I A ha U V ex G).2.2
  exact of_shuffle hp ha ex hz dz hL (cycles_of_chain ha ex hL hc)
    (reflect_of_kernel ha ex hL P hc hk)

end IndexGeometry.TOP05.HopfSeries.Columns

namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec Columns

/-- The seed determines a single system of representatives for both
the spanning statement and the action of every closed even principal class. -/
theorem coverColumns :
    ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
        ∀ z, Principal G z (l G) → differential A z ∈ Forms A U (l G + 1) →
          ∃ v, ColumnLaws G v := by
  intro p hp I _ _ A ha U V ex G z hz dz
  obtain ⟨L,hL⟩ := shuffleReaders p hp I A ha U V ex G
  exact of_chain_kernel hp ha ex hz dz hL
    (shuffleChain p hp I A ha U V ex G L hL)
    (shuffleKernel p hp I A ha U V ex G L hL)

end IndexGeometry.TOP05.HopfSeries
