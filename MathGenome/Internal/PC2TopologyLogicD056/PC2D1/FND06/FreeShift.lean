import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FreeShift
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ShiftCode
import Mathlib.GroupTheory.FreeGroup.Reduce
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.FreeShift
open PC2D1.FND05.SequenceTrees ShiftCode SimpleGraph
open private totalize from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_06
universe u
noncomputable section
variable {X : Type u} {G : SimpleGraph X} {A : Type} {x y z : X}

def rev (l : A × Bool) := (l.1, !l.2)
def letter (l : A × Bool) : FreeGroup A := FreeGroup.mk [l]
lemma letter_rev (l : A × Bool) : letter (rev l) = (letter l)⁻¹ := rfl

structure Labels (G : SimpleGraph X) (A : Type) where
  L : X → X → A × Bool
  back : ∀ {x y}, G.Adj x y → L y x = rev (L x y)
  det : ∀ {x y z}, G.Adj x y → G.Adj x z → L x y = L x z → y = z

namespace Labels
variable (D : Labels G A)

def val : {x y : X} → G.Walk x y → FreeGroup A
  | _, _, .nil => 1
  | x, _, .cons (v := y) _ p => letter (D.L x y) * val p

variable [DecidableEq A]

lemma avoids (p : G.Walk y z) (hp : p.IsPath) (h : G.Adj x y) (hx : x ∉ p.support) :
    (D.val p).toWord.head? ≠ some (rev (D.L x y)) := by
  induction p generalizing x with
  | nil => simp [val]
  | @cons y w z k p ih =>
    obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have a := ih ht k hn
    unfold rev at a
    rw [val, letter, ← Prod.eta (D.L y w), FreeGroup.toWord_mk_mul_eq, if_neg a]
    intro eq
    have e : D.L y w = rev (D.L x y) := Option.some.inj eq
    have ew := D.det k h.symm (e.trans (D.back h).symm)
    subst w
    exact hx (by simp)

lemma head (h : G.Adj x y) (p : G.Walk y z) (hp : (p.cons h).IsPath) :
    (D.val (p.cons h)).toWord.head? = some (D.L x y) := by
  obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
  have a := D.avoids p ht h hn
  unfold rev at a
  rw [val, letter, ← Prod.eta (D.L x y), FreeGroup.toWord_mk_mul_eq, if_neg a]
  rfl

lemma retrace (p : G.Walk x y) (q : G.Walk x z) (hp : p.IsPath) (hq : q.IsPath)
    (eq : D.val p = D.val q) : y = z ∧ p.support = q.support := by
  induction p generalizing z with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,rfl⟩
    | cons k q =>
      have t := D.head k q hq
      rw [← eq] at t
      simp [val] at t
  | @cons x w y h p ih =>
    have t := D.head h p hp
    rw [eq] at t
    cases q with
    | nil => simp [val] at t
    | @cons _ v _ k q =>
      rw [D.head k q hq] at t
      have e := D.det k h (Option.some.inj t)
      subst v
      rw [val,val] at eq
      obtain ⟨e,s⟩ := ih q hp.of_cons hq.of_cons (mul_left_cancel eq)
      exact ⟨e,by simp [s]⟩

lemma simplifyWalk (ac : G.IsAcyclic) (p : G.Walk x y) :
    ∃ q : G.Walk x y, q.IsPath ∧ D.val p = D.val q := by
  induction p with
  | nil => exact ⟨.nil,.nil,rfl⟩
  | @cons x w y h p ih =>
    obtain ⟨q,hq,eq⟩ := ih
    rw [val,eq]
    by_cases a : x ∈ q.support
    · have b := ac.eq_snd_of_adj_start hq h.symm a
      cases q with
      | nil => exact (h.ne (by simpa using a)).elim
      | @cons _ v _ k r =>
        have b : x = v := by simpa [Walk.snd] using b
        subst v
        exact ⟨r,hq.of_cons,by rw [val,D.back h,letter_rev,mul_inv_cancel_left]⟩
    · exact ⟨q.cons h,hq.cons a,by rw [val]⟩

lemma same (ac : G.IsAcyclic) (p q : G.Walk x y) : D.val p = D.val q := by
  obtain ⟨r,hr,er⟩ := D.simplifyWalk ac p
  obtain ⟨s,hs,es⟩ := D.simplifyWalk ac q
  have e : r = s := Subtype.mk.inj ((ac.subsingleton_path _ _).elim ⟨r,hr⟩ ⟨s,hs⟩)
  rw [er,es,e]

lemma append (p : G.Walk x y) (q : G.Walk y z) :
    D.val (p.append q) = D.val p * D.val q := by
  induction p with
  | nil => simp [val]
  | cons h p ih => simp [val,ih,mul_assoc]
end Labels


section gen
lemma shmul (g h : F₂) (v : F₂ → Bool) :
    shift (g*h) v = shift g (shift h v) := by
  funext t
  simp [shift,mul_assoc]

@[simp] lemma shone (v : F₂ → Bool) : shift 1 v = v := by funext t; simp [shift]

lemma shinv {g : F₂} {v w : F₂ → Bool} (h : shift g v = w) : shift g⁻¹ w = v := by
  rw [← h,← shmul,inv_mul_cancel,shone]

lemma shinj (v : Vertex) {g h : F₂} (e : shift g v.val = shift h v.val) : g = h := by
  apply inv_mul_eq_one.mp
  apply v.property
  rw [shmul,← e,← shmul,inv_mul_cancel,shone]

lemma letter_inj : Function.Injective (letter (A := Bool)) := by
  intro l k h
  have t (r : Bool × Bool) : (letter r).toWord = [r] := by
    rw [← mul_one (letter r),letter,← Prod.eta r,FreeGroup.toWord_mk_mul_eq]
    simp
  have := congrArg FreeGroup.toWord h
  simpa [t] using this

def edges : SimpleGraph Vertex where
  Adj x y := ∃ l : Bool × Bool, shift (letter l) y.val = x.val
  symm := by
    constructor
    rintro x y ⟨l,h⟩
    exact ⟨rev l,by rw [letter_rev]; exact shinv h⟩
  loopless := by
    constructor
    rintro x ⟨⟨i,b⟩,h⟩
    have e := x.property _ h
    cases b
    · change (FreeGroup.of i)⁻¹ = 1 at e
      exact FreeGroup.of_ne_one i (inv_eq_one.mp e)
    · exact FreeGroup.of_ne_one i e

lemma edge_iff (x y : Vertex) : edges.Adj x y ↔ ∃ i : Bool,
    shift (FreeGroup.of i) x.val = y.val ∨ shift (FreeGroup.of i) y.val = x.val := by
  constructor
  · rintro ⟨⟨i,b⟩,h⟩
    cases b
    · change shift (FreeGroup.of i)⁻¹ y.val = x.val at h
      exact ⟨i,.inl (by simpa using shinv h)⟩
    · exact ⟨i,.inr h⟩
  · rintro ⟨i,h|h⟩
    · exact ⟨(i,false),shinv h⟩
    · exact ⟨(i,true),h⟩

lemma forest : edges.IsAcyclic := by
  classical
  let L (x y : Vertex) := if h : edges.Adj x y then Classical.choose h else (false,false)
  have step {x y : Vertex} (h : edges.Adj x y) : shift (letter (L x y)) y.val = x.val := by
    simp only [L,dif_pos h]
    exact Classical.choose_spec h
  let D : Labels edges Bool := {
    L := L
    back := by
      intro x y h
      apply letter_inj
      rw [letter_rev]
      exact shinj x ((step h.symm).trans (shinv (step h)).symm)
    det := by
      intro x y z h k e
      apply Subtype.ext
      have a := shinv (step h)
      rw [e] at a
      exact a.symm.trans (shinv (step k)) }
  have act {x y : Vertex} (p : edges.Walk x y) : shift (D.val p) y.val = x.val := by
    induction p with
    | nil => rw [Labels.val,shone]
    | cons h p ih => rw [Labels.val,shmul,ih]; exact step h
  apply isAcyclic_of_path_unique
  intro x y p q
  apply Subtype.ext
  apply Walk.ext_support
  exact (D.retrace p.val q.val p.property q.property
    (shinj y ((act p.val).trans (act q.val).symm))).2

def move (g : F₂) (v : Vertex) : Vertex :=
  ⟨shift g v.val,by
    intro h hh
    have e : h*g = 1*g := shinj v (by rw [shmul,hh,one_mul])
    exact mul_right_cancel e⟩

lemma components (x y : Vertex) : orbit x y ↔ edges.Reachable x y := by
  constructor
  · rintro ⟨g,hg⟩
    have all (g : F₂) (v : Vertex) : edges.Reachable v (move g v) := by
      induction g using FreeGroup.induction_on generalizing v with
      | one =>
        rw [show move 1 v = v from Subtype.ext (shone _)]
      | of i => exact ((edge_iff _ _).mpr ⟨i,.inl rfl⟩).reachable
      | inv_of i _ => exact ((edge_iff _ _).mpr ⟨i,.inr (by
          change shift _ (shift _ _) = _
          rw [← shmul,mul_inv_cancel,shone])⟩).reachable
      | mul g h a b =>
        rw [show move (g*h) v = move g (move h v) from Subtype.ext (shmul _ _ _)]
        exact (b v).trans (a _)
    rw [← show move g x = y from Subtype.ext hg]
    exact all g x
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨1,shone _⟩
    | cons h p ih =>
      obtain ⟨l,hl⟩ := h.symm
      obtain ⟨g,hg⟩ := ih
      exact ⟨g * letter l, by rw [shmul,hl,hg]⟩

lemma msh (g : F₂) : Measurable (shift (A := Bool) g) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem generators : Expected.generators := by
  refine ⟨?_,edges,⟨?_,forest,components⟩,edge_iff⟩
  · change MeasurableSet {v : F₂ → Bool | ∀ g, shift g v = v → g = 1}
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro g
    by_cases e : g = 1
    · simp [e]
    · simp only [e,imp_false]
      exact (measurableSet_eq_fun (msh g) measurable_id).compl
  · change MeasurableSet {p : Vertex × Vertex | ∃ l : Bool × Bool,
      shift (letter l) p.2.val = p.1.val}
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun l => measurableSet_eq_fun
      ((msh _).comp (measurable_subtype_coe.comp measurable_snd))
      (measurable_subtype_coe.comp measurable_fst)
end gen


lemma compareNames {s t : Cantor} (h : s ≠ t) : earlier t s ↔ ¬ earlier s t := by
  classical
  constructor
  · rintro ⟨n,hn,a,b⟩ ⟨m,hm,c,d⟩
    rcases lt_trichotomy n m with e|e|e
    · simpa [a,b] using hm n e
    · subst n; simp_all
    · simpa [c,d] using hn m e
  · intro hn
    have ex : ∃ i, s i ≠ t i := Function.ne_iff.mp h
    let n := Nat.find ex
    have a : ∀ i < n, s i = t i := fun i hi => not_not.mp (Nat.find_min ex hi)
    have b : s n ≠ t n := Nat.find_spec ex
    cases es : s n <;> cases et : t n
    · exact (b (es.trans et.symm)).elim
    · exact (hn ⟨n,a,es,et⟩).elim
    · exact ⟨n,fun i hi => (a i hi).symm,et,es⟩
    · exact (b (es.trans et.symm)).elim

variable [MeasurableSpace X] [StandardBorelSpace X]
variable {E : X → X → Prop}

lemma orient (b : X → Cantor) (mb : Measurable b) :
    MeasurableSet {p : X × X | earlier (b p.1) (b p.2)} := by
  unfold earlier
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro n
  have m (i : ℕ) : Measurable (fun x => b x i) := (measurable_pi_apply i).comp mb
  apply MeasurableSet.inter _ (MeasurableSet.inter
    (measurableSet_eq_fun ((m n).comp measurable_fst) measurable_const)
    (measurableSet_eq_fun ((m n).comp measurable_snd) measurable_const))
  change MeasurableSet {p : X × X | ∀ i < n, b p.1 i = b p.2 i}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((m i).comp measurable_fst) ((m i).comp measurable_snd)

lemma numbering (f : ℕ → X → X) (mf : ∀ n, Measurable (f n))
    (enum : ∀ x y, E x y ↔ ∃ n, f n x = y) (T : Treeing E G) :
    ∃ i : X → X → ℕ, Measurable (Function.uncurry i) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → i x y = i x z → y = z := by
  classical
  let P (p : X × X) (n : ℕ) := G.Adj p.1 p.2 → f n p.1 = p.2
  have ex (p) : ∃ n, P p n := by
    by_cases a : G.Adj p.1 p.2
    · obtain ⟨n,hn⟩ := (enum _ _).mp ((T.2.2 _ _).mpr a.reachable)
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun e => (a e).elim⟩
  refine ⟨fun x y => Nat.find (ex (x,y)),measurable_find ex ?_,?_⟩
  · intro k
    simp only [P,imp_iff_not_or]
    exact T.1.compl.union (measurableSet_eq_fun ((mf k).comp measurable_fst) measurable_snd)
  · intro x y z h k e
    have a : f (Nat.find (ex (x,y))) x = y := Nat.find_spec (ex (x,y)) h
    dsimp only at e
    rw [e] at a
    exact a.symm.trans (Nat.find_spec (ex (x,z)) k)

lemma labeling (G : SimpleGraph X) (b : X → Cantor) (mb : Measurable b)
    (ib : Function.Injective b) (i : X → X → ℕ) (mi : Measurable (Function.uncurry i))
    (ii : ∀ x y z, G.Adj x y → G.Adj x z → i x y = i x z → y = z) :
    ∃ D : Labels G ℤ, Measurable (Function.uncurry D.L) ∧
      ∀ x y, earlier (b x) (b y) → D.L x y = ((Nat.pair (i x y) (i y x) : ℤ),true) := by
  classical
  let j (x y : X) : ℤ := Nat.pair (i x y) (i y x)
  let L (x y : X) := if earlier (b x) (b y) then (j x y,true) else (j y x,false)
  have back {x y} (h : G.Adj x y) : L y x = rev (L x y) := by
    by_cases a : earlier (b x) (b y) <;>
      simp [L,compareNames (ib.ne h.ne),a,rev]
  have det {x y z} (h : G.Adj x y) (k : G.Adj x z) (e : L x y = L x z) : y = z := by
    apply ii x y z h k
    unfold L at e
    split at e <;> split at e <;> simp [j,Nat.pair_eq_pair] at e
    · exact e.1
    · exact e.2
  refine ⟨⟨L,back,det⟩,?_,fun x y h => ite_eq_left h⟩
  have mj : Measurable (Function.uncurry j) :=
    (measurable_of_countable (fun p : ℕ × ℕ => (Nat.pair p.1 p.2 : ℤ))).comp
      (mi.prodMk (mi.comp measurable_swap))
  exact Measurable.ite (orient b mb) (mj.prodMk measurable_const)
    ((mj.comp measurable_swap).prodMk measurable_const)


def walks (D : Labels G ℤ) (e : FreeGroup ℤ ≃* H) (n : ℕ) (h : H) (x y : X) :=
  ∃ p : G.Walk x y, p.length = n ∧ e (D.val p) = h

lemma walkBorel (T : Treeing E G) (f : ℕ → X → X) (mf : ∀ n, Measurable (f n))
    (enum : ∀ x y, E x y ↔ ∃ n, f n x = y)
    (D : Labels G ℤ) (mD : Measurable (Function.uncurry D.L))
    (e : FreeGroup ℤ ≃* H) (n : ℕ) (h : H) :
    MeasurableSet {p : X × X | walks D e n h p.1 p.2} := by
  induction n generalizing h with
  | zero =>
    have eq (x y : X) : walks D e 0 h x y ↔ x = y ∧ 1 = h := by
      constructor
      · rintro ⟨p,hp,rfl⟩
        cases p with
        | nil => simp [Labels.val]
        | cons => simp at hp
      · rintro ⟨rfl,rfl⟩
        exact ⟨.nil,rfl,by simp [Labels.val]⟩
    simp only [eq]
    exact (measurableSet_eq_fun measurable_fst measurable_snd).inter (MeasurableSet.const _)
  | succ n ih =>
    have eq (x y : X) : walks D e (n+1) h x y ↔
        ∃ i, ∃ l : ℤ × Bool, G.Adj x (f i x) ∧ D.L x (f i x) = l ∧
          walks D e n ((e (letter l))⁻¹ * h) (f i x) y := by
      constructor
      · rintro ⟨p,hp,rfl⟩
        cases p with
        | nil => simp at hp
        | @cons _ w _ a q =>
          obtain ⟨i,hi⟩ := (enum _ _).mp ((T.2.2 _ _).mpr a.reachable)
          subst w
          exact ⟨i,_,a,rfl,q,Nat.succ.inj hp,by simp [Labels.val]⟩
      · rintro ⟨i,_,a,rfl,q,hq,b⟩
        exact ⟨q.cons a,by simp [hq],by rw [Labels.val,map_mul,b,mul_inv_cancel_left]⟩
    simp only [eq,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro l
    have m : Measurable fun p : X × X => (p.1,f i p.1) :=
      measurable_fst.prodMk ((mf i).comp measurable_fst)
    exact (T.1.preimage m).inter ((measurableSet_eq_fun (mD.comp m) (measurable_const (a := l))).inter
      ((ih _).preimage (((mf i).comp measurable_fst).prodMk measurable_snd)))

lemma cocycle (T : Treeing E G) (f : ℕ → X → X) (mf : ∀ n, Measurable (f n))
    (enum : ∀ x y, E x y ↔ ∃ n, f n x = y)
    (D : Labels G ℤ) (mD : Measurable (Function.uncurry D.L))
    (e : FreeGroup ℤ ≃* H) :
    ∃ c : X → X → H, (∀ h, MeasurableSet {p : X × X | c p.1 p.2 = h}) ∧
      (∀ x y, G.Adj x y → c x y = e (letter (D.L x y))) ∧
      (∀ x y z, E x y → E y z → c x z = c x y * c y z) ∧
      (∀ x y z, E x y → E x z → c x y = c x z → y = z) := by
  classical
  let c (x y : X) := if a : E x y then
    e (D.val ((T.2.2 x y).mp a).exists_isPath.choose) else 1
  have val {x y : X} (p : G.Walk x y) : c x y = e (D.val p) := by
    have a := (T.2.2 _ _).mpr ⟨p⟩
    simp only [c,dif_pos a]
    exact congrArg e (D.same T.2.1 _ _)
  refine ⟨c,?_,?_,?_,?_⟩
  · intro h
    have eq (x y : X) : c x y = h ↔ (¬ E x y ∧ 1 = h) ∨ ∃ n, walks D e n h x y := by
      constructor
      · intro a
        by_cases b : E x y
        · obtain ⟨p⟩ := (T.2.2 _ _).mp b
          exact .inr ⟨_,p,rfl,(val p).symm.trans a⟩
        · exact .inl ⟨b,by simpa [c,b] using a⟩
      · rintro (⟨b,rfl⟩|⟨_,p,_,rfl⟩)
        · simp [c,b]
        · exact val p
    have mE : MeasurableSet {p : X × X | E p.1 p.2} := by
      simp only [enum,Set.setOf_exists]
      exact MeasurableSet.iUnion fun i => measurableSet_eq_fun ((mf i).comp measurable_fst) measurable_snd
    simp only [eq,Set.setOf_or,Set.setOf_exists]
    exact (mE.compl.inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun n => walkBorel T f mf enum D mD e n h)
  · intro x y a
    rw [val (.cons a .nil),Labels.val,Labels.val,mul_one]
  · intro x y z a b
    obtain ⟨p⟩ := (T.2.2 _ _).mp a
    obtain ⟨q⟩ := (T.2.2 _ _).mp b
    rw [val (p.append q),val p,val q,D.append,map_mul]
  · intro x y z a b d
    obtain ⟨p,hp⟩ := ((T.2.2 _ _).mp a).exists_isPath
    obtain ⟨q,hq⟩ := ((T.2.2 _ _).mp b).exists_isPath
    rw [val p,val q] at d
    exact (D.retrace p q hp hq (e.injective d)).1


lemma arrays (f : ℕ → X → X) (mf : ∀ n, Measurable (f n))
    (enum : ∀ x y, E x y ↔ ∃ n, f n x = y)
    (b : X → Cantor) (mb : Measurable b)
    (c : X → X → H) (mc : ∀ h, MeasurableSet {p : X × X | c p.1 p.2 = h})
    (inj : ∀ x y z, E x y → E x z → c x y = c x z → y = z) :
    ∃ v : X → H → Cantor, Measurable v ∧
      (∀ x y, E x y → v x (c x y) = marked (b y)) ∧
      (∀ x h, (¬ ∃ y, E x y ∧ c x y = h) → v x h = fun _ => false) := by
  classical
  let P (x : X) (h : H) (k : ℕ) :=
    ∃ y, E x y ∧ c x y = h ∧ marked (b y) k = true
  let v (x : X) (h : H) (k : ℕ) := if P x h k then true else false
  refine ⟨v,?_,?_,?_⟩
  · apply measurable_pi_iff.mpr
    intro h
    apply measurable_pi_iff.mpr
    intro k
    have eq (x : X) : P x h k ↔ ∃ n, c x (f n x) = h ∧ marked (b (f n x)) k = true := by
      constructor
      · rintro ⟨y,a,t⟩
        obtain ⟨n,rfl⟩ := (enum _ _).mp a
        exact ⟨n,t⟩
      · rintro ⟨n,t⟩
        exact ⟨_,(enum _ _).mpr ⟨n,rfl⟩,t⟩
    have m : MeasurableSet {x | P x h k} := by
      simp only [eq, Set.setOf_exists]
      apply MeasurableSet.iUnion
      intro n
      have mk : Measurable (fun x => marked (b (f n x)) k) := by
        cases k with
        | zero => exact measurable_const
        | succ k => exact (measurable_pi_apply k).comp (mb.comp (mf n))
      exact ((mc h).preimage (measurable_id.prodMk (mf n))).inter
        (measurableSet_eq_fun mk measurable_const)
    exact Measurable.ite m measurable_const measurable_const
  · intro x y a
    funext k
    have eq : P x (c x y) k ↔ marked (b y) k = true := by
      constructor
      · rintro ⟨z,d,t,r⟩
        rwa [← inj x z y d a t]
      · exact fun r => ⟨y,a,rfl,r⟩
    simp [v,eq]
  · intro x h a
    funext k
    exact ite_eq_right (show ¬ P x h k from fun ⟨y,d,t,_⟩ => a ⟨y,d,t⟩)

lemma translate (he : Equivalence E) (b : X → Cantor) (ib : Function.Injective b)
    (c : X → X → H) (mul : ∀ x y z, E x y → E y z → c x z = c x y * c y z)
    (v : X → H → Cantor)
    (occ : ∀ x y, E x y → v x (c x y) = marked (b y))
    (blank : ∀ x h, (¬ ∃ y, E x y ∧ c x y = h) → v x h = fun _ => false) :
    (∀ x y h, shift h (v x) = v y ↔ E x y ∧ h⁻¹ = c x y) ∧ ∀ x, FreePoint (v x) := by
  have diag (x) : c x x = 1 := by
    have a := mul x x x (he.refl _) (he.refl _)
    exact mul_left_cancel (show c x x * c x x = c x x * 1 by rw [mul_one]; exact a.symm)
  have reflName (x) : v x 1 = marked (b x) := by
    simpa only [diag] using occ x x (he.refl _)
  have reflect (x y h) (hh : shift h (v x) = v y) : E x y ∧ h⁻¹ = c x y := by
    have a : v x h⁻¹ = marked (b y) := by
      simpa only [shift,mul_one] using (congrFun hh 1).trans (reflName y)
    by_cases r : ∃ z, E x z ∧ c x z = h⁻¹
    · obtain ⟨z,d,t⟩ := r
      rw [← t,occ _ _ d] at a
      have e : z = y := ib (funext fun n => congrFun a (n+1))
      subst z
      exact ⟨d,t.symm⟩
    · rw [blank _ _ r] at a
      exact Bool.false_ne_true (congrFun a 0) |>.elim
  refine ⟨fun x y h => ⟨reflect x y h,?_⟩,?_⟩
  · rintro ⟨d,t⟩
    funext k
    change v x (h⁻¹ * k) = v y k
    rw [t]
    by_cases r : ∃ z, E y z ∧ c y z = k
    · obtain ⟨z,a,rfl⟩ := r
      rw [← mul _ _ _ d a,occ _ _ (he.trans d a),occ _ _ a]
    · rw [blank y k r]
      apply blank
      rintro ⟨z,a,e⟩
      have yz := he.trans (he.symm d) a
      rw [mul _ _ _ d yz] at e
      exact r ⟨z,yz,mul_left_cancel e⟩
  · intro x h a
    exact inv_eq_one.mp ((reflect _ _ _ a).2.trans (diag x))

theorem products : Expected.products.{u} := by
  intro X m std E he hb hc G T
  obtain ⟨f,mf,enum⟩ := totalize E he hb hc
  obtain ⟨b,mb,_⟩ := C01_02.cantor_embedding X
  obtain ⟨i,mi,ii⟩ := numbering f mf enum T
  obtain ⟨D,mD,pos⟩ := labeling G b mb.measurable mb.injective i mi ii
  obtain ⟨e,basisEq⟩ := ShiftCode.basis
  obtain ⟨c,mc,edge,mul,inj⟩ := cocycle T f mf enum D mD e
  obtain ⟨v,mv,occ,blank⟩ := arrays f mf enum b mb.measurable c mc inj
  obtain ⟨tr,fr⟩ := translate he b mb.injective c mul v occ blank
  refine ⟨b,i,e,c,v,mb.measurable,mb.injective,mi,ii,basisEq,mc,?_,mul,inj,mv,occ,blank,tr,fr,?_⟩
  · intro x y a earlierXY
    rw [edge _ _ a,pos _ _ earlierXY]
    rfl
  · obtain ⟨B,mB,_,_,digitEq,_,_,_,orb,free⟩ := ShiftCode.transfer
    let F (x : X) : Vertex := ⟨B (v x),(free _).mpr (fr x)⟩
    refine ⟨F,(mB.comp mv).subtype_mk,?_,fun x => digitEq (v x)⟩
    intro x y
    change E x y ↔ ∃ g, shift g (B (v x)) = B (v y)
    rw [orb]
    constructor
    · exact fun d => ⟨(c x y)⁻¹,(tr _ _ _).mpr ⟨d,inv_inv _⟩⟩
    · rintro ⟨h,hh⟩
      exact ((tr _ _ _).mp hh).1

end
end PC2D1.FND06.FreeShift

