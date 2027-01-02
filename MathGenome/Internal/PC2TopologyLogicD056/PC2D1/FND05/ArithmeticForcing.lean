import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ArithmeticForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BoundedMatrix
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

namespace PC2D1.FND05.ArithmeticForcing
open FND04 Arithmetic Pair PairData Hierarchy StringCodes Function BoundedMatrix

def Impl.force := ArithmeticForcing.force
def Impl.indexed := ArithmeticForcing.indexed
def Impl.GenericFor := ArithmeticForcing.GenericFor

theorem generality : Expected.generality := by
  intro f
  induction f with
  | equal s t => exact ⟨.eq s t, fun G r => (satEq s t G r).symm⟩
  | @atom m l ts =>
    change Letter [1] m at l
    obtain ⟨i,hi⟩ := l
    have ei : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    change 1 = m at hi
    subst m
    have e : ts = fun _ => ts 0 := funext fun j => congrArg ts (Subsingleton.elim j 0)
    rw [e]
    refine ⟨.pred (ts 0), fun G r => ?_⟩
    change val (ts 0) r ∈ G ↔ sat (Arithmetic.X (ts 0)) G r
    rw [← valEq G]
    exact (realize_oracle G _ r).symm
  | neg a ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨.neg b, fun G r => not_congr (h G r)⟩
  | imp a b ih jh =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨d,k⟩ := jh
    refine ⟨.disj (.neg c) d, fun G r => ?_⟩
    change (¬ holds c G r) ∨ holds d G r ↔ (sat a G r → sat b G r)
    exact (or_congr (not_congr (h G r)) (k G r)).trans imp_iff_not_or.symm
  | all i a ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨.neg (.ex i (.neg b)), fun G r => ?_⟩
    change (¬ ∃ n, ¬ holds b G (update r i n)) ↔ ∀ n, sat a G (update r i n)
    simp only [not_exists,not_not]
    exact forall_congr' fun n => h G _

theorem Extends.trans {p q s} (h : Extends p q) (k : Extends q s) : Extends p s :=
  ⟨le_trans h.1 k.1,fun i hi => (h.2 i hi).trans (k.2 i (lt_of_lt_of_le hi h.1))⟩

theorem persistence : Expected.persistence := by
  intro a
  induction a with
  | eq => exact fun _ _ _ _ h => h
  | pred t =>
    intro p q r e h
    rw [force] at *
    exact ⟨lt_of_lt_of_le h.1 e.1, (e.2 _ h.1).mp h.2⟩
  | neg a => exact fun _ _ _ e h s k => h s (e.trans k)
  | disj a b ih jh =>
    intro p q r e h
    exact Or.imp (ih p q r e) (jh p q r e) h
  | ex i a ih =>
    intro p q r e h
    obtain ⟨n,hn⟩ := h
    exact ⟨n, ih p q _ e hn⟩

theorem density : Expected.density := by
  intro a p r
  by_cases h : ∃ q, Extends p q ∧ force a q r
  · obtain ⟨q,e,hq⟩ := h
    exact ⟨q,e,.inl hq⟩
  · exact ⟨p,⟨le_rfl,fun _ _ => Iff.rfl⟩,.inr fun q e hq => h ⟨q,e,hq⟩⟩

theorem stemExists (G : Set ℕ) (n : ℕ) : ∃ p, Stem G p ∧ length p = n := by
  classical
  refine ⟨code (List.ofFn fun i : Fin n => if i.val ∈ G then 1 else 0), ?_, by simp⟩
  intro i hi
  simp only [length_code,List.length_ofFn] at hi
  simp [read_code,List.getD,hi]

theorem compatible {G p q} (hp : Stem G p) (hq : Stem G q) (e : length p ≤ length q) :
    Extends p q :=
  ⟨e,fun i hi => (hp i hi).trans (hq i (lt_of_lt_of_le hi e)).symm⟩

theorem selfMem (a : Form) : a ∈ subs a := by cases a <;> simp [subs]

theorem closedSubs (a : Form) : ∀ b ∈ subs a, ∀ c ∈ subs b, c ∈ subs a := by
  induction a <;> simp only [subs,List.mem_cons,List.mem_append] <;> grind [subs]

theorem truthRoot (a : Form) (G) (h : GenericFor a G) (r) :
    holds a G r ↔ ∃ p, Stem G p ∧ force a p r := by
  induction a generalizing r with
  | eq s t =>
    obtain ⟨p,hp,_⟩ := stemExists G 0
    exact ⟨fun e => ⟨p,hp,e⟩,fun ⟨_,_,e⟩ => e⟩
  | pred t =>
    simp only [holds,force]
    constructor
    · intro e
      obtain ⟨p,hp,ep⟩ := stemExists G (value t r + 1)
      have lt : value t r < length p := by omega
      exact ⟨p,hp,lt,(hp _ lt).mpr e⟩
    · exact fun ⟨p,hp,lt,e⟩ => (hp _ lt).mp e
  | neg a ih =>
    have ha : GenericFor a G := fun b hb => h b (by simp [subs,hb])
    rw [holds,ih ha r]
    constructor
    · intro hn
      obtain ⟨p,hp,hf|hf⟩ := ha a (selfMem a) r
      · exact (hn ⟨p,hp,hf⟩).elim
      · exact ⟨p,hp,hf⟩
    · rintro ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
      rcases le_total (length p) (length q) with e|e
      · exact hf q (compatible hp hq e) hg
      · exact hf p ⟨le_rfl,fun _ _ => Iff.rfl⟩ (persistence a q p r (compatible hq hp e) hg)
  | disj a b ih jh =>
    have ha : GenericFor a G := fun c hc => h c (by simp [subs,hc])
    have hb : GenericFor b G := fun c hc => h c (by simp [subs,hc])
    rw [holds,ih ha r,jh hb r]
    simp only [force,and_or_left,exists_or]
  | ex i a ih =>
    have ha : GenericFor a G := fun c hc => h c (by simp [subs,hc])
    simp only [holds,force,ih ha]
    exact ⟨fun ⟨n,p,hp,hf⟩ => ⟨p,hp,n,hf⟩,fun ⟨p,hp,n,hf⟩ => ⟨n,p,hp,hf⟩⟩

theorem truth : Expected.truth :=
  fun a G h b hb => truthRoot b G (fun c hc => h c (closedSubs a b hb c hc))

def vars : Form → Finset ℕ
  | .eq s t => s.varFinset ∪ t.varFinset
  | .pred t => t.varFinset
  | .neg a => vars a
  | .disj a b => vars a ∪ vars b
  | .ex _ a => vars a

theorem valueCongr (t : Tm [1]) (r s : Env) (h : ∀ i ∈ t.varFinset, r i = s i) :
    value t r = value t s := by
  letI := expansion ∅
  change t.realize r = t.realize s
  induction t with
  | var i => exact h i (by simp)
  | func f ts ih =>
    exact congrArg (natOp f) (funext fun i => ih i fun j hj =>
      h j (by simp only [FirstOrder.Language.Term.varFinset,Finset.mem_biUnion]
              exact ⟨i,Finset.mem_univ _,hj⟩))

theorem forceCongr (a : Form) (r s : Env) (h : ∀ i ∈ vars a, r i = s i) (p) :
    force a p r ↔ force a p s := by
  induction a generalizing p r s with
  | eq t u =>
    rw [vars] at h
    simp only [force,valueCongr t r s (fun i hi => h i (Finset.mem_union_left _ hi)),
      valueCongr u r s (fun i hi => h i (Finset.mem_union_right _ hi))]
  | pred t => simp only [force,valueCongr t r s h]
  | neg a ih => simp only [force,ih r s h]
  | disj a b ih jh =>
    rw [vars] at h
    exact or_congr (ih r s (fun i hi => h i (Finset.mem_union_left _ hi)) p)
      (jh r s (fun i hi => h i (Finset.mem_union_right _ hi)) p)
  | ex i a ih =>
    rw [force,force]
    refine exists_congr fun n => ih _ _ (fun j hj => ?_) p
    by_cases e : j = i
    · simp [e]
    · simp [e,h j hj]

theorem assignments : Expected.assignments := by
  intro a r
  let n := (vars a).sup id + 1
  refine ⟨code (List.ofFn fun i : Fin n => r i.val),forceCongr a _ _ ?_⟩
  intro i hi
  have lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  simp [read_code,List.getD,lt,-List.ofFn_succ]

private abbrev Ar (P : ℕ → Prop) := FiniteForm fun _ => P

private theorem arCongr {P Q : ℕ → Prop} (hp : Ar P) (e : ∀ z, P z ↔ Q z) : Ar Q :=
  (show P = Q from funext fun z => propext (e z)) ▸ hp

private theorem arOr {P Q : ℕ → Prop} (hp : Ar P) (hq : Ar Q) :
    Ar fun z => P z ∨ Q z :=
  arCongr (hp.neg.imp hq) fun z => by tauto

private theorem arAnd {P Q : ℕ → Prop} (hp : Ar P) (hq : Ar Q) :
    Ar fun z => P z ∧ Q z :=
  arCongr (hp.imp hq.neg).neg fun z => by tauto

private theorem extTest {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) :
    Ar fun z => Extends (p z) (q z) := by
  have bit (f : ℕ → ℕ) (h : Primrec f) :
      Test fun _ z => read (f (fstT z)) (sndT z) = 1 :=
    Test.pr (Primrec.eq.comp (read_pr.comp (h.comp fstT_pr) sndT_pr) (.const 1))
  have he := (((bit p hp).imp (bit q hq)).and ((bit q hq).imp (bit p hp))).allLt
    (length_pr.comp hp)
  apply Test.finite
  refine ((Test.pr (Primrec.nat_le.comp (length_pr.comp hp) (length_pr.comp hq))).and he).congr ?_
  intro X z
  simp only [Extends,left,right,iff_iff_implies_and_implies]

private theorem forceAr (a : Form) {p : ℕ → ℕ} {r : ℕ → Env}
    (hp : Primrec p) (hr : Effective r) :
    Ar fun z => force a (p z) (r z) := by
  induction a generalizing p r with
  | eq s t => exact (Test.pr (Primrec.eq.comp (termPR s hr) (termPR t hr))).finite
  | pred t =>
    have ht := termPR t hr
    exact ((Test.pr (Primrec.nat_lt.comp ht (length_pr.comp hp))).and
      (Test.pr (Primrec.eq.comp (read_pr.comp hp ht) (.const 1)))).finite
  | neg a ih =>
    have ha := ih sndT_pr (r := fun z => r (fstT z)) (fun i => (hr i).comp fstT_pr)
    have hh := ((extTest (hp.comp fstT_pr) sndT_pr).imp ha.neg).all
    simpa only [force,left,right,Ar] using hh
  | disj a b ih jh => exact arOr (ih hp hr) (jh hp hr)
  | ex i a ih =>
    have hh := (ih (hp.comp fstT_pr) (hr.extendAt i)).neg.all.neg
    simpa only [force,BoundedMatrix.extend,left,right,Ar,not_forall,not_not] using hh

private theorem indexAr (l : List Form) {i p u : ℕ → ℕ}
    (hi : Primrec i) (hp : Primrec p) (hu : Primrec u) :
    Ar fun z => indexed l (i z) (p z) (u z) := by
  induction l generalizing i with
  | nil =>
    exact arCongr (Test.pr (Primrec.eq.comp (Primrec.const (α := ℕ) 0)
      (.const (1 : ℕ)))).finite fun z => by simp [indexed]
  | cons a l ih =>
    have h0 := (Test.pr (Primrec.eq.comp hi (.const 0))).finite
    have ha := forceAr a hp (r := fun z => read (u z)) (fun j => read_pr.comp hu (.const j))
    have hl := ih (Primrec.nat_sub.comp hi (.const 1))
    refine arCongr (arOr (arAnd h0 ha) (arAnd h0.neg hl)) ?_
    intro z
    cases i z <;> simp [indexed]

theorem definability : Expected.definability := by
  intro l
  apply (finiteLevels ∅ _).mpr
  obtain ⟨m,hm⟩ := indexAr l fstT_pr (fstT_pr.comp sndT_pr) (sndT_pr.comp sndT_pr)
  obtain ⟨D,hD,e⟩ := (hm (m+1) (by omega) true).toSearch ∅ 3 Pair.primitive.2.2.2.2.2.1
  refine ⟨m+1,Or.inl ⟨by omega,D,hD,fun x => ?_⟩⟩
  rw [← e _ List.length_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,tupleT,left,right,Fin.succ_zero_eq_one,
    Set.mem_ofPred_eq]
  rfl

end PC2D1.FND05.ArithmeticForcing
