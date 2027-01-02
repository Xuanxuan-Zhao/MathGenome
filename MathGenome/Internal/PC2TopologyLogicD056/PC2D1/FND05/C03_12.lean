import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ArithmeticForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C03_12
open FND04 Arithmetic Pair PairData Hierarchy StringCodes ArithmeticForcing BoundedMatrix
open private Ar arAnd extTest indexAr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ArithmeticForcing
noncomputable section
open scoped Classical

private def Step (l : List Form) (n p q : ℕ) :=
  Extends p q ∧ length p < length q ∧
    ∀ t, Extends p t → indexed l (fstT n) t (sndT n) → indexed l (fstT n) q (sndT n)

private theorem appendBit (p : ℕ) (B : Prop) :
    ∃ q, Extends p q ∧ length p < length q ∧ (read q (length p) = 1 ↔ B) := by
  let G : Set ℕ := {i | if i < length p then read p i = 1 else B}
  obtain ⟨q,hq,e⟩ := stemExists G (length p + 1)
  have lt : length p < length q := by omega
  refine ⟨q,⟨lt.le, fun i hi => ?_⟩,lt,?_⟩
  · rw [hq i (hi.trans lt)]
    simp [G,hi]
  · rw [hq _ lt]
    simp [G]

private theorem possible (l : List Form) (n p : ℕ) : ∃ q, Step l n p q := by
  by_cases h : ∃ t, Extends p t ∧ indexed l (fstT n) t (sndT n)
  · obtain ⟨t,e,b,hb,hf⟩ := h
    obtain ⟨q,d,lt,_⟩ := appendBit t False
    exact ⟨q,e.trans d,lt_of_le_of_lt e.1 lt,fun _ _ _ =>
      ⟨b,hb,persistence b t q _ d hf⟩⟩
  · obtain ⟨q,d,lt,_⟩ := appendBit p False
    exact ⟨q,d,lt,fun t e ht => (h ⟨t,e,ht⟩).elim⟩

private def realOf (s : ℕ → ℕ) : Set ℕ := {i | read (s (i+1)) i = 1}

private theorem chain (a : Form) (s : ℕ → ℕ)
    (hs : ∀ n, Step (subs a) n (s n) (s (n+1))) :
    (∀ n, Stem (realOf s) (s n)) ∧ GenericFor a (realOf s) := by
  have mono (n m : ℕ) (h : n ≤ m) : Extends (s n) (s m) := by
    induction h with
    | refl => exact ⟨le_rfl,fun _ _ => Iff.rfl⟩
    | step _ ih => exact ih.trans (hs _).1
  have grow (n) : n ≤ length (s n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hs n).2.1)
  have stem (n) : Stem (realOf s) (s n) := by
    intro i hi
    rcases le_total n (i+1) with h|h
    · exact (mono _ _ h).2 i hi
    · exact ((mono _ _ h).2 i (grow (i+1))).symm
  refine ⟨stem,?_⟩
  intro b hb r
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨u,hu⟩ := assignments b r
  let n := pairT i u
  refine ⟨s (n+1),stem _,?_⟩
  by_cases h : force b (s (n+1)) r
  · exact .inl h
  · right
    intro t e ht
    have d := (hs n).2.2
    simp only [n,left,right] at d
    obtain ⟨c,hc,hf⟩ := d t ((hs n).1.trans e) ⟨b,hi,(hu _).mp ht⟩
    cases Option.some.inj (hi.symm.trans hc)
    exact h ((hu _).mpr hf)


private def Least (l : List Form) (n p q : ℕ) :=
  Step l n p q ∧ ∀ t, Step l n p t → q ≤ t

private def History (l : List Form) (x u : ℕ) :=
  read u 0 = 0 ∧ (∀ i, i < x+1 → Least l i (read u i) (read u (i+1))) ∧
    read (read u (x+1)) x = 1

private theorem stepAr (l : List Form) {n p q : ℕ → ℕ}
    (hn : Primrec n) (hp : Primrec p) (hq : Primrec q) :
    Ar fun z => Step l (n z) (p z) (q z) := by
  have hi := fstT_pr.comp (hn.comp fstT_pr)
  have hu := sndT_pr.comp (hn.comp fstT_pr)
  have h := ((extTest (hp.comp fstT_pr) sndT_pr).imp
    ((indexAr l hi sndT_pr hu).imp (indexAr l hi (hq.comp fstT_pr) hu))).all
  refine arAnd (extTest hp hq) (arAnd
    (Test.pr (Primrec.nat_lt.comp (length_pr.comp hp) (length_pr.comp hq))).finite ?_)
  simpa only [left,right,Ar] using h

private theorem leastAr (l : List Form) {n p q : ℕ → ℕ}
    (hn : Primrec n) (hp : Primrec p) (hq : Primrec q) :
    Ar fun z => Least l (n z) (p z) (q z) := by
  have h := ((stepAr l (hn.comp fstT_pr) (hp.comp fstT_pr) sndT_pr).imp
    (Test.pr (Primrec.nat_le.comp (hq.comp fstT_pr) sndT_pr)).finite).all
  refine arAnd (stepAr l hn hp hq) ?_
  simpa only [left,right,Ar] using h

private theorem histAr (l : List Form) :
    Ar fun x => ∃ u, History l x u := by
  have h := ((Test.pr (Primrec.nat_lt.comp sndT_pr
    (Primrec.succ.comp (fstT_pr.comp fstT_pr)))).finite.imp
      (leastAr l sndT_pr (read_pr.comp (sndT_pr.comp fstT_pr) sndT_pr)
        (read_pr.comp (sndT_pr.comp fstT_pr) (Primrec.succ.comp sndT_pr)))).all
  have hm : Ar fun z => ∀ i, i < fstT z + 1 →
      Least l i (read (sndT z) i) (read (sndT z) (i+1)) := by
    simpa only [left,right,Ar] using h
  have hh : Ar fun z => History l (fstT z) (sndT z) :=
    arAnd (Test.pr (Primrec.eq.comp (read_pr.comp sndT_pr (.const 0)) (.const 0))).finite
      (arAnd hm (Test.pr (Primrec.eq.comp (read_pr.comp
        (read_pr.comp sndT_pr (Primrec.succ.comp fstT_pr)) fstT_pr) (.const 1))).finite)
  simpa only [Ar,left,right,not_forall,not_not] using hh.neg.all.neg


private abbrev ArithmeticSet (G : Set ℕ) := ∃ a : Fm [1], defines ∅ a (unary G)

private theorem genericArithmetic (a : Form) :
    ∃ G, GenericFor a G ∧ ArithmeticSet G := by
  let l := subs a
  let s : ℕ → ℕ := Nat.rec 0 fun n p => Nat.find (possible l n p)
  have least (n) : Least l n (s n) (s (n+1)) :=
    ⟨Nat.find_spec (possible l n (s n)),fun _ h => Nat.find_min' (possible l n (s n)) h⟩
  refine ⟨realOf s,(chain a s (fun n => (least n).1)).2,?_⟩
  have eq (x) : x ∈ realOf s ↔ ∃ u, History l x u := by
    constructor
    · intro hx
      let u := code (List.ofFn fun i : Fin (x+2) => s i.val)
      have e (i) (hi : i < x+2) : read u i = s i := by
        simp [u,read_code,List.getD,hi,-List.ofFn_succ]
      refine ⟨u,e 0 (by omega),?_,?_⟩
      · intro i hi
        rw [e i (by omega),e (i+1) (by omega)]
        exact least i
      · rw [e (x+1) (by omega)]
        exact hx
    · rintro ⟨u,h0,h,hx⟩
      have e (i) (hi : i ≤ x+1) : read u i = s i := by
        induction i with
        | zero => exact h0
        | succ i ih =>
          have d := h i hi
          rw [ih (by omega)] at d
          exact le_antisymm (d.2 _ (least i).1) ((least i).2 _ d.1)
      rw [e _ le_rfl] at hx
      exact hx
  obtain ⟨m,hm⟩ := histAr l
  obtain ⟨D,hD,e⟩ := (hm (m+1) (by omega) true).toSearch ∅ 1 Pair.primitive.2.2.2.2.2.1
  apply (finiteLevels ∅ _).mpr
  refine ⟨m+1,Or.inl ⟨by omega,D,hD,fun x => ?_⟩⟩
  rw [← e _ List.length_ofFn]
  simpa only [List.ofFn_succ,List.ofFn_zero,tupleT,unary,Set.mem_setOf_eq] using eq (x 0)


/-- Code the level, polarity and matrix program. Codes of partial programs
may yield extra sets, which causes no problem for diagonalization. -/
private def catalog (j : ℕ) : Set ℕ :=
  {x | Hierarchy.search {y | 1 ∈ Oracle.phi (sndT (sndT j)) ∅ y}
    (fstT j) (fstT (sndT j) == 0) [x]}

private theorem listed (G) (h : ArithmeticSet G) : ∃ j, G = catalog j := by
  obtain ⟨n,hn⟩ := (finiteLevels ∅ _).mp h
  have aux (b : Bool) (hb : alternating b n ∅ (unary G)) : ∃ j, G = catalog j := by
    obtain ⟨_,D,⟨e,he⟩,hd⟩ := hb
    have d : {y | 1 ∈ Oracle.phi e ∅ y} = D := by
      ext y
      have c : Oracle.characteristic D y = 1 ↔ y ∈ D := by
        simp [Oracle.characteristic,Oracle.bit]
      exact ⟨fun hy => c.mp (Part.mem_unique (he y) hy),fun hy =>
        (c.mpr hy) ▸ he y⟩
    refine ⟨pairT n (pairT (if b then 0 else 1) e),?_⟩
    ext x
    have hb' : ((if b then 0 else 1 : ℕ) == 0) = b := by cases b <;> rfl
    simp only [catalog,Set.mem_setOf_eq,left,right,hb',d]
    simpa only [List.ofFn_succ,List.ofFn_zero,unary,Set.mem_setOf_eq] using hd (fun _ => x)
  exact hn.elim (aux true) (aux false)

private theorem avoid (a : Form) (p : ℕ) :
    ∃ G, Stem G p ∧ GenericFor a G ∧ ¬ ArithmeticSet G := by
  let q := fun n r => Nat.find (possible (subs a) n r)
  let next := fun n r => Classical.choose
    (appendBit (q n r) (length (q n r) ∉ catalog n))
  let s : ℕ → ℕ := Nat.rec p next
  have more (n) : Extends (q n (s n)) (s (n+1)) ∧
      length (q n (s n)) < length (s (n+1)) ∧
      (read (s (n+1)) (length (q n (s n))) = 1 ↔ length (q n (s n)) ∉ catalog n) :=
    Classical.choose_spec (appendBit _ _)
  have hs (n) : Step (subs a) n (s n) (s (n+1)) := by
    have h : Step (subs a) n (s n) (q n (s n)) := Nat.find_spec _
    refine ⟨h.1.trans (more n).1,h.2.1.trans (more n).2.1,?_⟩
    intro t e ht
    obtain ⟨b,hb,hf⟩ := h.2.2 t e ht
    exact ⟨b,hb,persistence b _ _ _ (more n).1 hf⟩
  obtain ⟨stem,gen⟩ := chain a s hs
  refine ⟨realOf s,stem 0,gen,?_⟩
  intro h
  obtain ⟨n,hn⟩ := listed _ h
  have bad := (stem (n+1) _ (more n).2.1).symm.trans (more n).2.2
  rw [hn] at bad
  exact iff_not_self bad

theorem addison : Expected.addison := by
  rintro ⟨θ,r,h⟩
  obtain ⟨a,ha⟩ := generality θ
  obtain ⟨G,g,hG⟩ := genericArithmetic a
  obtain ⟨p,_,hf⟩ := (truthRoot a G g r).mp ((ha G r).mpr ((h G).mpr hG))
  obtain ⟨H,hp,k,hH⟩ := avoid a p
  exact hH ((h H).mp ((ha H r).mp ((truthRoot a H k r).mpr ⟨p,hp,hf⟩)))

end
end PC2D1.FND05.C03_12

