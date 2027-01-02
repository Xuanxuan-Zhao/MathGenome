import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TreeNormalForm
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND05.TreeNormalForm
open Lightface SequenceTrees Oracle OracleBlocks FND04.PairData FND04.Pair
noncomputable section
set_option maxHeartbeats 1200000

open Primrec in
private theorem rb : Primrec₂ readBit := by
  have t : Primrec (fun p : List Row × ℕ => p.2 / 2) := nat_div.comp snd (.const 2)
  have v := nat_div.comp t (.const 2)
  exact (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (.const 2)) (.const 1))
    (Primrec.beq.comp (fst.comp (snd.comp (snd.comp ((list_getD (default : Row)).comp fst
      (fstT_pr.comp t))))) (sndT_pr.comp t))
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp t (.const 2)) (.const 1))
      (Primrec.beq.comp (fst.comp (snd.comp ((list_getD (default : Row)).comp fst
        (fstT_pr.comp v)))) (sndT_pr.comp v))
      (fst.comp ((list_getD (default : Row)).comp fst v)))).to₂

private theorem allPR {α : Type} [Primcodable α] {f : α → ℕ} {R : ℕ → α → Prop}
    (h : Primrec f) (g : PrimrecPred (fun p : ℕ × α => R p.1 p.2)) :
    PrimrecPred (fun x => ∀ i < f x, R i x) :=
  ((PrimrecRel.forall_mem_list (R := R) g).comp (Primrec.list_range.comp h) .id).of_eq (by simp)

open Primrec in
private theorem ck : PrimrecPred (fun p : ℕ × ℕ × List Row × ℕ =>
    check p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have a : Primrec₂ (fun u q => some (readBit u q)) := (Primrec.option_some.comp rb).to₂
  have u : Primrec (fun p : ℕ × ℕ × List Row × ℕ => p.2.2.1) := fst.comp (snd.comp snd)
  have i : Primrec (fun p : ℕ × ℕ × List Row × ℕ => p.2.2.2) := snd.comp (snd.comp snd)
  have b := snd.comp (snd.comp (snd.comp ((list_getD (default : Row)).comp u i)))
  have n := list_length.comp u
  have tr : Primrec (fun p : ℕ × ℕ × List Row × ℕ => trial p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (Oracle.uniform _ a).2.comp (fst.pair (u.pair ((pairT_pr.comp (fst.comp snd) i).pair
      (nat_min.comp n b))))
  have vis : PrimrecRel (fun q : ℕ × Bool => fun s => q.1 < s) :=
    nat_lt.comp (fst.comp fst) snd
  have out := output_pr.comp tr
  exact ((vis.forall_mem_list.comp (snd.comp tr) n).not.or
    ((Primrec.eq.comp out (.const (some 1))).or ((nat_lt.comp n b).and
      (Primrec.eq.comp out (.const none))))).of_eq (by simp [check, imp_iff_not_or])

theorem primitive : Expected.primitive := by
  constructor
  · apply allPR (R := fun s p => ∀ i < s, check p.1 p.2.1 (p.2.2.take s) i)
      (Primrec.succ.comp (Primrec.list_length.comp (.comp .snd .snd)))
    apply allPR (α := ℕ × ℕ × ℕ × List Row) (R := fun i p => check p.2.1 p.2.2.1 (p.2.2.2.take p.1) i) .fst
    open Primrec in
      exact ck.comp ((fst.comp (snd.comp snd)).pair
        ((fst.comp (snd.comp (snd.comp snd))).pair
          ((list_take.comp (fst.comp snd) (snd.comp (snd.comp (snd.comp snd)))).pair fst)))
  · rintro e a u v ⟨w,rfl⟩ h s hs i hi
    have t := h s (by simp; omega) i hi
    rwa [List.take_append_of_le_length (by omega)] at t

private theorem bitJoin (X Y : Set ℕ) (q : ℕ) :
    bit (Oracle.join X Y) q = if q % 2 = 1 then bit Y (q/2) else bit X (q/2) := by
  have ev : q ∈ (fun n => 2*n) '' X ↔ q % 2 = 0 ∧ q/2 ∈ X := by
    constructor
    · rintro ⟨n,h,rfl⟩; simpa using h
    · rintro ⟨h,h'⟩; exact ⟨_,h',by dsimp; omega⟩
  have od : q ∈ (fun n => 2*n+1) '' Y ↔ q % 2 = 1 ∧ q/2 ∈ Y := by
    constructor
    · rintro ⟨n,h,rfl⟩
      exact ⟨by dsimp; omega,by rwa [show (2*n+1)/2 = n by omega]⟩
    · rintro ⟨h,h'⟩; exact ⟨_,h',by dsimp; omega⟩
  classical
  apply Bool.eq_iff_iff.mpr
  unfold bit
  rw [decide_eq_true_eq]
  rcases show q%2 = 0 ∨ q%2 = 1 by omega with h|h <;>
    simp [Oracle.join,Set.mem_union,ev,od,h]

private theorem bitGraph (W : Baire) (q : ℕ) :
    bit (Lightface.graph W) q = (W (fstT q) == sndT q) := by
  have h : q ∈ Lightface.graph W ↔ W (fstT q) = sndT q := by
    constructor
    · rintro ⟨i,rfl⟩; simp
    · intro h; exact ⟨_,by rw [h,(reconstruction q).1]⟩
  apply Bool.eq_iff_iff.mpr; simp [bit,h]

private theorem getInit {α : Type} [Inhabited α] (f : Stream α) {q s : ℕ} (h : q < s) :
    (SequenceTrees.initial f s).getD q default = f q := by
  simp [SequenceTrees.initial,List.getD,h]

private theorem visible (Z D W C) {s q : ℕ} (h : q < s) :
    readBit (SequenceTrees.initial (stream Z D W C) s) q = bit (combined Z D W) q := by
  have h1 := (reconstruction (q/2)).2.1
  have h2 := (reconstruction (q/2/2)).2.1
  simp only [readBit,combined,bitJoin,bitGraph,
    getInit _ (show fstT (q/2) < s by omega),
    getInit _ (show fstT (q/2/2) < s by omega),
    getInit _ (show q/2/2 < s by omega),stream]

private theorem replayFull (e x : ℕ) (f g : ℕ → Bool) (t : ℕ)
    (h : ∀ p ∈ (stage e (fun q => some (f q)) x t).log, f p.1 = g p.1) :
    stage e (fun q => some (f q)) x t = stage e (fun q => some (g q)) x t := by
  unfold stage at *
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run] at h
    rw [run,run]
    generalize hz : run _ (fun q => some (f q)) _ t = z at h ⊢
    rw [hz] at ih
    have aux : ∀ p ∈ z.log, f p.1 = g p.1 := by
      intro p hp
      apply h
      unfold step
      cases ht : z.cfg.tag <;> simp only [ht]
      · cases ho : (decodeProgram e)[z.cfg.pc]? with
        | none => exact hp
        | some a => cases a
                    · exact hp
                    · exact List.mem_cons_of_mem _ hp
      · exact hp
      · exact hp
    rw [← ih aux]
    unfold step
    cases ht : z.cfg.tag <;> simp only [ht]
    cases ho : (decodeProgram e)[z.cfg.pc]? with
    | none => rfl
    | some a =>
      cases a with
      | ordinary => rfl
      | query r j k =>
        have eq := h (z.cfg.regs r,f (z.cfg.regs r)) (by
          simp [step,ht,ho])
        change f (z.cfg.regs r) = g (z.cfg.regs r) at eq
        simp [eq]

private theorem level (e a Z D W C) {s i : ℕ} (hi : i < s) :
    check e a (SequenceTrees.initial (stream Z D W C) s) i ↔
    let f := readBit (SequenceTrees.initial (stream Z D W C) s)
    let x := pairT a i
    let t := min s (C i)
    let A := fun q => some (f q)
    (∀ p ∈ (stage e A x t).log, p.1 < s) →
      bounded e A x t = some 1 ∨ (s < C i ∧ bounded e A x t = none) := by
  have len : (SequenceTrees.initial (stream Z D W C) s).length = s := by
    simp [SequenceTrees.initial]
  simp only [check,trial,getInit _ hi,len,stream]
  simp only [(correspondence _ _ _ _).2]
  simp only [(correspondence _ _ _ _).1,pack]

private theorem earlier (e A x s b) (h : bounded e A x b = some 1) :
    bounded e A x (min s b) = some 1 ∨
      (s < b ∧ bounded e A x (min s b) = none) := by
  by_cases l : s < b
  · rw [min_eq_left l.le]
    by_cases t : haltsAt e A x s
    · left
      unfold bounded at *
      rwa [frozen e A x s t b l.le] at h
    · exact Or.inr ⟨l,ite_eq_right t⟩
  · rw [min_eq_right (le_of_not_gt l)]
    exact Or.inl h

theorem deadlines : Expected.deadlines := by
  intro e a Z D W C
  let y := stream Z D W C
  let X := combined Z D W
  constructor
  · intro h i
    let x := pairT a i
    let u := use (stage e (full X) x (C i)).log
    let s := i + 1 + C i + u
    have hi : i < s := by unfold s; omega
    have hb : C i ≤ s := by unfold s; omega
    have hs := h s s (by simp [SequenceTrees.initial]) i hi
    rw [List.take_of_length_le (by simp [SequenceTrees.initial]),level _ _ _ _ _ _ hi] at hs
    dsimp only at hs
    rw [min_eq_right hb] at hs
    have hv : ∀ p ∈ (stage e (full X) x (C i)).log, p.1 < s := by
      intro p hp
      exact lt_of_lt_of_le (lt_use hp) (show u ≤ s by unfold s; omega)
    have eq := replayFull e x (bit X) (readBit (SequenceTrees.initial y s)) (C i)
      (fun p hp => (visible Z D W C (hv p hp)).symm)
    unfold bounded at hs
    rw [← eq] at hs
    exact (hs hv).resolve_right (fun t => (not_lt_of_ge hb) t.1)
  · intro h n s hs i hi
    have le : s ≤ n := by simpa [SequenceTrees.initial] using hs
    have tk : (SequenceTrees.initial y n).take s = SequenceTrees.initial y s := by
      apply List.ext_getElem
      · simp [SequenceTrees.initial,le]
      · intros; simp [SequenceTrees.initial]
    rw [tk,level _ _ _ _ _ _ hi]
    dsimp only
    intro hv
    have eq := replayFull e (pairT a i) (readBit (SequenceTrees.initial y s)) (bit X)
      (min s (C i)) (fun p hp => visible Z D W C (hv p hp))
    unfold bounded
    rw [eq]
    exact earlier e (full X) (pairT a i) s (C i) (h i)

theorem projection : Expected.projection := by
  intro e a Z D W
  simp only [accepts,phi,mem_eval_iff,deadlines e a Z D W,phiStage]
  exact Classical.skolem

private def col (W : Baire) (j : ℕ) : Baire := fun i => W (pairT j i + 1)
private def assemble (n : ℕ) (F : ℕ → Baire) : Baire
  | 0 => n
  | k+1 => F (fstT k) (sndT k)
@[simp] private theorem col_assemble (n F j) : col (assemble n F) j = F j := by
  funext i; simp [col,assemble]

private def subOracle (X : Set ℕ) (W : Baire) (d : ℕ) :=
  if d = 0 then X else Oracle.join X (Lightface.graph (col W (d-1)))

private def route (z : ℕ) :=
  let d := fstT z
  let q := sndT z
  let t := q/2
  if d = 0 then 2*q else if q%2 = 1 then
    2 * pairT (pairT (d-1) (fstT t) + 1) (sndT t) + 1 else q

open Primrec in
private theorem routePR : Primrec route := by
  have t := nat_div.comp sndT_pr (.const 2)
  exact Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) (nat_double.comp sndT_pr)
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp sndT_pr (.const 2)) (.const 1))
      (nat_double_succ.comp (pairT_pr.comp (succ.comp (pairT_pr.comp
        (nat_sub.comp fstT_pr (.const 1)) (fstT_pr.comp t))) (sndT_pr.comp t))) sndT_pr)

private theorem evenBit (X Y : Set ℕ) (i : ℕ) : bit (Oracle.join X Y) (2*i) = bit X i := by
  rw [bitJoin]; simp
private theorem oddBit (X Y : Set ℕ) (i : ℕ) : bit (Oracle.join X Y) (2*i+1) = bit Y i := by
  rw [bitJoin,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega,ite_eq_left rfl]

private theorem routeOK (X W d q) :
    characteristic (Oracle.join X (Lightface.graph W)) (route (pairT d q)) =
    characteristic (subOracle X W d) q := by
  simp only [characteristic,route,Machine.left,Machine.right,subOracle]
  by_cases hd : d = 0
  · simp [hd,evenBit]
  simp only [ite_eq_right hd]
  by_cases h : q%2 = 1
  · rw [ite_eq_left h,oddBit,bitGraph,bitJoin,ite_eq_left h,bitGraph]
    simp [col]
  · simp only [ite_eq_right h,bitJoin]

private theorem reader : ∃ g : Family, Generated g ∧
    ∀ X W x, g (Oracle.join X (Lightface.graph W)) x = Part.some (W 0) := by
  have p := Primrec.nat_double_succ.comp (pairT_pr.comp (.const 0) sndT_pr)
  have neg : Primrec (fun v : ℕ => if v = 1 then 0 else 1 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1)
  refine ⟨_,generatedSearch _ (((Generated.pr _ p).bind .ask).bind (.pr _ neg)),?_⟩
  intro X W x
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp [characteristic,oddBit,bitGraph]
  · intro m hm
    simp [characteristic,oddBit,bitGraph,Nat.ne_of_gt hm]

/-- The result encodes (expected value, oracle selector, program, input). -/
private def plan (t u v a i w : ℕ) :=
  let j := if t = 1 then fstT i else w
  let b := if t = 3 then w else fstT i
  let x := if v = 0 then b else pairT b a
  if t = 0 then pairT v (pairT 0 (pairT u a))
  else if t < 3 then pairT 1 (pairT (j+1) (pairT (if j = 0 then u else v)
    (pairT a (if t = 1 then sndT i else i))))
  else pairT 1 (pairT (b+1) (pairT u (pairT x (if t = 3 then i else sndT i))))

private def prepare (z : ℕ) :=
  let k := fstT (fstT z)
  let a := sndT (fstT z)
  plan (fstT k) (fstT (sndT k)) (sndT (sndT k)) (fstT a) (sndT a) (sndT z)

open Primrec in
private theorem preparePR : Primrec prepare := by
  have k := fstT_pr.comp fstT_pr
  have t := fstT_pr.comp k
  have u := fstT_pr.comp (sndT_pr.comp k)
  have v := sndT_pr.comp (sndT_pr.comp k)
  have a := fstT_pr.comp (sndT_pr.comp fstT_pr)
  have i := sndT_pr.comp (sndT_pr.comp fstT_pr)
  have one := Primrec.eq.comp t (.const 1)
  have three := Primrec.eq.comp t (.const 3)
  have j := Primrec.ite one (fstT_pr.comp i) sndT_pr
  have b := Primrec.ite three sndT_pr (fstT_pr.comp i)
  have x := Primrec.ite (Primrec.eq.comp v (.const 0)) b (pairT_pr.comp b a)
  exact Primrec.ite (Primrec.eq.comp t (.const 0))
    (pairT_pr.comp v (pairT_pr.comp (.const 0) (pairT_pr.comp u a)))
    (Primrec.ite (nat_lt.comp t (.const 3))
      (pairT_pr.comp (.const 1) (pairT_pr.comp (succ.comp j)
        (pairT_pr.comp (Primrec.ite (Primrec.eq.comp j (.const 0)) u v)
          (pairT_pr.comp a (Primrec.ite one (sndT_pr.comp i) i)))))
      (pairT_pr.comp (.const 1) (pairT_pr.comp (succ.comp b)
        (pairT_pr.comp u (pairT_pr.comp x (Primrec.ite three i (sndT_pr.comp i)))))))

private def executes (X : Set ℕ) (W : Baire) (z : ℕ) : Prop :=
  fstT z ∈ phi (fstT (sndT (sndT z))) (subOracle X W (fstT (sndT z))) (sndT (sndT (sndT z)))

private def test (e a : ℕ) (X : Set ℕ) (W : Baire) (i : ℕ) :=
  1 ∈ phi e (Oracle.join X (Lightface.graph W)) (pairT a i)
private def wins (e a : ℕ) (X : Set ℕ) := ∃ W, ∀ i, test e a X W i
private def Correct (k : ℕ → ℕ) :=
  ∀ t u v a X W i, test (op k t u v) a X W i ↔ executes X W (plan t u v a i (W 0))

private def compareResult (n : ℕ) : ℕ := if fstT n = sndT n then 1 else 0

private theorem compare_ok (b : ℕ) (p : Part ℕ) :
    1 ∈ (p.map (pairT b)).bind (fun n => Part.some (compareResult n)) ↔ b ∈ p := by
  simp [Part.mem_bind_iff, compareResult]

private theorem operation : ∃ k : ℕ → ℕ, Primrec k ∧ Correct k := by
  obtain ⟨g,hg,hr⟩ := reader
  obtain ⟨sim,hs,he⟩ := simulateWith _ ((Generated.pr _ routePR).bind .ask)
  have simok (X W d e x) :
      sim (Oracle.join X (Lightface.graph W)) (pairT d (pairT e x)) =
        phi e (subOracle X W d) x := by
    apply he
    intro q
    rw [Part.bind_some,routeOK]
  have endok (X W z) :
      1 ∈ ((sim (Oracle.join X (Lightface.graph W)) (sndT z)).map (pairT (fstT z))).bind
        (fun n => Part.some (compareResult n)) ↔ executes X W z := by
    rw [compare_ok]
    have h := simok X W (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z)))
    rw [(reconstruction (sndT (sndT z))).1,(reconstruction (sndT z)).1] at h
    rw [h]; rfl
  have cp : Primrec compareResult :=
    Primrec.ite (Primrec.eq.comp fstT_pr sndT_pr) (.const 1) (.const 0)
  have start := ((Generated.pr id Primrec.id).pair hg).bind (.pr _ preparePR)
  have finish := ((Generated.pr _ fstT_pr).pair ((Generated.pr _ sndT_pr).bind hs)).bind
    (.pr _ cp)
  obtain ⟨k,hk,h⟩ := (start.bind finish).uniform.parameters
  refine ⟨k,hk,?_⟩
  intro t u v a X W i
  unfold test op
  rw [h]
  simp only [Part.bind_some,hr,Part.map_some,id_eq]
  rw [endok]
  simp only [prepare,Machine.left,Machine.right]

private theorem binary (k) (h : Correct k) (u v a X) :
    (wins (op k 1 u v) a X ↔ wins u a X ∧ wins v a X) ∧
    (wins (op k 2 u v) a X ↔ wins u a X ∨ wins v a X) := by
  have andStep (W i) : test (op k 1 u v) a X W i ↔
      test (if fstT i = 0 then u else v) a X (col W (fstT i)) (sndT i) := by
    rw [h]
    simp [plan,executes,subOracle,test]
  have orStep (W i) : test (op k 2 u v) a X W i ↔
      test (if W 0 = 0 then u else v) a X (col W (W 0)) i := by
    rw [h]
    simp [plan,executes,subOracle,test]
  constructor
  · constructor
    · rintro ⟨W,hW⟩
      exact ⟨⟨col W 0,fun i => by simpa using (andStep W _).mp (hW (pairT 0 i))⟩,
        ⟨col W 1,fun i => by simpa using (andStep W _).mp (hW (pairT 1 i))⟩⟩
    · rintro ⟨⟨U,hU⟩,⟨V,hV⟩⟩
      refine ⟨assemble 0 (fun j => if j = 0 then U else V),fun i => (andStep _ _).mpr ?_⟩
      rw [col_assemble]
      split
      · exact hU _
      · exact hV _
  · constructor
    · rintro ⟨W,hW⟩
      have g := fun i => (orStep W i).mp (hW i)
      by_cases l : W 0 = 0
      · exact Or.inl ⟨col W (W 0),by simpa only [l,ite_true] using g⟩
      · exact Or.inr ⟨col W (W 0),by simpa only [ite_eq_right l] using g⟩
    · rintro (⟨U,hU⟩|⟨V,hV⟩)
      · refine ⟨assemble 0 (fun _ => U),fun i => (orStep _ _).mpr ?_⟩
        simpa [assemble] using hU i
      · refine ⟨assemble 1 (fun _ => V),fun i => (orStep _ _).mpr ?_⟩
        simpa [assemble] using hV i

private def num {m : ℕ} (a : Numbers m) := tupleT (List.ofFn a)
private theorem push {m} (a : Numbers m) (j : ℕ) :
    num (m := m+1) (Fin.cons j a) = if m = 0 then j else pairT j (num a) := by
  unfold num
  rw [List.ofFn_cons]
  cases m with
  | zero => simp [tupleT]
  | succ m => rw [List.ofFn_succ]; rfl

private theorem binder (k) (h : Correct k) (u : ℕ) {m} (a : Numbers m) (X : Set ℕ) :
    (wins (op k 3 u m) (num a) X ↔ ∃ j : ℕ, wins u (num (m := m+1) (Fin.cons j a)) X) ∧
    (wins (op k 4 u m) (num a) X ↔ ∀ j : ℕ, wins u (num (m := m+1) (Fin.cons j a)) X) := by
  have exStep (W : Baire) (i) : test (op k 3 u m) (num a) X W i ↔
      test u (num (m := m+1) (Fin.cons (W 0) a)) X (col W (W 0)) i := by
    rw [h,push]
    simp [plan,executes,subOracle,test]
  have allStep (W : Baire) (i) : test (op k 4 u m) (num a) X W i ↔
      test u (num (m := m+1) (Fin.cons (fstT i) a)) X (col W (fstT i)) (sndT i) := by
    rw [h,push]
    simp [plan,executes,subOracle,test]
  constructor
  · constructor
    · rintro ⟨W,hW⟩
      exact ⟨W 0,col W (W 0),fun i => (exStep W i).mp (hW i)⟩
    · rintro ⟨j,W,hW⟩
      refine ⟨assemble j (fun _ => W),fun i => (exStep _ _).mpr ?_⟩
      simpa [assemble] using hW i
  · constructor
    · rintro ⟨W,hW⟩ j
      exact ⟨col W j,fun i => by simpa using (allStep W _).mp (hW (pairT j i))⟩
    · intro hW
      choose F hF using hW
      refine ⟨assemble 0 F,fun i => (allStep _ _).mpr ?_⟩
      rw [col_assemble]
      exact hF _ _

private theorem atomWin (k) (h : Correct k) (e b a X) :
    wins (op k 0 e b) a X ↔ b ∈ phi e X a := by
  have step (W i) : test (op k 0 e b) a X W i ↔ b ∈ phi e X a := by
    rw [h]
    simp [plan,executes,subOracle]
  exact ⟨fun ⟨W,g⟩ => (step W 0).mp (g 0),fun g => ⟨fun _ => 0,fun i => (step _ i).mpr g⟩⟩

private theorem compileExists (k) {m r z} {P : Lightface.Relation m r} (h : Arithmetic z P) :
    ∃ p n, Compiled k z P p n := by
  induction h with
  | atom h => obtain ⟨e,h⟩ := h; exact ⟨_,_,.atom e h⟩
  | neg _ ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.neg h⟩
  | conj _ _ ih jh =>
    obtain ⟨_,_,f⟩ := ih
    obtain ⟨_,_,g⟩ := jh
    exact ⟨_,_,.conj f g⟩
  | ex _ ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.ex h⟩

private theorem compileCorrect (k) (hk : Correct k) {m r z} {P : Lightface.Relation m r}
    {p n} (h : Compiled k z P p n) :
    (∀ a x, P a x ↔ wins p (num a) (inputOracle z x)) ∧
    (∀ a x, ¬ P a x ↔ wins n (num a) (inputOracle z x)) := by
  classical
  induction h with
  | @atom m P e h =>
    constructor <;> intro a x <;> rw [atomWin k hk] <;>
      change _ ↔ _ ∈ phi e (inputOracle z x) (tupleT (List.ofFn a)) <;>
      rw [Part.eq_some_iff.mpr (h a x)] <;>
      by_cases hp : P a x <;> simp [characteristic,bit,hp]
  | neg _ ih =>
    exact ⟨ih.2, fun a x => not_not.trans (ih.1 a x)⟩
  | @conj m P Q p n q l _ _ ih jh =>
    constructor
    · intro a x
      rw [(binary k hk p q _ _).1,← ih.1,← jh.1]
    · intro a x
      rw [(binary k hk n l _ _).2,← ih.2,← jh.2]
      tauto
  | @ex m P p n _ ih =>
    constructor
    · intro a x
      rw [(binder k hk p a _).1]
      exact exists_congr fun j => ih.1 _ _
    · intro a x
      rw [(binder k hk n a _).2,not_exists]
      exact forall_congr' fun j => ih.2 _ _

theorem compiler : Expected.compiler := by
  obtain ⟨k,hk,h⟩ := operation
  exact ⟨k,hk,fun _ _ => ⟨compileExists k, fun _ _ g => compileCorrect k h g⟩⟩

theorem analytic : Expected.analytic := by
  intro m r z P hp
  obtain ⟨Q,hQ,h⟩ := hp
  obtain ⟨k,_,hc⟩ := compiler
  obtain ⟨e,n,g⟩ := (hc z Q).1 hQ
  have he := ((hc z Q).2 e n g).1
  refine ⟨e,fun a x => (h a x).trans (exists_congr fun y => ?_)⟩
  exact (he a (Fin.cons y x)).trans (exists_congr fun W =>
    projection e (tupleT (List.ofFn a)) (oracle z) (data x y) W)


open Primrec in
private theorem convertPR : Primrec (fun p : ℕ × List InputRow × ℕ =>
    convertRow p.1 p.2.1 p.2.2) := by
  have i : Primrec (fun p : ℕ × List InputRow × ℕ => p.2.2) := snd.comp snd
  have u : Primrec (fun p : ℕ × List InputRow × ℕ => p.2.1) := fst.comp snd
  have a := (list_getD (default : InputRow)).comp u i
  have b := (list_getD (default : InputRow)).comp u (nat_div.comp i (succ.comp fst))
  have t := sndT_pr.comp (snd.comp (snd.comp a))
  exact (fst.comp a).pair (((list_getD 0).comp (list_cons.comp
    (fstT_pr.comp (snd.comp (snd.comp b))) (fst.comp (snd.comp b)))
    (nat_mod.comp i (succ.comp fst))).pair ((fstT_pr.comp t).pair (sndT_pr.comp t)))

open Primrec in
private theorem syncPR : PrimrecPred (fun p : ℕ × ℕ × ℕ × List InputRow =>
    p.2.2.2 ∈ synchronized p.1 p.2.1 p.2.2.1) := by
  apply allPR (α := ℕ × ℕ × ℕ × List InputRow)
    (R := fun s p => (List.range s).map (convertRow p.1 (p.2.2.2.take s)) ∈ nodes p.2.1 p.2.2.1)
    (succ.comp (list_length.comp (snd.comp (snd.comp snd))))
  have conv : Primrec₂ (fun p : ℕ × ℕ × ℕ × ℕ × List InputRow =>
      convertRow p.2.1 (p.2.2.2.2.take p.1)) :=
    (convertPR.comp ((fst.comp (snd.comp fst)).pair
      ((list_take.comp (fst.comp fst) (snd.comp (snd.comp (snd.comp (snd.comp fst))))).pair
        snd))).to₂
  exact primitive.1.comp ((fst.comp (snd.comp snd)).pair
    ((fst.comp (snd.comp (snd.comp snd))).pair (list_map (list_range.comp fst) conv)))

private def packWitness (y W C : Baire) : Baire := fun i => pairT (y i) (pairT (W i) (C i))

private theorem converted {r} (Z : Set ℕ) (x : Reals r) (y W C : Baire) (s : ℕ) :
    (List.range s).map (convertRow r (SequenceTrees.initial (inputs Z x (packWitness y W C)) s)) =
    SequenceTrees.initial (stream Z (data x y) W C) s := by
  apply List.ext_getElem
  · simp [SequenceTrees.initial]
  intro i hi hj
  have l : i < s := by simpa [SequenceTrees.initial] using hj
  have l' := lt_of_le_of_lt (Nat.div_le_self i (r+1)) l
  rw [List.getElem_map,List.getElem_range]
  have entry (f : Stream Row) (h : i < (SequenceTrees.initial f s).length) :
      (SequenceTrees.initial f s)[i] = f i := by simp [SequenceTrees.initial]
  rw [entry]
  simp only [convertRow,getInit _ l,getInit _ l',inputs,packWitness,Machine.left,Machine.right,
    stream,data,interleave,Nat.not_lt_zero,Nat.zero_lt_succ,dite_eq_left,Nat.sub_zero]
  let j := i/(r+1)
  have rowEq : (y j :: List.ofFn (rows x j)) =
      List.ofFn (rows (Fin.cons y x : Reals (r+1)) j) := by
    rw [List.ofFn_succ]
    simp [rows]
    rfl
  rw [rowEq]
  have get (f : Fin (r+1) → ℕ) : (List.ofFn f).getD (i % (r+1)) 0 =
      f ⟨_,Nat.mod_lt i (Nat.zero_lt_succ r)⟩ := by
    simp [-List.ofFn_succ,List.getD,Nat.mod_lt i (Nat.zero_lt_succ r)]
  rw [get]
  rfl

private theorem synced {r} (Z : Set ℕ) (x : Reals r) (y W C : Baire) (e a) :
    (∀ s, SequenceTrees.initial (inputs Z x (packWitness y W C)) s ∈ synchronized r e a) ↔
    ∀ s, SequenceTrees.initial (stream Z (data x y) W C) s ∈ nodes e a := by
  constructor
  · intro h s
    have hs := h s s (by simp [SequenceTrees.initial])
    rwa [List.take_of_length_le (by simp [SequenceTrees.initial]),converted] at hs
  · intro h n s hs
    have le : s ≤ n := by simpa [SequenceTrees.initial] using hs
    have tk (f : Stream InputRow) :
        (SequenceTrees.initial f n).take s = SequenceTrees.initial f s := by
      apply List.ext_getElem
      · simp [SequenceTrees.initial,le]
      · intros; simp [SequenceTrees.initial]
    rw [tk,converted]
    exact h s

theorem single : Expected.single := by
  refine ⟨syncPR,?_,?_⟩
  · rintro r e a u v ⟨w,rfl⟩ h s hs
    have t := h s (by simp; omega)
    rwa [List.take_append_of_le_length (by omega)] at t
  · intro m r z P hp
    obtain ⟨e,h⟩ := analytic z P hp
    refine ⟨e,fun a x => (h a x).trans ?_⟩
    constructor
    · rintro ⟨y,W,C,g⟩
      exact ⟨packWitness y W C,(synced _ _ _ _ _ _ _).mpr g⟩
    · rintro ⟨w,g⟩
      let y := fun i => fstT (w i)
      let W := fun i => fstT (sndT (w i))
      let C := fun i => sndT (sndT (w i))
      have eq : packWitness y W C = w := by
        funext i
        unfold packWitness y W C
        rw [(reconstruction (sndT (w i))).1,(reconstruction (w i)).1]
      refine ⟨y,W,C,(synced _ _ _ _ _ _ _).mp ?_⟩
      rwa [eq]

end
end PC2D1.FND05.TreeNormalForm
