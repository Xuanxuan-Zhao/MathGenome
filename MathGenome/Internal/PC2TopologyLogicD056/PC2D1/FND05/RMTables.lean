import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords

namespace PC2D1.FND05.RMTables
open PC2D1.FND04 TwoSort RM RMRecords RMRecords.Henkin Function
open Arithmetic (zero succ)
noncomputable section

variable {w : World}
local notation "N" => World.Num w

def get (b d i : N) : N := (w.divRem b (w.md i d) (w.mdPos ..)).choose

theorem readGet (b d i : N) : w.Rem b (w.md i d) (get b d i) :=
  (w.divRem b (w.md i d) (w.mdPos ..)).choose_spec

theorem getIff (b d i r : N) : w.Rem b (w.md i d) r ↔ get b d i = r := by
  have h := readGet b d i
  exact ⟨fun e => (h.cong.symm.trans e.cong).small h.lt e.lt, fun e => e ▸ h⟩

theorem satRead (w : World) (σ : Nat → Tm) (b d i r : Tm) :
    w.Sat σ (read b d i r) ↔ get (w.E σ b) (w.E σ d) (w.E σ i) = w.E σ r := by
  unfold RMRecords.read
  rw [w.satRem,w.eMod,getIff]

theorem push (l b d x : N) :
    ∃ B D : N, (∀ i, i < l → get B D i = get b d i) ∧ get B D l = x := by
  obtain ⟨a,rfl⟩ := w.onto l
  obtain ⟨c,rfl⟩ := w.onto b
  obtain ⟨e,rfl⟩ := w.onto d
  obtain ⟨f,rfl⟩ := w.onto x
  let σ : Nat → Tm := update (update (update (update v 0 a) 1 c) 2 e) 3 f
  have h := w.satProof σ RMRecords.append
  change w.Sat σ (.ex 4 (.ex 6 (.conj suitable
    (.conj (agrees (v 0) (v 1) (v 2) (v 6) (v 4)) (read (v 6) (v 4) (v 0) (v 3)))))) at h
  simp [w.satEx,w.satConj,w.satAgrees,satRead,w.eV,σ] at h
  obtain ⟨D,B,_,k,r⟩ := h
  exact ⟨w.val B,w.val D,fun i hi => (getIff ..).mp (k i hi _ (readGet ..).le (readGet ..)),r⟩

theorem ltNext {i j : N} : i < j+1 ↔ i ≤ j :=
  (w.discrete ..).symm.trans (add_le_add_iff_right _)

def Hit (l b d x : N) := ∃ i, i < l ∧ get b d i = x

def Valid (k l b d : N) :=
  ∀ i, i < l → get b d i < k ∧ ¬ Hit i b d (get b d i)

theorem satHit (w : World) (σ : Nat → Tm) (l b d x i : Nat)
    (hl : l ≠ i) (hb : b ≠ i) (hd : d ≠ i) (hx : x ≠ i) :
    w.Sat σ (hit l b d x i) ↔ Hit (w.val (σ l)) (w.val (σ b)) (w.val (σ d)) (w.val (σ x)) := by
  simp [hit,Hit,w.satBL,satRead,w.eV,hl,hb,hd,hx,w.onto.exists]

theorem satGood (w : World) (σ : Nat → Tm) (k l b d r : Nat)
    (hk : k < r) (hl : l < r) (hb : b < r) (hd : d < r) :
    w.Sat σ (good k l b d r) ↔ Valid (w.val (σ k)) (w.val (σ l)) (w.val (σ b)) (w.val (σ d)) := by
  simp [good,w.satAL,w.satBL,w.satConj,w.satNeg,satRead,w.eV,update_of_ne,
    show k ≠ r+1 by omega, hk.ne, hl.ne, hb.ne, hd.ne, show b ≠ r+1 by omega,
    show b ≠ r+2 by omega, show d ≠ r+1 by omega, show d ≠ r+2 by omega,
    w.onto.exists,w.onto.forall,Valid,Hit]
  apply forall_congr'; intro i; apply imp_congr_right; intro _
  constructor
  · rintro ⟨u,h,e,f⟩; rw [e]; exact ⟨h,f⟩
  · rintro ⟨h,f⟩; obtain ⟨u,e⟩ := w.onto (get (w.val (σ b)) (w.val (σ d)) (w.val i))
    exact ⟨u,e.symm ▸ h,e.symm,by rw [e]; exact f⟩

private theorem both {a b : Formula} (ha : Delta0 a) (hb : Delta0 b) :
    Delta0 (.conj a b) := .neg (.imp ha (.neg hb))

theorem countsD : Delta0 counts := by
  have h : Delta0 (hit 1 2 3 6 8) := .ex true 8 (v 1) (by decide) (readD ..)
  exact both (readD ..) (.all true 6 (v 0) (by decide)
    (.all false 7 (v 4) (by decide) (.imp (readD ..)
      (both (.imp h (readD ..)) (.imp (.neg h) (readD ..))))))

def Counts (k l b d B D : N) :=
  get B D 0 = 0 ∧ ∀ i, i < k →
    (Hit l b d i → get B D (i+1) = get B D i + 1) ∧
    (¬ Hit l b d i → get B D (i+1) = get B D i)

theorem satCounts (w : World) (σ : Nat → Tm) :
    w.Sat σ counts ↔ Counts (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 2))
      (w.val (σ 3)) (w.val (σ 4)) (w.val (σ 5)) := by
  simp [counts,w.satConj,w.satAL,w.satBA,w.satImp,w.satNeg,satRead,w.eV,w.eZero,w.eSucc,
    satHit w _ 1 2 3 6 8 (by decide) (by decide) (by decide) (by decide),
    w.onto.forall,Counts]
  intro _; apply forall_congr'; intro i; apply imp_congr_right; intro _
  constructor
  · intro f; obtain ⟨u,e⟩ := w.onto (get (w.val (σ 4)) (w.val (σ 5)) (w.val i))
    have h := f u (by rw [e]; exact (readGet ..).le) e.symm
    rwa [e] at h
  · intro f u _ e; rw [← e]; exact f


def Tally (k l b d : N) := ∃ B D : N, Counts k l b d B D ∧ get B D k ≤ k

private def tallyF := Formula.ex 4 (.ex 5 (.conj counts
  (boundedEx false 6 (v 0) (read (v 4) (v 5) (v 0) (v 6)))))

private theorem tallyS : Sigma1 tallyF :=
  ⟨[4,5],_,both countsD (.ex false 6 (v 0) (by decide) (readD ..)),rfl⟩

theorem tally (σ : Nat → Tm) (k : N) :
    Tally k (w.val (σ 1)) (w.val (σ 2)) (w.val (σ 3)) := by
  let l := w.val (σ 1)
  let b := w.val (σ 2)
  let d := w.val (σ 3)
  refine w.satInd σ 0 tallyF tallyS (fun j => Tally j l b d) ?_ ?_ ?_ k
  · intro t
    simp [tallyF,Tally,l,b,d,w.satEx,w.satConj,satCounts,w.satBE,satRead,w.eV,w.onto.exists]
    apply exists_congr; intro B; apply exists_congr; intro D
    apply and_congr_right; intro _
    constructor
    · rintro ⟨_,h,e⟩; exact e.le.trans h
    · intro h
      obtain ⟨u,e⟩ := w.onto (get (w.val B) (w.val D) (w.val t))
      exact ⟨u,e.le.trans h,e.symm⟩
  · obtain ⟨B,D,_,h⟩ := push (0 : N) 0 0 0
    exact ⟨B,D,⟨h,fun i hi => ((w.nn i).not_gt hi).elim⟩,h.le⟩
  · rintro j ⟨B,D,⟨h,f⟩,g⟩
    classical
    let z := if Hit l b d j then get B D j + 1 else get B D j
    obtain ⟨C,E,r,s⟩ := push (j+1) B D z
    have bound : z ≤ j+1 := by
      unfold z
      split
      · exact add_le_add_left g _
      · exact g.trans (le_add_of_nonneg_right zero_le_one)
    refine ⟨C,E,⟨(r _ (ltNext.mpr (w.nn j))).trans h,?_⟩,s.le.trans bound⟩
    intro i hi
    rw [r i hi]
    rcases (ltNext.mp hi).eq_or_lt with e|e
    · subst i
      rw [s]
      exact ⟨fun a => ite_eq_left a,fun a => ite_eq_right a⟩
    rw [r _ (ltNext.mpr ((w.discrete ..).mpr e))]
    exact f i e

def Change (k x B D C E i : N) := i ≤ k →
  (i ≤ x → get C E i = get B D i) ∧ (x < i → get C E i = get B D i + 1)

private def changeF := Formula.imp (le (v 6) (v 0))
  (boundedAll false 7 (v 2) (.imp (read (v 2) (v 3) (v 6) (v 7))
    (.conj (.imp (le (v 6) (v 1)) (read (v 4) (v 5) (v 6) (v 7)))
      (.imp (lt (v 1) (v 6)) (read (v 4) (v 5) (v 6) (succ (v 7)))))))

private theorem changeD : Delta0 changeF :=
  .imp (.cmp false _ _) (.all false 7 (v 2) (by decide) (.imp (readD ..)
    (both (.imp (.cmp false _ _) (readD ..)) (.imp (.cmp true _ _) (readD ..)))))

theorem changeInd (k x B D C E : N) (base : Change k x B D C E 0)
    (step : ∀ i, Change k x B D C E i → Change k x B D C E (i+1)) :
    Change k x B D C E k := by
  obtain ⟨a,rfl⟩ := w.onto k
  obtain ⟨b,rfl⟩ := w.onto x
  obtain ⟨c,rfl⟩ := w.onto B
  obtain ⟨d,rfl⟩ := w.onto D
  obtain ⟨e,rfl⟩ := w.onto C
  obtain ⟨f,rfl⟩ := w.onto E
  let σ : Nat → Tm := fun i => [a,b,c,d,e,f][i]?.getD a
  refine w.satInd σ 6 changeF ⟨[],_,changeD,rfl⟩ _ ?_ base step _
  intro t
  simp [changeF,w.satImp,w.satConj,w.satBA,w.satLe,w.satLt,satRead,w.eV,w.eSucc,Change,σ]
  apply imp_congr_right; intro _
  constructor
  · intro g
    obtain ⟨u,h⟩ := w.onto (get (w.val c) (w.val d) (w.val t))
    have r := g u (by rw [h]; exact (readGet ..).le) h.symm
    rwa [h] at r
  · intro g u _ h; rw [← h]; exact g

theorem hitNext (l b d i : N) : Hit (l+1) b d i ↔ Hit l b d i ∨ get b d l = i := by
  constructor
  · rintro ⟨j,h,r⟩
    rcases (ltNext.mp h).eq_or_lt with e|e
    · exact Or.inr (e ▸ r)
    exact Or.inl ⟨j,e,r⟩
  · rintro (⟨j,h,r⟩|r)
    · exact ⟨j,ltNext.mpr h.le,r⟩
    exact ⟨l,ltNext.mpr le_rfl,r⟩

theorem increase {k l b d B D C E : N} (h : Counts k l b d B D)
    (g : Counts k (l+1) b d C E) (hx : get b d l < k) (freshVal : ¬ Hit l b d (get b d l)) :
    get C E k = get B D k + 1 := by
  suffices Change k (get b d l) B D C E k from (this le_rfl).2 hx
  apply changeInd
  · exact fun _ => ⟨fun _ => g.1.trans h.1.symm,fun e => ((w.nn _).not_gt e).elim⟩
  intro i ih hi
  have ik := (w.discrete ..).mp hi
  specialize ih ik.le
  have r := h.2 i ik
  have s := g.2 i ik
  rcases lt_trichotomy i (get b d l) with e|e|e
  · refine ⟨fun _ => ?_,fun a => (a.not_ge ((w.discrete ..).mpr e)).elim⟩
    by_cases u : Hit l b d i
    · rw [s.1 ((hitNext ..).mpr (.inl u)),r.1 u,ih.1 e.le]
    rw [s.2 (fun a => ((hitNext ..).mp a).elim u e.ne'),r.2 u,ih.1 e.le]
  · subst i
    refine ⟨fun a => (lt_irrefl _ ((w.discrete ..).mp a)).elim,fun _ => ?_⟩
    rw [s.1 ((hitNext ..).mpr (.inr rfl)),r.2 freshVal,ih.1 le_rfl]
  · refine ⟨fun a => (e.asymm ((w.discrete ..).mp a)).elim,fun _ => ?_⟩
    by_cases u : Hit l b d i
    · rw [s.1 ((hitNext ..).mpr (.inl u)),r.1 u,ih.2 e]
    rw [s.2 (fun a => ((hitNext ..).mp a).elim u e.ne),r.2 u,ih.2 e]


theorem goodD (k l b d r : Nat) (hk : k < r) (hl : l < r) : Delta0 (good k l b d r) :=
  .all true r (v l) (by simp [v]; omega)
    (.ex true (r+1) (v k) (by simp [v]; omega)
      (both (readD ..) (.all true (r+2) (v r) (by simp [v]) (.neg (readD ..)))))

def Exact (k l b d : N) := ∃ B D : N, Valid k l b d →
  Counts k l b d B D ∧ get B D k = l ∧ l ≤ k

private def exactF := Formula.ex 4 (.ex 5 (.imp (good 0 1 2 3 6)
  (.conj counts (.conj (read (v 4) (v 5) (v 0) (v 1)) (le (v 1) (v 0))))))

private theorem exactS : Sigma1 exactF :=
  ⟨[4,5],_,.imp (goodD _ _ _ _ _ (by decide) (by decide))
    (both countsD (both (readD ..) (.cmp false _ _))),rfl⟩

theorem emptyRead (i : N) : get (0 : N) 0 i = 0 :=
  (getIff ..).mp ⟨0,by simp,w.mdPos ..⟩

theorem exactCount (k l b d : N) : Exact k l b d := by
  obtain ⟨a,rfl⟩ := w.onto k
  obtain ⟨c,rfl⟩ := w.onto b
  obtain ⟨e,rfl⟩ := w.onto d
  let σ : Nat → Tm := fun i => [a,a,c,e][i]?.getD a
  refine w.satInd σ 1 exactF exactS (fun j => Exact (w.val a) j (w.val c) (w.val e)) ?_ ?_ ?_ l
  · intro t
    simp [exactF,w.satEx,w.satImp,w.satConj,satCounts,satRead,w.eV,w.satLe,
      satGood w _ 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide),Exact,w.onto.exists,σ]
  · refine ⟨0,0,fun _ => ⟨⟨emptyRead _,?_⟩,emptyRead _,w.nn _⟩⟩
    intro i _
    exact ⟨fun ⟨j,h,_⟩ => ((w.nn j).not_gt h).elim,
      fun _ => (emptyRead _).trans (emptyRead _).symm⟩
  · rintro j ⟨B,D,ih⟩
    obtain ⟨t,ht⟩ := w.onto (j+1)
    have p : Tally (w.val a) (j+1) (w.val c) (w.val e) := by
      rw [← ht]; exact tally (update σ 1 t) _
    obtain ⟨C,E,h,g⟩ := p
    refine ⟨C,E,fun u => ?_⟩
    obtain ⟨s,r,_⟩ := ih fun i hi => u i (ltNext.mpr hi.le)
    have z := u j (ltNext.mpr le_rfl)
    have f := increase s h z.1 z.2
    rw [r] at f
    exact ⟨h,f,f.ge.trans g⟩

theorem bound {k l b d : N} (h : Valid k l b d) : l ≤ k := by
  obtain ⟨_,_,f⟩ := exactCount k l b d
  exact (f h).2.2

theorem counting : Expected.counting := by
  apply complete
  intro w
  rw [← w.satId]
  simp [w.satImp,w.satEx,w.satConj,satRead,w.eV,satCounts,
    satGood w _ 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)]
  intro h
  obtain ⟨B,D,f⟩ := exactCount (w.val (v 0)) (w.val (v 1)) (w.val (v 2)) (w.val (v 3))
  obtain ⟨s,rfl⟩ := w.onto B
  obtain ⟨t,rfl⟩ := w.onto D
  exact ⟨s,t,(f h).1,(f h).2.1⟩

theorem pigeonhole : Expected.pigeonhole := by
  apply complete
  intro w
  rw [← w.satId]
  simp [w.satImp,w.satLe,w.eV,
    satGood w _ 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)]
  exact bound


open RMLogic.Derivation

variable {n x : Nat} {xs : List Nat} {a : Formula}
def Same (n : Nat) (σ τ : Nat → Tm) := ∀ i, i < n → σ i = τ i

theorem Same.up {σ τ : Nat → Tm} (h : Same n σ τ) (i : Nat) (t : Tm) :
    Same n (update σ i t) (update τ i t) := by
  intro j hj
  by_cases e : j = i <;> simp [e,h j hj]

theorem Fresh.tail {i : Nat} (h : Fresh n x (i::xs) a) : Fresh n x xs a :=
  ⟨h.1,fun j hj => h.2.1 j (by simp [hj]),h.2.2⟩

theorem limitedD (h : Fresh n x xs a) (ha : Delta0 a) : Delta0 (limited (n+1) xs a) := by
  induction xs with
  | nil => exact ha
  | cons i is ih =>
    have hi := h.2.1 i (by simp)
    exact .ex true i (v (n+1)) (by simp [v]; omega) (ih h.tail)

def Bnd (u : N) (a : Formula) : List Nat → (Nat → Tm) → Prop
  | [], σ => w.Sat σ a
  | i::is, σ => ∃ t, w.val t < u ∧ Bnd u a is (update σ i t)

theorem Bnd.mono {u z : N} (h : u ≤ z) {σ : Nat → Tm} (p : Bnd u a xs σ) : Bnd z a xs σ := by
  induction xs generalizing σ with
  | nil => exact p
  | cons i is ih =>
    obtain ⟨t,r,f⟩ := p
    exact ⟨t,r.trans_le h,ih f⟩

theorem satBlock (w : World) (σ : Nat → Tm) (xs : List Nat) (a : Formula) :
    w.Sat σ (xs.foldr Formula.ex a) ↔ ∃ u : w.Num, Bnd u a xs σ := by
  induction xs generalizing σ with
  | nil => exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩
  | cons i is ih =>
    rw [List.foldr_cons,w.satEx]
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨u,r⟩ := (ih _).mp h
      exact ⟨max u (w.val t+1),t,lt_of_lt_of_le (ltNext.mpr le_rfl) (le_max_right ..),
        r.mono (le_max_left ..)⟩
    · rintro ⟨u,t,_,r⟩
      exact ⟨t,(ih _).mpr ⟨u,r⟩⟩

theorem satLimited (w : World) (h : Fresh n x xs a) (σ τ : Nat → Tm) (e : Same n σ τ) :
    w.Sat σ (limited (n+1) xs a) ↔ Bnd (w.val (σ (n+1))) a xs τ := by
  induction xs generalizing σ τ with
  | nil => exact w.alpha (substCongr a a σ τ id id rfl
      (fun i hi => e i (h.2.2 i hi)) (by intros; rfl))
  | cons i is ih =>
    have hi := h.2.1 i (by simp)
    have ne : n+1 ≠ i := by omega
    change w.Sat σ (boundedEx true i (v (n+1)) (limited (n+1) is a)) ↔ _
    rw [w.satBL,Bnd]
    apply exists_congr; intro t
    rw [w.eV,ih h.tail _ _ (e.up i t),update_of_ne ne]

theorem moveBnd (h : Fresh n x xs a) {u : N} {s t : Tm} (eq : w.val s = w.val t)
    (p : Bnd u a xs (update v x s)) : Bnd u a xs (update v x t) := by
  obtain ⟨b,rfl⟩ := w.onto u
  let σ := update (update (update v (n+1) b) (n+2) s) (n+3) t
  let q := limited (n+1) xs a
  have d : Derives RCA0 (.imp (.equal (v (n+2)) (v (n+3)))
      (.imp (q.inst x (v (n+2))) (q.inst x (v (n+3))))) :=
    ⟨.replace x q _ _ _ _ rfl rfl⟩
  have r := w.satProof σ d
  rw [w.satImp,w.satEq,w.eV,w.eV,w.satImp,w.satInst,w.satInst] at r
  have e : Same n σ v := by
    intro i hi
    simp [σ,show i ≠ n+1 by omega,show i ≠ n+2 by omega,show i ≠ n+3 by omega]
  have f (z : Tm) : w.Sat (update σ x z) q ↔ Bnd (w.val b) a xs (update v x z) := by
    rw [satLimited w h _ _ (e.up x z)]
    have hx := h.1
    simp [σ,show n+1 ≠ x by omega]
  have es : σ (n+2) = s := by simp [σ]
  have et : σ (n+3) = t := by simp [σ]
  have ev (i : Nat) : (v i).subst σ = σ i := rfl
  simp only [ev,es,et] at r
  exact (f t).mp (r eq ((f s).mpr p))


def Listed (k l b d u : N) (x : Nat) (xs : List Nat) (a : Formula) :=
  Valid k l b d ∧ ∀ t, w.val t < k → Hit l b d (w.val t) → Bnd u a xs (update v x t)

def Success (k : N) (x : Nat) (xs : List Nat) (a : Formula) (l : N) :=
  ∃ u b d : N, Listed k l b d u x xs a

def successF (n x : Nat) (xs : List Nat) (a : Formula) :=
  Formula.ex (n+1) (.ex (n+3) (.ex (n+4)
    (.conj (good n (n+2) (n+3) (n+4) (n+5))
      (boundedAll true x (v n)
        (.imp (hit (n+2) (n+3) (n+4) x (n+5)) (limited (n+1) xs a))))))

theorem successS (h : Fresh n x xs a) (ha : Delta0 a) : Sigma1 (successF n x xs a) := by
  have hx := h.1
  exact ⟨[n+1,n+3,n+4],_,both (goodD n (n+2) (n+3) (n+4) (n+5) (by omega) (by omega))
    (.all true x (v n) (by simp [v]; omega)
      (.imp (.ex true (n+5) (v (n+2)) (by simp [v]) (readD ..)) (limitedD h ha))),rfl⟩

theorem satSuccess (w : World) (h : Fresh n x xs a) (j : Tm) :
    w.Sat (update v (n+2) j) (successF n x xs a) ↔
      Success (w.val (v n)) x xs a (w.val j) := by
  have hx := h.1
  simp only [successF,w.satEx,Success,w.onto.exists]
  apply exists_congr; intro u
  apply exists_congr; intro b
  apply exists_congr; intro d
  let σ := update (update (update (update v (n+2) j) (n+1) u) (n+3) b) (n+4) d
  have e : Same n σ v := by
    intro i hi
    simp [σ,show i ≠ n+1 by omega,show i ≠ n+2 by omega,show i ≠ n+3 by omega,
      show i ≠ n+4 by omega]
  rw [w.satConj,satGood w σ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),w.satAL]
  unfold Listed
  apply and_congr
  · simp [σ]
  apply forall_congr'; intro t
  rw [w.satImp,satHit w _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    satLimited w h _ _ (e.up x t),w.eV]
  simp [σ,hx.ne',show n+1 ≠ x by omega,show n+2 ≠ x by omega,show n+3 ≠ x by omega,
    show n+4 ≠ x by omega]

theorem extendList (h : Fresh n x xs a) {k l b d u z : N}
    (p : Listed k l b d u x xs a) {s : Tm} (sk : w.val s < k)
    (miss : ¬ Hit l b d (w.val s)) (yes : Bnd z a xs (update v x s)) :
    Success k x xs a (l+1) := by
  obtain ⟨B,D,r,f⟩ := push l b d (w.val s)
  have sub (i y : N) (hi : i ≤ l) (g : Hit i B D y) : Hit i b d y := by
    obtain ⟨j,hj,e⟩ := g
    exact ⟨j,hj,(r j (hj.trans_le hi)).symm.trans e⟩
  refine ⟨max u z,B,D,?_,?_⟩
  · intro i hi
    rcases (ltNext.mp hi).eq_or_lt with e|e
    · subst i; rw [f]
      exact ⟨sk,fun g => miss (sub _ _ le_rfl g)⟩
    rw [r _ e]
    exact ⟨(p.1 i e).1,fun g => (p.1 i e).2 (sub _ _ e.le g)⟩
  · intro t tk g
    rcases (hitNext ..).mp g with a'|a'
    · exact (p.2 t tk (sub _ _ le_rfl a')).mono (le_max_left ..)
    exact (moveBnd h (f.symm.trans a') yes).mono (le_max_right ..)

theorem maximal (w : World) (h : Fresh n x xs a) (ha : Delta0 a) :
    ∃ l : w.Num, Success (w.val (v n)) x xs a l ∧ ¬ Success (w.val (v n)) x xs a (l+1) := by
  by_contra bad
  let k := w.val (v n)
  have base : Success k x xs a 0 := by
    refine ⟨0,0,0,fun i hi => ((w.nn i).not_gt hi).elim,?_⟩
    rintro t _ ⟨j,hj,_⟩
    exact ((w.nn j).not_gt hj).elim
  have step (j : w.Num) (p : Success k x xs a j) : Success k x xs a (j+1) := by
    by_contra q
    exact bad ⟨j,p,q⟩
  obtain ⟨_,_,_,r,_⟩ := w.satInd v (n+2) _ (successS h ha) _ (satSuccess w h) base step (k+1)
  exact (lt_irrefl k) ((w.discrete ..).mp (bound r))


theorem satSame (w : World) (h : Fresh n x xs a) {σ τ : Nat → Tm} (e : Same n σ τ) :
    w.Sat σ (xs.foldr Formula.ex a) ↔ w.Sat τ (xs.foldr Formula.ex a) := by
  induction xs generalizing σ τ with
  | nil => exact w.alpha (substCongr a a σ τ id id rfl
      (fun i hi => e i (h.2.2 i hi)) (by intros; rfl))
  | cons i is ih =>
    rw [List.foldr_cons,w.satEx,w.satEx]
    exact exists_congr fun t => ih h.tail (e.up i t)

theorem finished (w : World) (h : Fresh n x xs a) (ha : Delta0 a) :
    ∃ u j b d : Tm, w.val j ≤ w.val (v n) ∧ Valid (w.val (v n)) (w.val j) (w.val b) (w.val d) ∧
      ∀ t, w.val t < w.val (v n) →
        (w.Sat (update v x t) (xs.foldr Formula.ex a) ↔ Hit (w.val j) (w.val b) (w.val d) (w.val t)) ∧
        (w.Sat (update v x t) (xs.foldr Formula.ex a) → Bnd (w.val u) a xs (update v x t)) := by
  obtain ⟨l,⟨z,B,D,p⟩,q⟩ := maximal w h ha
  obtain ⟨j,rfl⟩ := w.onto l
  obtain ⟨b,rfl⟩ := w.onto B
  obtain ⟨d,rfl⟩ := w.onto D
  obtain ⟨u,rfl⟩ := w.onto z
  refine ⟨u,j,b,d,bound p.1,p.1,?_⟩
  intro t ht
  rw [satBlock]
  have yes : (∃ y : w.Num, Bnd y a xs (update v x t)) →
      Hit (w.val j) (w.val b) (w.val d) (w.val t) := by
    rintro ⟨y,r⟩
    by_contra miss
    exact q (extendList h p ht miss r)
  exact ⟨⟨yes,fun g => ⟨_,p.2 t ht g⟩⟩,fun g => p.2 t ht (yes g)⟩

theorem satIff (w : World) (σ : Nat → Tm) (p q : Formula) :
    w.Sat σ (.iff p q) ↔ (w.Sat σ p ↔ w.Sat σ q) := by
  rw [Formula.iff,w.satConj,w.satImp,w.satImp]
  exact iff_iff_implies_and_implies.symm

theorem tables : Expected.tables := by
  intro n x xs a h ha
  apply complete
  intro w
  have hx := h.1
  obtain ⟨u,j,b,d,r,f,g⟩ := finished w h ha
  rw [← w.satId]
  simp only [table,w.satEx]
  refine ⟨u,j,b,d,?_⟩
  let σ := update (update (update (update v (n+1) u) (n+2) j) (n+3) b) (n+4) d
  have e : Same n σ v := by
    intro i hi
    simp [σ,show i ≠ n+1 by omega,show i ≠ n+2 by omega,show i ≠ n+3 by omega,
      show i ≠ n+4 by omega]
  rw [w.satConj,w.satLe,w.eV,w.eV,w.satConj,
    satGood w σ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),w.satAL]
  refine ⟨by simpa [σ] using r,by simpa [σ] using f,?_⟩
  intro t
  rw [w.eV,w.satConj,satIff,w.satImp,satSame w h (e.up x t),
    satHit w _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    satLimited w h _ _ (e.up x t)]
  simpa [σ,hx.ne',show n+1 ≠ x by omega,show n+2 ≠ x by omega,show n+3 ≠ x by omega,
    show n+4 ≠ x by omega] using g t

theorem collection : Expected.collection := by
  intro n x xs a h ha
  apply complete
  intro w
  have hx := h.1
  obtain ⟨u,_,_,_,_,_,g⟩ := finished w h ha
  rw [← w.satId,collect,w.satImp,w.satAL,w.satEx]
  intro total
  refine ⟨u,?_⟩
  rw [w.satAL]
  intro t
  have e : Same n (update v (n+1) u) v := by
    intro i hi
    exact update_of_ne (by omega) _ _
  rw [w.eV,satLimited w h _ _ (e.up x t)]
  simp only [update_of_ne hx.ne',update_of_ne (show n+1 ≠ x by omega),
    update_of_ne (show n ≠ n+1 by omega),update_self]
  intro ht
  apply (g t ht).2
  apply total t
  simpa [w.eV,hx.ne'] using ht

end
end PC2D1.FND05.RMTables
