import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffScale
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankMaps
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.EffScale
open FND05 Lightface SequenceTrees C05_01 C05_02 RankMaps Filter StringCodes
open FND04.PairData FND04.Pair
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 1000000
variable {z : Base} {A : Set Baire} {T : Baire → Rooted} {r : Labels}


def entry (r : Labels) (x : Baire) (i : ℕ) : Entry := toLex (r x i,x i)

theorem earlier {n : ℕ} {x y : Baire} :
    value r n x < value r n y ↔ ∃ i ≤ n,
      (∀ j < i, entry r x j = entry r y j) ∧ entry r x i < entry r y i := by
  rw [value,value,Ordinal.typein_lt_typein]
  constructor
  · rintro ⟨i,h,k⟩
    exact ⟨i,Nat.le_of_lt_succ i.isLt,fun j hj => h ⟨j,by omega⟩ hj,k⟩
  · rintro ⟨i,hi,h,k⟩
    exact ⟨⟨i,by omega⟩,fun j hj => h j hj,k⟩

theorem nested (A : Set Baire) (r : Labels) : Nested A r := by
  intro x hx
  constructor
  · intro n
    let S : Set Baire := {y | zip x y ∈ A}
    let f := fun y => value r n (zip x y)
    exact ⟨_,Function.argminOn_mem f S hx, fun w hw => Function.argminOn_le f S hw⟩
  · intro m n h y p
    refine ⟨p.1,fun w hw => le_of_not_gt fun q => ?_⟩
    obtain ⟨i,hi,e,d⟩ := earlier.mp q
    exact (p.2 w hw).not_gt (earlier.mpr ⟨i,hi.trans h,e,d⟩)

theorem stable (H : Regular z A T r) : Stable A r := by
  intro u l hu hl
  have fix (n : ℕ) : ∃ b : CountOrd, ∃ d : ℕ,
      ∀ᶠ i in atTop, r (u i) n = b ∧ u i n = d := by
    obtain ⟨k,hk⟩ := (hl n).exists
    refine ⟨r (u k) n,u k n,?_⟩
    filter_upwards [hl n] with i hi
    have eq := (Ordinal.typein_inj _).mp (hi.trans hk.symm)
    have h := congrArg (fun t : Tuple n => ofLex (ofLex t (Fin.last n))) eq
    exact Prod.mk.inj h
  choose b x hb using fix
  have lim : Tendsto u atTop (nhds x) := tendsto_pi_nhds.mpr fun n =>
    tendsto_const_nhds.congr' ((hb n).mono fun _ p => p.2.symm)
  let f := fun s : Node => (b (code s)).val
  have ev (s : Node) : ∀ᶠ i in atTop, nodeRank (T (u i)) s = f s := by
    filter_upwards [hb (code s)] with i h
    simpa [f,h.1] using (H.2.1 _ (hu i) (code s)).symm
  have dec (t s : Node) (h : Child (T x) t s) : f t < f s := by
    obtain ⟨i,⟨p,q⟩,w⟩ := (((ev t).and (ev s)).and
      (lim.eventually (H.2.2.1 x t))).exists
    rw [← p,← q]
    exact rank_lt (((H.1 _).mp (hu i)).apply s) ⟨w.mpr h.1,h.2⟩
  have wf : WellFounded (Child (T x)) := Subrelation.wf (fun h => dec _ _ h) (InvImage.wf f wellFounded_lt)
  have bound (s : Node) : nodeRank (T x) s ≤ f s := by
    induction s using wf.induction with
    | h s ih =>
      rw [rank_eq _ _ (wf.apply s)]
      exact Ordinal.iSup_le fun t => Order.succ_le_iff.mpr
        ((ih _ t.property).trans_lt (dec _ _ t.property))
  have le (n : ℕ) : r x n ≤ b n := by
    change (r x n).val ≤ _
    rw [H.2.1 _ ((H.1 _).mpr wf)]
    simpa [f] using bound (decode n)
  refine ⟨x,(H.1 _).mpr wf,lim,?_,fun n => ⟨_,le n,hb n⟩⟩
  intro n
  obtain ⟨k,hk⟩ := (hl n).exists
  rw [← hk]
  apply le_of_not_gt
  intro q
  obtain ⟨i,hin,_,d⟩ := earlier.mp q
  obtain ⟨j,hj,h⟩ := ((hl n).and (hb i)).exists
  have e := (Ordinal.typein_inj _).mp (hk.trans hj.symm)
  have hi : i < n+1 := by omega
  have eq : entry r (u k) i = entry r (u j) i :=
    congrArg (fun t : Tuple n => ofLex t ⟨i,hi⟩) e
  rw [eq,entry,entry,h.1,h.2,Prod.Lex.toLex_lt_toLex] at d
  exact d.elim (le i).not_gt (fun p => lt_irrefl _ p.2)


def below (U : SequenceTrees.Tree ℕ) (s : Node) : Rooted :=
  ⟨⟨{t | t = [] ∨ s ++ t ∈ U.val},by
    rintro a _ ⟨b,rfl⟩ (h|h)
    · exact Or.inl (List.append_eq_nil_iff.mp h).1
    · exact Or.inr (U.property ⟨b,by simp⟩ h)⟩,Or.inl rfl⟩

def familyT (z : Base) (e : ℕ) (x : Baire) := below (witnessTree z e x) []

theorem emptyRoot (U : SequenceTrees.Tree ℕ) :
    (body (below U []).val).Nonempty ↔ (body U).Nonempty := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun n => ?_⟩
    have p : SequenceTrees.initial x (n+1) ∈ U.val :=
      (h (n+1)).resolve_left (fun e => by simpa [SequenceTrees.initial] using congrArg List.length e)
    apply U.property _ p
    exact ⟨[x n],by unfold SequenceTrees.initial; rw [List.ofFn_succ_last]; rfl⟩
  · rintro ⟨x,h⟩
    exact ⟨x,fun n => Or.inr (h n)⟩

theorem countRank (U : Rooted) (s : Node) : (Set.Iio (nodeRank U s)).Countable := by
  apply (Set.countable_range (nodeRank U)).mono
  intro o ho
  change o < nodeRank U s at ho
  by_cases h : Acc (Child U) s
  · rw [nodeRank_acc h] at ho
    obtain ⟨t,p,q⟩ := h.mem_range_rank_of_le ho.le
    exact ⟨t,(nodeRank_acc p).trans q⟩
  · simp [nodeRank,h] at ho

def labels (T : Baire → Rooted) : Labels :=
  fun x i => ⟨_,countRank (T x) (decode i)⟩

theorem testOr {α} {D : Env α} {P Q : α → Prop} (p : Test D P) (q : Test D Q) :
    Test D (fun b => P b ∨ Q b) :=
  (C.not (C.and (C.not p) (C.not q))).eq fun _ => truthEq (by tauto)

theorem memTest {m k} (z e) (j : Fin k) {f : Numbers m × Reals k → ℕ}
    (hf : C (ctx z m k) f) :
    Test (ctx z m k) (fun b => decode (f b) ∈ (familyT z e (b.2 j)).val.val) := by
  have hz : RC (ctx z m k) (fun _ => Oracle.characteristic (oracle z)) := by
    apply ((C.last _).map Primrec.nat_double).query.eq
    intro a
    simp [ctx,Env.more,inputOracle,Oracle.characteristic,evenBit]
  have h := sectionC (E := ctx z m k) (Z := fun _ => oracle z) (x := fun b i => [b.2 j i])
    hz (C.bin (parts z m k j) (C.const _ 0) cons_pr)
    (C.const _ 1) (C.const _ e) (C.const _ 0) hf
  apply C.eq (testOr (eqTest hf (C.const _ 0)) h)
  intro b
  apply truthEq
  change _ ↔ decode (f b) = [] ∨ decode (f b) ∈ (witnessTree z e (b.2 j)).val
  rw [← codeInj.eq_iff (a := decode (f b)),code_decode]
  rfl

theorem regular (ha : Pi11 z (reals A)) :
    ∃ e, Regular z A (familyT z e) (labels (familyT z e)) := by
  obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z _ ha
  refine ⟨e,?_,fun _ _ _ => rfl,?_,?_⟩
  · intro x
    rw [wf_iff,familyT,emptyRoot]
    have h : x ∉ A ↔ (body (witnessTree z e x)).Nonempty := by
      have t := branch (oracle z) e 0 (one x)
      simpa only [reals,witnessTree,rows,List.ofFn_succ,List.ofFn_zero,one,Set.Nonempty] using
        (p Fin.elim0 (one x)).trans t.symm
    exact not_not.symm.trans (not_congr h)
  · intro x s
    have h : ∀ᶠ y : Baire in nhds x, ∀ i : Fin s.length, y i.val = x i.val := by
      rw [Filter.eventually_all]
      exact fun i => (continuous_apply i.val).continuousAt.eventually
        (show ∀ᶠ t in nhds (x i.val), t = x i.val by simp [nhds_discrete])
    filter_upwards [h] with y hy
    have eq : mix (oracle z) (fun i => [y i]) s = mix (oracle z) (fun i => [x i]) s := by
      apply List.map_congr_left
      intro i hi
      simp only [show y i = x i from hy ⟨i,List.mem_range.mp hi⟩]
    simp only [familyT,below,Set.mem_ofPred_eq,List.nil_append,witnessTree,sectionTree,eq]
  · obtain ⟨d,hd⟩ := C.program (memTest z e 0 (headTail z 0 1).1)
    exact ⟨d,fun a x => hd (a,x)⟩


def sub (U : Rooted) (i : ℕ) := below U.val (decode i)
theorem childSub (U : Rooted) (i : ℕ) (t : Node) (k : ℕ) :
    Child (sub U i) (t ++ [k]) t ↔ decode i ++ (t ++ [k]) ∈ U.val.val := by
  constructor
  · exact fun h => h.1.resolve_left (by simp)
  · exact fun h => ⟨Or.inr h,k,rfl⟩

theorem subInfo (U : Rooted) (i : ℕ) (h : WellFounded (Child U)) :
    ¬ (body (sub U i).val).Nonempty ∧ rootRank (sub U i) = nodeRank U (decode i) := by
  have edge {t s} (p : Child (sub U i) t s) : Child U (decode i ++ t) (decode i ++ s) := by
    obtain ⟨_,k,rfl⟩ := id p
    exact ⟨(childSub U i s k).mp p,k,by simp⟩
  have wf : WellFounded (Child (sub U i)) :=
    Subrelation.wf (fun p => edge p) (InvImage.wf (fun t => decode i ++ t) h)
  have eq (s : Node) : nodeRank (sub U i) s = nodeRank U (decode i ++ s) := by
    induction s using wf.induction with
    | h s ih =>
      apply le_antisymm
      · rw [rank_eq _ _ (wf.apply s)]
        apply Ordinal.iSup_le
        intro t
        rw [ih _ t.property]
        exact Order.succ_le_iff.mpr (rank_lt (h.apply _) (edge t.property))
      · rw [rank_eq U _ (h.apply _)]
        apply Ordinal.iSup_le
        rintro ⟨_,ht,k,rfl⟩
        rw [List.append_assoc] at ht
        have p := (childSub U i s k).mpr ht
        apply Order.succ_le_iff.mpr
        change nodeRank U ((decode i ++ s) ++ [k]) < _
        rw [List.append_assoc,← ih _ p]
        exact rank_lt (wf.apply _) p
  exact ⟨(wf_iff _).mp wf,by simpa [rootRank] using eq []⟩

theorem subZero (U : Rooted) : sub U 0 = U := by
  apply Subtype.ext
  apply Subtype.ext
  ext s
  change (s = [] ∨ [] ++ s ∈ U.val.val) ↔ _
  exact or_iff_right_of_imp (fun e => e.symm ▸ U.property)

def Maps (strict : Bool) (U V : Rooted) : Prop :=
  if strict then Strict U V else Weak U V

def edgeCheck (U V : Rooted) (i : ℕ) (w : Baire) (q k : ℕ) : Prop :=
  decode i ++ (decode q ++ [k]) ∈ U.val.val →
    decode i ++ decode (w (code (decode q ++ [k]))) ∈ V.val.val ∧
    ∃ d, decode (w (code (decode q ++ [k]))) = decode (w q) ++ [d]

def startCheck (strict : Bool) (V : Rooted) (i : ℕ) (w : Baire) : Prop :=
  if strict then decode i ++ decode (w 0) ∈ V.val.val ∧ ∃ d, decode (w 0) = [d]
  else w 0 = 0

theorem mapsIff (strict : Bool) (U V : Rooted) (i : ℕ) :
    Maps strict (sub U i) (sub V i) ↔
      ∃ w, startCheck strict V i w ∧ ∀ q k, edgeCheck U V i w q k := by
  have start (w : Baire) : startCheck strict V i w ↔
      if strict then Child (sub V i) (decode (w 0)) [] else decode (w 0) = [] := by
    cases strict
    · simp only [startCheck,Bool.false_eq_true,↓reduceIte]
      rw [← codeInj.eq_iff (a := decode _),code_decode]; rfl
    · simp only [startCheck,↓reduceIte]
      constructor
      · rintro ⟨p,d,e⟩
        exact ⟨Or.inr p,d,e⟩
      · rintro ⟨p,d,e⟩
        exact ⟨p.resolve_left (by rw [e];simp),d,e⟩
  constructor
  · intro h
    have h' : ∃ f, Preserves (sub U i) (sub V i) f ∧
        (if strict then Child (sub V i) (f []) [] else f [] = []) := by
      cases strict <;> exact h
    obtain ⟨f,p,hf⟩ := h'
    refine ⟨fun q => code (f (decode q)),(start _).mpr ?_,?_⟩
    · simp only [decode_code]; exact hf
    intro q k hk
    obtain ⟨m,d,e⟩ := p.2 _ _ ((childSub U i _ _).mpr hk)
    simp only [decode_code]
    exact ⟨m.resolve_left (by rw [e]; simp),d,e⟩
  · rintro ⟨w,hw,h⟩
    let f := fun t => decode (w (code t))
    have root : if strict then Child (sub V i) (f []) [] else f [] = [] := (start w).mp hw
    have edge : ∀ t s, Child (sub U i) t s → Child (sub V i) (f t) (f s) := by
      rintro _ s ⟨hs,k,rfl⟩
      have p := h (code s) k
      simp only [edgeCheck,decode_code] at p
      obtain ⟨m,d,e⟩ := p (hs.resolve_left (by simp))
      exact ⟨Or.inr m,d,e⟩
    have p : Preserves (sub U i) (sub V i) f := by
      refine ⟨?_,edge⟩
      intro s hs
      induction s using List.reverseRecOn with
      | nil =>
        split at root
        · exact root.1
        · rw [root]; exact (sub V i).property
      | append_singleton s k _ => exact (edge _ s ⟨hs,k,rfl⟩).1
    cases strict <;> exact ⟨f,p,root⟩


theorem numAt {m k} (z : Base) (j : Fin m) :
    C (ctx z m k) (fun b => b.1 j) := by
  have aux {α} {E : Env α} {n} {a : α → Numbers n}
      (h : C E (fun b => num (a b))) (i : Fin n) : C E (fun b => a b i) := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      cases i using Fin.cases with
      | zero => exact h.splitNum.1
      | succ i => exact ih (a := fun b => Fin.tail (a b)) h.splitNum.2 i
  exact aux (a := Prod.fst) (C.input _) j

theorem appendTest {α} {E : Env α} {f g : α → ℕ} (p : C E f) (q : C E g) :
    Test E (fun b => ∃ d, decode (f b) = decode (g b) ++ [d]) := by
  have d := p.bin (q.map (Primrec.list_length.comp decode_pr)) read_pr
  apply C.eq (eqTest p (q.bin (d.bin (C.const _ 0) cons_pr) concat_pr))
  intro b
  apply truthEq
  change f b = concat (g b) (code [read (f b) (decode (g b)).length]) ↔ _
  simp only [concat,decode_code]
  constructor
  · intro h
    exact ⟨_,by exact (congrArg decode h).trans (decode_code _)⟩
  · rintro ⟨d,h⟩
    have e := congrArg code h
    rw [code_decode] at e
    rw [e,read_code]
    simp [List.getD]

theorem mapsSigma (z e) (strict : Bool) :
    Sigma11 (m := 1) (r := 2) z (fun a x =>
      Maps strict (sub (familyT z e (x 0)) (a 0)) (sub (familyT z e (x 1)) (a 0))) := by
  have h0 : Arithmetic (m := 1) (r := 3) z (fun a x =>
      startCheck strict (familyT z e (x 2)) (a 0) (x 0)) := by
    apply testArith
    have w := (parts z 1 3 0).atIndex (C.const _ 0)
    cases strict
    · exact eqTest w (C.const _ 0)
    · have h := memTest z e (2 : Fin 3) ((numAt (m := 1) z 0).bin w concat_pr)
      apply C.eq (C.and h (appendTest w (C.const _ 0)))
      intro b
      apply truthEq
      simp only [concat,decode_code,startCheck,↓reduceIte]
      rfl
  have h1 : Arithmetic (m := 3) (r := 3) z (fun a x =>
      edgeCheck (familyT z e (x 1)) (familyT z e (x 2)) (a 2) (x 0) (a 1) (a 0)) := by
    apply testArith
    let D := ctx z 3 3
    have i := numAt (m := 3) (k := 3) z 2
    have q := numAt (m := 3) (k := 3) z 1
    have k := numAt (m := 3) (k := 3) z 0
    have u : C D (fun b => code (decode (b.1 1) ++ [b.1 0])) := by
      apply (q.bin (k.bin (C.const _ 0) cons_pr) concat_pr).eq
      intro b
      change code (_ ++ decode (code [_])) = _
      rw [decode_code]
    have v := (parts z 3 3 0).atIndex u
    have h := memTest z e (1 : Fin 3) (i.bin u concat_pr)
    have t := memTest z e (2 : Fin 3) (i.bin v concat_pr)
    apply C.eq (h.imp (C.and t (appendTest v ((parts z 3 3 0).atIndex q))))
    intro b
    apply truthEq
    simp only [concat,decode_code,edgeCheck]
  refine ⟨_,Arith.conj h0 (allArith (allArith h1)),fun a x => ?_⟩
  simp only [mapsIff]
  apply exists_congr
  intro w
  simp only [show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,
    show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_zero,Fin.cons_succ]

theorem atomSigma {m k} {P : Lightface.Relation m k}
    (p : Test (ctx z m k) (fun b => P b.1 b.2)) : Sigma11 z P := by
  have h := arithSub (m := m) (r := k+1) (testArith (R := P) p) Prod.fst
    (fun b => Fin.tail b.2) (C.input _) (combine (fun j => parts z m _ j.succ))
  refine ⟨_,h,fun a x => ?_⟩
  simp

theorem natLt {α} {E : Env α} {f g : α → ℕ} (p : C E f) (q : C E g) :
    Test E (fun b => f b < g b) := by
  simpa only [OracleBlocks.Machine.left,OracleBlocks.Machine.right,Test] using
    (p.pair q).map (truthPR (Primrec.nat_lt.comp fstT_pr sndT_pr))

theorem both {m k} {P Q : Lightface.Relation m k} (p : Sigma11 z P) (q : Sigma11 z Q) :
    Sigma11 (m := m) (r := k) z (fun a x => P a x ∧ Q a x) := (finite z P Q p q).1
theorem either {m k} {P Q : Lightface.Relation m k} (p : Sigma11 z P) (q : Sigma11 z Q) :
    Sigma11 (m := m) (r := k) z (fun a x => P a x ∨ Q a x) := (finite z P Q p q).2


def M (T : Baire → Rooted) (b : Bool) (i : ℕ) (x y : Baire) :=
  Maps b (sub (T x) i) (sub (T y) i)
def Same (T : Baire → Rooted) (i : ℕ) (x y : Baire) :=
  M T false i x y ∧ M T false i y x ∧ x i = y i
def Smaller (T : Baire → Rooted) (i : ℕ) (x y : Baire) :=
  M T true i x y ∨ (M T false i x y ∧ M T false i y x ∧ x i < y i)
def First (T : Baire → Rooted) (n : ℕ) (x y : Baire) :=
  ∃ i, ¬ n < i ∧ (∀ j, ¬ j < i ∨ Same T j x y) ∧ Smaller T i x y
def Full (T : Baire → Rooted) (n : ℕ) (x y : Baire) :=
  ∀ j, n < j ∨ Same T j x y
def test (P : ℕ → Baire → Baire → Prop) : Lightface.Relation 1 2 :=
  fun a x => P (a 0) (x 0) (x 1)

theorem reindex {m} {P : ℕ → Baire → Baire → Prop}
    (h : Sigma11 z (test P)) (i : Fin m) (j k : Fin 2) :
    Sigma11 (m := m) (r := 2) z (fun a x => P (a i) (x j) (x k)) := by
  have p := mapSigma (m := m) (r := 2) h (fun a _ => one (a i))
    (fun _ x => ![x j,x k]) (by simp only [oneNum]; exact numAt z i)
    (by
      apply combine
      intro t
      fin_cases t
      · exact parts z _ _ j
      · exact parts z _ _ k)
  exact p

theorem analytic (z e) :
    Sigma11 z (test (First (familyT z e))) ∧ Sigma11 z (test (Full (familyT z e))) := by
  let T := familyT z e
  have sm {m} (i : Fin m) : Sigma11 (m := m) (r := 2) z
      (fun a x => Same T (a i) (x 0) (x 1)) ∧
      Sigma11 (m := m) (r := 2) z (fun a x => Smaller T (a i) (x 0) (x 1)) := by
    have h (b) (j k : Fin 2) := reindex (P := M T b) (mapsSigma z e b) i j k
    have d (j) := (parts z m 2 j).atIndex (numAt z i)
    have eq : Sigma11 (m := m) (r := 2) z (fun a x => x 0 (a i) = x 1 (a i)) :=
      atomSigma (eqTest (d 0) (d 1))
    have lt : Sigma11 (m := m) (r := 2) z (fun a x => x 0 (a i) < x 1 (a i)) :=
      atomSigma (natLt (d 0) (d 1))
    exact ⟨both (h false 0 1) (both (h false 1 0) eq),
      either (h true 0 1) (both (h false 0 1) (both (h false 1 0) lt))⟩
  have p : Sigma11 (m := 2) (r := 2) z (fun a _ => ¬ a 1 < a 0) :=
    atomSigma (C.not (natLt (numAt z 1) (numAt z 0)))
  have q : Sigma11 (m := 3) (r := 2) z (fun a _ => ¬ a 0 < a 1) :=
    atomSigma (C.not (natLt (numAt z 0) (numAt z 1)))
  have t : Sigma11 (m := 2) (r := 2) z (fun a _ => a 1 < a 0) :=
    atomSigma (natLt (numAt z 1) (numAt z 0))
  have l := (sigmaNum (both p (both (sigmaNum (either q (sm 0).1)).2 (sm 0).2))).1
  have w := (sigmaNum (either t (sm 0).1)).2
  constructor
  · apply sigmaEq l
    intro a x
    simp only [test,First,T,show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
      show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_zero,Fin.cons_succ]
  · apply sigmaEq w
    intro a x
    simp only [test,Full,T,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      Fin.cons_zero,Fin.cons_succ]


variable {x y : Baire} {i n : ℕ}

theorem rootSound (h : Regular z A T r) (hy : y ∈ A) {b} (p : M T b 0 x y) : x ∈ A := by
  unfold M at p
  rw [subZero,subZero] at p
  have q := (wf_iff _).mp ((h.1 y).mp hy)
  apply (h.1 x).mpr
  apply (wf_iff _).mpr
  cases b
  · exact ((weak_iff _ _ q).mp p).1
  · exact ((strict_iff _ _ q).mp p).1

theorem mapOrder (h : Regular z A T r) (hx : x ∈ A) (hy : y ∈ A) (i) :
    (M T false i x y ↔ r x i ≤ r y i) ∧ (M T true i x y ↔ r x i < r y i) := by
  obtain ⟨p,e⟩ := subInfo (T x) i ((h.1 _).mp hx)
  obtain ⟨q,d⟩ := subInfo (T y) i ((h.1 _).mp hy)
  change (Weak _ _ ↔ (r x i).val ≤ (r y i).val) ∧ (Strict _ _ ↔ (r x i).val < (r y i).val)
  rw [weak_iff _ _ q,strict_iff _ _ q,e,d,h.2.1 _ hx,h.2.1 _ hy,and_iff_right p,and_iff_right p]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem entryOrder (h : Regular z A T r) (hx : x ∈ A) (hy : y ∈ A) (i) :
    (Same T i x y ↔ entry r x i = entry r y i) ∧
    (Smaller T i x y ↔ entry r x i < entry r y i) := by
  obtain ⟨a,b⟩ := mapOrder h hx hy i
  have c := (mapOrder h hy hx i).1
  unfold Same Smaller entry
  rw [a,b,c,toLex.injective.eq_iff,Prod.mk.injEq,Prod.Lex.toLex_lt_toLex]
  simp only [← and_assoc,← le_antisymm_iff,true_and]

theorem firstOrder (h : Regular z A T r) (hy : y ∈ A) :
    First T n x y ↔ x ∈ A ∧ value r n x < value r n y := by
  rw [earlier]
  constructor
  · rintro ⟨i,hi,eq,lt⟩
    have hx : x ∈ A := by
      cases i with
      | zero => exact lt.elim (fun p => rootSound h hy p) (fun p => rootSound h hy p.1)
      | succ i => exact rootSound h hy ((eq 0).resolve_left (by omega)).1
    exact ⟨hx,i,le_of_not_gt hi,fun j hj =>
      (entryOrder h hx hy j).1.mp ((eq j).resolve_left (not_not.mpr hj)),
      (entryOrder h hx hy i).2.mp lt⟩
  · rintro ⟨hx,i,hi,eq,lt⟩
    exact ⟨i,hi.not_gt,fun j => or_iff_not_imp_left.mpr fun hj =>
      (entryOrder h hx hy j).1.mpr (eq j (not_not.mp hj)),(entryOrder h hx hy i).2.mpr lt⟩

theorem fullOrder (h : Regular z A T r) (hy : y ∈ A) :
    Full T n x y ↔ x ∈ A ∧ value r n x = value r n y := by
  rw [value,value,Ordinal.typein_inj]
  constructor
  · intro p
    have hx := rootSound h hy ((p 0).resolve_left (by omega)).1
    refine ⟨hx,ofLex.injective (funext fun i => ?_)⟩
    exact (entryOrder h hx hy i.val).1.mp ((p i.val).resolve_left (by omega))
  · rintro ⟨hx,e⟩ j
    apply or_iff_not_imp_left.mpr
    intro hj
    apply (entryOrder h hx hy j).1.mpr
    exact congrArg (fun t : Tuple n => ofLex t ⟨j,by omega⟩) e

def WeakTest (T : Baire → Rooted) (n : ℕ) (x y : Baire) :=
  First T n x y ∨ Full T n x y

theorem weakOrder (h : Regular z A T r) (hy : y ∈ A) :
    WeakTest T n x y ↔ x ∈ A ∧ value r n x ≤ value r n y := by
  rw [WeakTest,firstOrder h hy,fullOrder h hy,← and_or_left,le_iff_lt_or_eq]

theorem opposite (ha : Pi11 z (reals A)) {P : ℕ → Baire → Baire → Prop}
    (hp : Sigma11 z (test P)) :
    Pi11 (m := 1) (r := 2) z (fun a x => x 0 ∈ A ∧ ¬ P (a 0) (x 1) (x 0)) := by
  have h := mapSigma (m := 1) (r := 2) ha (fun _ _ => Fin.elim0)
    (fun _ x => one (x 0)) (C.const _ 0) (by simp only [oneReal]; exact parts z _ _ 0)
  apply sigmaEq (either h (reindex (m := 1) hp 0 1 0))
  intro a x
  simp [reals,one,imp_iff_not_or]

theorem comparisons (ha : Pi11 z (reals A)) {e}
    (h : Regular z A (familyT z e) r) : Comparisons z A r := by
  obtain ⟨l,f⟩ := analytic z e
  have w : Sigma11 z (test (WeakTest (familyT z e))) := either l f
  refine ⟨_,_,l,w,fun a x hy => ⟨firstOrder h hy,weakOrder h hy⟩,?_,?_⟩
  · apply sigmaEq (opposite ha w)
    intro a x
    by_cases hx : x 0 ∈ A
    · simp [hx,weakOrder h hx]
    · simp [hx]
  · apply sigmaEq (opposite ha l)
    intro a x
    by_cases hx : x 0 ∈ A
    · simp [hx,firstOrder h hx]
    · simp [hx]

theorem absent (h : Regular z A T r) (hx : x ∈ A) (hi : decode i ∉ (T x).val.val) :
    (r x i).val = 0 := by
  rw [h.2.1 _ hx]
  exact rank_leaf _ _ fun _ p => hi (parent_mem p)

theorem digit_eq (h : value r n x = value r n y) (hi : i ≤ n) : x i = y i := by
  have e := (Ordinal.typein_inj _).mp h
  exact congrArg (fun t : Tuple n => (ofLex (ofLex t ⟨i,by omega⟩)).2) e

theorem scale : Expected.scale := by
  intro z A ha
  obtain ⟨e,h⟩ := regular ha
  exact ⟨_,_,h,comparisons ha h,stable h,nested _ _⟩

end
end PC2D1.FND06.EffScale

