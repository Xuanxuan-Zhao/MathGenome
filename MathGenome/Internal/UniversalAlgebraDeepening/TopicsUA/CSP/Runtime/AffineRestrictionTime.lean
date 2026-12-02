import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRestrictionTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineQuotientScans
namespace TopicsUA.CSP.Runtime.AffineRestrictionTime

open TimeModelSpec (Word unary readUnary readList pairWords unpairWords optionalPair separatePair polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair
open AffineRestrictionTimeSpec
open AffineQuotientScansSpec (QuotientRecord)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
open private completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private successHeadTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private equalWordsTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans

private def paired {A B : Type} (ea : A → Word) (eb : B → Word) (x : A × B) : Word :=
  separatePair (ea x.1, eb x.2)

private def tagged {A : Type} (e : A → Word) (x : Option A) : Word :=
  FrameWordScansSpec.reply (x.map e)

private theorem firstTime {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (paired ea eb) ea Prod.fst :=
  FrameEncoding.ScopeMask.pairFirst ea eb

private theorem secondTypedTime {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (paired ea eb) eb Prod.snd :=
  FrameEncoding.ScopeMask.pairSecond ea eb

private theorem pairTime {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → B} {g : A → D} (hf : polyTime ea eb f) (hg : polyTime ea ed g) :
    polyTime ea (paired eb ed) (fun x => (f x, g x)) :=
  reencode id (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private theorem identityTime {A : Type} (ea : A → Word) : polyTime ea ea (id : A → A) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (polyTime_comp duplicateTime secondTime)

private theorem constantTime {A B : Type} (ea : A → Word) (eb : B → Word) (b : B) :
    polyTime ea eb (fun _ : A => b) :=
  reencode ea (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.ControlSummary.boundedLookup 0 (fun _ => eb b) (eb b)
      (fun _ _ => rfl) (fun _ => by by_cases h : eb b = []; exact Or.inr h; exact Or.inl h))

private theorem bindTime {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → Option B} {g : B → Option D}
    (hf : polyTime ea (tagged eb) f) (hg : polyTime eb (tagged ed) g) :
    polyTime ea (tagged ed) (fun x => (f x).bind g) := by
  have h : polyTime (tagged eb) (tagged ed) (fun p : Option B => p.bind g) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (runOptional hg)
  exact polyTime_comp hf h

private theorem mapTime {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → Option B} {g : B → D}
    (hf : polyTime ea (tagged eb) f) (hg : polyTime eb ed g) :
    polyTime ea (tagged ed) (fun x => (f x).map g) := by
  have ht : polyTime (tagged eb) (tagged ed) (Option.map g) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (mapOptionalTime hg)
  exact polyTime_comp hf ht

private theorem keepTime {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → B} {g : A → Option D}
    (hf : polyTime ea eb f) (hg : polyTime ea (tagged ed) g) :
    polyTime ea (tagged (paired eb ed)) (fun x => (g x).map fun y => (f x, y)) := by
  have hpair : polyTime ea (fun p : Word × Option D => separatePair (p.1,
      FrameEncodingSpec.frameReply (p.2.map ed))) (fun x => (eb (f x),g x)) :=
    reencode id (fun _ => rfl) (fun x => by simp only [id_eq]; cases g x <;> rfl) (fanout hf hg)
  have h := polyTime_comp hpair (promoteEncodedTime ed)
  refine reencode id (fun _ => rfl) ?_ h
  intro x
  change tagged (paired eb ed) ((g x).map fun y => (f x,y)) =
    optionalPair ((g x).map fun y => (eb (f x), ed y))
  cases g x <;> rfl

private theorem inputPair_time :
    polyTime (id : Word → Word) (tagged (paired id id)) unpairWords :=
  reencode id (fun _ => rfl) (fun w => by simp only [id_eq]; cases unpairWords w <;> rfl)
    TopicsUA.CSP.unpairWords_polyTime

private theorem stripTime {A : Type} {ea : A → Word} {f : A → Word}
    (hf : polyTime ea id f) :
    polyTime (tagged ea) id (fun o : Option A => (o.map f).getD []) :=
  reencode id (fun o => by cases o <;> rfl) (fun o => by cases o <;> rfl) (runOptional hf)

private theorem unaryFieldTime :
    polyTime (id : Word → Word) (tagged (paired unary id)) readUnary := by
  refine reencode id (fun _ => rfl) ?_ AffineHeaderScans.readUnaryField_time
  intro w
  cases h : readUnary w <;> simp [AffineHeaderScans.readUnaryField, AffineHeaderScansSpec.readUnaryField, h, tagged, paired, TimeModelSpec.optionalPair, FrameWordScansSpec.reply]

private theorem asWordTime {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (hf : polyTime ea eb f) : polyTime ea (id : Word → Word) (fun x => eb (f x)) :=
  reencode id (fun _ => rfl) (fun _ => rfl) hf

private theorem gateTime {A : Type} {ea : A → Word} {f : A → Word} {p : A → Bool}
    (hf : polyTime ea id f)
    (hp : polyTime ea id (fun a => if p a then [true] else [])) :
    polyTime ea id (fun a => if p a then f a else []) := by
  apply reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hf hp) selectPayloadTime)
  intro a
  cases h : p a <;> simp [Function.comp_def, selectPayload, h]

private theorem negatedTagTime {A : Type} {ea : A → Word} {p : A → Bool}
    (hp : polyTime ea id (fun a => if p a then [true] else [])) :
    polyTime ea id (fun a => if !p a then [true] else []) := by
  let f : Word → Word := fun w => if w.isEmpty then [true] else []
  have ht : polyTime id id f :=
    FrameEncoding.ControlSummary.boundedLookup 0 f []
      (by intro w h; cases w <;> simp_all [f]) (by intro w; simp [f])
  apply reencode id (fun _ => rfl) ?_ (polyTime_comp hp ht)
  intro a
  cases h : p a <;> simp [Function.comp_def, selectPayload, f, h]

private theorem chooseTime {A B : Type} {ea : A → Word} {eb : B → Word} {p : A → Bool}
    {f g : A → B}
    (hp : polyTime ea id (fun a => if p a then [true] else []))
    (hf : polyTime ea eb f) (hg : polyTime ea eb g) :
    polyTime ea eb (fun a => if p a then f a else g a) := by
  have h₁ := gateTime (asWordTime hf) hp
  have h₂ := gateTime (asWordTime hg) (negatedTagTime hp)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout h₁ h₂) concatTime)
  intro a
  cases h : p a <;> simp [Function.comp_def, h]

private theorem tagOptionTime {A : Type} {ea : A → Word} :
    polyTime (tagged ea) id (fun o : Option A => if o.isSome then [true] else []) := by
  refine reencode (tagged ea) (fun _ => rfl) ?_ successHeadTag_time
  intro a
  cases a <;> rfl

private def ordinalsPayload (xs : List Nat) : Word := xs.flatMap unary

private def splitOrdinals : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs => some (x, xs)

private theorem splitOrdinals_time :
    polyTime ordinalsPayload (tagged (paired unary ordinalsPayload)) splitOrdinals := by
  refine reencode ordinalsPayload (fun _ => rfl) ?_ unaryFieldTime
  intro xs
  cases xs with
  | nil => rfl
  | cons head tail =>
    rw [show ordinalsPayload (head :: tail) = unary head ++ ordinalsPayload tail from rfl, readUnary_encode]
    rfl

private theorem successorTime : polyTime unary unary Nat.succ := by
  refine reencode unary (fun _ => rfl) ?_ (FrameEncoding.TableReplyParts.prependTime [true])
  intro n
  rfl

namespace OwnerRank

/- Search the retained ordinal list from left to right. Once the first match
is found the state stays fixed, so the loop can use the declared list length. -/

private abbrev State := (Nat × Nat) × List Nat
private def encoding : State → Word := paired (paired unary unary) ordinalsPayload

private def step (s : State) : State :=
  match s.2 with
  | [] => s
  | x :: xs => if s.1.1 = x then s else ((s.1.1, s.1.2 + 1), xs)

private theorem step_time : polyTime encoding encoding step := by
  let e := paired unary unary
  let es := paired e (paired unary ordinalsPayload)
  have hsplit : polyTime encoding (tagged es)
      (fun s : State => (splitOrdinals s.2).map fun p => (s.1,p)) :=
    keepTime (firstTime e ordinalsPayload)
      (polyTime_comp (secondTypedTime e ordinalsPayload) splitOrdinals_time)
  have hkey := polyTime_comp (firstTime e (paired unary ordinalsPayload)) (firstTime unary unary)
  have hindex := polyTime_comp (firstTime e (paired unary ordinalsPayload)) (secondTypedTime unary unary)
  have hhead := polyTime_comp (secondTypedTime e (paired unary ordinalsPayload))
    (firstTime unary ordinalsPayload)
  have heq : polyTime es id (fun p : (Nat × Nat) × (Nat × List Nat) =>
      if decide (p.1.1 = p.2.1) then [true] else []) := by
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hkey hhead) equalWordsTag_time)
    intro p
    simp [Function.comp_def, unary, List.replicate_inj]
  have hneq := negatedTagTime heq
  let advanced (p : (Nat × Nat) × (Nat × List Nat)) : State :=
    ((p.1.1, p.1.2 + 1), p.2.2)
  have hadvance : polyTime es encoding advanced :=
    pairTime (pairTime hkey (polyTime_comp hindex successorTime))
      (polyTime_comp (secondTypedTime e (paired unary ordinalsPayload))
        (secondTypedTime unary ordinalsPayload))
  have hmove : polyTime encoding id
      (fun s : State => ((splitOrdinals s.2).map fun p =>
        if s.1.1 = p.1 then [] else encoding (advanced (s.1,p))).getD []) := by
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp hsplit
      (stripTime (gateTime (asWordTime hadvance) hneq)))
    intro s
    rcases s with ⟨⟨key, index⟩, _ | ⟨x,xs⟩⟩
    · rfl
    · by_cases h : key = x <;> simp [splitOrdinals, Function.comp_def, h]
  have htest : polyTime encoding id (fun s : State =>
      if ((splitOrdinals s.2).any fun p => decide (s.1.1 ≠ p.1)) then [true] else []) := by
    -- The decision is the same on the split fields, independently of the advanced state.
    refine reencode id (fun _ => rfl) ?_
      (polyTime_comp hsplit (stripTime hneq))
    rintro ⟨⟨key,index⟩, _ | ⟨x,xs⟩⟩
    · rfl
    · by_cases h : key = x <;> simp [splitOrdinals, Function.comp_def, h]
  have hstay := gateTime (asWordTime (identityTime encoding)) (negatedTagTime htest)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hstay hmove) concatTime)
  rintro ⟨⟨key,index⟩, _ | ⟨x,xs⟩⟩
  · simp [step, splitOrdinals, Function.comp_def]
  · by_cases h : key = x <;> simp [step, splitOrdinals, advanced, Function.comp_def, h]

private theorem encoding_step_bound (s : State) :
    (encoding (step s)).length ≤ (encoding s).length + 4 := by
  rcases s with ⟨⟨key,index⟩, _ | ⟨x,xs⟩⟩
  · simp [step]
  · by_cases h : key = x
    · simp [step, h]
    · simp [step, h, encoding, paired, ordinalsPayload, TopicsUA.CSP.separatePair_length, unary]
      omega

private theorem loop_time : polyTime (FrameEncoding.CountedWordLoop.encodeWith encoding)
    encoding (fun p : Nat × State => step^[p.1] p.2) := by
  apply FrameEncoding.CountedWordLoop.iterateEncodedTime step_time (C 5 * X)
  intro n s i hi
  have h : (encoding (step^[i] s)).length ≤ (encoding s).length + 4 * i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hb := encoding_step_bound (step^[i] s)
      omega
  simp [FrameEncoding.CountedWordLoop.encodeWith, unary]
  omega


private theorem init_time :
    polyTime (paired unary encodeRetained) (FrameEncoding.CountedWordLoop.encodeWith encoding)
      (fun p : Nat × List Nat => (p.2.length, (p.1, 0), p.2)) := by
  let input := paired unary encodeRetained
  have hsplit : polyTime input (tagged (paired unary (paired unary ordinalsPayload)))
      (fun p : Nat × List Nat => some (p.2.length,p.1,p.2)) := by
    have hlist : polyTime encodeRetained (tagged (paired unary ordinalsPayload))
        (fun xs : List Nat => some (xs.length,xs)) := by
      refine reencode encodeRetained (fun _ => rfl) ?_ unaryFieldTime
      intro xs
      change _ = tagged (paired unary id) (readUnary (unary xs.length ++ ordinalsPayload xs))
      rw [readUnary_encode]
      rfl
    have hswap := keepTime (firstTime unary encodeRetained)
      (polyTime_comp (secondTypedTime unary encodeRetained) hlist)
    have hreorder : polyTime (paired unary (paired unary ordinalsPayload))
        (paired unary (paired unary ordinalsPayload))
          (fun p : Nat × Nat × List Nat => (p.2.1,p.1,p.2.2)) := by
      let ht := secondTypedTime unary (paired unary ordinalsPayload)
      exact pairTime (polyTime_comp ht (firstTime unary ordinalsPayload))
        (pairTime (firstTime unary (paired unary ordinalsPayload))
          (polyTime_comp ht (secondTypedTime unary ordinalsPayload)))
    exact mapTime hswap hreorder
  let es := paired unary (paired unary ordinalsPayload)
  have hhead := firstTime unary (paired unary ordinalsPayload)
  have htail := secondTypedTime unary (paired unary ordinalsPayload)
  have hm : polyTime es encoding (fun p : Nat × Nat × List Nat => ((p.2.1,0),p.2.2)) :=
    pairTime (pairTime (polyTime_comp htail (firstTime unary ordinalsPayload))
      (constantTime es unary 0))
      (polyTime_comp htail (secondTypedTime unary ordinalsPayload))
  have ha : polyTime es id (fun p : Nat × Nat × List Nat =>
      unary p.1 ++ encoding ((p.2.1,0),p.2.2)) :=
    polyTime_comp (fanout hhead hm) concatTime
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp hsplit (stripTime ha))
  intro p
  rfl

private def finish (s : State) : Option Nat :=
  if s.2.isEmpty then none else some s.1.2

private theorem finish_time : polyTime encoding (tagged unary) finish := by
  let e := paired unary unary
  have hsplit := polyTime_comp (secondTypedTime e ordinalsPayload) splitOrdinals_time
  have htag := polyTime_comp hsplit (tagOptionTime (ea := paired unary ordinalsPayload))
  have hi := polyTime_comp (firstTime e ordinalsPayload) (secondTypedTime unary unary)
  have hs : polyTime unary (tagged unary) (some : Nat → Option Nat) :=
    reencode (eb := id) unary (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true])
  refine reencode id (fun _ => rfl) ?_
    (gateTime (asWordTime (polyTime_comp hi hs)) htag)
  rintro ⟨⟨key,i⟩, _ | ⟨x,xs⟩⟩ <;> rfl

def lookup (p : Nat × List Nat) : Option Nat :=
  if p.1 ∈ p.2 then some (p.2.idxOf p.1) else none

private theorem iterate_fixed_result (key index : Nat) (xs : List Nat) :
    finish (step^[xs.length] ((key,index),xs)) =
      if key ∈ xs then some (index + xs.idxOf key) else none := by
  induction xs generalizing index with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    by_cases h : key = x
    · subst x
      have he : step ((key,index),key :: xs) = ((key,index),key :: xs) := by simp [step]
      rw [he, Function.iterate_fixed he]
      simp [finish]
    · rw [show step ((key,index), x :: xs) = ((key,index+1),xs) by simp [step,h], ih]
      rw [List.idxOf_cons_ne _ (Ne.symm h)]
      simp [h, Nat.add_assoc, Nat.add_comm 1]

theorem lookup_time : polyTime (paired unary encodeRetained) (tagged unary) lookup := by
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (polyTime_comp init_time loop_time) finish_time)
  intro p
  change tagged unary (lookup p) =
    tagged unary (finish (step^[p.2.length] ((p.1,0),p.2)))
  rw [iterate_fixed_result]
  simp [lookup]

end OwnerRank


private theorem wordLength_time : polyTime (id : Word → Word) unary List.length := by
  have hpair : polyTime (id : Word → Word) id (fun w => pairWords w []) :=
    FrameEncoding.RetainedPair.frameReportTime
  refine reencode id (fun _ => rfl) ?_
    (polyTime_comp (polyTime_comp hpair unaryFieldTime)
      (stripTime (asWordTime (firstTime unary (id : Word → Word)))))
  intro w
  simp only [id_eq, Function.comp_apply]
  rw [show pairWords w [] = unary w.length ++ w by simp [TimeModelSpec.pairWords, unary, List.append_assoc]]
  change unary w.length = (((readUnary (unary w.length ++ w)).map
    fun p => unary p.1).getD [])
  rw [readUnary_encode]
  rfl

namespace OrdinalScan

/- The length of the unary payload is a budget for mapping the entire list.
Each step consumes one ordinal or stays fixed at the end of the list. -/

variable {A : Type} (ctx : A → Word)

private abbrev State (A : Type) := A × (Word × List Nat)

private def encoding : State A → Word := paired ctx (paired id ordinalsPayload)

private def step (report : A × Nat → Word) (s : State A) : State A :=
  match s.2.2 with
  | [] => s
  | x :: xs => (s.1,s.2.1 ++ report (s.1,x),xs)

private theorem step_time (report : A × Nat → Word) (ht : polyTime (paired ctx unary) id report) :
    polyTime (encoding ctx) (encoding ctx) (step report) := by
  let es := paired ctx (paired id ordinalsPayload)
  let er := paired ctx (paired id (paired unary ordinalsPayload))
  have h1 := firstTime ctx (paired id ordinalsPayload)
  have h2 := secondTypedTime ctx (paired id ordinalsPayload)
  have hw := polyTime_comp h2 (firstTime id ordinalsPayload)
  have hr := polyTime_comp (polyTime_comp h2 (secondTypedTime id ordinalsPayload))
    splitOrdinals_time
  have hsplit : polyTime es (tagged er) (fun s : State A =>
      (splitOrdinals s.2.2).map fun p => (s.1,s.2.1,p)) := by
    have h := keepTime (pairTime h1 hw) hr
    have hf := firstTime (paired ctx id) (paired unary ordinalsPayload)
    refine reencode id (fun _ => rfl) ?_ (mapTime h (pairTime
      (polyTime_comp hf (firstTime ctx id))
      (pairTime (polyTime_comp hf (secondTypedTime ctx id))
        (secondTypedTime (paired ctx id) (paired unary ordinalsPayload)))))
    intro s
    cases h : splitOrdinals s.2.2 <;> simp [h, er, Function.comp_def]
  have hc := firstTime ctx (paired id (paired unary ordinalsPayload))
  have hbody := secondTypedTime ctx (paired id (paired unary ordinalsPayload))
  have hwritten := polyTime_comp hbody (firstTime id (paired unary ordinalsPayload))
  have hitem := polyTime_comp hbody (secondTypedTime id (paired unary ordinalsPayload))
  have hk := polyTime_comp hitem (firstTime unary ordinalsPayload)
  have hremain := polyTime_comp hitem (secondTypedTime unary ordinalsPayload)
  have ha := polyTime_comp (pairTime hc hk) ht
  have hout : polyTime er es (fun p : A × Word × Nat × List Nat =>
      (p.1, p.2.1 ++ report (p.1,p.2.2.1), p.2.2.2)) :=
    pairTime hc (pairTime (polyTime_comp (fanout hwritten ha) concatTime) hremain)
  have hyes := polyTime_comp hsplit (stripTime (asWordTime hout))
  have htag : polyTime es id
      (fun s : State A => if (splitOrdinals s.2.2).isSome then [true] else []) := by
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp hsplit (tagOptionTime (ea := er)))
    intro s
    cases h : splitOrdinals s.2.2 <;> simp [h, Function.comp_def]
  have hno := gateTime (asWordTime (identityTime es)) (negatedTagTime htag)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hyes hno) concatTime)
  rintro ⟨a, acc, _ | ⟨x,xs⟩⟩ <;> simp [step, splitOrdinals, Function.comp_def, tagged, encoding, es]

private theorem iterate_eq (report : A × Nat → Word) (n : Nat) (s : State A) :
    (step report)^[n] s =
      (s.1, s.2.1 ++ ((s.2.2.take n).flatMap fun x => report (s.1,x)), s.2.2.drop n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rcases s with ⟨a, acc, _ | ⟨x,xs⟩⟩
    · rw [Function.iterate_succ_apply, show step report (a,acc,[]) = (a,acc,[]) from rfl, ih]
      simp
    · rw [Function.iterate_succ_apply, show step report (a,acc,x::xs) =
        (a,acc ++ report (a,x),xs) from rfl, ih]
      simp [List.append_assoc]

private theorem reportBound {report : A × Nat → Word} (c : Nat)
    (hb : ∀ a x, (report (a,x)).length ≤ c * ((ctx a).length + 1)) (a : A) (xs : List Nat) :
    (xs.flatMap fun x => report (a,x)).length ≤ xs.length * (c * ((ctx a).length + 1)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hb a x
    omega

private theorem ordinalsPayload_length_le (xs : List Nat) :
    xs.length ≤ (ordinalsPayload xs).length := by
  induction xs with
  | nil => simp [ordinalsPayload]
  | cons x xs ih =>
    change xs.length + 1 ≤ (unary x ++ ordinalsPayload xs).length
    simp [unary]
    omega

private theorem ordinalsPayload_drop_le (xs : List Nat) (n : Nat) :
    (ordinalsPayload (xs.drop n)).length ≤ (ordinalsPayload xs).length := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      exact (ih xs).trans (by simp [ordinalsPayload])

theorem map_time {report : A × Nat → Word}
    (ht : polyTime (paired ctx unary) id report) (c : Nat)
    (hb : ∀ a x, (report (a,x)).length ≤ c * ((ctx a).length + 1)) :
    polyTime (paired ctx ordinalsPayload) id
      (fun p : A × List Nat => p.2.flatMap fun x => report (p.1,x)) := by
  let es := paired ctx ordinalsPayload
  have h₁ := firstTime ctx ordinalsPayload
  have h₂ := secondTypedTime ctx ordinalsPayload
  have hlen : polyTime ordinalsPayload unary (fun xs => (ordinalsPayload xs).length) :=
    reencode ordinalsPayload (fun _ => rfl) (fun _ => rfl) wordLength_time
  have hcount := polyTime_comp h₂ hlen
  have hstate : polyTime es (encoding ctx) (fun p : A × List Nat => (p.1,[],p.2)) :=
    pairTime h₁ (pairTime (constantTime es id ([] : Word)) h₂)
  have hinit : polyTime es (FrameEncoding.CountedWordLoop.encodeWith (encoding ctx))
      (fun p : A × List Nat => ((ordinalsPayload p.2).length, p.1,[],p.2)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) (polyTime_comp (fanout hcount hstate) concatTime)
  let P : Polynomial Nat := X + C (2*c) * X * (X + 1)
  have hloop : polyTime (FrameEncoding.CountedWordLoop.encodeWith (encoding ctx))
      (encoding ctx) (fun p : Nat × State A => (step report)^[p.1] p.2) := by
    apply FrameEncoding.CountedWordLoop.iterateEncodedTime (step_time ctx report ht) P
    rintro n ⟨a, acc, xs⟩ i hi
    let N := (FrameEncoding.CountedWordLoop.encodeWith (encoding ctx) (n,a,acc,xs)).length
    have hn : n + 1 + (encoding ctx (a,acc,xs)).length = N := by
      simp [N, FrameEncoding.CountedWordLoop.encodeWith, unary, Nat.add_assoc, Nat.add_comm]
    have hc : (ctx a).length ≤ N := by
      simp [encoding, paired, TopicsUA.CSP.separatePair_length] at hn
      omega
    rw [iterate_eq]
    change _ ≤ P.eval N
    have h := reportBound ctx c hb a (xs.take i)
    have hdrop := ordinalsPayload_drop_le xs i
    have hlist : (xs.take i).length ≤ N := (by simp : (xs.take i).length ≤ i).trans (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega : (ctx a).length + 1 ≤ N + 1)) hlist
    have hprod : (xs.take i).length * (c * ((ctx a).length + 1)) ≤ c * N * (N + 1) := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    have hs : P.eval N = N + 2 * (c * N * (N + 1)) := by
      simp [P, Nat.mul_assoc]
    rw [hs]
    simp only [encoding, paired, TopicsUA.CSP.separatePair_length, List.length_append,
      Prod.fst, Prod.snd, id_eq] at hn ⊢
    exact (by omega)

  have hlast := polyTime_comp (secondTypedTime ctx (paired id ordinalsPayload))
    (firstTime id ordinalsPayload)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (polyTime_comp hinit hloop) hlast)
  intro p
  change _ = ((step report)^[(ordinalsPayload p.2).length] (p.1,[],p.2)).2.1
  simp [iterate_eq, List.take_of_length_le (ordinalsPayload_length_le p.2)]

end OrdinalScan


open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)

private def membershipBits (p : List Nat × List Nat) : Word :=
  p.2.map fun o => p.1.contains o

private def ownerOrdinals (p : List Nat × List Nat) : Word :=
  p.2.flatMap fun o => (OwnerRank.lookup (o,p.1)).map unary |>.getD []

private theorem ownerRank_report_time :
    polyTime (paired encodeRetained unary) (tagged unary)
      (fun p : List Nat × Nat => OwnerRank.lookup (p.2,p.1)) :=
  reencode id (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp (pairTime (secondTypedTime encodeRetained unary)
      (firstTime encodeRetained unary)) OwnerRank.lookup_time)

private theorem membershipBits_time :
    polyTime (paired encodeRetained ordinalsPayload) id membershipBits := by
  let f (p : List Nat × Nat) : Word := [p.1.contains p.2]
  have h : polyTime (paired encodeRetained unary) id f := by
    have hc := polyTime_comp ownerRank_report_time (tagOptionTime (ea := unary))
    refine reencode id (fun _ => rfl) ?_ (chooseTime hc
      (constantTime (paired encodeRetained unary) id ([true] : Word))
      (constantTime (paired encodeRetained unary) id ([false] : Word)))
    intro p
    by_cases hm : p.2 ∈ p.1 <;> simp [OwnerRank.lookup, f, hm]
  refine reencode id (fun _ => rfl) ?_
    (OrdinalScan.map_time encodeRetained h 1 (by intro a x; simp [f]))
  intro p
  exact List.map_eq_flatMap

private theorem ownerOrdinals_time :
    polyTime (paired encodeRetained ordinalsPayload) id ownerOrdinals := by
  have h := polyTime_comp ownerRank_report_time (stripTime (asWordTime (identityTime unary)))
  apply OrdinalScan.map_time encodeRetained h 1
  intro a x
  have ha : a.length ≤ (encodeRetained a).length := by
    simp [encodeRetained, ScopedFieldWordsSpec.encodeList, unary]
  simp only [Function.comp_apply, id_eq]
  by_cases hm : x ∈ a
  · simp only [OwnerRank.lookup, hm, ↓reduceIte, Option.map_some, Option.getD_some,
      unary, List.length_append, List.length_replicate, List.length_singleton, Nat.one_mul]
    linarith [List.idxOf_le_length (l := a) (a := x)]
  · simp [OwnerRank.lookup, hm]

private theorem ownerBlocks_flat_exact (space : SpaceHeader) (owners : List Nat)
    (h : owners.length = (space.map Prod.snd).sum) :
    (ownerBlocks space owners).flatten = owners := by
  induction space generalizing owners with
  | nil =>
    have hz : owners.length = 0 := by simpa using h
    simpa [ownerBlocks] using (List.length_eq_zero_iff.mp hz).symm
  | cons pn rest ih =>
    obtain ⟨p, n⟩ := pn
    have hd : (owners.drop n).length = (rest.map Prod.snd).sum := by
      simp [List.length_drop] at *
      omega
    simp [ownerBlocks, ih _ hd, List.take_append_drop]

private theorem membershipBits_blocks (q : QuotientRecord) (ordinals : List Nat)
    (h : q.owners.length = (q.space.map Prod.snd).sum) :
    (retainedPositions q.space q.owners ordinals).flatten = membershipBits (ordinals,q.owners) := by
  unfold retainedPositions membershipBits
  rw [← List.map_flatten, ownerBlocks_flat_exact _ _ h]

private theorem retainedPositions_counts (q : QuotientRecord) (ordinals : List Nat)
    (h : q.owners.length = (q.space.map Prod.snd).sum) :
    List.Forall₂ (fun (bits : Word) (pn : Nat × Nat) => bits.length = pn.2)
      (retainedPositions q.space q.owners ordinals) q.space := by
  suffices hgen : ∀ (header : SpaceHeader) (owners : List Nat),
      owners.length = (header.map Prod.snd).sum →
      List.Forall₂ (fun (bits : Word) (pn : Nat × Nat) => bits.length = pn.2)
        (retainedPositions header owners ordinals) header from hgen q.space q.owners h
  intro header owners hlen
  induction header generalizing owners with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    have hn : n ≤ owners.length := by simp at hlen; omega
    have hd : (owners.drop n).length = (xs.map Prod.snd).sum := by
      simp [List.length_drop] at *
      omega
    apply List.Forall₂.cons
    · simp [Nat.min_eq_left hn]
    · exact ih _ hd

private def partsWire (q : QuotientRecord) : Word := paired
  (fun q : QuotientRecord => writeSpaceHeader q.space) (paired
    (fun q : QuotientRecord => q.ownerWord) (fun q : QuotientRecord => q.valuesWord)) (q,q,q)

private theorem ownersFromParts_time :
    polyTime partsWire ordinalsPayload (fun q : QuotientRecord => q.owners) := by
  let e := paired id id
  have h₁ := secondTypedTime (id : Word → Word) e
  have h₂ := firstTime (id : Word → Word) (id : Word → Word)
  have hr : polyTime id id (fun w : Word => (readUnary w).map Prod.snd |>.getD []) :=
    polyTime_comp unaryFieldTime (stripTime (secondTypedTime unary (id : Word → Word)))
  refine reencode (fun q => (writeSpaceHeader q.space, q.ownerWord,q.valuesWord))
    (fun _ => rfl) ?_ (polyTime_comp (polyTime_comp h₁ h₂) hr)
  intro q
  change ordinalsPayload q.owners = ((readUnary q.ownerWord).map Prod.snd).getD []
  rw [AffineQuotientScansSpec.QuotientRecord.ownerWord, readUnary_encode]
  rfl

private theorem maskFromParts_time :
    polyTime (paired partsWire encodeRetained) id
      (fun p : QuotientRecord × List Nat => membershipBits (p.2,p.1.owners)) := by
  have hp := pairTime (secondTypedTime partsWire encodeRetained)
    (polyTime_comp (firstTime partsWire encodeRetained) ownersFromParts_time)
  exact polyTime_comp hp membershipBits_time

namespace RetainedParser

open FrameEncoding
open AffineArrayScansSpec (readResidue readResidueWord)
open private readUnary_exact readUnary_encode readList_exact readList_length
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def previousWord (o : Option Nat) : Word :=
  (o.map fun x => unary (x + 1)).getD []

private abbrev State := Option (Nat × Option Nat × Word)

private def fieldsWord := paired unary (paired previousWord (id : Word → Word))

private def stateWord : State → Word := tagged fieldsWord

private def next (p : Nat × Option Nat × Word) : State := do
  let (x, tail) ← readResidue p.1 p.2.2
  if (p.2.1.map (· + 1)).getD 0 ≤ x then
    some (p.1, some x, tail)
  else none

private def step (s : State) : State := s.bind next

private theorem readResidueTyped_time :
    polyTime (paired unary id) (tagged (paired unary id))
      (fun p : Nat × Word => readResidue p.1 p.2) := by
  refine reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_
    AffineArrayScans.readResidue_time
  intro p
  change tagged (paired unary id) (readResidue p.1 p.2) = optionalPair (readResidueWord p)
  unfold readResidueWord
  cases readResidue p.1 p.2 <;> rfl

private theorem next_time : polyTime fieldsWord stateWord next := by
  let middle := paired (paired unary previousWord) (paired unary (id : Word → Word))
  let inputLeft := firstTime unary (paired previousWord (id : Word → Word))
  let inputRight := secondTypedTime unary (paired previousWord (id : Word → Word))
  let last := polyTime_comp inputRight (firstTime previousWord (id : Word → Word))
  let tail := polyTime_comp inputRight (secondTypedTime previousWord (id : Word → Word))
  have hread : polyTime fieldsWord (tagged middle)
      (fun p : Nat × Option Nat × Word =>
        (readResidue p.1 p.2.2).map fun r => ((p.1,p.2.1),r)) :=
    keepTime (pairTime inputLeft last)
      (polyTime_comp (pairTime inputLeft tail) readResidueTyped_time)
  let left := firstTime (paired unary previousWord) (paired unary (id : Word → Word))
  let right := secondTypedTime (paired unary previousWord) (paired unary (id : Word → Word))
  let upper := polyTime_comp left (firstTime unary previousWord)
  let prev := polyTime_comp left (secondTypedTime unary previousWord)
  let curr := polyTime_comp right (firstTime unary (id : Word → Word))
  let rest := polyTime_comp right (secondTypedTime unary (id : Word → Word))
  have hsucc : polyTime unary unary (fun x : Nat => x + 1) :=
    reencode unary (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true])
  have hcat : polyTime (paired previousWord id) id
      (fun p : Option Nat × Word => previousWord p.1 ++ p.2) :=
    reencode (fun p : Option Nat × Word => (previousWord p.1,p.2))
      (fun _ => rfl) (fun _ => rfl) concatTime
  have hprev : polyTime previousWord id (fun p : Option Nat => previousWord p ++ [false]) :=
    polyTime_comp (pairTime (identityTime previousWord)
      (constantTime previousWord id [false])) hcat
  have hcheck : polyTime middle (tagged (paired unary id))
      (fun p : (Nat × Option Nat) × (Nat × Word) =>
        readResidue (p.2.1 + 1) (previousWord p.1.2 ++ [false])) :=
    polyTime_comp (pairTime (polyTime_comp curr hsucc) (polyTime_comp prev hprev))
      readResidueTyped_time
  have hsave : polyTime middle fieldsWord
      (fun p : (Nat × Option Nat) × (Nat × Word) => (p.1.1, some p.2.1, p.2.2)) := by
    have hp : polyTime middle previousWord
        (fun p : (Nat × Option Nat) × (Nat × Word) => some p.2.1) :=
      reencode id (fun _ => rfl) (fun _ => rfl) (polyTime_comp curr hsucc)
    exact pairTime upper (pairTime hp rest)
  have hstage : polyTime middle stateWord
      (fun p : (Nat × Option Nat) × (Nat × Word) =>
        (readResidue (p.2.1 + 1) (previousWord p.1.2 ++ [false])).map
          (fun _ => (p.1.1, some p.2.1, p.2.2))) := by
    have h := keepTime hsave hcheck
    have h' := mapTime (identityTime (tagged (paired fieldsWord (paired unary id))))
      (firstTime fieldsWord (paired unary id))
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp h h')
    intro p
    cases hres : readResidue (p.2.1 + 1) (previousWord p.1.2 ++ [false]) <;>
      simp [hres, stateWord, tagged]
  refine reencode id (fun _ => rfl) ?_ (bindTime hread hstage)
  rintro ⟨bound, prev, w⟩
  cases hu : readResidue bound w with
  | none => simp [next, hu, stateWord]
  | some pr =>
    obtain ⟨x, t⟩ := pr
    simp only [next, hu, Option.bind_eq_bind, Option.bind_some, Option.map_some, stateWord, id_eq]
    cases prev with
    | none => simp [previousWord, readResidue, TimeModelSpec.readUnary]
    | some old => simp [previousWord, readResidue, readUnary_encode]

private theorem step_time : polyTime stateWord stateWord step :=
  reencode id (fun _ => rfl) (fun _ => rfl)
    (bindTime (identityTime stateWord) next_time)

private def sizeMeasure : State → Nat
  | none => 0
  | some (bound, prev, w) => (unary bound).length + (previousWord prev).length + w.length

private theorem measure_step (s : State) : sizeMeasure (step s) ≤ sizeMeasure s + 1 := by
  rcases s with _ | ⟨bound, prev, w⟩
  · simp [step, sizeMeasure]
  cases hr : readResidue bound w with
  | none => simp [step, next, hr, sizeMeasure]
  | some r =>
    obtain ⟨x,t⟩ := r
    have hw := (AffineArrayScans.readResidue_exact.mp hr).2
    have hlen : w.length = x + 1 + t.length := by simp [hw, unary]; omega
    by_cases hx : (prev.map (· + 1)).getD 0 ≤ x
    · simp [step, next, hr, hx, sizeMeasure, previousWord, unary]
      omega
    · simp [step, next, hr, hx, sizeMeasure]

private theorem measure_iter (s : State) (i : Nat) :
    sizeMeasure (step^[i] s) ≤ sizeMeasure s + i := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (step s)
    have hs := measure_step s
    omega

private theorem size_state (s : State) :
    sizeMeasure s ≤ (stateWord s).length ∧ (stateWord s).length ≤ 2 * sizeMeasure s + 3 := by
  rcases s with _ | ⟨bound, prev, w⟩
  · simp [stateWord, tagged, FrameWordScansSpec.reply, sizeMeasure]
  have hlen : (stateWord (some (bound, prev, w))).length =
      2 * (unary bound).length + 2 * (previousWord prev).length + w.length + 3 := by
    change (true :: separatePair (unary bound, separatePair (previousWord prev, w))).length = _
    simp only [List.length_cons, TopicsUA.CSP.separatePair_length]
    omega
  simp only [sizeMeasure, hlen]
  omega

private theorem iter_time :
    polyTime (CountedWordLoop.encodeWith stateWord) stateWord
      (fun p : Nat × State => step^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime step_time (C 2 * X + C 3)
  intro n s i hi
  have hs := size_state s
  have ht := (size_state (step^[i] s)).2
  have hm := measure_iter s i
  simp only [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
    CountedWordLoop.encodeWith, List.length_append, unary, List.length_replicate, List.length_singleton]
  omega

private def begin (p : Nat × Word) : Nat × State :=
  match readUnary p.2 with
  | none => (0, none)
  | some (count, t) => (count, some (p.1, none, t))

private theorem begin_time :
    polyTime (paired unary id) (CountedWordLoop.encodeWith stateWord) begin := by
  have hinput : polyTime (paired unary id) optionalPair
      (fun p : Nat × Word => some (unary p.1, p.2)) := by
    exact reencode (paired unary id) (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp hinput TableScan.prepareTime)
  rintro ⟨n, w⟩
  cases h : readUnary w with
  | none => simp [h, begin, CountedWordLoop.encode, CountedWordLoop.encodeWith, stateWord,
      tagged, FrameWordScansSpec.reply, TableScan.prepare]
  | some r =>
    obtain ⟨c,t⟩ := r
    simp [h, begin, CountedWordLoop.encode, CountedWordLoop.encodeWith, stateWord,
      tagged, FrameWordScansSpec.reply, TableScan.prepare]
    rfl

private def completeTag : State → Word
  | some (_, _, []) => [true]
  | _ => []

private theorem completeTag_time : polyTime stateWord id completeTag := by
  have ht : polyTime (tagged (paired previousWord id)) id
      (fun p : Option (Option Nat × Word) =>
        match p with | some (_,[]) => [true] | _ => []) := by
    refine reencode (fun p : Option (Option Nat × Word) => p.map fun r => (previousWord r.1,r.2))
      (fun p => by cases p <;> rfl) ?_ completePairTag_time
    rintro (_ | ⟨last,tail⟩)
    · rfl
    cases tail <;> rfl
  have hs := mapTime (identityTime stateWord) (secondTypedTime unary (paired previousWord id))
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp hs ht)
  rintro (_ | ⟨n,last,tail⟩)
  · rfl
  cases tail <;> rfl

private theorem next_cons (bound : Nat) (prev : Option Nat)
    (w : Word) :
    next (bound, prev, w) =
      (readUnary w).bind fun (x, t) =>
        if x < bound ∧ (prev.map (· + 1)).getD 0 ≤ x then some (bound, some x, t) else none := by
  unfold next readResidue
  cases h : readUnary w with
  | none => rfl
  | some r =>
    obtain ⟨x,t⟩ := r
    by_cases hb : x < bound <;> simp [hb]

private theorem listChecks_cons (bound lower a : Nat) (xs : List Nat) :
    ((a :: xs).Pairwise (· < ·) ∧ (∀ x ∈ a :: xs, x < bound) ∧
      ∀ x ∈ a :: xs, lower ≤ x) ↔
    (a < bound ∧ lower ≤ a) ∧
      (xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x < bound) ∧
        ∀ x ∈ xs, a + 1 ≤ x) := by
  simp only [List.pairwise_cons, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨horder, hp⟩, ⟨hab, hb⟩, hla, _⟩
    exact ⟨⟨hab,hla⟩, hp, hb, fun y hy => horder y hy⟩
  · rintro ⟨⟨hab,hla⟩, hp, hb, horder⟩
    exact ⟨⟨(fun y hy => horder y hy), hp⟩, ⟨hab,hb⟩,hla,
      fun y hy => hla.trans (Nat.le_of_lt (horder y hy))⟩

private theorem iter_none (c : Nat) : step^[c] (none : State) = none := by
  induction c with
  | zero => rfl
  | succ k hk => simpa [Function.iterate_succ_apply, step] using hk

private theorem iter_agrees (count bound : Nat) (prev : Option Nat) (w : Word) :
    step^[count] (some (bound, prev, w)) =
      (readList readUnary count w).bind fun (xs,t) =>
        if xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x < bound) ∧
            (∀ x ∈ xs, (prev.map (· + 1)).getD 0 ≤ x) then
          some (bound, xs.getLast?.or prev, t)
        else none := by
  induction count generalizing prev w with
  | zero => simp [readList]
  | succ c ih =>
    rw [Function.iterate_succ_apply]
    change step^[c] (next (bound, prev, w)) = _
    rw [next_cons]
    cases h : readUnary w with
    | none =>
      simp [h, readList, iter_none]
    | some r =>
      obtain ⟨x,t⟩ := r
      simp only [readList, h, Option.bind_some, Option.bind_eq_bind]
      by_cases hx : x < bound ∧ (prev.map (· + 1)).getD 0 ≤ x
      · rw [ite_eq_left hx, ih]
        cases hr : readList readUnary c t with
        | none => rfl
        | some r =>
          obtain ⟨xs, ending⟩ := r
          simp only [Option.bind_some, pure, listChecks_cons, hx, true_and, Option.map_some, Option.getD_some]
          split
          · cases xs <;> rfl
          · rfl
      · rw [ite_eq_right hx]
        rw [iter_none]
        cases hr : readList readUnary c t with
        | none => rfl
        | some r =>
          obtain ⟨xs,ending⟩ := r
          simp only [Option.bind_some, pure, listChecks_cons, hx, false_and, ite_false]

theorem readRetained_time :
    polyTime (fun p : Nat × Word => separatePair (unary p.1,p.2))
      (fun o => FrameWordScansSpec.reply (o.map encodeRetained))
      (fun p => readRetained p.1 p.2) := by
  have hp : polyTime (paired unary id) id (fun p : Nat × Word => true :: p.2) :=
    polyTime_comp (secondTypedTime unary id) (FrameEncoding.TableReplyParts.prependTime [true])
  have hscan := polyTime_comp begin_time (polyTime_comp iter_time completeTag_time)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hp hscan) selectPayloadTime)
  rintro ⟨n,w⟩
  unfold readRetained
  cases hu : readUnary w with
  | none => simp [hu, selectPayload, begin, completeTag, FrameWordScansSpec.reply, Function.comp_def]
  | some r =>
    obtain ⟨count, t⟩ := r
    simp only [id_eq, hu, Function.comp_apply, begin, Option.bind_some, Option.bind_eq_bind]
    rw [iter_agrees]
    cases hr : readList readUnary count t with
    | none => simp [completeTag, FrameWordScansSpec.reply, selectPayload]
    | some r =>
      obtain ⟨xs,rest⟩ := r
      have hl : xs.length = count := readList_length readUnary hr
      have hf : t = xs.flatMap unary ++ rest := by
        apply (readList_exact (fun {_ _ _} => readUnary_exact) xs t rest).mp
        simpa only [hl] using hr
      cases rest with
      | nil =>
        have hw : w = encodeRetained xs := by
          rw [readUnary_exact.mp hu, hf, List.append_nil, ← hl]
          rfl
        simp only [Option.bind_some, Option.map_none, completeTag,
          Option.getD_none, Nat.zero_le, implies_true, and_true]
        by_cases hv : xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < n
        · simp only [ite_eq_left hv]
          simp [selectPayload, FrameWordScansSpec.reply, hw]
        · simp only [ite_eq_right hv]
          rfl
      | cons b rest =>
        by_cases hv : xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < n <;>
          simp [hv, completeTag, selectPayload, FrameWordScansSpec.reply]

end RetainedParser


abbrev View (m : Nat) := {q : QuotientRecord // q.Valid m}

/-- A validated quotient and retained ordinals that index its owner list. -/
abbrev Selection (m : Nat) :=
  {p : View m × List Nat // ∀ i ∈ p.2, i < p.1.val.values.length}

def viewWord (m : Nat) (q : View m) : Word :=
  separatePair (q.val.parts.1, separatePair q.val.parts.2)

def selectionWord (m : Nat) (p : Selection m) : Word :=
  paired (viewWord m) encodeRetained p.val

def chartInputWord (m : Nat) : View m × List Nat × Word → Word :=
  paired (viewWord m) (paired encodeRetained id)

def restrictChartPayload (m : Nat) (p : View m × List Nat × Word) : Word :=
  (do
    let (parameter, matrix) ← readChartWord m p.1.val.space p.2.2
    let keep := retainedPositions p.1.val.space p.1.val.owners p.2.1
    pure (pairWords (AffineHeaderScansSpec.writeSpaceHeader parameter)
      (AffineArrayScansSpec.writeDenseBlocks (keptBlocks keep matrix)))).getD []

section Outer
open AffineQuotientScansSpec (ReadQuotientWordExact ReadQuotientPartsTime
  readQuotientWord readQuotientParts partsReply)

private def checkedView (m : Nat) (hExact : ReadQuotientWordExact) (input : Word) :
    Option (View m) :=
  match h : readQuotientWord m input with
  | none => none
  | some q => some ⟨q, ((hExact m input q).mp h).1⟩

@[simp] private theorem checkedView_none (m : Nat) (hExact : ReadQuotientWordExact)
    (input : Word) (h : readQuotientWord m input = none) :
    checkedView m hExact input = none := by
  unfold checkedView
  split <;> simp_all

@[simp] private theorem checkedView_some (m : Nat) (hExact : ReadQuotientWordExact)
    (input : Word) (q : QuotientRecord) (h : readQuotientWord m input = some q) :
    checkedView m hExact input = some ⟨q, ((hExact m input q).mp h).1⟩ := by
  unfold checkedView
  split <;> simp_all
  rename_i x hx
  exact Option.some.inj (hx.symm.trans h)

private theorem checkedView_time (m : Nat) (hExact : ReadQuotientWordExact)
    (hParts : ReadQuotientPartsTime) :
    polyTime id (tagged (viewWord m)) (checkedView m hExact) := by
  refine reencode id (fun _ => rfl) ?_ (hParts m)
  intro input
  cases h : readQuotientWord m input <;> simp [readQuotientParts, h, tagged, viewWord,
    partsReply, TimeModelSpec.optionalPair, FrameWordScansSpec.reply]

theorem spaceField_time (m : Nat) :
    polyTime (viewWord m) AffineHeaderScansSpec.writeSpaceHeader (fun q : View m => q.val.space) :=
  reencode (fun q : View m => (q.val.parts.1,q.val.parts.2))
    (fun _ => rfl) (fun _ => rfl) (firstTime id (paired id id))

theorem ownerField_time (m : Nat) :
    polyTime (viewWord m) id (fun q : View m => q.val.ownerWord) := by
  have h : polyTime (paired id (paired id id)) id (fun p : Word × Word × Word => p.2.1) :=
    polyTime_comp (secondTypedTime id (paired id id)) (firstTime id id)
  exact reencode (fun q : View m => (q.val.parts.1,q.val.parts.2))
    (fun _ => rfl) (fun _ => rfl) h

theorem valuesField_time (m : Nat) :
    polyTime (viewWord m) id (fun q : View m => q.val.valuesWord) := by
  have h : polyTime (paired id (paired id id)) id (fun p : Word × Word × Word => p.2.2) :=
    polyTime_comp (secondTypedTime id (paired id id)) (secondTypedTime id id)
  exact reencode (fun q : View m => (q.val.parts.1,q.val.parts.2))
    (fun _ => rfl) (fun _ => rfl) h

theorem ownerCount_time (m : Nat) :
    polyTime (viewWord m) unary (fun q : View m => q.val.values.length) := by
  refine reencode id (fun _ => rfl) ?_
    (polyTime_comp (ownerField_time m) FrameEncoding.DomainHeader.unaryPrefixTime)
  intro q
  simp [AffineQuotientScansSpec.QuotientRecord.ownerWord,
    FrameEncoding.DomainHeader.unaryPrefix, readUnary_encode, Function.comp_def]

private theorem keepRightTime {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → Option D} (hf : polyTime ea (tagged ed) f) :
    polyTime (paired ea eb) (tagged (paired ed eb))
      (fun p : A × B => (f p.1).map fun x => (x,p.2)) := by
  have hkeep := keepTime (secondTypedTime ea eb)
    (polyTime_comp (firstTime ea eb) hf)
  have hswap : polyTime (paired eb ed) (paired ed eb) (fun p : B × D => (p.2,p.1)) :=
    reencode (fun p : B × D => (eb p.1,ed p.2)) (fun _ => rfl) (fun _ => rfl) swapTime
  simpa only [Function.comp_def, Option.map_map] using mapTime hkeep hswap

private def withOrdinals (m : Nat) (p : View m × Word) : Option (View m × List Nat) :=
  (readRetained p.1.val.values.length p.2).map fun xs => (p.1,xs)

private theorem withOrdinals_time (m : Nat) :
    polyTime (paired (viewWord m) id) (tagged (paired (viewWord m) encodeRetained))
      (withOrdinals m) := by
  have hargs := pairTime (polyTime_comp (firstTime (viewWord m) id) (ownerCount_time m))
    (secondTypedTime (viewWord m) id)
  have hp : polyTime (paired unary id) (tagged encodeRetained)
      (fun p : Nat × Word => readRetained p.1 p.2) := RetainedParser.readRetained_time
  exact keepTime (firstTime (viewWord m) id) (polyTime_comp hargs hp)

private theorem readRetained_bound {n : Nat} {input : Word} {xs : List Nat}
    (h : readRetained n input = some xs) : ∀ i ∈ xs, i < n := by
  unfold readRetained at h
  obtain ⟨⟨count,tail⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨as,suffix⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases suffix with
  | cons => simp at h
  | nil =>
    change (if as.Pairwise (· < ·) ∧ ∀ i ∈ as, i < n then some as else none) = some xs at h
    split at h
    · next hv => cases Option.some.inj h; exact hv.2
    · simp at h

private def checkedSelection (m : Nat) (p : View m × Word) : Option (Selection m) :=
  match h : readRetained p.1.val.values.length p.2 with
  | none => none
  | some xs => some ⟨(p.1,xs), readRetained_bound h⟩

@[simp] private theorem checkedSelection_none (m : Nat) (p : View m × Word)
    (h : readRetained p.1.val.values.length p.2 = none) :
    checkedSelection m p = none := by
  unfold checkedSelection
  split <;> simp_all

@[simp] private theorem checkedSelection_some (m : Nat) (p : View m × Word) (xs : List Nat)
    (h : readRetained p.1.val.values.length p.2 = some xs) :
    checkedSelection m p = some ⟨(p.1,xs), readRetained_bound h⟩ := by
  unfold checkedSelection
  split <;> simp_all
  rename_i x hx
  exact Option.some.inj (hx.symm.trans h)

private theorem checkedSelection_time (m : Nat) :
    polyTime (paired (viewWord m) id) (tagged (selectionWord m)) (checkedSelection m) := by
  refine reencode id (fun _ => rfl) ?_ (withOrdinals_time m)
  intro p
  cases h : readRetained p.1.val.values.length p.2 <;>
    simp [withOrdinals, h, tagged, FrameWordScansSpec.reply, selectionWord]

theorem restrictQuotient_of_selection_time (m : Nat) (hExact : ReadQuotientWordExact)
    (hParts : ReadQuotientPartsTime)
    (hOut : polyTime (selectionWord m) id
      (fun p : Selection m => (restrictRecord p.val.1.val p.val.2).encode)) :
    polyTime id id (restrictQuotientWord m) := by
  have hin := bindTime inputPair_time (keepRightTime (eb := id) (checkedView_time m hExact hParts))
  have hsel := bindTime hin (checkedSelection_time m)
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp hsel (stripTime hOut))
  intro input
  unfold restrictQuotientWord
  cases hu : unpairWords input with
  | none => simp [hu, Function.comp_def]
  | some r =>
    obtain ⟨qw, retained⟩ := r
    cases hq : readQuotientWord m qw with
    | none => simp [hu, hq, Function.comp_def]
    | some q =>
      cases hr : readRetained q.values.length retained <;>
        simp [hu, hq, hr, Function.comp_def]

private theorem chartSelection_time (m : Nat) :
    polyTime (paired (viewWord m) (paired id id)) (tagged (chartInputWord m))
      (fun p : View m × Word × Word =>
        (withOrdinals m (p.1,p.2.2)).map fun (q, ords) => (q,ords,p.2.1)) := by
  let space := viewWord m
  have h₁ := firstTime space (paired id id)
  have h₂ := secondTypedTime space (paired id id)
  have chart := polyTime_comp h₂ (firstTime (id : Word → Word) id)
  have payload := polyTime_comp h₂ (secondTypedTime (id : Word → Word) id)
  have hord := polyTime_comp (pairTime h₁ payload) (withOrdinals_time m)
  have h := keepTime chart hord
  have hs := secondTypedTime (id : Word → Word) (paired space encodeRetained)
  have hf := firstTime (id : Word → Word) (paired space encodeRetained)
  have hfin : polyTime (paired id (paired space encodeRetained)) (chartInputWord m)
      (fun p : Word × (View m × List Nat) => (p.2.1,p.2.2,p.1)) :=
    pairTime (polyTime_comp hs (firstTime space encodeRetained))
      (pairTime (polyTime_comp hs (secondTypedTime space encodeRetained)) hf)
  simpa only [Function.comp_def, Option.map_map] using mapTime h hfin

theorem restrictChart_of_payload_time (m : Nat) (hExact : ReadQuotientWordExact)
    (hParts : ReadQuotientPartsTime)
    (hOut : polyTime (chartInputWord m) id (restrictChartPayload m)) :
    polyTime id id (restrictChartWord m) := by
  have hinput := keepRightTime (eb := paired (id : Word → Word) id) (checkedView_time m hExact hParts)
  have hread := bindTime hinput (chartSelection_time m)
  have htriple := polyTime_comp hread (stripTime hOut)
  refine reencode id (fun _ => rfl) ?_
    (AffineArrayScans.withAdapterTriple_time htriple)
  intro input
  unfold restrictChartWord
  cases hu : unpairWords input with
  | none => simp [hu, Function.comp_def, AffineArrayScans.parseAdapterTriple,
      AffineArrayScansSpec.parseAdapterTriple]
  | some r =>
    obtain ⟨qw,saved⟩ := r
    cases hs : unpairWords saved with
    | none => simp [hu, hs, Function.comp_def, AffineArrayScans.parseAdapterTriple,
        AffineArrayScansSpec.parseAdapterTriple]
    | some r =>
      obtain ⟨chart, retained⟩ := r
      cases hq : readQuotientWord m qw with
      | none => simp [hu, hs, hq, Function.comp_def,
          AffineArrayScans.parseAdapterTriple, AffineArrayScansSpec.parseAdapterTriple]
      | some q =>
        cases hr : readRetained q.values.length retained with
        | none => simp [hu, hs, hq, hr, withOrdinals, Function.comp_def,
            AffineArrayScans.parseAdapterTriple, AffineArrayScansSpec.parseAdapterTriple]
        | some ords =>
          simp [hu, hs, hq, hr, withOrdinals, restrictChartPayload, Function.comp_def,
            AffineArrayScans.parseAdapterTriple, AffineArrayScansSpec.parseAdapterTriple]

end Outer

namespace RestrictionDense

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader writeHeaderEntry blockWidth)
open AffineArrayScansSpec (readResidue readResidues readResiduesWord readDenseBlocks writeDenseBlocks)
open FrameEncoding
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open Polynomial (C X)
open private readUnary_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private AffineArrayScans.EquationTiming.productWire AffineArrayScans.EquationTiming.optionWire
  AffineArrayScans.EquationTiming.productTime AffineArrayScans.EquationTiming.bindTime
  AffineArrayScans.EquationTiming.keepTime AffineArrayScans.EquationTiming.mapTime
  AffineArrayScans.EquationDimension.matchWidth AffineArrayScans.EquationDimension.widthReply
  AffineArrayScans.EquationDimension.dimensionTime AffineArrayScans.equationResidues_splits
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private FrameEncoding.TableReplyParts.prependTime FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private AffineArrayScans.EquationTiming.tailUnaryTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private abbrev wire := @AffineArrayScans.EquationTiming.productWire
private abbrev opt := @AffineArrayScans.EquationTiming.optionWire

private theorem idTime {A : Type} (e : A → Word) : polyTime e e (id : A → A) :=
  RetainedPair.reencode e (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)

private theorem constTime {A B : Type} (e : A → Word) (out : B → Word) (a : B) :
    polyTime e out (fun _ : A => a) :=
  RetainedPair.reencode e (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.TableReplyParts.constantTime (out a))

private theorem someTime {A : Type} (e : A → Word) :
    polyTime e (opt e) (some : A → Option A) :=
  RetainedPair.reencode e (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true])

private theorem thenSome {A B : Type} {eA : A → Word} {eB : B → Word} {f : A → B}
    (h : polyTime eA eB f) : polyTime eA (opt eB) (fun a => some (f a)) :=
  polyTime_comp h (someTime eB)

private theorem optionalPairEq (r : Option (Word × Word)) :
    opt (wire id id) r = optionalPair r := by
  cases r <;> rfl

private theorem concatTime {A B : Type} (a : A → Word) (b : B → Word) :
    polyTime (wire a b) id (fun p => a p.1 ++ b p.2) :=
  RetainedPair.reencode (fun p : A × B => (a p.1, b p.2))
    (fun _ => rfl) (fun _ => rfl) RetainedPair.concatTime

private theorem lengthWire {A B : Type} (eA : A → Word) (eB : B → Word) (p : A × B) :
    (wire eA eB p).length = 2 * (eA p.1).length + (eB p.2).length + 1 := by
  simp only [wire, AffineArrayScans.EquationTiming.productWire, TopicsUA.CSP.separatePair_length]
  omega

private theorem optSome {A : Type} (e : A → Word) (a : A) :
    (opt e (some a)).length = (e a).length + 1 := rfl

private def flagWire (b : Bool) : Word := if b then [true] else []

private def readFlag : Word → Option (Bool × Word)
  | [] => none
  | bit :: rest => some (bit, rest)

private theorem readFlagTime : polyTime id (opt (wire flagWire id)) readFlag := by
  let lookup : Word → Option Word
    | [b] => some (separatePair (flagWire b, []))
    | _ => none
  have h := BoundedPrefix.time 1 3 lookup (by
    intro seen answer hseen h
    rcases seen with _ | ⟨b, _ | ⟨c, rest⟩⟩ <;> simp [lookup] at h
    subst answer
    cases b <;> decide)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨b, rest⟩)
  · rfl
  · cases b <;> rfl

private def readNat (input : Word) : Option (Nat × Word) := readUnary input

private theorem readNatTime : polyTime id (opt (wire unary id)) readNat := by
  apply RetainedPair.reencode id (fun _ => rfl) ?_ AffineHeaderScans.readUnaryField_time
  intro w
  unfold readNat AffineHeaderScans.readUnaryField AffineHeaderScansSpec.readUnaryField
  cases h : readUnary w with
  | none => simp [id_eq, h]; rfl
  | some p => rcases p with ⟨n, rest⟩; simp [id_eq, h]; rfl

private def sizeWire (p : Nat × Nat) : Word := unary p.1 ++ unary p.2

private def rowOutput (p : Word × Bool) : Word := if p.2 then p.1 else []

private theorem rowOutputTime : polyTime (wire id flagWire) id rowOutput := by
  apply RetainedPair.reencode (fun p : Word × Bool => (p.1, flagWire p.2))
    (fun _ => rfl) ?_ RetainedPair.selectPayloadTime
  rintro ⟨w, b⟩
  cases b <;> rfl

private abbrev RowState := (Nat × Nat) × Word × Word × Word
private abbrev RowTail := Word × Word × Word

private def rowTailWire : RowTail → Word := wire id (wire id id)
private def rowStateWire : RowState → Word := wire sizeWire rowTailWire

private def rowStep (s : RowState) : Option RowState := do
  let (choice, mask) ← readFlag s.2.2.1
  let (row, tail) ← readResiduesWord (s.1, s.2.2.2)
  pure (s.1, s.2.1 ++ rowOutput (row, choice), mask, tail)

private theorem rowStepTime : polyTime rowStateWire (opt rowStateWire) rowStep := by
  have hs := pairFirst sizeWire rowTailWire
  have ht := pairSecond sizeWire rowTailWire
  have ha := polyTime_comp ht (pairFirst id (wire id id))
  have hm := polyTime_comp ht (polyTime_comp (pairSecond id (wire id id)) (pairFirst id id))
  have hd := polyTime_comp ht (polyTime_comp (pairSecond id (wire id id)) (pairSecond id id))
  let firstWire : (RowState × Bool × Word) → Word := wire rowStateWire (wire flagWire id)
  let secondWire : ((RowState × Bool × Word) × Word × Word) → Word :=
    wire firstWire (wire id id)
  have h₁ : polyTime rowStateWire (opt firstWire)
      (fun s => (readFlag s.2.2.1).map fun m => (s, m)) :=
    AffineArrayScans.EquationTiming.keepTime (idTime rowStateWire) (polyTime_comp hm readFlagTime)
  have harg := AffineArrayScans.EquationTiming.productTime hs hd
  have hread : polyTime rowStateWire (opt (wire id id))
      (fun s => readResiduesWord (s.1, s.2.2.2)) := by
    have h := polyTime_comp harg AffineArrayScans.readResidues_time
    exact RetainedPair.reencode id (fun _ => rfl)
      (fun s => optionalPairEq (readResiduesWord (s.1, s.2.2.2))) h
  have h₂ : polyTime firstWire (opt secondWire)
      (fun s => (readResiduesWord (s.1.1, s.1.2.2.2)).map fun r => (s, r)) := by
    have hread' := polyTime_comp (pairFirst rowStateWire (wire flagWire id)) hread
    exact AffineArrayScans.EquationTiming.keepTime (idTime firstWire) hread' 
  have hbase := polyTime_comp (pairFirst firstWire (wire id id))
    (pairFirst rowStateWire (wire flagWire id))
  have hrow := polyTime_comp (pairSecond firstWire (wire id id)) (pairFirst id id)
  have hchoice := polyTime_comp (pairFirst firstWire (wire id id))
    (polyTime_comp (pairSecond rowStateWire (wire flagWire id)) (pairFirst flagWire id))
  have hmask := polyTime_comp (pairFirst firstWire (wire id id))
    (polyTime_comp (pairSecond rowStateWire (wire flagWire id)) (pairSecond flagWire id))
  have htail := polyTime_comp (pairSecond firstWire (wire id id)) (pairSecond id id)
  have happ := polyTime_comp (AffineArrayScans.EquationTiming.productTime (polyTime_comp hbase ha)
      (polyTime_comp (AffineArrayScans.EquationTiming.productTime hrow hchoice) rowOutputTime)) RetainedPair.concatTime
  have h₃ : polyTime secondWire (opt rowStateWire)
      (fun s => some (s.1.1.1, s.1.1.2.1 ++ rowOutput (s.2.1, s.1.2.1), s.1.2.2, s.2.2)) :=
    thenSome (AffineArrayScans.EquationTiming.productTime (polyTime_comp hbase hs) (AffineArrayScans.EquationTiming.productTime happ (AffineArrayScans.EquationTiming.productTime hmask htail)))
  have h := AffineArrayScans.EquationTiming.bindTime h₁ (AffineArrayScans.EquationTiming.bindTime h₂ h₃)
  have eq : (fun s : RowState =>
      ((readFlag s.2.2.1).map fun m => (s, m)).bind fun t =>
        ((readResiduesWord (t.1.1, t.1.2.2.2)).map fun r => (t, r)).bind fun v =>
          some (v.1.1.1, v.1.1.2.1 ++ rowOutput (v.2.1, v.1.2.1), v.1.2.2, v.2.2))
      = rowStep := by
    funext s
    cases h₄ : readFlag s.2.2.1 with
    | none => simp [rowStep, h₄]
    | some p =>
      obtain ⟨b, mask⟩ := p
      cases hr : readResiduesWord (s.1, s.2.2.2) <;> simp [rowStep, h₄, hr]
  rwa [eq] at h

private theorem rowBalances {s t : RowState} (h : rowStep s = some t) :
    t.1 = s.1 ∧ t.2.2.1.length ≤ s.2.2.1.length ∧
    t.2.1.length + t.2.2.2.length ≤ s.2.1.length + s.2.2.2.length := by
  unfold rowStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨⟨b, mask⟩, hb, ⟨row, tail⟩, hr, ht⟩ := h
  cases Option.some.inj ht
  have hmask : mask.length ≤ s.2.2.1.length := by
    cases h : s.2.2.1 with
    | nil => simp [readFlag, h] at hb
    | cons b rest =>
      simp [readFlag, h] at hb
      simp [hb.2]
  obtain ⟨⟨data, rest⟩, hp, hbytes⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbytes
  have he := AffineArrayScans.equationResidues_splits s.1.2 hp
  constructor
  · rfl
  · refine ⟨hmask, ?_⟩
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen ⊢
    cases b <;> simp only [rowOutput, Bool.false_eq_true, ↓reduceIte,
      List.length_nil] <;> omega

private def stepRow := fun r : Option RowState => r.bind rowStep

private theorem stepRowTime : polyTime (opt rowStateWire) (opt rowStateWire) stepRow :=
  AffineArrayScans.EquationTiming.bindTime (idTime (opt rowStateWire)) rowStepTime

private theorem rowIterBalances (n : Nat) (start : RowState) {out : RowState}
    (h : stepRow^[n] (some start) = some out) :
    out.1 = start.1 ∧ out.2.2.1.length ≤ start.2.2.1.length ∧
    out.2.1.length + out.2.2.2.length ≤ start.2.1.length + start.2.2.2.length := by
  induction n generalizing start out with
  | zero =>
    have he : start = out := Option.some.inj h
    subst out
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨mid, hm, hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨he, hmask, hlen⟩ := ih start hm
    obtain ⟨heo, hmasko, hleno⟩ := rowBalances hout
    exact ⟨heo.trans he, hmasko.trans hmask, hleno.trans hlen⟩

private theorem rowLoopTime :
    polyTime (CountedWordLoop.encodeWith (opt rowStateWire)) (opt rowStateWire)
      (fun p => stepRow^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime stepRowTime (C 4 * X)
  intro n s i hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    CountedWordLoop.encodeWith, List.length_append]
  cases he : stepRow^[i] s with
  | none => simp [opt, AffineArrayScans.EquationTiming.optionWire]
  | some out =>
    cases s with
    | none =>
      rw [Function.iterate_fixed (show stepRow none = none from rfl)] at he
      contradiction
    | some start =>
      obtain ⟨h₁, h₂, h₃⟩ := rowIterBalances i start he
      rw [optSome, optSome]
      simp only [rowStateWire, rowTailWire, lengthWire, id_eq]
      rw [h₁]
      omega


private def atEnd (w : Word) : Word := if w.isEmpty then [true] else []

private theorem atEndTime : polyTime id id atEnd := by
  have h : FrameLocalTablesSpec.RetainingTime atEnd :=
    FrameLocalTables.finiteLookupTime 0 _ (fun w hw => by
      cases w with
      | nil => simp at hw
      | cons _ _ => rfl)
  exact polyTime_comp h RetainedPair.secondTime

private theorem endGateTime : polyTime separatePair id
    (fun p : Word × Word => if p.2.isEmpty then p.1 else []) := by
  exact RetainedPair.reencode id (fun _ => rfl) (fun p => by obtain ⟨_, _ | ⟨_, _⟩⟩ := p <;> rfl)
    (polyTime_comp (RetainedPair.mapRight false atEndTime) RetainedPair.selectPayloadTime)

private theorem widthTime : polyTime (wire writeSpaceHeader unary) unary
    (fun p : SpaceHeader × Nat => blockWidth p.1 p.2 + 1) := by
  have ha := pairFirst writeSpaceHeader unary
  have hp := pairSecond writeSpaceHeader unary
  have harg := polyTime_comp (AffineArrayScans.EquationTiming.productTime hp ha) (concatTime unary writeSpaceHeader)
  have harg' : polyTime (wire writeSpaceHeader unary)
      (fun p : Nat × SpaceHeader => unary p.1 ++ AffineArrayScansSpec.writeSpaceHeader p.2)
      (fun p : SpaceHeader × Nat => (p.2, p.1)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) harg
  have hlookup := polyTime_comp harg' AffineArrayScans.EquationDimension.dimensionTime
  have hfallback : polyTime id id (fun w : Word =>
      if w.isEmpty then unary 1 else []) := by
    exact polyTime_comp (AffineArrayScans.EquationTiming.productTime (constTime id id (unary 1)) (idTime id)) endGateTime
  have htotal := polyTime_comp (AffineArrayScans.EquationTiming.productTime (idTime id) hfallback) RetainedPair.concatTime
  have h := polyTime_comp hlookup
    (RetainedPair.reencode AffineArrayScans.EquationDimension.widthReply (fun _ => rfl) (fun _ => rfl) htotal)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  let value := AffineArrayScans.EquationDimension.matchWidth p.1 p.2
  change unary (value.getD 0 + 1) = AffineArrayScans.EquationDimension.widthReply value ++
    (if (AffineArrayScans.EquationDimension.widthReply value).isEmpty then unary 1 else [])
  cases value with
  | none => rfl
  | some v => simp [AffineArrayScans.EquationDimension.widthReply, unary, List.replicate_succ]

private def fields (ambient : SpaceHeader) : Word := ambient.flatMap writeHeaderEntry

private def cutHeader (ambient : SpaceHeader) : Option ((Nat × Nat) × SpaceHeader) :=
  ambient.head?.map fun pn => (pn, ambient.tail)

private theorem cutHeaderTime : polyTime fields (opt (wire sizeWire fields)) cutHeader := by
  let firstWire : (Nat × Word) → Word := wire unary id
  let secondWire : ((Nat × Nat) × Word) → Word := wire sizeWire id
  have hstep : polyTime firstWire (opt (wire unary firstWire))
      (fun p : Nat × Word => (readNat p.2).map fun q => (p.1, q)) :=
    AffineArrayScans.EquationTiming.keepTime (pairFirst unary id) (polyTime_comp (pairSecond unary id) readNatTime)
  have hpack : polyTime (wire unary firstWire) secondWire
      (fun p : Nat × Nat × Word => ((p.1, p.2.1), p.2.2)) := by
    have h₁ := pairFirst unary firstWire
    have h₂ := polyTime_comp (pairSecond unary firstWire) (pairFirst unary id)
    have h₃ := polyTime_comp (pairSecond unary firstWire) (pairSecond unary id)
    have h₁₂ := polyTime_comp (AffineArrayScans.EquationTiming.productTime h₁ h₂) (concatTime unary unary)
    have h := AffineArrayScans.EquationTiming.productTime h₁₂ h₃
    exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h
  have h := polyTime_comp (AffineArrayScans.EquationTiming.bindTime readNatTime hstep) (AffineArrayScans.EquationTiming.mapTime hpack)
  apply RetainedPair.reencode fields (fun _ => rfl) ?_ h
  rintro (_ | ⟨⟨p, ht⟩, ambient⟩)
  · rfl
  · simp only [fields, List.flatMap_cons, writeHeaderEntry, List.append_assoc]
    simp only [Function.comp_apply]
    rw [show readNat (unary p ++ (unary ht ++ List.flatMap writeHeaderEntry ambient)) =
      some (p, unary ht ++ List.flatMap writeHeaderEntry ambient) from readUnary_exact.mpr rfl]
    simp only [Option.bind_some]
    rw [show readNat (unary ht ++ List.flatMap writeHeaderEntry ambient) =
      some (ht, List.flatMap writeHeaderEntry ambient) from readUnary_exact.mpr rfl]
    rfl

private abbrev BlockState := SpaceHeader × SpaceHeader × RowTail

private def blockStateWire : BlockState → Word :=
  wire writeSpaceHeader (wire fields rowTailWire)

private def blockStep (s : BlockState) : Option BlockState := do
  let ((p, h), rest) ← cutHeader s.2.1
  let r ← stepRow^[h] (some ((p, blockWidth s.1 p + 1), s.2.2))
  pure (s.1, rest, r.2)

private theorem blockStepTime : polyTime blockStateWire (opt blockStateWire) blockStep := by
  let afterCut : Type := (SpaceHeader × RowTail) × ((Nat × Nat) × SpaceHeader)
  let savedWire : (SpaceHeader × RowTail) → Word := wire writeSpaceHeader rowTailWire
  let cutWire : ((Nat × Nat) × SpaceHeader) → Word := wire sizeWire fields
  let cutPairWire : ((Nat × Nat) × SpaceHeader) → Word := wire (wire unary unary) fields
  let cutStateWire : afterCut → Word := wire savedWire cutWire
  let splitStateWire : afterCut → Word := wire savedWire cutPairWire
  have hparam := pairFirst writeSpaceHeader (wire fields rowTailWire)
  have hamb := polyTime_comp (pairSecond writeSpaceHeader (wire fields rowTailWire))
    (pairFirst fields rowTailWire)
  have hdata := polyTime_comp (pairSecond writeSpaceHeader (wire fields rowTailWire))
    (pairSecond fields rowTailWire)
  have hcut : polyTime blockStateWire (opt cutStateWire) (fun s =>
      (cutHeader s.2.1).map fun c => ((s.1, s.2.2), c)) :=
    AffineArrayScans.EquationTiming.keepTime (AffineArrayScans.EquationTiming.productTime hparam hdata) (polyTime_comp hamb cutHeaderTime)
  have hpair1 : polyTime sizeWire (wire unary unary) (id : Nat × Nat → Nat × Nat) := by
    have optRead : polyTime sizeWire (opt (wire unary unary)) some := by
      apply RetainedPair.reencode sizeWire (fun _ => rfl) ?_ readNatTime
      intro p
      rw [show readNat (sizeWire p) = some (p.1, unary p.2) from readUnary_exact.mpr rfl]
      rfl
    have h := polyTime_comp optRead
      (RetainedPair.reencode (opt (wire unary unary)) (fun _ => rfl) (fun _ => rfl)
        QueryDispatch.stripTime)
    exact RetainedPair.reencode id (fun _ => rfl) (fun p => by cases p; rfl) h
  have hsplit : polyTime cutStateWire splitStateWire (id : afterCut → afterCut) := by
    have hright := pairSecond savedWire cutWire
    have h := AffineArrayScans.EquationTiming.productTime (polyTime_comp hright (polyTime_comp (pairFirst sizeWire fields) hpair1))
      (polyTime_comp hright (pairSecond sizeWire fields))
    exact AffineArrayScans.EquationTiming.productTime (pairFirst savedWire cutWire) h
  have hleft := pairFirst savedWire cutPairWire
  have hright := pairSecond savedWire cutPairWire
  have hpar := polyTime_comp hleft (pairFirst writeSpaceHeader rowTailWire)
  have hraw := polyTime_comp hleft (pairSecond writeSpaceHeader rowTailWire)
  have he := polyTime_comp hright (pairFirst (wire unary unary) fields)
  have hprime := polyTime_comp he (pairFirst unary unary)
  have hheight := polyTime_comp he (pairSecond unary unary)
  have hrest := polyTime_comp hright (pairSecond (wire unary unary) fields)
  have hwidth := polyTime_comp (AffineArrayScans.EquationTiming.productTime hpar hprime) widthTime
  have hfields := polyTime_comp (AffineArrayScans.EquationTiming.productTime hprime hwidth) (concatTime unary unary)
  have hsize : polyTime splitStateWire sizeWire
      (fun t : afterCut => (t.2.1.1, blockWidth t.1.1 t.2.1.1 + 1)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hfields
  have hstart := thenSome (AffineArrayScans.EquationTiming.productTime hsize hraw)
  have hp := polyTime_comp (AffineArrayScans.EquationTiming.productTime hheight hstart) (concatTime unary (opt rowStateWire))
  have hprep : polyTime splitStateWire (CountedWordLoop.encodeWith (opt rowStateWire))
      (fun t : afterCut => (t.2.1.2, some ((t.2.1.1, blockWidth t.1.1 t.2.1.1 + 1), t.1.2))) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hp
  let carriedWire : (SpaceHeader × SpaceHeader) → Word := wire writeSpaceHeader fields
  have hrows := AffineArrayScans.EquationTiming.keepTime (AffineArrayScans.EquationTiming.productTime hpar hrest) (polyTime_comp hprep rowLoopTime)
  have hfinish : polyTime (wire carriedWire rowStateWire) blockStateWire
      (fun p : (SpaceHeader × SpaceHeader) × RowState => (p.1.1, p.1.2, p.2.2)) := by
    have hl := pairFirst carriedWire rowStateWire
    have hr := pairSecond carriedWire rowStateWire
    exact AffineArrayScans.EquationTiming.productTime (polyTime_comp hl (pairFirst writeSpaceHeader fields))
      (AffineArrayScans.EquationTiming.productTime (polyTime_comp hl (pairSecond writeSpaceHeader fields))
        (polyTime_comp hr (pairSecond sizeWire rowTailWire)))
  have h := AffineArrayScans.EquationTiming.bindTime hcut (polyTime_comp hsplit (polyTime_comp hrows (AffineArrayScans.EquationTiming.mapTime hfinish)))
  have eq : (fun s : BlockState =>
      ((cutHeader s.2.1).map fun c => ((s.1, s.2.2), c)).bind fun t =>
        (((fun p : Nat × Option RowState => stepRow^[p.1] p.2)
          (t.2.1.2, some ((t.2.1.1, blockWidth t.1.1 t.2.1.1 + 1), t.1.2))).map
          fun r => ((t.1.1, t.2.2), r)).map fun p => (p.1.1, p.1.2, p.2.2)) =
      blockStep := by
    funext s
    obtain ⟨param, ambient, data⟩ := s
    cases ambient with
    | nil => rfl
    | cons head tail =>
      obtain ⟨p, h⟩ := head
      let r := stepRow^[h] (some ((p, blockWidth param p + 1), data))
      change ((r.map (fun t => ((param, tail), t))).map fun v =>
        (v.1.1, v.1.2, v.2.2)) = r.bind (fun t => some (param, tail, t.2))
      cases r <;> rfl
  exact RetainedPair.reencode id (fun _ => rfl) (fun s => by rw [← eq]; rfl) h

private def stepBlock := fun r : Option BlockState => r.bind blockStep

private theorem stepBlockTime : polyTime (opt blockStateWire) (opt blockStateWire) stepBlock :=
  AffineArrayScans.EquationTiming.bindTime (idTime (opt blockStateWire)) blockStepTime

private theorem blockBalances {s t : BlockState} (h : blockStep s = some t) :
    t.1 = s.1 ∧ (fields t.2.1).length ≤ (fields s.2.1).length ∧
    t.2.2.2.1.length ≤ s.2.2.2.1.length ∧
    t.2.2.1.length + t.2.2.2.2.length ≤ s.2.2.1.length + s.2.2.2.2.length := by
  obtain ⟨param, ambient, acc, mask, input⟩ := s
  cases ambient with
  | nil => contradiction
  | cons head tail =>
    obtain ⟨p, height⟩ := head
    let start : RowState := ((p, blockWidth param p + 1), acc, mask, input)
    change (stepRow^[height] (some start)).bind (fun out => some (param, tail, out.2)) = some t at h
    cases he : stepRow^[height] (some start) with
    | none => simp [he] at h
    | some out =>
      have h' : (param, tail, out.2) = t := Option.some.inj (by simpa only [he, Option.bind_some] using h)
      subst t
      obtain ⟨_, hm, hl⟩ := rowIterBalances height start he
      exact ⟨rfl, by simp [fields], hm, hl⟩

private theorem blockIterBalances (n : Nat) (start : BlockState) {out : BlockState}
    (h : stepBlock^[n] (some start) = some out) :
    out.1 = start.1 ∧ (fields out.2.1).length ≤ (fields start.2.1).length ∧
    out.2.2.2.1.length ≤ start.2.2.2.1.length ∧
    out.2.2.1.length + out.2.2.2.2.length ≤ start.2.2.1.length + start.2.2.2.2.length := by
  induction n generalizing start out with
  | zero =>
    have he : start = out := Option.some.inj h
    subst out
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨mid, hm, hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨he, hamb, hmask, hlen⟩ := ih start hm
    obtain ⟨heo, hambo, hmasko, hleno⟩ := blockBalances hout
    exact ⟨heo.trans he, hambo.trans hamb, hmasko.trans hmask, hleno.trans hlen⟩

private theorem blockLoopTime :
    polyTime (CountedWordLoop.encodeWith (opt blockStateWire)) (opt blockStateWire)
      (fun p => stepBlock^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime stepBlockTime (C 4 * X)
  intro n s i hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    CountedWordLoop.encodeWith, List.length_append]
  cases he : stepBlock^[i] s with
  | none => simp [opt, AffineArrayScans.EquationTiming.optionWire]
  | some out =>
    cases s with
    | none =>
      rw [Function.iterate_fixed (show stepBlock none = none from rfl)] at he
      contradiction
    | some start =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := blockIterBalances i start he
      rw [optSome, optSome]
      simp only [blockStateWire, rowTailWire, lengthWire, id_eq]
      rw [h₁]
      omega

abbrev Input := SpaceHeader × SpaceHeader × Word × Word

def inputWire : Input → Word := wire writeSpaceHeader (wire writeSpaceHeader (wire id id))

private def prepare (x : Input) : Nat × Option BlockState :=
  (x.2.1.length, some (x.1, x.2.1, [], x.2.2))

private theorem prepareTime :
    polyTime inputWire (CountedWordLoop.encodeWith (opt blockStateWire)) prepare := by
  have hparam := pairFirst writeSpaceHeader (wire writeSpaceHeader (wire id id))
  have hright := pairSecond writeSpaceHeader (wire writeSpaceHeader (wire id id))
  have hamb := polyTime_comp hright (pairFirst writeSpaceHeader (wire id id))
  have hdata := polyTime_comp hright (pairSecond writeSpaceHeader (wire id id))
  have hamb' : polyTime writeSpaceHeader fields (id : SpaceHeader → SpaceHeader) := by
    apply RetainedPair.reencode writeSpaceHeader (fun _ => rfl) ?_ AffineArrayScans.EquationTiming.tailUnaryTime
    intro a
    rw [show readUnary (writeSpaceHeader a) = some (a.length, fields a) from readUnary_exact.mpr rfl]
    rfl
  have hcount : polyTime writeSpaceHeader unary List.length := by
    apply RetainedPair.reencode writeSpaceHeader (fun _ => rfl) ?_ DomainHeader.unaryPrefixTime
    intro a
    unfold DomainHeader.unaryPrefix
    rw [show readUnary (writeSpaceHeader a) = some (a.length, fields a) from readUnary_exact.mpr rfl]
    rfl
  have hzero : polyTime inputWire id (fun _ => ([] : Word)) := constTime inputWire id []
  have hstate := thenSome (AffineArrayScans.EquationTiming.productTime hparam
    (AffineArrayScans.EquationTiming.productTime (polyTime_comp hamb hamb') (AffineArrayScans.EquationTiming.productTime hzero hdata)))
  have h := polyTime_comp (AffineArrayScans.EquationTiming.productTime (polyTime_comp hamb hcount) hstate) (concatTime unary (opt blockStateWire))
  exact RetainedPair.reencode (eb := (id : Word → Word)) (g := prepare) (id : Input → Input) (fun _ => rfl) (fun _ => rfl) h

private def finish (s : BlockState) : Option (Word × Word) :=
  if s.2.2.2.1.isEmpty then some (s.2.2.1, s.2.2.2.2) else none

private theorem finishTime : polyTime blockStateWire optionalPair finish := by
  have hsrc := polyTime_comp (pairSecond writeSpaceHeader (wire fields rowTailWire))
    (pairSecond fields rowTailWire)
  have hmid := polyTime_comp hsrc (pairSecond id (wire id id))
  have hm := polyTime_comp hmid (pairFirst id id)
  have ho := polyTime_comp hsrc (pairFirst id (wire id id))
  have ht := polyTime_comp hmid (pairSecond id id)
  have hout := thenSome (AffineArrayScans.EquationTiming.productTime ho ht)
  have hgate : polyTime (wire (opt (wire id id)) id) id
      (fun p : Option (Word × Word) × Word =>
        if p.2.isEmpty then opt (wire id id) p.1 else []) :=
    RetainedPair.reencode (fun p : Option (Word × Word) × Word => (opt (wire id id) p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) endGateTime
  have h := polyTime_comp (AffineArrayScans.EquationTiming.productTime hout hm) hgate
  exact RetainedPair.reencode id (fun _ => rfl) (fun s => by
    cases h : s.2.2.2.1 <;> simp [finish, h, opt, AffineArrayScans.EquationTiming.optionWire, AffineArrayScans.EquationTiming.productWire, TimeModelSpec.optionalPair]) h

/-- Validate every row, preserving only the rows indicated by the scalar mask. -/
def select (x : Input) : Option (Word × Word) :=
  (stepBlock^[(prepare x).1] (prepare x).2).bind finish

theorem select_time : polyTime inputWire optionalPair select := by
  have hf : polyTime blockStateWire (opt (wire id id)) finish := by
    exact RetainedPair.reencode id (fun _ => rfl) (fun p => optionalPairEq (finish p)) finishTime
  have h := polyTime_comp prepareTime (polyTime_comp blockLoopTime
    (AffineArrayScans.EquationTiming.bindTime (idTime (opt blockStateWire)) hf))
  exact RetainedPair.reencode id (fun _ => rfl) (fun x => (optionalPairEq (select x)).symm) h

theorem select_bounds {x : Input} {out tail : Word} (h : select x = some (out, tail)) :
    out.length + tail.length ≤ x.2.2.2.length := by
  obtain ⟨done, hdone, hout⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, _, hl⟩ := blockIterBalances _ _ hdone
  unfold finish at hout
  split at hout
  · cases Option.some.inj hout
    simpa [prepare] using hl
  · contradiction

/-- Emit precisely the selected rows, retaining both block and row order. -/
def selectedRows (bits : Word) (rows : List (List Nat)) : Word :=
  (bits.zip rows).flatMap fun (keep, row) => rowOutput (row.flatMap unary, keep)

def selectedBlocks (bits : List Word) (blocks : List (List (List Nat))) : Word :=
  (bits.zip blocks).flatMap fun (keep, rows) => selectedRows keep rows

private theorem rowRun (sizes : Nat × Nat) (bits mask acc input : Word) :
    stepRow^[bits.length] (some (sizes, acc, bits ++ mask, input)) =
      (readList (readResidues sizes.1 sizes.2) bits.length input).map fun (rows, tail) =>
        (sizes, acc ++ selectedRows bits rows, mask, tail) := by
  induction bits generalizing acc input with
  | nil => simp [readList, selectedRows]
  | cons b bits ih =>
    simp only [List.length_cons, Function.iterate_succ_apply]
    cases h : readResidues sizes.1 sizes.2 input with
    | none =>
      have hz : stepRow (some (sizes, acc, (b :: bits) ++ mask, input)) = none := by
        simp [stepRow, rowStep, readFlag, readResiduesWord, h]
      rw [hz, Function.iterate_fixed (show stepRow none = none from rfl)]
      simp [readList, h]
    | some p =>
      obtain ⟨xs, remaining⟩ := p
      have hz : stepRow (some (sizes, acc, (b :: bits) ++ mask, input)) =
          some (sizes, acc ++ rowOutput (xs.flatMap unary, b), bits ++ mask, remaining) := by
        simp [stepRow, rowStep, readFlag, readResiduesWord, h]
      rw [hz, ih]
      cases hh : readList (readResidues sizes.1 sizes.2) bits.length remaining with
      | none => simp [readList, h, hh]
      | some q =>
        obtain ⟨rows, tail⟩ := q
        simp [readList, h, hh, selectedRows, List.append_assoc]

private theorem blockRun (param : SpaceHeader) {ambient : SpaceHeader} {bits : List Word}
    (hm : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) bits ambient)
    (mask acc input : Word) :
    stepBlock^[ambient.length] (some (param, ambient, acc, bits.flatten ++ mask, input)) =
      (readDenseBlocks param ambient input).map fun (blocks, tail) =>
        (param, [], acc ++ selectedBlocks bits blocks, mask, tail) := by
  induction hm generalizing acc input with
  | nil => simp [readDenseBlocks, AffineArrayScansSpec.readDenseBlocksAligned,
      AffineArrayScansSpec.alignDenseProfile, selectedBlocks]
  | @cons b pn bs ambient hb hs ih =>
    obtain ⟨p, h⟩ := pn
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatten_cons]
    let n := blockWidth param p + 1
    have hstep : stepBlock (some (param, (p, h) :: ambient, acc, (b ++ bs.flatten) ++ mask, input)) =
        (readList (readResidues p n) h input).map fun (rows, tail) =>
          (param, ambient, acc ++ selectedRows b rows, bs.flatten ++ mask, tail) := by
      change (stepRow^[h] (some ((p, n), acc, (b ++ bs.flatten) ++ mask, input))).bind
        (fun r => some (param, ambient, r.2)) = _
      change b.length = h at hb
      rw [List.append_assoc, ← hb, rowRun]
      cases readList (readResidues p n) b.length input <;> rfl
    rw [hstep]
    cases hrows : readList (readResidues p n) h input with
    | none =>
      simp only [Option.map_none, Function.iterate_fixed (show stepBlock none = none from rfl)]
      change _ = (do
        let (rows, tail) ← readList (readResidues p n) h input
        let (blocks, rest) ← readDenseBlocks param ambient tail
        some (rows :: blocks, rest)).map _
      simp [hrows]
    | some pair =>
      obtain ⟨rows, remaining⟩ := pair
      simp only [Option.map_some]
      rw [ih]
      cases hblocks : readDenseBlocks param ambient remaining with
      | none =>
        change _ = (do
          let (rows, tail) ← readList (readResidues p n) h input
          let (blocks, rest) ← readDenseBlocks param ambient tail
          some (rows :: blocks, rest)).map _
        simp [hrows, hblocks]
      | some pair =>
        obtain ⟨blocks, tail⟩ := pair
        change _ = (do
          let (rows, tail) ← readList (readResidues p n) h input
          let (blocks, rest) ← readDenseBlocks param ambient tail
          some (rows :: blocks, rest)).map _
        simp [hrows, hblocks, selectedBlocks, List.append_assoc]

theorem select_agrees (param ambient : SpaceHeader) (bits : List Word) (input : Word)
    (hm : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) bits ambient) :
    select (param, ambient, bits.flatten, input) =
      (readDenseBlocks param ambient input).map fun (blocks, tail) =>
        (selectedBlocks bits blocks, tail) := by
  have hr := blockRun param hm [] [] input
  rw [List.append_nil] at hr
  change (stepBlock^[ambient.length] (some (param, ambient, [], bits.flatten, input))).bind finish = _
  rw [hr]
  cases h : readDenseBlocks param ambient input with
  | none => rfl
  | some p => cases p; rfl


open AffineRestrictionTimeSpec (keptBlocks keepPositions)
open AffineArrayScansSpec (readVectorBlocks writeVectorBlocks)

private theorem selectedRows_eq (bits : Word) (rows : List (List Nat)) :
    selectedRows bits rows = (keepPositions bits rows).flatMap (List.flatMap unary) := by
  induction bits generalizing rows with
  | nil => rfl
  | cons b bits ih =>
    cases rows with
    | nil => rfl
    | cons row rows =>
      have he := ih rows
      unfold selectedRows keepPositions at he ⊢
      simp [rowOutput] at he
      cases b <;> simp [rowOutput, List.zip_cons_cons, he]

private theorem keepPositions_of_no_keep {A : Type} {bits : Word} {xs : List A}
    (h : bits.any id = false) : keepPositions bits xs = [] := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases b
      · exact ih (by simpa using h)
      · simp at h

private theorem keptBlocks_cons {A : Type} (b : Word) (bs : List Word) (xs : List A)
    (xss : List (List A)) :
    keptBlocks (b :: bs) (xs :: xss) =
      if b.any id then keepPositions b xs :: keptBlocks bs xss else keptBlocks bs xss := by
  unfold keptBlocks
  rw [List.zip_cons_cons, List.filterMap_cons]
  cases h : b.any id <;> simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem selectedBlocks_cons (b : Word) (bs : List Word) (rows : List (List Nat))
    (blocks : List (List (List Nat))) :
    selectedBlocks (b :: bs) (rows :: blocks) =
      selectedRows b rows ++ selectedBlocks bs blocks :=
  by simp only [selectedBlocks, List.zip_cons_cons, List.flatMap_cons]

theorem selectedBlocks_eq (bits : List Word) (blocks : List (List (List Nat))) :
    selectedBlocks bits blocks = writeDenseBlocks (keptBlocks bits blocks) := by
  induction bits generalizing blocks with
  | nil => rfl
  | cons b bits ih =>
    cases blocks with
    | nil => rfl
    | cons rows blocks =>
      rw [selectedBlocks_cons, keptBlocks_cons, selectedRows_eq, ih]
      cases hb : b.any id
      · rw [keepPositions_of_no_keep hb]
        rfl
      · simp only [↓reduceIte, AffineArrayScansSpec.writeDenseBlocks,
          List.flatMap_cons]

private theorem readRowsOne (p n : Nat) (input : Word) :
    readList (readResidues p 1) n input =
      (readResidues p n input).map fun (xs, tail) => (xs.map List.singleton, tail) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    have hone : readResidues p 1 input =
        (readResidue p input).map fun (x, tail) => ([x], tail) := by
      unfold readResidues
      cases hr : readResidue p input <;> simp [readList, hr]
    cases hr : readResidue p input with
    | none =>
      change _ = (readList (readResidue p) (n+1) input).map _
      simp [readList, hone, hr]
    | some q =>
      obtain ⟨x, rest⟩ := q
      cases ht : readResidues p n rest with
      | none =>
        change _ = (readList (readResidue p) (n+1) input).map _
        have ht' : readList (readResidue p) n rest = none := ht
        simp [readList, hone, hr, ih, ht, ht']
      | some q =>
        obtain ⟨xs, tail⟩ := q
        change _ = (readList (readResidue p) (n+1) input).map _
        have ht' : readList (readResidue p) n rest = some (xs, tail) := ht
        simp [readList, hone, hr, ih, ht, ht', List.singleton]

private theorem denseZero (ambient : SpaceHeader) (input : Word) :
    readDenseBlocks [] ambient input =
      (readVectorBlocks ambient input).map fun (blocks, tail) =>
        (blocks.map (List.map List.singleton), tail) := by
  induction ambient generalizing input with
  | nil => rfl
  | cons pn ambient ih =>
    obtain ⟨p, n⟩ := pn
    change (do
      let (rows, rest) ← readList (readResidues p 1) n input
      let (blocks, tail) ← readDenseBlocks [] ambient rest
      some (rows :: blocks, tail)) = _
    rw [readRowsOne]
    cases hr : readResidues p n input with
    | none => simp [readVectorBlocks, hr]
    | some q =>
      obtain ⟨xs, rest⟩ := q
      cases ht : readVectorBlocks ambient rest <;>
        simp [Option.bind_eq_bind, ih, readVectorBlocks, hr, ht]

private theorem selectRowsSingleton (bits : Word) (xs : List Nat) :
    selectedRows bits (xs.map List.singleton) = (keepPositions bits xs).flatMap unary := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have he := ih xs
      unfold selectedRows keepPositions at he ⊢
      simp [rowOutput] at he
      cases b <;> simp [rowOutput, List.zip_cons_cons, List.singleton, he]

private theorem selectBlocksSingleton (bits : List Word) (blocks : List (List Nat)) :
    selectedBlocks bits (blocks.map (List.map List.singleton)) =
      writeVectorBlocks (keptBlocks bits blocks) := by
  induction bits generalizing blocks with
  | nil => rfl
  | cons b bits ih =>
    cases blocks with
    | nil => rfl
    | cons xs blocks =>
      rw [List.map_cons, selectedBlocks_cons, keptBlocks_cons, selectRowsSingleton, ih]
      cases hb : b.any id
      · rw [keepPositions_of_no_keep hb]
        rfl
      · simp only [↓reduceIte, AffineArrayScansSpec.writeVectorBlocks,
          List.flatMap_cons]

theorem select_vector_agrees (ambient : SpaceHeader) (bits : List Word) (input : Word)
    (hm : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) bits ambient) :
    select ([], ambient, bits.flatten, input) =
      (readVectorBlocks ambient input).map fun (blocks, tail) =>
        (writeVectorBlocks (keptBlocks bits blocks), tail) := by
  rw [select_agrees _ _ _ _ hm, denseZero]
  cases h : readVectorBlocks ambient input with
  | none => rfl
  | some p =>
    obtain ⟨blocks, tail⟩ := p
    simp [selectBlocksSingleton]


open TimeModelSpec (pairWords unpairWords)
open AffineHeaderScansSpec (readSpaceHeader)
open AffineRestrictionTimeSpec (readChartWord)

private theorem gateWordTime {A : Type} (e : A → Word) :
    polyTime (wire e id) id (fun p : A × Word => if p.2.isEmpty then e p.1 else []) :=
  RetainedPair.reencode (fun p : A × Word => (e p.1, p.2))
    (fun _ => rfl) (fun _ => rfl) endGateTime

private def completeHeader (m : Nat) (w : Word) : Option SpaceHeader := do
  let (header, []) ← readSpaceHeader m w | none
  some header

private theorem completeHeader_time (m : Nat) :
    polyTime id (opt writeSpaceHeader) (completeHeader m) := by
  let e : SpaceHeader × Word → Word := wire writeSpaceHeader id
  have hparse : polyTime id (opt e) (readSpaceHeader m) := by
    refine RetainedPair.reencode id (fun _ => rfl) ?_ (AffineHeaderScans.readSpaceHeaderPrefix_time m)
    intro w
    change opt e (readSpaceHeader m w) =
      optionalPair ((readSpaceHeader m w).map fun (header, rest) => (writeSpaceHeader header, rest))
    rcases readSpaceHeader m w with _ | ⟨header, rest⟩ <;> rfl
  have hcheck : polyTime e (opt writeSpaceHeader)
      (fun p => if p.2.isEmpty then some p.1 else none) := by
    have h := polyTime_comp (AffineArrayScans.EquationTiming.productTime
      (thenSome (pairFirst writeSpaceHeader id)) (pairSecond writeSpaceHeader id))
      (gateWordTime (opt writeSpaceHeader))
    refine RetainedPair.reencode (eb := (id : Word → Word)) id (fun _ => rfl) ?_ h
    rintro ⟨header, _ | ⟨b, tail⟩⟩ <;> rfl
  have h := AffineArrayScans.EquationTiming.bindTime hparse hcheck
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro w
  unfold completeHeader
  simp only [id_eq]
  rcases readSpaceHeader m w with _ | ⟨header, _ | ⟨b, tail⟩⟩ <;> rfl

abbrev ChartInput := SpaceHeader × Word × Word

def chartInputWire : ChartInput → Word := wire writeSpaceHeader (wire id id)

def chartCore (m : Nat) (x : ChartInput) : Word :=
  (do
    let (header, dense) ← unpairWords x.2.2
    let param ← completeHeader m header
    let (selected, []) ← select (param, x.1, x.2.1, dense) | none
    some (pairWords (writeSpaceHeader param) selected)).getD []

theorem chartCore_time (m : Nat) : polyTime chartInputWire id (chartCore m) := by
  let parsed : Type := ChartInput × Word × Word
  let prepared : Type := parsed × SpaceHeader
  let parsedWire : parsed → Word := wire chartInputWire (wire id id)
  let preparedWire : prepared → Word := wire parsedWire writeSpaceHeader
  let selectedWire : SpaceHeader × Word × Word → Word := wire writeSpaceHeader (wire id id)
  have hparse : polyTime id (opt (wire id id)) unpairWords := by
    exact RetainedPair.reencode id (fun _ => rfl) (fun w => optionalPairEq (unpairWords w))
      TopicsUA.CSP.unpairWords_polyTime
  have hchart := polyTime_comp (pairSecond writeSpaceHeader (wire id id)) (pairSecond id id)
  have hfirst : polyTime chartInputWire (opt parsedWire) (fun x =>
      (unpairWords x.2.2).map fun pair => (x, pair)) :=
    AffineArrayScans.EquationTiming.keepTime (idTime chartInputWire) (polyTime_comp hchart hparse)
  have hheader := polyTime_comp (pairSecond chartInputWire (wire id id)) (pairFirst id id)
  have hsecond : polyTime parsedWire (opt preparedWire)
      (fun p => (completeHeader m p.2.1).map fun param => (p, param)) :=
    AffineArrayScans.EquationTiming.keepTime (idTime parsedWire)
      (polyTime_comp hheader (completeHeader_time m))
  have hfirstArg := polyTime_comp (pairFirst parsedWire writeSpaceHeader)
    (pairFirst chartInputWire (wire id id))
  have hamb := polyTime_comp hfirstArg (pairFirst writeSpaceHeader (wire id id))
  have hmask := polyTime_comp hfirstArg
    (polyTime_comp (pairSecond writeSpaceHeader (wire id id)) (pairFirst id id))
  have hdense := polyTime_comp (pairFirst parsedWire writeSpaceHeader)
    (polyTime_comp (pairSecond chartInputWire (wire id id)) (pairSecond id id))
  have hparam := pairSecond parsedWire writeSpaceHeader
  have hselect : polyTime preparedWire (opt (wire id id))
      (fun p => select (p.2, p.1.1.1, p.1.1.2.1, p.1.2.2)) := by
    have h := polyTime_comp (AffineArrayScans.EquationTiming.productTime hparam
      (AffineArrayScans.EquationTiming.productTime hamb
        (AffineArrayScans.EquationTiming.productTime hmask hdense))) select_time
    exact RetainedPair.reencode id (fun _ => rfl)
      (fun p => optionalPairEq (select (p.2, p.1.1.1, p.1.1.2.1, p.1.2.2))) h
  have hthird : polyTime preparedWire (opt selectedWire)
      (fun p => (select (p.2, p.1.1.1, p.1.1.2.1, p.1.2.2)).map fun s => (p.2, s)) :=
    AffineArrayScans.EquationTiming.keepTime hparam hselect
  have hleft := pairFirst writeSpaceHeader (wire id id)
  have hright := pairSecond writeSpaceHeader (wire id id)
  have hassm : polyTime selectedWire id
      (fun p : SpaceHeader × Word × Word => pairWords (writeSpaceHeader p.1) p.2.1) := by
    have ht : polyTime (wire writeSpaceHeader id) id
        (fun p : SpaceHeader × Word => pairWords (writeSpaceHeader p.1) p.2) :=
      RetainedPair.reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2))
        (fun _ => rfl) (fun _ => rfl) TopicsUA.CSP.pairWords_polyTime
    exact polyTime_comp (AffineArrayScans.EquationTiming.productTime hleft
      (polyTime_comp hright (pairFirst id id))) ht
  have hfinal : polyTime selectedWire id (fun p : SpaceHeader × Word × Word =>
      if p.2.2.isEmpty then pairWords (writeSpaceHeader p.1) p.2.1 else []) :=
    polyTime_comp (AffineArrayScans.EquationTiming.productTime hassm
      (polyTime_comp hright (pairSecond id id))) endGateTime
  have h := polyTime_comp
    (AffineArrayScans.EquationTiming.bindTime hfirst (AffineArrayScans.EquationTiming.bindTime hsecond hthird))
    (RetainedPair.runOptional hfinal)
  refine RetainedPair.reencode (eb := (id : Word → Word)) id (fun _ => rfl) ?_ h
  rintro ⟨ambient, mask, chart⟩
  cases hp : unpairWords chart with
  | none => simp [chartCore, hp]
  | some p =>
    obtain ⟨header, dense⟩ := p
    cases hh : completeHeader m header with
    | none => simp [chartCore, hp, hh]
    | some param =>
      cases hd : select (param, ambient, mask, dense) with
      | none => simp [chartCore, hp, hh, hd]
      | some q => rcases q with ⟨selected, _ | ⟨b, rest⟩⟩ <;> simp [chartCore, hp, hh, hd]

theorem chartCore_agrees (m : Nat) (ambient : SpaceHeader) (bits : List Word) (chart : Word)
    (hm : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) bits ambient) :
    chartCore m (ambient, bits.flatten, chart) =
      ((readChartWord m ambient chart).map fun (param, blocks) =>
        pairWords (writeSpaceHeader param) (writeDenseBlocks (keptBlocks bits blocks))).getD [] := by
  cases hp : unpairWords chart with
  | none => simp [chartCore, readChartWord, hp]
  | some pair =>
    obtain ⟨header, dense⟩ := pair
    cases hh : readSpaceHeader m header with
    | none => simp [chartCore, readChartWord, hp, completeHeader, hh]
    | some p =>
      obtain ⟨param, rest⟩ := p
      cases rest with
      | cons b rest => simp [chartCore, readChartWord, hp, completeHeader, hh]
      | nil =>
        unfold chartCore readChartWord
        simp only [hp, Bind.bind, Option.bind_some, completeHeader, hh]
        rw [select_agrees _ _ _ _ hm]
        cases hd : readDenseBlocks param ambient dense with
        | none => rfl
        | some p =>
          rcases p with ⟨data, _ | ⟨b, tail⟩⟩
          · simp [selectedBlocks_eq]
          · rfl

end RestrictionDense

namespace RestrictionValues

open TimeModelSpec (Word polyTime readList readUnary unary separatePair optionalPair pairWords)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineQuotientScansSpec (QuotientRecord ValidVector)
open AffineRestrictionTimeSpec (encodeRetained keptBlocks)
open FrameEncoding
set_option backward.isDefEq.respectTransparency false
open FrameEncoding.RetainedPair
open FrameWordScans (polyTime_comp)
open Polynomial (C X)

open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev wire {A B : Type} (ea : A → Word) (eb : B → Word) (p : A × B) : Word :=
  separatePair (ea p.1, eb p.2)

private abbrev tag {A : Type} (ea : A → Word) : Option A → Word
  | none => []
  | some a => true :: ea a

private theorem leftTime : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
  show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
    polyTime_comp swapTime secondTime

private theorem first {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (wire ea eb) ea (Prod.fst : A × B → A) :=
  reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl) leftTime

private theorem second {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (wire ea eb) eb (Prod.snd : A × B → B) :=
  reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl) secondTime

private theorem identity {A : Type} (ea : A → Word) : polyTime ea ea (id : A → A) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (polyTime_comp duplicateTime secondTime)

private theorem pair {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → B} {g : A → D} (hf : polyTime ea eb f) (hg : polyTime ea ed g) :
    polyTime ea (wire eb ed) (fun a => (f a, g a)) :=
  reencode (id : A → A) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private theorem map {A B : Type} {ea : A → Word} {eb : B → Word}
    {f : A → B} (hf : polyTime ea eb f) :
    polyTime (tag ea) (tag eb) (Option.map f) :=
  reencode (id : Option A → Option A) (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl) (mapOptionalTime hf)

private theorem bindOption {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → Option B} {g : B → Option D}
    (hf : polyTime ea (tag eb) f) (hg : polyTime eb (tag ed) g) :
    polyTime ea (tag ed) (fun a => (f a).bind g) := by
  have hh : polyTime (tag eb) (tag ed) (fun b : Option B => b.bind g) :=
    reencode (id : Option B → Option B) (eb := id) (fun a => by cases a <;> rfl)
      (fun a => by
        cases a with
        | none => rfl
        | some a => cases g a <;> rfl) (runOptional hg)
  exact polyTime_comp hf hh

private theorem keep {A B D : Type} {ea : A → Word} {eb : B → Word} {ed : D → Word}
    {f : A → B} {g : A → Option D}
    (hf : polyTime ea eb f) (hg : polyTime ea (tag ed) g) :
    polyTime ea (tag (wire eb ed)) (fun a => (g a).map fun x => (f a, x)) := by
  have hp := pair hf hg
  have hpromote : polyTime (wire eb (tag ed)) (tag (wire eb ed))
      (fun p : B × Option D => p.2.map fun a => (p.1, a)) := by
    apply reencode (fun p : B × Option D => (eb p.1, p.2))
      (eb := optionalPair) ?_ ?_ (promoteEncodedTime ed)
    · rintro ⟨b, p⟩
      cases p <;> rfl
    · rintro ⟨b, p⟩
      cases p <;> rfl
  exact polyTime_comp hp hpromote

private theorem joinTime :
    polyTime (wire (id : Word → Word) (id : Word → Word)) id
      (fun p : Word × Word => p.1 ++ p.2) := concatTime

private theorem readUnary_append (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) :=
  readUnary_exact.mpr rfl

private theorem unaryTime :
    polyTime (id : Word → Word) (tag (wire unary (id : Word → Word))) readUnary := by
  apply reencode (id : Word → Word) (eb := optionalPair) (fun _ => rfl) ?_
    AffineHeaderScans.readUnaryField_time
  intro w
  cases h : readUnary w with
  | none => simp [AffineHeaderScansSpec.readUnaryField, h, tag, TimeModelSpec.optionalPair]
  | some p => cases p; simp [AffineHeaderScansSpec.readUnaryField, h, tag, wire, TimeModelSpec.optionalPair]

private abbrev State (A : Type) := Option (A × Word × Word)

private def stateWire {A : Type} (ea : A → Word) : State A → Word :=
  tag (wire ea (wire id id))

private def step {A : Type} (readOne : A → Word → Option (Word × Word))
    (s : State A) : Option (A × Word × Word) := do
  let (ctx, written, unread) ← (s : Option (A × Word × Word))
  let (out, remaining) ← readOne ctx unread
  some (ctx, written ++ out, remaining)

private theorem stepTime {A : Type} (ea : A → Word)
    (one : A → Word → Option (Word × Word))
    (hone : polyTime (wire ea (id : Word → Word)) optionalPair
      (fun p : A × Word => one p.1 p.2)) :
    polyTime (stateWire ea) (stateWire ea) (step one) := by
  let iw := wire ea (wire (id : Word → Word) (id : Word → Word))
  let submit := fun p : A × Word × Word => (p.1, p.2.2)
  let out := fun p : A × Word × Word => one p.1 p.2.2
  have hctx := first ea (wire (id : Word → Word) (id : Word → Word))
  have hrest := second ea (wire (id : Word → Word) (id : Word → Word))
  have hwritten := polyTime_comp hrest (first (id : Word → Word) (id : Word → Word))
  have hunread := polyTime_comp hrest (second (id : Word → Word) (id : Word → Word))
  have hsubmit : polyTime iw (wire ea (id : Word → Word)) submit :=
    pair hctx hunread
  have hout : polyTime iw optionalPair out := polyTime_comp hsubmit hone
  have hcombine : polyTime iw spliceEncoding (fun p : A × Word × Word => (p.2.1, out p)) :=
    pair hwritten hout
  have hmerged := polyTime_comp hcombine spliceTime
  have hview : polyTime iw (wire ea optionalPair)
      (fun p : A × Word × Word =>
        (p.1, (out p).map fun q => (p.2.1 ++ q.1, q.2))) := by
    exact pair hctx hmerged
  have hpromote : polyTime (wire ea optionalPair) (stateWire ea)
      (fun p : A × Option (Word × Word) => p.2.map fun a => (p.1, a)) := by
    apply reencode (fun p : A × Option (Word × Word) => (ea p.1, p.2))
      (eb := optionalPair) (fun _ => rfl) ?_ promoteOptionalTime
    rintro ⟨a, p⟩
    cases p <;> rfl
  have hr := runOptional (polyTime_comp hview hpromote)
  refine reencode (id : State A → State A) (eb := id) (fun p => by cases p <;> rfl) ?_ hr
  intro p
  cases p with
  | none => rfl
  | some p =>
    obtain ⟨ctx, written, unread⟩ := p
    cases h : one ctx unread <;> simp [step, out, stateWire, tag, wire, h]

private theorem stepIterate {A : Type} (one : A → Word → Option (Word × Word)) (n : Nat)
    (s : State A) :
    (step one)^[n] s =
      s.bind fun (ctx, written, unread) => (readList (one ctx) n unread).map fun (out, tail) =>
        (ctx, written ++ out.flatten, tail) := by
  induction n generalizing s with
  | zero =>
    rcases s with _ | ⟨ctx, written, unread⟩ <;> simp [readList]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases s with _ | ⟨ctx, written, unread⟩
    · rfl
    · cases h : one ctx unread with
      | none => simp [step, readList, h]
      | some p =>
        obtain ⟨out, rest⟩ := p
        cases ht : readList (one ctx) n rest with
        | none => simp [step, readList, h, ht]
        | some q => obtain ⟨outs, tail⟩ := q; simp [step, readList, h, ht, List.append_assoc]

private theorem scanSize {A : Type} (ea : A → Word)
    (one : A → Word → Option (Word × Word))
    (hbound : ∀ a w r t, one a w = some (r, t) →
      t.length ≤ w.length ∧ r.length ≤ 2 * (ea a).length + 2 * w.length + 2)
    (a : A) (n : Nat) (w : Word) {rs : List Word} {t : Word}
    (hscan : readList (one a) n w = some (rs, t)) :
    t.length ≤ w.length ∧
      rs.flatten.length ≤ n * (2 * (ea a).length + 2 * w.length + 2) := by
  induction n generalizing w rs t with
  | zero =>
    cases Option.some.inj hscan
    simp
  | succ n ih =>
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hscan
    obtain ⟨⟨r, rest⟩, h₁, ⟨rr, tail⟩, h₂, he⟩ := hscan
    cases Option.some.inj he
    obtain ⟨htail, hout⟩ := hbound a w r rest h₁
    obtain ⟨ht, hrs⟩ := ih rest h₂
    constructor
    · exact ht.trans htail
    · have hm := Nat.mul_le_mul_left n
        (show 2 * (ea a).length + 2 * rest.length + 2 ≤
          2 * (ea a).length + 2 * w.length + 2 by omega)
      simp only [List.flatten_cons, List.length_append, Nat.add_mul, Nat.one_mul]
      omega

private def start {A : Type} (p : A × Word) : Nat × State A :=
  match readUnary p.2 with
  | none => (0, none)
  | some (n, suffix) => (n, some (p.1, [], suffix))

private theorem startTime {A : Type} (ea : A → Word) :
    polyTime (wire ea (id : Word → Word)) (CountedWordLoop.encodeWith (stateWire ea)) start := by
  have ht : polyTime (wire ea (id : Word → Word)) optionalPair
      (fun p : A × Word => some (ea p.1, p.2)) :=
    reencode (wire ea (id : Word → Word)) (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  refine reencode (id : A × Word → A × Word) (fun _ => rfl) ?_
    (polyTime_comp ht TableScan.prepareTime)
  intro p
  cases h : readUnary p.2 with
  | none => simp [h, start, TableScan.prepare, CountedWordLoop.encode, CountedWordLoop.encodeWith,
      stateWire, tag]
  | some v =>
    cases v
    simp [h, start, TableScan.prepare, CountedWordLoop.encode, CountedWordLoop.encodeWith,
      stateWire, tag, wire, TableScan.state]

private def scanWith {A : Type} (one : A → Word → Option (Word × Word)) (p : A × Word) :
    Option (Word × Word) := do
  let (n, unread) ← readUnary p.2
  let (out, tail) ← readList (one p.1) n unread
  pure (out.flatten, tail)

private theorem scanWithTime {A : Type} (ea : A → Word)
    (one : A → Word → Option (Word × Word))
    (hbound : ∀ a w r t, one a w = some (r, t) →
      t.length ≤ w.length ∧ r.length ≤ 2 * (ea a).length + 2 * w.length + 2)
    (hone : polyTime (wire ea (id : Word → Word)) optionalPair
      (fun p : A × Word => one p.1 p.2)) :
    polyTime (wire ea (id : Word → Word)) optionalPair (scanWith one) := by
  let size : Polynomial Nat := X + C 2 * X * (C 4 * X + C 2)
  have hr : polyTime (CountedWordLoop.encodeWith (stateWire ea)) (stateWire ea)
      (fun p : Nat × State A => (step one)^[p.1] p.2) := by
    apply CountedWordLoop.iterateEncodedTime (stepTime ea one hone) size
    intro n s i hi
    rw [stepIterate]
    rcases s with _ | ⟨ctx, written, input⟩
    · simp [stateWire, tag]
    · cases hs : readList (one ctx) i input with
      | none => simp [hs, stateWire, tag]
      | some p =>
        obtain ⟨out, rest⟩ := p
        obtain ⟨ht, hout⟩ := scanSize ea one hbound ctx i input hs
        let N := (CountedWordLoop.encodeWith (stateWire ea) (n, some (ctx, written, input))).length
        have he : N =
            n + 1 + (2 * (ea ctx).length + 2 * written.length + input.length + 3) := by
          simp [N, CountedWordLoop.encodeWith, stateWire, wire, tag,
            TopicsUA.CSP.separatePair_length]
          omega
        have hle : out.flatten.length ≤ N * (4 * N + 2) :=
          hout.trans ((Nat.mul_le_mul_left i (by omega : 2 * (ea ctx).length +
            2 * input.length + 2 ≤ 4 * N + 2)).trans
            (Nat.mul_le_mul_right (4 * N + 2) (by omega : i ≤ N)))
        have hsize : size.eval N = N + 2 * (N * (4 * N + 2)) := by
          simp [size, Nat.mul_assoc]
        change _ ≤ size.eval N
        rw [hsize]
        simp only [Option.bind_some, hs, Option.map_some, stateWire, tag, wire, id_eq,
          List.length_cons, TopicsUA.CSP.separatePair_length, List.length_append]
        omega
  have hrun := polyTime_comp (startTime ea) hr
  have hfinish : polyTime (stateWire ea) optionalPair (fun s : State A => s.map Prod.snd) :=
    reencode (id : State A → State A) (fun _ => rfl) (fun s => by cases s <;> rfl)
      (map (second ea (wire (id : Word → Word) (id : Word → Word))))
  refine reencode (id : A × Word → A × Word) (fun _ => rfl) ?_
    (polyTime_comp hrun hfinish)
  intro p
  unfold scanWith
  simp only [Function.comp_apply, id_eq]
  cases h : readUnary p.2 with
  | none =>
    rw [show start p = (0, none) by simp [start, h]]
    rfl
  | some v =>
    obtain ⟨n, suffix⟩ := v
    rw [show start p = (n, some (p.1, [], suffix)) by simp [start, h]]
    rw [stepIterate]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hscan : readList (one p.1) n suffix with
    | none => rfl
    | some v => obtain ⟨outs, tail⟩ := v; rfl

open AffineArrayScansSpec (writeVectorBlocks)
open AffineQuotientScansSpec (writeCountedVectors)
open FrameEncoding.IndexedDomains (gather gather_scope gatherTime lookup_exact readReply_reply)

open FrameWordScansSpec (writeCounted reply)
open private emit_recordStream from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

abbrev VectorSelector := (SpaceHeader × Word) → Word → Option (Word × Word)

private abbrev profileWire : SpaceHeader × Word → Word := wire writeSpaceHeader id

abbrev countedInput : (SpaceHeader × Word) × Word → Word := wire profileWire id

private def projectVectors (select : VectorSelector)
    (p : (SpaceHeader × Word) × Word) : Option (Word × Word) := do
  let (n, _) ← readUnary p.2
  let (out, tail) ← scanWith select p
  pure (unary n ++ out, tail)

private theorem projectVectorsTime (select : VectorSelector)
    (hbound : ∀ a w r t, select a w = some (r, t) → r.length + t.length ≤ w.length)
    (hone : polyTime countedInput optionalPair (fun p : (SpaceHeader × Word) × Word =>
      select p.1 p.2)) :
    polyTime countedInput optionalPair (projectVectors select) := by
  have bnd : ∀ a w r t, select a w = some (r, t) →
      t.length ≤ w.length ∧ r.length ≤ 2 * (profileWire a).length + 2 * w.length + 2 := by
    intro a w r t h
    have h := hbound _ _ _ _ h
    omega
  have hr := scanWithTime profileWire select bnd hone
  have hc : polyTime countedInput (tag unary)
      (fun p : (SpaceHeader × Word) × Word => (readUnary p.2).map Prod.fst) :=
    polyTime_comp (second profileWire (id : Word → Word))
      (polyTime_comp unaryTime (map (first unary (id : Word → Word))))
  have hkeep := keep (identity countedInput) hc
  have hpair : polyTime (wire countedInput unary) spliceEncoding
      (fun p : ((SpaceHeader × Word) × Word) × Nat => (unary p.2, scanWith select p.1)) := by
    have hleft : polyTime (wire countedInput unary) (id : Word → Word)
        (fun p : ((SpaceHeader × Word) × Word) × Nat => unary p.2) :=
      reencode (id : ((SpaceHeader × Word) × Word) × Nat → _) (fun _ => rfl)
        (fun _ => rfl) (second countedInput unary)
    exact pair hleft (polyTime_comp (first countedInput unary) hr)
  have hsp : polyTime spliceEncoding (tag (wire (id : Word → Word) (id : Word → Word)))
      (fun p : Word × Option (Word × Word) => p.2.map fun (mid, tail) => (p.1 ++ mid, tail)) :=
    reencode (id : Word × Option (Word × Word) → _) (fun _ => rfl) (fun p => by
      rcases p with ⟨w, _ | ⟨mid, tail⟩⟩ <;> rfl) spliceTime
  have h := bindOption hkeep (polyTime_comp hpair hsp)
  refine reencode (id : (SpaceHeader × Word) × Word → (SpaceHeader × Word) × Word)
    (fun _ => rfl) ?_ h
  intro p
  cases hu : readUnary p.2 with
  | none => simp [projectVectors, hu, TimeModelSpec.optionalPair, tag]
  | some v =>
    obtain ⟨n, rest⟩ := v
    cases hs : scanWith select p <;>
      simp [projectVectors, hu, hs, TimeModelSpec.optionalPair, tag, wire]

private theorem readList_length_bound {A : Type}
    (select : A → Word → Option (Word × Word))
    (hb : ∀ a w r t, select a w = some (r, t) → r.length + t.length ≤ w.length)
    (ctx : A) (n : Nat) (input : Word) {out : List Word} {tail : Word}
    (hs : readList (select ctx) n input = some (out, tail)) :
    out.flatten.length + tail.length ≤ input.length := by
  induction n generalizing input out tail with
  | zero =>
    cases Option.some.inj hs
    simp
  | succ n ih =>
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨r, rest⟩, h₁, ⟨rs, ending⟩, h₂, he⟩ := hs
    cases Option.some.inj he
    have h₁ := hb _ _ _ _ h₁
    have h₂ := ih _ h₂
    simp only [List.flatten_cons, List.length_append] at h₂ ⊢
    omega

private theorem projectVectors_bound (select : VectorSelector)
    (hb : ∀ a w r t, select a w = some (r, t) → r.length + t.length ≤ w.length)
    (a : SpaceHeader × Word) (w r t : Word)
    (h : projectVectors select (a, w) = some (r, t)) :
    r.length + t.length ≤ w.length := by
  unfold projectVectors scanWith at h
  cases hu : readUnary w with
  | none => simp [hu] at h
  | some p =>
    obtain ⟨n, unread⟩ := p
    cases hr : readList (select a) n unread with
    | none => simp [hu, hr] at h
    | some v =>
      obtain ⟨rs, tail⟩ := v
      simp [hu, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb := readList_length_bound select hb _ _ _ hr
      rw [readUnary_exact.mp hu, List.length_append, List.length_append]
      omega

private def framedVectorList (select : VectorSelector) (ctx : SpaceHeader × Word)
    (w : Word) : Option (Word × Word) :=
  (projectVectors select (ctx, w)).map fun p => (pairWords p.1 [], p.2)

private theorem framedVectorListsTime (select : VectorSelector)
    (hb : ∀ a w r t, select a w = some (r, t) → r.length + t.length ≤ w.length)
    (hone : polyTime countedInput optionalPair (fun p : (SpaceHeader × Word) × Word =>
      select p.1 p.2)) :
    polyTime countedInput optionalPair (scanWith (framedVectorList select)) := by
  have hl : ∀ a w r t, framedVectorList select a w = some (r, t) →
      t.length ≤ w.length ∧ r.length ≤ 2 * (profileWire a).length + 2 * w.length + 2 := by
    intro a w r t h
    obtain ⟨⟨row, ending⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have h := projectVectors_bound select hb _ _ _ _ hp
    simp only [TopicsUA.CSP.pairWords_length, List.length_nil]
    omega
  have hframe : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (pairWords p.1 [], p.2)) :=
    reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl)
      (fun p => by cases p <;> rfl) (map (mapLeft frameReportTime))
  exact scanWithTime profileWire (framedVectorList select) hl
    (polyTime_comp (projectVectorsTime select hb hone) hframe)

private theorem emitTime : polyTime (id : Word → Word) id FrameWordScansSpec.emit :=
  forget FrameWordScans.emitTime

private def selectedValues (p : List Nat × Word) : Word :=
  DomainHeader.dropCounts (false :: gather (encodeRetained p.1, p.2))

private theorem selectedValuesTime :
    polyTime (wire encodeRetained (id : Word → Word)) id selectedValues := by
  have hg : polyTime (wire encodeRetained (id : Word → Word)) id
      (fun p : List Nat × Word => gather (encodeRetained p.1, p.2)) :=
    reencode (fun p : List Nat × Word => (encodeRetained p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) gatherTime
  have hd := polyTime_comp (FrameEncoding.TableReplyParts.prependTime [false]) DomainHeader.dropCountsTime
  exact polyTime_comp
    (f := fun p : List Nat × Word => gather (encodeRetained p.1, p.2))
    (g := DomainHeader.dropCounts ∘ fun w : Word => [false] ++ w) hg hd

abbrev Request := SpaceHeader × Word × Nat × List Nat × Word

/-- The old profile and mask, source count, selected ordinals, and raw value field are separate. -/
def requestWire : Request → Word :=
  wire writeSpaceHeader (wire id (wire unary (wire encodeRetained id)))

private def valuesRequest (p : Request) : (SpaceHeader × Word) × Word :=
  ((p.1, p.2.1), unary p.2.2.1 ++ p.2.2.2.2)

private theorem valuesRequestTime : polyTime requestWire countedInput valuesRequest := by
  let rest := wire unary (wire encodeRetained (id : Word → Word))
  let e := wire (id : Word → Word) rest
  have hhead := first writeSpaceHeader e
  have hrest := second writeSpaceHeader e
  have hmask := polyTime_comp hrest (first (id : Word → Word) rest)
  have hlast := polyTime_comp hrest (second (id : Word → Word) rest)
  have hcount := polyTime_comp hlast (first unary (wire encodeRetained (id : Word → Word)))
  have hc : polyTime requestWire (id : Word → Word) (fun p : Request => unary p.2.2.1) :=
    reencode (id : Request → Request) (fun _ => rfl) (fun _ => rfl) hcount
  have hw := polyTime_comp (polyTime_comp hlast
    (second unary (wire encodeRetained (id : Word → Word))))
    (second encodeRetained (id : Word → Word))
  exact pair (pair hhead hmask) (polyTime_comp (pair hc hw) joinTime)

private theorem requestOrdinalsTime :
    polyTime requestWire encodeRetained (fun p : Request => p.2.2.2.1) := by
  let w := wire encodeRetained (id : Word → Word)
  let r := wire unary w
  have h₁ := polyTime_comp (second writeSpaceHeader (wire (id : Word → Word) r))
    (second (id : Word → Word) r)
  have h₂ := polyTime_comp h₁ (second unary w)
  exact polyTime_comp h₂ (first encodeRetained (id : Word → Word))

/-- Process each original value list while retaining its count and store it as
one framed record. Indexed extraction then yields the retained owners in order. -/
def restrictValues (select : VectorSelector) (p : Request) : Word :=
  ((scanWith (framedVectorList select) (valuesRequest p)).map fun answer =>
    selectedValues (p.2.2.2.1, (FrameWordScansSpec.emit answer.1).drop 1)).getD []

theorem restrictValues_time (select : VectorSelector)
    (hb : ∀ a w r t, select a w = some (r, t) → r.length + t.length ≤ w.length)
    (hone : polyTime countedInput optionalPair (fun p : (SpaceHeader × Word) × Word =>
      select p.1 p.2)) :
    polyTime requestWire id (restrictValues select) := by
  have hscan := polyTime_comp valuesRequestTime (framedVectorListsTime select hb hone)
  have hpayload : polyTime (id : Word → Word) id (fun w => (FrameWordScansSpec.emit w).drop 1) := by
    apply reencode (id : Word → Word) (fun _ => rfl) ?_
      (polyTime_comp emitTime FrameEncoding.QueryDispatch.stripTime)
    intro w
    simp only [Function.comp_apply, id_eq, FrameWordScansSpec.emit, FrameWordScansSpec.reply]
    split <;> rfl
  have hfirst : polyTime (wire (id : Word → Word) (id : Word → Word)) id
      (fun a : Word × Word => (FrameWordScansSpec.emit a.1).drop 1) :=
    polyTime_comp (f := Prod.fst) (g := fun w : Word => (FrameWordScansSpec.emit w).drop 1)
      (first (id : Word → Word) (id : Word → Word)) hpayload
  have hm :
      polyTime optionalPair (tag (id : Word → Word))
        (Option.map fun a : Word × Word => (FrameWordScansSpec.emit a.1).drop 1) :=
    reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl) (fun _ => rfl)
      (map hfirst)
  have hwrite := polyTime_comp hscan hm
  have hselectCall : polyTime (tag (wire encodeRetained (id : Word → Word))) id
      (fun a : Option (List Nat × Word) => (a.map selectedValues).getD []) :=
    reencode (id : Option (List Nat × Word) → _) (fun a => by cases a <;> rfl)
      (fun a => by cases a <;> rfl) (runOptional selectedValuesTime)
  have hselect := polyTime_comp (keep requestOrdinalsTime hwrite) hselectCall
  refine reencode (id : Request → Request) (fun _ => rfl) ?_ hselect
  intro p
  unfold restrictValues
  simp only [Function.comp_apply]
  cases h : scanWith (framedVectorList select) (valuesRequest p) <;> simp [h]

private theorem projectVectors_exact (select : VectorSelector)
    (space : SpaceHeader) (keep : List Word) (mask : Word)
    (hselect : ∀ v tail, ValidVector space v →
      select (space, mask) (writeVectorBlocks v ++ tail) =
        some (writeVectorBlocks (keptBlocks keep v), tail))
    (vs : List (List (List Nat))) (hvs : ∀ v ∈ vs, ValidVector space v) (tail : Word) :
    projectVectors select ((space, mask), writeCountedVectors vs ++ tail) =
      some (writeCountedVectors (vs.map (keptBlocks keep)), tail) := by
  have hitems :
      readList (select (space, mask)) vs.length (vs.flatMap writeVectorBlocks ++ tail) =
        some ((vs.map (keptBlocks keep)).map writeVectorBlocks, tail) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have hv := hselect v (vs.flatMap writeVectorBlocks ++ tail) (hvs _ (by simp))
      have ht := ih (fun v hv => hvs v (by simp [hv]))
      simp [readList, List.append_assoc, hv, ht]
  have hu := readUnary_append vs.length (vs.flatMap writeVectorBlocks ++ tail)
  unfold projectVectors scanWith writeCountedVectors
  rw [List.append_assoc]
  simp only [List.flatMap_def] at hu hitems ⊢
  simp only [hu, Option.bind_eq_bind, Option.bind_some, hitems, Option.pure_def, List.length_map]

private theorem flatten_getElem?_map {A : Type} (ea : A → Word) (as : List A)
    (os : List Nat) (h : ∀ i ∈ os, i < as.length) :
    (os.mapM (fun i => (as.map ea)[i]?)).map List.flatten =
      some ((os.filterMap (fun i => as[i]?)).flatMap ea) := by
  induction os with
  | nil => rfl
  | cons i is ih =>
    have hi := h i (by simp)
    have he : as[i]? = some (as[i]'hi) := List.getElem?_eq_getElem hi
    have hs := ih (fun j hj => h j (by simp [hj]))
    simp only [List.getElem?_map] at hs ⊢
    simp only [List.mapM_cons, he, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      List.filterMap_cons, List.flatMap_cons]
    cases ht : is.mapM (fun i => as[i]?.map ea) with
    | none => simp [ht] at hs
    | some l =>
      simp only [ht, Option.map_some, Option.some.injEq] at hs
      simp [hs]

theorem restrictValues_exact (select : VectorSelector)
    (q : QuotientRecord) (ordinals : List Nat) (keep : List Word) (mask : Word)
    (hselect : ∀ v tail, ValidVector q.space v →
      select (q.space, mask) (writeVectorBlocks v ++ tail) =
        some (writeVectorBlocks (keptBlocks keep v), tail))
    (hvalues : ∀ vs ∈ q.values, ∀ v ∈ vs, ValidVector q.space v)
    (hord : ∀ i ∈ ordinals, i < q.values.length) :
    restrictValues select (q.space, mask, q.values.length, ordinals, q.valuesWord) =
      (ordinals.filterMap fun i =>
        q.values[i]?.map (fun rows => rows.map (keptBlocks keep))).flatMap writeCountedVectors := by
  let lists := q.values.map (List.map (keptBlocks keep))
  let ws := lists.map writeCountedVectors
  have hrs : readList (framedVectorList select (q.space, mask)) q.values.length q.valuesWord =
      some (ws.map (fun w => pairWords w []), []) := by
    change readList (framedVectorList select (q.space, mask)) q.values.length
      (q.values.flatMap writeCountedVectors) = _
    have recscan (vs : List (List (List (List Nat))))
        (hvs : ∀ vals ∈ vs, ∀ v ∈ vals, ValidVector q.space v) (tail : Word) :
        readList (framedVectorList select (q.space, mask)) vs.length
          (vs.flatMap writeCountedVectors ++ tail) =
        some ((vs.map (fun vs => pairWords (writeCountedVectors (vs.map (keptBlocks keep))) [])), tail) := by
      induction vs with
      | nil => rfl
      | cons vs rest ih =>
        have hr := projectVectors_exact select q.space keep mask hselect vs
          (hvs vs (by simp)) (rest.flatMap writeCountedVectors ++ tail)
        have ht := ih (fun ys hys => hvs ys (by simp [hys]))
        simp [framedVectorList, hr, ht, readList, List.append_assoc]
    simpa [ws, lists, List.map_map, Function.comp_def] using recscan q.values hvalues []
  have hscan : scanWith (framedVectorList select)
      (valuesRequest (q.space, mask, q.values.length, ordinals, q.valuesWord)) =
      some (FrameWordScans.recordStream ws, []) := by
    simp [valuesRequest, scanWith, readUnary_append, hrs, FrameWordScans.recordStream,
      List.flatMap_def]
  unfold restrictValues
  rw [hscan]
  simp only [Option.map_some, Option.getD_some, emit_recordStream, List.drop_succ_cons, List.drop_zero]
  unfold selectedValues
  change DomainHeader.dropCounts (false :: gather
    (FrameEncodingSpec.writeList unary ordinals, writeCounted ws)) = _
  rw [gather_scope]
  have hlookup :
      (ordinals.mapM (fun i =>
        FrameEncoding.IndexedDomains.readReply
          (FrameEncoding.IndexedDomains.lookup (unary i, writeCounted ws)))).map
        List.flatten =
        some ((ordinals.filterMap fun i => lists[i]?).flatMap writeCountedVectors) := by
    simp only [lookup_exact, readReply_reply, ws]
    exact flatten_getElem?_map writeCountedVectors lists ordinals (by
      simpa [lists] using hord)
  have hlist : (ordinals.filterMap fun i => lists[i]?) =
      ordinals.filterMap (fun i => q.values[i]?.map (List.map (keptBlocks keep))) := by
    simp only [lists, List.getElem?_map]
  rw [hlist] at hlookup
  unfold FrameEncoding.IndexedDomains.tableInput
  cases hraw : ordinals.mapM (fun i =>
      FrameEncoding.IndexedDomains.readReply
        (FrameEncoding.IndexedDomains.lookup (unary i, writeCounted ws))) with
  | none => simp [hraw] at hlookup
  | some bs =>
    simp only [hraw, Option.map_some, Option.some.injEq] at hlookup
    have hread := readUnary_append ordinals.length bs.flatten
    unfold DomainHeader.dropCounts
    simp only [Option.bind_eq_bind, Option.bind_some, reply, readUnary, List.append_nil, hread,
      Option.map_some, Option.getD_some]
    exact hlookup

end RestrictionValues

namespace RestrictionValues

open TimeModelSpec (Word polyTime readList unary optionalPair)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineArrayScansSpec (readResidue readResidues readVectorBlocks writeVectorBlocks)
open AffineQuotientScansSpec (QuotientRecord ValidVector writeCountedVectors)
open AffineRestrictionTimeSpec (keptBlocks)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)

open private FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- A vector uses a chart of input width zero, so every ambient row consists
of its single scalar residue. -/
def denseVector (p : SpaceHeader × Word) (input : Word) : Option (Word × Word) :=
  RestrictionDense.select ([], p.1, p.2, input)

private theorem denseVector_time :
    polyTime countedInput optionalPair
      (fun p : (SpaceHeader × Word) × Word => denseVector p.1 p.2) := by
  have hc : polyTime countedInput writeSpaceHeader
      (fun _ : (SpaceHeader × Word) × Word => ([] : SpaceHeader)) :=
    reencode countedInput (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.constantTime (writeSpaceHeader []))
  have hleft := first profileWire (id : Word → Word)
  have hspace := polyTime_comp hleft (first writeSpaceHeader (id : Word → Word))
  have hmask := polyTime_comp hleft (second writeSpaceHeader (id : Word → Word))
  have hinput := second profileWire (id : Word → Word)
  have hreq : polyTime countedInput RestrictionDense.inputWire
      (fun p : (SpaceHeader × Word) × Word => (([] : SpaceHeader), p.1.1, p.1.2, p.2)) :=
    pair hc (pair hspace (pair hmask hinput))
  exact polyTime_comp hreq RestrictionDense.select_time

private theorem readResidues_write (p : Nat) (xs : List Nat) (tail : Word)
    (hxs : ∀ x ∈ xs, x < p) :
    readResidues p xs.length (xs.flatMap unary ++ tail) = some (xs, tail) := by
  unfold readResidues
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : readResidue p (unary x ++ (xs.flatMap unary ++ tail)) =
        some (x, xs.flatMap unary ++ tail) :=
      AffineArrayScans.readResidue_exact.mpr ⟨hxs x (by simp), rfl⟩
    have hrest := ih (fun y hy => hxs y (by simp [hy]))
    simp [List.append_assoc, readList, hx, hrest]

private theorem readValidVector (space : SpaceHeader) (v : List (List Nat)) (tail : Word)
    (hv : ValidVector space v) :
    readVectorBlocks space (writeVectorBlocks v ++ tail) = some (v, tail) := by
  induction space generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x vs => contradiction
  | cons p space ih =>
    obtain ⟨p, n⟩ := p
    cases v with
    | nil => contradiction
    | cons xs vs =>
      obtain ⟨hlen, hres, hrest⟩ := hv
      have h₁ := readResidues_write p xs (writeVectorBlocks vs ++ tail) hres
      rw [hlen] at h₁
      have h₂ := ih vs hrest
      have henc : writeVectorBlocks (xs :: vs) ++ tail =
          xs.flatMap unary ++ (writeVectorBlocks vs ++ tail) := by
        simp [writeVectorBlocks, List.append_assoc]
      rw [henc]
      simp [readVectorBlocks, h₁, h₂]

theorem restrictValues_dense_time :
    polyTime requestWire id (restrictValues denseVector) :=
  restrictValues_time denseVector (fun _ _ _ _ h => RestrictionDense.select_bounds h)
    denseVector_time

theorem restrictValues_dense_exact (q : QuotientRecord) (ordinals : List Nat) (keep : List Word)
    (hkeep : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) keep q.space)
    (hvalues : ∀ vs ∈ q.values, ∀ v ∈ vs, ValidVector q.space v)
    (hord : ∀ i ∈ ordinals, i < q.values.length) :
    restrictValues denseVector (q.space, keep.flatten, q.values.length, ordinals, q.valuesWord) =
      (ordinals.filterMap fun i =>
        q.values[i]?.map (fun rows => rows.map (keptBlocks keep))).flatMap writeCountedVectors := by
  apply restrictValues_exact denseVector q ordinals keep keep.flatten _ hvalues hord
  intro v tail hv
  unfold denseVector
  rw [RestrictionDense.select_vector_agrees _ _ _ hkeep, readValidVector _ _ _ hv]
  rfl

end RestrictionValues


section QuotientOutput
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)

private theorem selectionValues_time (m : Nat) :
    polyTime (selectionWord m) id
      (fun s : Selection m => (restrictRecord s.val.1.val s.val.2).valuesWord) := by
  let qwire := viewWord m
  let source := paired qwire encodeRetained
  have hview := firstTime qwire encodeRetained
  have hord := secondTypedTime qwire encodeRetained
  have hspace := polyTime_comp hview (spaceField_time m)
  have hvalues := polyTime_comp hview (valuesField_time m)
  have hcount := polyTime_comp hview (ownerCount_time m)
  have hmask : polyTime source id
      (fun p : View m × List Nat => membershipBits (p.2, p.1.val.owners)) := by
    exact reencode (fun p : View m × List Nat => (p.1.val, p.2))
      (fun _ => rfl) (fun _ => rfl) maskFromParts_time
  have hrequest : polyTime source RestrictionValues.requestWire
      (fun p : View m × List Nat =>
        (p.1.val.space, membershipBits (p.2, p.1.val.owners), p.1.val.values.length, p.2,
          p.1.val.valuesWord)) :=
    pairTime hspace (pairTime hmask (pairTime hcount (pairTime hord hvalues)))
  refine reencode (Subtype.val : Selection m → View m × List Nat) (fun _ => rfl)
    ?_ (polyTime_comp hrequest RestrictionValues.restrictValues_dense_time)
  intro s
  let q := s.val.1.val
  let ordinals := s.val.2
  let bits := retainedPositions q.space q.owners ordinals
  have hq : q.Valid m := s.val.1.property
  have hm : bits.flatten = membershipBits (ordinals, q.owners) :=
    membershipBits_blocks q ordinals hq.2.1
  have hkeep : List.Forall₂ (fun (b : Word) (pn : Nat × Nat) => b.length = pn.2) bits q.space :=
    retainedPositions_counts q ordinals hq.2.1
  change (restrictRecord q ordinals).valuesWord =
    RestrictionValues.restrictValues RestrictionValues.denseVector
      (q.space, membershipBits (ordinals, q.owners), q.values.length, ordinals, q.valuesWord)
  rw [← hm, RestrictionValues.restrictValues_dense_exact q ordinals bits hkeep hq.2.2.2 s.property]
  rfl

private theorem quotientSelection_time (m : Nat)
    (hprefix : polyTime (selectionWord m) id
      (fun s : Selection m =>
        writeSpaceHeader (restrictRecord s.val.1.val s.val.2).space ++
          (restrictRecord s.val.1.val s.val.2).ownerWord)) :
    polyTime (selectionWord m) id (fun s : Selection m => (restrictRecord s.val.1.val s.val.2).encode) := by
  have h := polyTime_comp (pairTime hprefix (selectionValues_time m)) concatTime
  refine reencode (id : Selection m → Selection m) (fun _ => rfl) ?_ h
  intro s
  simp [AffineQuotientScansSpec.QuotientRecord.encode, Function.comp_def, List.append_assoc]

end QuotientOutput

namespace RetainedHeader

open private AffineHeaderScans.readHeaderEntry_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private emit_recordStream from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

open AffineHeaderScansSpec (readHeaderEntry writeHeaderEntry)

private def positive (pn : Nat × Nat) : Bool := pn.2 != 0

private def report (pn : Nat × Nat) : Word :=
  if positive pn then pairWords (writeHeaderEntry pn) [] else []

private def readOne (_ : Unit) (w : Word) : Option (Word × Word) :=
  (readHeaderEntry w).map fun p => (report p.1,p.2)

private theorem headerEntry_time :
    polyTime (id : Word → Word) (tagged (paired (paired unary unary) id)) readHeaderEntry := by
  let stage := paired unary (paired unary (id : Word → Word))
  let rest := secondTypedTime unary (id : Word → Word)
  have hs : polyTime (paired unary id) (tagged stage)
      (fun p : Nat × Word => (readUnary p.2).map fun v => (p.1,v)) :=
    keepTime (firstTime unary (id : Word → Word)) (polyTime_comp rest unaryFieldTime)
  have hr : polyTime stage (paired (paired unary unary) (id : Word → Word))
      (fun p : Nat × Nat × Word => ((p.1,p.2.1),p.2.2)) := by
    have h := secondTypedTime unary (paired unary (id : Word → Word))
    exact pairTime (pairTime (firstTime unary (paired unary (id : Word → Word)))
      (polyTime_comp h (firstTime unary (id : Word → Word))))
      (polyTime_comp h rest)
  refine reencode id (fun _ => rfl) ?_ (bindTime unaryFieldTime (mapTime hs hr))
  intro w
  cases h : readUnary w with
  | none => simp [readHeaderEntry, h]
  | some p =>
    obtain ⟨p,w'⟩ := p
    cases hn : readUnary w' <;> simp [readHeaderEntry, h, hn]

private theorem report_time : polyTime (paired unary unary) id report := by
  let e := paired unary unary
  let second := secondTypedTime unary unary
  have hz := polyTime_comp (fanout second (constantTime e unary 0)) equalWordsTag_time
  have hc : polyTime e id (fun p : Nat × Nat => if decide (p.2 = 0) then [true] else []) := by
    refine reencode id (fun _ => rfl) ?_ hz
    rintro ⟨p, n⟩
    cases n <;> simp [Function.comp_def, unary, List.replicate_succ]
  have hbytes : polyTime e id writeHeaderEntry :=
    polyTime_comp (fanout (firstTime unary unary) second) concatTime
  have hframe := polyTime_comp hbytes FrameEncoding.RetainedPair.frameReportTime
  refine reencode id (fun _ => rfl) ?_ (chooseTime hc (constantTime e id ([] : Word)) hframe)
  intro p
  by_cases hp : p.2 = 0 <;> simp [report, positive, hp]

private theorem readOne_time :
    polyTime (paired (fun _ : Unit => ([] : Word)) id) optionalPair
      (fun p : Unit × Word => readOne p.1 p.2) := by
  have h := polyTime_comp (secondTypedTime (fun _ : Unit => ([] : Word)) (id : Word → Word))
    headerEntry_time
  have hm := pairTime (polyTime_comp (firstTime (paired unary unary) (id : Word → Word)) report_time)
    (secondTypedTime (paired unary unary) (id : Word → Word))
  refine reencode id (fun _ => rfl) ?_ (mapTime h hm)
  intro p
  cases hp : readHeaderEntry p.2 <;> simp [readOne, hp, tagged, paired, FrameWordScansSpec.reply, TimeModelSpec.optionalPair]

private theorem readOne_bound (a : Unit) (w r t : Word) (h : readOne a w = some (r,t)) :
    t.length ≤ w.length ∧ r.length ≤ 2 * ([] : Word).length + 2 * w.length + 2 := by
  obtain ⟨⟨pn,rest⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have hs := AffineHeaderScans.readHeaderEntry_exact.mp hp
  change rest.length ≤ w.length ∧ (report pn).length ≤ 2 * ([] : Word).length + 2 * w.length + 2
  rw [hs, List.length_append]
  constructor
  · omega
  · by_cases hn : positive pn
    · simp [report, hn, TopicsUA.CSP.pairWords_length]
      omega
    · simp [report, hn]

private theorem scan_exact (header : SpaceHeader) :
    RestrictionValues.scanWith readOne ((),writeSpaceHeader header) =
      some (FrameWordScans.recordStream ((header.filter positive).map writeHeaderEntry), []) := by
  have h (hs : SpaceHeader) :
      readList (readOne ()) hs.length (hs.flatMap writeHeaderEntry) =
        some (hs.map report, []) := by
    induction hs with
    | nil => rfl
    | cons pn hs ih =>
      have hread : readHeaderEntry (writeHeaderEntry pn ++ hs.flatMap writeHeaderEntry) =
          some (pn, hs.flatMap writeHeaderEntry) := AffineHeaderScans.readHeaderEntry_exact.mpr rfl
      simp [readList, readOne, hread, ih]
  have hf (hs : SpaceHeader) :
      (hs.map report).flatten = FrameWordScans.recordStream ((hs.filter positive).map writeHeaderEntry) := by
    induction hs with
    | nil => rfl
    | cons pn hs ih =>
      cases hb : positive pn <;> simp [report, hb, FrameWordScans.recordStream,
        show (hs.map report).flatten = _ from ih]
  simp [RestrictionValues.scanWith, writeSpaceHeader, readUnary_encode, h, hf]

private theorem filtered_time :
    polyTime writeSpaceHeader writeSpaceHeader (fun h => h.filter positive) := by
  let ctx := fun _ : Unit => ([] : Word)
  have hs := RestrictionValues.scanWithTime (A := Unit) ctx readOne readOne_bound readOne_time
  have hp : polyTime writeSpaceHeader (paired ctx id)
      (fun h : SpaceHeader => ((),writeSpaceHeader h)) :=
    reencode writeSpaceHeader (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [false])
  have hscan := polyTime_comp hp hs
  have hemit := forget FrameWordScans.emitTime
  have hdrop := FrameEncoding.QueryDispatch.stripTime
  have hp := polyTime_comp hemit (polyTime_comp hdrop
    (polyTime_comp FrameEncoding.CountedRecords.flattenTime hdrop))
  have hf : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map fun v => FrameEncoding.QueryDispatch.strip (FrameEncoding.CountedRecords.flatten
        (FrameEncoding.QueryDispatch.strip (FrameWordScansSpec.emit v.1)))).getD []) := by
    refine reencode id (fun p => by cases p <;> rfl) (fun _ => rfl)
      (stripTime (polyTime_comp (firstTime (id : Word → Word) (id : Word → Word)) hp))
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp hscan hf)
  intro header
  simp only [Function.comp_apply, id_eq, scan_exact, Option.map_some, Option.getD_some]
  rw [emit_recordStream]
  change writeSpaceHeader (header.filter positive) =
    FrameEncoding.QueryDispatch.strip
      (FrameEncoding.CountedRecords.flatten
        (FrameWordScansSpec.writeCounted ((header.filter positive).map writeHeaderEntry)))
  rw [FrameEncoding.CountedRecords.flatten_writeCounted]
  simp [FrameEncoding.QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument,
    writeSpaceHeader, List.flatMap_def]

private def count (header : SpaceHeader) (mask : List Word) : SpaceHeader :=
  (header.zip mask).map fun (pn,bits) => (pn.1,(bits.filter id).length)

private theorem header_exact (header : SpaceHeader) (mask : List Word)
    (h : List.Forall₂ (fun (b : Word) (p : Nat × Nat) => b.length = p.2) mask header) :
    AffineArrayScansSpec.eliminationChartHeader header mask.flatten = some (count header mask, []) := by
  induction h with
  | nil => rfl
  | @cons bits pn mask header hlen hrel ih =>
    obtain ⟨p,n⟩ := pn
    have hs : TimeModelSpec.splitPrefix n (bits ++ mask.flatten) = some (bits,mask.flatten) := by
      exact splitPrefix_exact.mpr ⟨hlen,rfl⟩
    simp [AffineArrayScansSpec.eliminationChartHeader, hs, ih, count]

private theorem filter_count (header : SpaceHeader) (mask : List Word) :
    (count header mask).filter positive =
      (header.zip mask).filterMap fun ((p,_), bits) =>
        let n := (bits.filter id).length
        if n = 0 then none else some (p,n) := by
  unfold count
  induction (header.zip mask) with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨⟨p,n⟩,bits⟩ := item
    by_cases h : (bits.filter id).length = 0
    · simp only [List.map_cons, List.filter_cons, List.filterMap_cons, positive,
        bne_iff_ne, decide_not, Prod.snd, h, ↓reduceIte, ne_self_iff_false, ite_false, ih]
    · simp only [List.map_cons, List.filter_cons, List.filterMap_cons, positive,
        bne_iff_ne, decide_not, Prod.snd, ite_eq_left h, ite_eq_right h, ih]

private theorem selectedHeader_time :
    polyTime (paired writeSpaceHeader id) id (fun p : SpaceHeader × Word =>
      ((AffineArrayScansSpec.eliminationChartHeader p.1 p.2).map
        (fun q => writeSpaceHeader (q.1.filter positive))).getD []) := by
  let em := tagged (paired writeSpaceHeader id)
  have h : polyTime (paired writeSpaceHeader id) em
      (fun p : SpaceHeader × Word => AffineArrayScansSpec.eliminationChartHeader p.1 p.2) := by
    refine reencode id (fun _ => rfl) ?_ AffineArrayScans.FreeMaskScan.eliminationChartHeader_time
    intro p
    change em (AffineArrayScansSpec.eliminationChartHeader p.1 p.2) =
      AffineArrayScans.FreeMaskScan.outputWord (AffineArrayScansSpec.eliminationChartHeader p.1 p.2)
    cases AffineArrayScansSpec.eliminationChartHeader p.1 p.2 <;> rfl
  have hf := polyTime_comp (firstTime writeSpaceHeader (id : Word → Word)) filtered_time
  exact polyTime_comp h (stripTime (asWordTime hf))

end RetainedHeader


section OwnerExact
open AffineHeaderScansSpec (SpaceHeader)

private theorem keepPositions_filter_nat (p : Nat → Bool) (owners : List Nat) :
    keepPositions (owners.map p) owners = owners.filter p := by
  induction owners with
  | nil => rfl
  | cons o os ih =>
    cases h : p o <;> simp [keepPositions, h, ← ih]

private theorem keptOwnerBlocks_flat (p : Nat → Bool) (blocks : List (List Nat)) :
    (keptBlocks (blocks.map (List.map p)) blocks).flatten = (blocks.flatten).filter p := by
  induction blocks with
  | nil => rfl
  | cons os rest ih =>
    cases h : (os.map p).any id
    · have hnil : os.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro o ho
        have hfalse := List.any_eq_false.mp h (p o) (List.mem_map_of_mem ho)
        exact hfalse
      simpa only [keptBlocks, List.map_cons, List.zip_cons_cons, List.filterMap_cons,
        h, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.filter_append,
        hnil, List.nil_append] using ih
    · simp only [keptBlocks, List.map_cons, List.zip_cons_cons, List.filterMap_cons, h,
        ↓reduceIte, List.flatten_cons, List.filter_append, keepPositions_filter_nat]
      rw [← ih]
      rfl

private theorem restrictedOwners_exact (q : QuotientRecord) (ordinals : List Nat)
    (hlen : q.owners.length = (q.space.map Prod.snd).sum) :
    (restrictRecord q ordinals).owners.flatMap unary =
      ownerOrdinals (ordinals, q.owners) := by
  change
    (((keptBlocks (retainedPositions q.space q.owners ordinals)
      (ownerBlocks q.space q.owners)).flatten.map ordinals.idxOf).flatMap unary) = _
  rw [retainedPositions, keptOwnerBlocks_flat, ownerBlocks_flat_exact _ _ hlen]
  simp only [List.flatMap_map, Function.comp_def, ownerOrdinals, OwnerRank.lookup]
  induction q.owners with
  | nil => rfl
  | cons o os ih =>
    by_cases h : o ∈ ordinals
    · have hh : ordinals.contains o = true := by simpa using h
      simp only [List.filter_cons, hh, ↓reduceIte, List.flatMap_cons, h,
        Option.map_some, Option.getD_some, ih]
    · have hh : ordinals.contains o = false := by simpa using h
      simp only [List.filter_cons, hh, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, h,
        Option.map_none, Option.getD_none, List.nil_append, ih]

private theorem restrictedValues_count (q : QuotientRecord) (ordinals : List Nat)
    (hord : ∀ i ∈ ordinals, i < q.values.length) :
    (restrictRecord q ordinals).values.length = ordinals.length := by
  unfold restrictRecord
  simp only
  apply List.filterMap_length_eq_length.mpr
  intro i hi
  rw [List.getElem?_eq_getElem (hord i hi)]
  rfl

end OwnerExact


private theorem restrictChartPayload_time (m : Nat) :
    polyTime (chartInputWord m) id (restrictChartPayload m) := by
  let chartTail := paired encodeRetained (id : Word → Word)
  let qwire := viewWord m
  have hq := firstTime qwire chartTail
  have htail := secondTypedTime qwire chartTail
  have hs := polyTime_comp hq (spaceField_time m)
  have ho := polyTime_comp htail (firstTime encodeRetained id)
  have hc := polyTime_comp htail (secondTypedTime encodeRetained id)
  have hm : polyTime (paired qwire encodeRetained) id
      (fun p : View m × List Nat => membershipBits (p.2, p.1.val.owners)) :=
    reencode (fun p : View m × List Nat => (p.1.val,p.2))
      (fun _ => rfl) (fun _ => rfl) maskFromParts_time
  have hmask := polyTime_comp (pairTime hq ho) hm
  have hi : polyTime (chartInputWord m) RestrictionDense.chartInputWire
      (fun p : View m × List Nat × Word =>
        (p.1.val.space, membershipBits (p.2.1,p.1.val.owners), p.2.2)) :=
    pairTime hs (pairTime hmask hc)
  have h := polyTime_comp hi (RestrictionDense.chartCore_time m)
  refine reencode (eb := (id : Word → Word)) id (fun _ => rfl) ?_ h
  intro p
  change restrictChartPayload m p = RestrictionDense.chartCore m
    (p.1.val.space, membershipBits (p.2.1,p.1.val.owners), p.2.2)
  have hlen := p.1.property.2.1
  rw [← membershipBits_blocks _ _ hlen]
  rw [RestrictionDense.chartCore_agrees _ _ _ _ (retainedPositions_counts _ _ hlen)]
  unfold restrictChartPayload
  cases hr : readChartWord m p.1.val.space p.2.2 with
  | none => rfl
  | some q => cases q; rfl



private theorem selectionPrefix_time (m : Nat) :
    polyTime (selectionWord m) id (fun s : Selection m =>
      writeSpaceHeader (restrictRecord s.val.1.val s.val.2).space ++
        (restrictRecord s.val.1.val s.val.2).ownerWord) := by
  let e := paired (viewWord m) encodeRetained
  have hq := firstTime (viewWord m) encodeRetained
  have hord := secondTypedTime (viewWord m) encodeRetained
  have hs := polyTime_comp hq (spaceField_time m)
  have hm : polyTime e id
      (fun p : View m × List Nat => membershipBits (p.2,p.1.val.owners)) :=
    reencode (fun p : View m × List Nat => (p.1.val,p.2))
      (fun _ => rfl) (fun _ => rfl) maskFromParts_time
  have header := polyTime_comp (pairTime hs hm) RetainedHeader.selectedHeader_time
  have hold : polyTime (viewWord m) ordinalsPayload (fun q : View m => q.val.owners) :=
    reencode (fun q : View m => q.val) (fun _ => rfl) (fun _ => rfl) ownersFromParts_time
  have howners := polyTime_comp (pairTime hord (polyTime_comp hq hold)) ownerOrdinals_time
  have hlength : polyTime encodeRetained unary (fun ords : List Nat => ords.length) := by
    refine reencode encodeRetained (fun _ => rfl) ?_ FrameEncoding.DomainHeader.unaryPrefixTime
    intro ords
    change unary ords.length =
      FrameEncoding.DomainHeader.unaryPrefix (unary ords.length ++ ordinalsPayload ords)
    simp [FrameEncoding.DomainHeader.unaryPrefix, readUnary_encode]
  have hownerWord := polyTime_comp (fanout (polyTime_comp hord hlength) howners) concatTime
  refine reencode (Subtype.val : Selection m → View m × List Nat) (fun _ => rfl) ?_
    (polyTime_comp (fanout header hownerWord) concatTime)
  intro s
  let q := s.val.1.val
  let ords := s.val.2
  let keep := retainedPositions q.space q.owners ords
  have hq := s.val.1.property.2.1
  have hm := membershipBits_blocks q ords hq
  have hc := RetainedHeader.header_exact q.space keep (retainedPositions_counts q ords hq)
  change writeSpaceHeader (restrictRecord q ords).space ++ (restrictRecord q ords).ownerWord =
    ((AffineArrayScansSpec.eliminationChartHeader q.space (membershipBits (ords,q.owners))).map
      (fun r => writeSpaceHeader (r.1.filter RetainedHeader.positive))).getD [] ++
      (unary ords.length ++ ownerOrdinals (ords,q.owners))
  rw [← hm, hc]
  simp only [Option.map_some, Option.getD_some, RetainedHeader.filter_count,
    AffineQuotientScansSpec.QuotientRecord.ownerWord,
    restrictedValues_count q ords s.property, restrictedOwners_exact q ords hq]
  rfl

open AffineQuotientScansSpec (QuotientHeaderReplyTime ReadQuotientPartsTime
  ReadQuotientWordExact ReadQuotientWordSound ReadQuotientWordTime)

/-- Conditional timing derivation for complete quotient restriction. -/
theorem restrictQuotientWord_time_conditional
    (_ : QuotientHeaderReplyTime) (parts : ReadQuotientPartsTime)
    (exactReader : ReadQuotientWordExact) (_ : ReadQuotientWordSound)
    (_ : ReadQuotientWordTime) : RestrictQuotientWordTime := by
  intro m _
  exact restrictQuotient_of_selection_time m exactReader parts
    (quotientSelection_time m (selectionPrefix_time m))

/-- Conditional timing derivation for dense chart restriction. -/
theorem restrictChartWord_time_conditional
    (_ : QuotientHeaderReplyTime) (parts : ReadQuotientPartsTime)
    (exactReader : ReadQuotientWordExact) (_ : ReadQuotientWordSound)
    (_ : ReadQuotientWordTime) : RestrictChartWordTime := by
  intro m _
  exact restrictChart_of_payload_time m exactReader parts (restrictChartPayload_time m)

end TopicsUA.CSP.Runtime.AffineRestrictionTime

theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTime».«restrictChartWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTimeSpec».«RestrictChartWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTime».«restrictChartWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTime».«restrictQuotientWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTimeSpec».«RestrictQuotientWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRestrictionTime».«restrictQuotientWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
