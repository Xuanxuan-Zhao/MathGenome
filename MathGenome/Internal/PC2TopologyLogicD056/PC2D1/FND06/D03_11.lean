import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ProgramFamily
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankMaps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_11
open FND05 Lightface SequenceTrees StringCodes C05_01 C05_02 RankMaps
open FND04.PairData FND04.Pair Oracle OracleBlocks
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u

theorem universal : Expected.universal.{u} :=
  ⟨ProgramFamily.universalFamily, ProgramFamily.presented, ProgramFamily.specialization⟩

private def rooted (T : SequenceTrees.Tree ℕ) : Rooted :=
  ⟨⟨{s | s = [] ∨ s ∈ T.val}, by
    intro s t h ht
    rcases ht with rfl | ht
    · exact Or.inl (by simpa using h)
    · exact Or.inr (T.property h ht)⟩, Or.inl rfl⟩

private theorem paths (T : SequenceTrees.Tree ℕ) :
    (body (rooted T).val).Nonempty ↔ (body T).Nonempty := by
  constructor
  · rintro ⟨w,h⟩
    have hs (n : ℕ) : SequenceTrees.initial w (n+1) ∈ T.val :=
      (show SequenceTrees.initial w (n+1) = [] ∨ _ from h (n+1)).resolve_left
        (by simp [SequenceTrees.initial])
    refine ⟨w,fun n => ?_⟩
    cases n with
    | zero => simpa [SequenceTrees.initial] using T.property List.nil_prefix (hs 0)
    | succ n => exact hs n
  · rintro ⟨w,h⟩
    exact ⟨w,fun n => Or.inr (h n)⟩

variable {α : Type} {E : Env α}
private def Reads (E : Env α) (T : α → Rooted) :=
  ∀ s : α → Node, C E (fun a => code (s a)) → Test E (fun a => s a ∈ (T a).val.val)

private theorem readRoot {T : α → SequenceTrees.Tree ℕ}
    (h : ∀ q, C E q → Test E (fun a => decode (q a) ∈ (T a).val)) :
    Reads E (fun a => rooted (T a)) := by
  intro s hs
  apply C.eq (Test.imp (C.not (eqTest hs (C.const _ 0))) (h _ hs))
  intro a
  apply truthEq
  change (¬ code (s a) = code [] → decode (code (s a)) ∈ (T a).val) ↔
    s a = [] ∨ s a ∈ (T a).val
  rw [codeInj.eq_iff,decode_code]
  tauto

private theorem edge {T : α → Rooted} (h : Reads E T) {u s : α → Node}
    (hu : C E (fun a => code (u a))) (hs : C E (fun a => code (s a))) :
    Test E (fun a => Child (T a) (u a) (s a)) := by
  have i := hu.bin (hs.map length_pr) read_pr
  have v := hs.bin (i.bin (C.const _ 0) cons_pr) concat_pr
  refine C.and (h _ hu) ?_
  apply C.eq (eqTest hu v)
  intro a
  apply truthEq
  change code (u a) = concat (code (s a))
    (code [read (code (u a)) (length (code (s a)))]) ↔ ∃ j, u a = s a ++ [j]
  rw [concat,decode_code,decode_code,codeInj.eq_iff,length_code,read_code]
  constructor
  · exact fun e => ⟨_,e⟩
  · rintro ⟨j,hj⟩
    simp [hj,List.getD]

private def checkMap (b : Bool) (S T : Rooted) (f : Node → Node) (q : ℕ) :=
  let s := decode (fstT q)
  let u := decode (sndT q)
  (if b then Child T (f []) [] else f [] = []) ∧
  (s ∈ S.val.val → f s ∈ T.val.val) ∧ (Child S u s → Child T (f u) (f s))

private def asMap (w : Baire) (s : Node) : Node := decode (w (code s))

private theorem checkIff (b : Bool) (S T : Rooted) :
    (if b then Strict S T else Weak S T) ↔ ∃ w, ∀ q, checkMap b S T (asMap w) q := by
  have aux : (if b then Strict S T else Weak S T) ↔
      ∃ f, Preserves S T f ∧ (if b then Child T (f []) [] else f [] = []) := by
    cases b <;> rfl
  rw [aux]
  constructor
  · rintro ⟨f,⟨h,k⟩,p⟩
    refine ⟨fun q => code (f (decode q)),?_⟩
    have e : asMap (fun q => code (f (decode q))) = f := by funext s; simp [asMap]
    rw [e]
    exact fun _ => ⟨p,h _,k _ _⟩
  · rintro ⟨w,h⟩
    have t (s u : Node) := h (pairT (code s) (code u))
    simp only [checkMap,Machine.left,Machine.right,decode_code] at t
    exact ⟨asMap w,⟨fun s => (t s []).2.1,fun u s => (t s u).2.2⟩,(t [] []).1⟩

private theorem checkTest (b : Bool) {S T : α → Rooted} (hs : Reads E S) (ht : Reads E T)
    {w : α → Baire} (hw : RC E w) {q} (hq : C E q) :
    Test E (fun a => checkMap b (S a) (T a) (asMap (w a)) (q a)) := by
  have dec {v} (hv : C E v) : C E (fun a => code (decode (v a))) :=
    hv.eq fun _ => (code_decode _).symm
  have img {s : α → Node} (h : C E (fun a => code (s a))) :
      C E (fun a => code (asMap (w a) (s a))) := dec (hw.atIndex h)
  have nil : C E (fun _ => code []) := C.const _ 0
  have i := dec hq.left
  have j := dec hq.right
  refine C.and ?_ (C.and ((hs _ i).imp (ht _ (img i)))
    ((edge hs j i).imp (edge ht (img j) (img i))))
  cases b
  · apply C.eq (eqTest (img nil) nil)
    intro a
    exact truthEq codeInj.eq_iff
  · exact edge ht (img nil) nil

private abbrev Args := Numbers 2 × Reals 2
private def lifted (S : ℕ → Baire → Rooted) (a : Args) := S (a.1 1) (a.2 1)

private theorem comparison (z : Base) (b : Bool) (S T : ℕ → Baire → Rooted)
    (hs : Reads (ctx z 2 2) (lifted S)) (ht : Reads (ctx z 2 2) (lifted T)) :
    Sigma11 (m := 1) (r := 1) z (fun a x =>
      if b then Strict (S (a 0) (x 0)) (T (a 0) (x 0))
      else Weak (S (a 0) (x 0)) (T (a 0) (x 0))) := by
  let R : Lightface.Relation 2 2 := fun a x =>
    checkMap b (S (a 1) (x 1)) (T (a 1) (x 1)) (asMap (x 0)) (a 0)
  have h : Arithmetic z R :=
    testArith (checkTest b hs ht (parts z 2 2 0) (headTail z 1 2).1)
  refine ⟨_,allArith h,fun a x => ?_⟩
  simpa only [R,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
    Fin.cons_zero,Fin.cons_succ] using checkIff b (S (a 0) (x 0)) (T (a 0) (x 0))

private theorem indexReads (z : Base) (S : ℕ → SequenceTrees.Tree ℕ) (d : ℕ)
    (p : ∀ i q, truth (decode q ∈ (S i).val) ∈ phi d (oracle z) (pairT i q)) :
    Reads (ctx z 2 2) (lifted (fun i _ => rooted (S i))) := by
  let D := ctx z 2 2
  have hz : RC D (fun _ => characteristic (oracle z)) := by
    apply ((C.last D).map Primrec.nat_double).query.eq
    intro a
    simp [D,ctx,Env.more,inputOracle,characteristic,evenBit]
  have hi : C D (fun a => a.1 1) :=
    (headTail z 1 2).2.eq fun a => by simp [num,List.ofFn_succ,tupleT,Fin.tail]
  apply readRoot (T := fun a : Args => S (a.1 1))
  intro q hq
  exact (C.const D d).simulate (hi.pair hq) (Y := fun _ => oracle z) hz
    (fun a => p _ _)

open private nodeTruth from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_02

private theorem pointReads (z : Base) (T : Baire → SequenceTrees.Tree ℕ) (d : ℕ)
    (p : ∀ y q, D03_02.treeName (T y) q ∈ phi d (inputOracle z (one y)) (pairT 0 q)) :
    Reads (ctx z 2 2) (lifted (fun _ y => rooted (T y))) := by
  let D := ctx z 2 2
  have hx : RC D (fun a => real (one (a.2 1))) :=
    combine (x := fun a : Args => one (a.2 1)) (fun _ => parts z 2 2 1)
  have hy := joinRead (E := D) (Z := fun _ => oracle z) (w := fun a => real a.2)
    (fun _ => rfl) hx
  apply readRoot (T := fun a : Args => T (a.2 1))
  intro q hq
  have hc := (C.const D d).simulate ((C.const D 0).pair hq) hy
    (fun a => p (a.2 1) (q a))
  exact hc.eq (fun a => (nodeTruth (T (a.2 1)) (q a)).symm)

private theorem slice {X : Type u} {z : Base} {c : X → Baire} {B : ℕ → Set X}
    (h : UniformOn z c B) (n : ℕ) : Presented.SigmaOn z c (B n) := by
  obtain ⟨P,hp,p⟩ := h
  refine ⟨_,mapSigma (m := 0) (r := 1) hp (fun _ _ => one n) (fun _ x => one (x 0))
    (C.const _ (num (one n))) ?_,p n⟩
  exact combine (x := fun a : Numbers 0 × Reals 1 => one (a.2 0)) (fun _ => parts z 0 1 0)

private theorem opposite (S T : Rooted) (hs : ¬ (body S.val).Nonempty) :
    ¬ Weak S T ↔ Strict T S := by
  rw [strict_iff T S hs]
  by_cases ht : (body T.val).Nonempty
  · simp [ht,(into_branch S T ht).1]
  · simp [weak_iff S T ht,ht,hs]

theorem reflection : Expected.reflection.{u} := by
  intro X z c Φ hΦ A hA ha
  obtain ⟨P,hp,p⟩ := hA
  obtain ⟨T,t,d,hd⟩ := (D03_02.projection.1 z P hp).2
  obtain ⟨S,⟨e,he⟩,_,bad⟩ := D03_02.indices z
  let L := fun i => rooted (S i)
  let R := fun y => rooted (T Fin.elim0 (one y))
  have l := indexReads z S e he
  have r := pointReads z (fun y => T Fin.elim0 (one y)) d
    (fun y q => hd Fin.elim0 (one y) q)
  have spec (x : X) : x ∈ A ↔ (body (R (c x)).val).Nonempty :=
    (p x).trans ((t Fin.elim0 (one (c x))).trans (paths _).symm)
  let B := fun n => {x : X | Weak (L n) (R (c x))}
  let F := fun n => {x : X | Strict (R (c x)) (L n)}
  have hb : UniformOn z c B :=
    ⟨_,comparison z false (fun i _ => L i) (fun _ y => R y) l r,fun _ _ => Iff.rfl⟩
  have hf : UniformOn z c F :=
    ⟨_,comparison z true (fun _ y => R y) (fun i _ => L i) r l,fun _ _ => Iff.rfl⟩
  have sub (n) : A ⊆ B n := fun x hx => (into_branch _ _ ((spec x).mp hx)).1
  have good : ∃ n, WellFoundedTree (S n) ∧ Φ (B n) := by
    by_contra hn
    apply bad
    apply sigmaEq (hΦ B hb)
    intro a _
    change ¬ Φ (B (a 0)) ↔ WellFoundedTree (S (a 0))
    constructor
    · intro h
      change ¬ (body (S (a 0))).Nonempty
      intro hpath
      have eq : B (a 0) = A := by
        apply Set.Subset.antisymm _ (sub _)
        intro x hx
        apply (spec x).mpr
        by_contra ht
        exact ((weak_iff _ _ ht).mp hx).1 ((paths _).mpr hpath)
      exact h (eq.symm ▸ ha)
    · exact fun hw h => hn ⟨_,hw,h⟩
  obtain ⟨n,hw,h⟩ := good
  refine ⟨B n,sub n,⟨slice hb n,?_⟩,h⟩
  have eq : (B n)ᶜ = F n := by
    ext x
    exact opposite (L n) (R (c x)) (fun p => hw ((paths _).mp p))
  unfold Presented.PiOn
  rw [eq]
  exact slice hf n

end
end PC2D1.FND06.D03_11
