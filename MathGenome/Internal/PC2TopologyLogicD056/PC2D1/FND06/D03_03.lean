import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CodePullback
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_05

import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_03
open FND05 Lightface SequenceTrees BorelSyntax CodePullback FastCodes C05_01
open private firstDigit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_05
noncomputable section
universe u v

theorem separation : D03_03.Expected.separation.{u} := by
  intro X t z D h A B ha hb hd
  let U := Presented.canonical D '' A
  let V := Presented.canonical D '' B
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro p ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have eq : y = x := FastCodes.unique (D := D) (k := .canon)
      (p := Presented.canonical D x) e rfl
    exact Set.disjoint_left.mp hd hx (eq ▸ hy)
  obtain ⟨T,ht,hs⟩ := C05_04.separation.2 z U V
    ((sigmaImage (.inl h) .canon A).mp ha) ((sigmaImage (.inl h) .canon B).mp hb) dis
  obtain ⟨R,hr⟩ := (CodePullback.translation D h T).1
  refine ⟨R,?_⟩
  rw [hr]
  exact ⟨fun x hx => ht ⟨x,hx,rfl⟩,Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp hs hx ⟨x,hy,rfl⟩⟩

theorem codes : D03_03.Expected.codes.{u} := by
  intro X t z D h A
  constructor
  · rintro ⟨T,rfl⟩
    obtain ⟨R,hr⟩ := (CodePullback.translation D h T).2
    apply (deltaNames (.inl h) .arbitrary _).mpr
    exact ⟨_,(C05_04.suslinKleene z (denotes R)).mp ⟨R,rfl⟩,fun x p hp => (hr x p hp).symm⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨T,ht,hs⟩ := separation z D h A Aᶜ ha hb disjoint_compl_right
    exact ⟨T,Set.Subset.antisymm (fun x hx => by
      by_contra hn
      exact Set.disjoint_left.mp hs hx hn) ht⟩

theorem numbers : D03_03.Expected.numbers := by
  refine ⟨C05_01.numbers,?_⟩
  intro m r z P h
  obtain ⟨a,b⟩ := C05_01.numbers z P
  exact ⟨⟨(a h.1).1,(b h.2).1⟩,⟨(a h.1).2,(b h.2).2⟩⟩

variable {z : Base} {m r n t : ℕ}

private theorem recMap (f : Args m r → Numbers n) (g : Args m r → Reals t)
    (hf : C (ctx z m r) (fun a => num (f a)))
    (hg : ∀ i, RC (ctx z m r) (fun a => g a i)) :
    RecursiveMap (m := m) (r := r) (n := n) (t := t) z
      (fun a x => f (a,x)) (fun a x => g (a,x)) := by
  obtain ⟨e,he⟩ := hf.program
  obtain ⟨d,hd⟩ := C.program (combine (x := g) hg)
  exact ⟨⟨e,fun a x => he (a,x)⟩,⟨d,fun a x i => hd ((a,x),i)⟩⟩

private theorem noNums (z m r) :
    C (ctx z m r) (fun _ => num (m := 0) Fin.elim0) := C.const _ _

theorem integers : D03_03.Expected.integers := by
  refine ⟨C05_05.integerSets,C05_05.reals,?_⟩
  intro z A
  let U : Set Baire := {p | p 0 ∈ A}
  have e : (∃ T : Code z, ∀ p : Baire, p ∈ denotes T ↔ p 0 ∈ A) ↔
      ∃ T : Code z, denotes T = U := by
    exact ⟨fun ⟨T,h⟩ => ⟨T,Set.ext h⟩,fun ⟨T,h⟩ => ⟨T,fun p => by rw [h]; rfl⟩⟩
  rw [e,C05_04.suslinKleene]
  constructor
  · intro h
    have g := recMap (t := 1) (fun _ => Fin.elim0) (fun a _ => fun _ => a.1 0)
      (noNums z 1 0) (fun _ => (headTail z 0 0).1.lift)
    exact ⟨sigmaPre _ _ g h.1,sigmaPre _ _ g h.2⟩
  · exact firstDigit z A

private theorem sigmaProject {X : Type u} (c : X → Baire) {B : Set X}
    {G : Lightface.Relation 0 2} {P : Lightface.Relation 0 1}
    (hg : Sigma11 z G) (hp : Sigma11 z P)
    (e : ∀ x, x ∈ B ↔ ∃ p, G Fin.elim0 ![p,c x] ∧ P Fin.elim0 (fun _ => p)) :
    Presented.SigmaOn z c B := by
  have g := recMap (t := 1) (fun _ => Fin.elim0) (fun a _ => a.2 0)
    (noNums z 0 2) (fun _ => parts z 0 2 0)
  have h := (C05_01.finite z _ _ hg (sigmaPre _ _ g hp)).1
  refine ⟨_,C05_01.projection z _ h,fun x => (e x).trans ?_⟩
  apply exists_congr
  intro p
  have eq : ![p,c x] = (Fin.cons p (fun _ => c x) : Reals 2) := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  rfl

private theorem both {X : Type u} {Y : Type v} {c : X → Baire} {d : Y → Baire}
    {f : X → Y} (h : ∀ A, Presented.SigmaOn z d A → Presented.SigmaOn z c (f ⁻¹' A))
    (A : Set Y) :
    (Presented.SigmaOn z d A → Presented.SigmaOn z c (f ⁻¹' A)) ∧
    (Presented.PiOn z d A → Presented.PiOn z c (f ⁻¹' A)) ∧
    (Presented.DeltaOn z d A → Presented.DeltaOn z c (f ⁻¹' A)) :=
  ⟨h A,h Aᶜ,fun g => ⟨h A g.1,h Aᶜ g.2⟩⟩

theorem substitution : D03_03.Expected.substitution.{u,v} := by
  intro X Y z c d f G hg he A
  apply both (f := f)
  rintro B ⟨P,hp,e⟩
  apply sigmaProject c hg.1 hp
  intro x
  simp only [he,exists_eq_left,Set.mem_preimage]
  exact e (f x)

theorem presentedSubstitution : D03_03.Expected.presentedSubstitution.{u,v} := by
  intro X tx Y ty z D E av f G hg he A
  apply both (c := Presented.canonical D) (d := Presented.canonical E) (f := f)
  intro B hb
  apply sigmaProject _ hg.1 ((sigmaImage av .canon B).mp hb)
  intro x
  constructor
  · intro hx
    exact ⟨_,(he x (f x)).mpr rfl,f x,hx,rfl⟩
  · rintro ⟨p,hp,y,hy,hy'⟩
    change Presented.canonical E y = p at hy'
    subst p
    exact Set.mem_preimage.mpr (((he x y).mp hp).symm ▸ hy)

/-- Check the candidate oracle one digit at a time with a single uniform graph test. -/
theorem singletonSigma {x : Baire}
    (hx : Sigma11 (m := 2) (r := 0) z (fun a _ => x (a 0) = a 1)) :
    Sigma11 (m := m) (r := 1) z (fun _ w => w 0 = x) := by
  have i := (headTail z m 1).1
  have j := (parts z (m+1) 1 0).atIndex i
  have g := recMap (m := m+1) (r := 1) (n := 2) (t := 0)
    (fun a => Fin.cons (a.1 0) (Fin.cons (a.2 0 (a.1 0)) Fin.elim0 : Numbers 1))
    (fun _ => Fin.elim0)
    (i.cons (a := fun a => (Fin.cons (a.2 0 (a.1 0)) Fin.elim0 : Numbers 1))
      (j.cons (a := fun _ => Fin.elim0) (noNums z (m+1) 1))) (fun k => Fin.elim0 k)
  apply sigmaEq (((C05_01.numbers z _).1 (sigmaPre _ _ g hx)).2)
  intro a w
  change (∀ k, x k = w 0 k) ↔ w 0 = x
  exact ⟨fun h => (funext h).symm,fun h => congrFun h.symm⟩

theorem specializeSigma {x : Baire}
    (hx : Sigma11 (m := 2) (r := 0) z (fun a _ => x (a 0) = a 1))
    {P : Lightface.Relation m 1} (hp : Sigma11 z P) :
    Sigma11 (m := m) (r := 0) z (fun a _ => P a (fun _ => x)) := by
  have h := (C05_01.finite z _ _ (singletonSigma hx) hp).1
  apply sigmaEq (C05_01.projection (r := 0) z _ h)
  intro a w
  constructor
  · rintro ⟨p,hp',hpa⟩
    have e : (Fin.cons p w : Reals 1) = fun _ => x := by
      funext j
      rw [show j = 0 by omega]
      exact hp'
    rwa [e] at hpa
  · intro ha
    refine ⟨x,rfl,?_⟩
    have e : (Fin.cons x w : Reals 1) = fun _ => x := by
      funext j
      rw [show j = 0 by omega]
      rfl
    rwa [e]

open FND04.PairData FND04.Pair

private theorem reindex {P : Lightface.Relation n 0} {Q : Lightface.Relation m 0}
    (f : Numbers m → Numbers n) (hn : ∀ a, num (f a) = num a)
    (e : ∀ a w, P (f a) w ↔ Q a w) (h : Delta11 z P) : Delta11 z Q := by
  have g := recMap (m := m) (r := 0) (n := n) (t := 0) (fun a => f a.1) Prod.snd
    ((C.input (ctx z m 0)).eq fun a => (hn a.1).symm) (fun i => Fin.elim0 i)
  have k := C05_01.preimage z _ _ g P
  exact ⟨sigmaEq (k.1 h.1) e,sigmaEq (k.2 h.2) (fun a w => not_congr (e a w))⟩

/-- The integer coding of a graph in FND05 agrees with the binary graph in FND06. -/
theorem graphBridge (z : Base) (x : Baire) :
    x ∈ C05_05.HYP z ↔ Delta11 (m := 2) (r := 0) z (fun a _ => x (a 0) = a 1) := by
  have g (q : ℕ) : q ∈ graph x ↔ x (fstT q) = sndT q := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [(projections _ _).1,(projections _ _).2]
    · intro h
      exact ⟨fstT q,by rw [h,(reconstruction q).1]⟩
  change Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ graph x) ↔ _
  constructor
  · apply reindex (fun a _ => pairT (a 0) (a 1))
    · intro a
      simp [num,List.ofFn_succ,tupleT]
    · intro a w
      rw [g,(projections _ _).1,(projections _ _).2]
  · apply reindex (fun a => ![fstT (a 0),sndT (a 0)])
    · intro a
      simp [num,List.ofFn_succ,tupleT,(reconstruction _).1]
    · intro a w
      exact (g _).symm

theorem hyper : D03_03.Expected.hyper := by
  intro z x y hx P hp e
  exact ⟨sigmaEq (specializeSigma hx.1 (sigmaArith hp)) (fun a _ => e a),
    sigmaEq (specializeSigma hx.1 (sigmaArith (Arith.neg hp))) (fun a _ => not_congr (e a))⟩

end
end PC2D1.FND06.D03_03
