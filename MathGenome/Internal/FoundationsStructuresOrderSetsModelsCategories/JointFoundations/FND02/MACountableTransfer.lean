import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MACountableTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
import Mathlib.ModelTheory.Skolem

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MACountableTransfer
open Core Core.Forcing Core.Names Core.Iterations Core.ForcingSyntax Core.MACodes Core.MAIteration
open Specs.JointFoundations.FND02.MACountableTransfer

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- A uniform formula with free variables indexed by α.
private abbrev Pred (α : Type) := (M : Type w) → [Nonempty M] → (M → M → Prop) → (α → M) → Prop
variable {α : Type}
private def Rep (P : Pred.{w} α) : Prop :=
  ∃ f : Form α, ∀ (M : Type w) [Nonempty M] (E : M → M → Prop) v,
    Core.satisfies E f v ↔ P M E v

private theorem dMem (x y : α) : Rep.{w} (fun _ _ E v => E (v x) (v y)) :=
  ⟨Core.mem x y, fun _ _ _ _ => Iff.rfl⟩
private theorem dEq (x y : α) : Rep.{w} (fun _ _ _ v => v x = v y) :=
  ⟨Core.eq x y, fun _ _ _ _ => Iff.rfl⟩

variable {P Q : Pred.{w} α}
private theorem dAnd (a : Rep P) (b : Rep Q) : Rep (α := α)
    (fun M _ E v => P M E v ∧ Q M E v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f ⊓ g, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_inf]
  exact and_congr (h M E v) (k M E v)

private theorem dOr (a : Rep P) (b : Rep Q) : Rep (α := α)
    (fun M _ E v => P M E v ∨ Q M E v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f ⊔ g, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_sup]
  exact or_congr (h M E v) (k M E v)

private theorem dImp (a : Rep P) (b : Rep Q) : Rep (α := α)
    (fun M _ E v => P M E v → Q M E v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f.imp g, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_imp]
  exact imp_congr (h M E v) (k M E v)

private theorem dIff (a : Rep P) (b : Rep Q) : Rep (α := α)
    (fun M _ E v => P M E v ↔ Q M E v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f.iff g, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_iff]
  exact iff_congr (h M E v) (k M E v)

private theorem dNot (a : Rep P) : Rep (α := α) (fun M _ E v => ¬ P M E v) := by
  obtain ⟨f,h⟩ := a
  refine ⟨f.not, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_not]
  exact not_congr (h M E v)

variable {U : Pred.{w} (Option α)}
private theorem dAll (a : Rep U) : Rep (α := α)
    (fun M _ E v => ∀ x, U M E (fun i => i.elim x v)) := by
  obtain ⟨f,h⟩ := a
  refine ⟨Core.univ f, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  exact (univClause v f).trans (forall_congr' fun _ => h M E _)

private theorem dEx (a : Rep U) : Rep (α := α)
    (fun M _ E v => ∃ x, U M E (fun i => i.elim x v)) := by
  obtain ⟨f,h⟩ := a
  refine ⟨Core.exist f, ?_⟩
  intro M _ E v
  let _ := Core.interpret E
  exact (existClause v f).trans (exists_congr fun _ => h M E _)

private theorem dForce {m n : ℕ} (C : Atomic.Codes) (t : Tree (Fin m) n)
    (a b p : α) (v : Fin m → α) (u : Fin n → α) :
    Rep.{w} (α := α) (fun _ _ E s => forces E C (s a) (s b) Set.univ (s ∘ v) t (s ∘ u) (s p)) := by
  obtain ⟨f,h⟩ := forcingFormula.{w} C t a b p (Core.eq none none) v u
  refine ⟨f, ?_⟩
  intro M _ E s
  have e : {x | Core.satisfies E (Core.eq none none) (fun i : Option α => i.elim x s)} = Set.univ :=
    Set.ext fun x => iff_of_true (show x = x from rfl) trivial
  exact (h E s).trans (by rw [e])

private theorem dTest (t : Atomic.Test) (a b x y p : α) :
    Rep.{w} (α := α) (fun _ _ E s => Atomic.test E t (s a) (s b) (s x) (s y) (s p)) := by
  refine ⟨Formula.relabel ![a,b,x,y,p] t, ?_⟩
  intro M _ E s
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_relabel, Atomic.test]
  have h : s ∘ ![a,b,x,y,p] = ![s a,s b,s x,s y,s p] := by funext i; fin_cases i <;> rfl
  rw [h]

private theorem dRel {n} (t : ClassRec.Rel n) (a : Fin n → α) (x y : α) :
    Rep.{w} (α := α) (fun _ _ E s => instanceRel E t (s ∘ a) (s x) (s y)) := by
  refine ⟨Formula.relabel (fun i => i.elim y (fun j => j.elim x a)) t, ?_⟩
  intro M _ E s
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_relabel, instanceRel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i) <;> rfl
private theorem dFalse : Rep.{w} (α := α) (fun _ _ _ _ => False) :=
  ⟨⊥, fun _ _ _ _ => Iff.rfl⟩

-- Each quantifier adds an Option slot. Lift the old variables past nested binders.
private abbrev up2 (x : α) := some (some x)
private abbrev up3 (x : α) := some (up2 x)
private abbrev up4 (x : α) := some (up3 x)
private abbrev up5 (x : α) := some (up4 x)
private abbrev up6 (x : α) := some (up5 x)
private abbrev up7 (x : α) := some (up6 x)
private abbrev up8 (x : α) := some (up7 x)
private abbrev up9 (x : α) := some (up8 x)
private abbrev up10 (x : α) := some (up9 x)

-- Basic set and graph predicates.
private theorem dtwoSet (a b c : α) :
    Rep.{w} (α := α) (fun _ _ E v => twoSet E (v a) (v b) (v c)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some c)) (dOr (dEq none (some a)) (dEq none (some b))))
  exact rep

private theorem dkuratowski (x y z : α) :
    Rep.{w} (α := α) (fun _ _ E v => kuratowski E (v x) (v y) (v z)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dtwoSet (some x) (some x) none) (dEx (dAnd (dtwoSet (up2 x) (up2 y) none)
    (dtwoSet (some none) none (up2 z)))))
  exact rep

private theorem dgraphValue (f x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => graphValue E (v f) (v x) (v y)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dMem none (some f)) (dkuratowski (some x) (some y) none))
  exact rep

private theorem dgraphOn (f d : α) :
    Rep.{w} (α := α) (fun _ _ E v => graphOn E (v f) (v d)) := by
  have rep :=
    dAnd.{w} (α := α) (dAnd (dAll (dIff (dMem none (some d)) (dEx (dgraphValue (up2 f) (some none)
    none)))) (dAll (dImp (dMem none (some d)) (dEx (dAnd (dgraphValue (up2 f) (some none) none) (dAll
    (dImp (dgraphValue (up3 f) (up2 none) none) (dEq none (some none))))))))) (dAll (dImp (dMem none
    (some f)) (dEx (dAnd (dMem none (up2 d)) (dEx (dkuratowski (some none) none (up2 none)))))))
  exact rep

private theorem disProduct (a b p : α) :
    Rep.{w} (α := α) (fun _ _ E v => isProduct E (v a) (v b) (v p)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some p)) (dEx (dAnd (dMem none (up2 a)) (dEx (dAnd (dMem none
    (up3 b)) (dkuratowski (some none) none (up2 none)))))))
  exact rep

private theorem disRange (f r : α) :
    Rep.{w} (α := α) (fun _ _ E v => isRange E (v f) (v r)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some r)) (dEx (dgraphValue (up2 f) none (some none))))
  exact rep

private theorem disRestriction (f a r : α) :
    Rep.{w} (α := α) (fun _ _ E v => isRestriction E (v f) (v a) (v r)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some r)) (dAnd (dMem none (some f)) (dEx (dAnd (dMem none
    (up2 a)) (dEx (dkuratowski (some none) none (up2 none)))))))
  exact rep

private theorem disMaps (a b s : α) :
    Rep.{w} (α := α) (fun _ _ E v => isMaps E (v a) (v b) (v s)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some s)) (dAnd (dgraphOn none (some a)) (dAll (dImp (dMem
    none (some none)) (dEx (dAnd (dMem none (up3 a)) (dEx (dAnd (dMem none (up4 b)) (dkuratowski
    (some none) none (up2 none))))))))))
  exact rep

private theorem dsetIncl (a b : α) :
    Rep.{w} (α := α) (fun _ _ E v => setIncl E (v a) (v b)) := by
  have rep :=
    dAll.{w} (α := α) (dImp (dMem none (some a)) (dMem none (some b)))
  exact rep

private theorem dtransSet (a : α) :
    Rep.{w} (α := α) (fun _ _ E v => transSet E (v a)) := by
  have rep :=
    dAll.{w} (α := α) (dImp (dMem none (some a)) (dsetIncl none (some a)))
  exact rep

private theorem dmemWellOrder (a : α) :
    Rep.{w} (α := α) (fun _ _ E v => memWellOrder E (v a)) := by
  have rep :=
    dAnd.{w} (α := α) (dAll (dImp (dsetIncl none (some a)) (dImp (dEx (dMem none (some none))) (dEx
    (dAnd (dMem none (some none)) (dAll (dImp (dMem none (up2 none)) (dNot (dMem none (some
    none)))))))))) (dAnd (dAll (dImp (dMem none (some a)) (dNot (dMem none none)))) (dAnd (dAll (dImp
    (dMem none (some a)) (dAll (dImp (dMem none (up2 a)) (dOr (dEq (some none) none) (dOr (dMem (some
    none) none) (dMem none (some none)))))))) (dAll (dImp (dMem none (some a)) (dAll (dImp (dMem none
    (up2 a)) (dAll (dImp (dMem none (up3 a)) (dImp (dAnd (dMem (up2 none) (some none)) (dMem (some
    none) none)) (dMem (up2 none) none))))))))))
  exact rep

private theorem disOrdSet (a : α) :
    Rep.{w} (α := α) (fun _ _ E v => isOrdSet E (v a)) := by
  have rep :=
    dAnd.{w} (α := α) (dtransSet a) (dmemWellOrder a)
  exact rep

private theorem dsameSize (a b : α) :
    Rep.{w} (α := α) (fun _ _ E v => sameSize E (v a) (v b)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dgraphOn none (some a)) (dAnd (disRange none (some b)) (dAll (dAll (dAll
    (dImp (dgraphValue (up3 none) (up2 none) none) (dImp (dgraphValue (up3 none) (some none) none)
    (dEq (up2 none) (some none)))))))))
  exact rep

private theorem disCardOf (a k : α) :
    Rep.{w} (α := α) (fun _ _ E v => isCardOf E (v a) (v k)) := by
  have rep :=
    dAnd.{w} (α := α) (disOrdSet k) (dAnd (dsameSize a k) (dAll (dImp (dMem none (some k)) (dNot
    (dsameSize (some a) none)))))
  exact rep

private theorem disInitial (k : α) :
    Rep.{w} (α := α) (fun _ _ E v => isInitial E (v k)) := by
  have rep :=
    dAnd.{w} (α := α) (disOrdSet k) (dAll (dImp (dMem none (some k)) (dNot (dsameSize (some k)
    none))))
  exact rep

private theorem disSuccessorCardinal (k l : α) :
    Rep.{w} (α := α) (fun _ _ E v => isSuccessorCardinal E (v k) (v l)) := by
  have rep :=
    dAnd.{w} (α := α) (disInitial k) (dAnd (disInitial l) (dAnd (dMem k l) (dAll (dImp (dMem none
    (some l)) (dNot (dAnd (disInitial none) (dMem (some k) none)))))))
  exact rep

private theorem dinjectsInto (B A : α) :
    Rep.{w} (α := α) (fun _ _ E v => injectsInto E (v B) (v A)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dgraphOn none (some B)) (dAnd (dAll (dAll (dImp (dgraphValue (up2 none)
    (some none) none) (dMem none (up3 A))))) (dAll (dAll (dAll (dImp (dgraphValue (up3 none) (up2
    none) none) (dImp (dgraphValue (up3 none) (some none) none) (dEq (up2 none) (some none)))))))))
  exact rep

private theorem dvoidSet (z : α) :
    Rep.{w} (α := α) (fun _ _ E v => Omega.voidSet E (v z)) := by
  have rep :=
    dAll.{w} (α := α) (dNot (dMem none (some z)))
  exact rep

private theorem dnextSet (x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Omega.nextSet E (v x) (v y)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some y)) (dOr (dMem none (some x)) (dEq none (some x))))
  exact rep

private theorem dinductiveSet (a : α) :
    Rep.{w} (α := α) (fun _ _ E v => Omega.inductiveSet E (v a)) := by
  have rep :=
    dAnd.{w} (α := α) (dEx (dAnd (dMem none (some a)) (dvoidSet none))) (dAll (dImp (dMem none (some
    a)) (dEx (dAnd (dMem none (up2 a)) (dnextSet (some none) none)))))
  exact rep

private theorem dleastInductive (o : α) :
    Rep.{w} (α := α) (fun _ _ E v => Omega.leastInductive E (v o)) := by
  have rep :=
    dAnd.{w} (α := α) (dinductiveSet o) (dAll (dImp (dinductiveSet none) (dsetIncl (some o) none)))
  exact rep

private theorem dfiniteSeq (a n f : α) :
    Rep.{w} (α := α) (fun _ _ E v => Omega.finiteSeq E (v a) (v n) (v f)) := by
  have rep :=
    dAnd.{w} (α := α) (dgraphOn f n) (dAll (dAll (dImp (dgraphValue (up2 f) (some none) none) (dMem
    none (up2 a)))))
  exact rep

private theorem disPreorder (P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => isPreorder E (v P) (v R)) := by
  have rep :=
    dAnd.{w} (α := α) (dEx (dMem none (some P))) (dAnd (dAll (dImp (dMem none (some R)) (dEx (dAnd
    (dMem none (up2 P)) (dEx (dAnd (dMem none (up3 P)) (dkuratowski (some none) none (up2
    none)))))))) (dAnd (dAll (dImp (dMem none (some P)) (dgraphValue (some R) none none))) (dAll
    (dAll (dAll (dImp (dMem (up2 none) (up3 P)) (dImp (dMem (some none) (up3 P)) (dImp (dMem none
    (up3 P)) (dImp (dgraphValue (up3 R) (up2 none) (some none)) (dImp (dgraphValue (up3 R) (some
    none) none) (dgraphValue (up3 R) (up2 none) none)))))))))))
  exact rep

private theorem disPoset (P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => isPoset E (v P) (v R)) := by
  have rep :=
    dAnd.{w} (α := α) (disPreorder P R) (dAll (dAll (dImp (dMem (some none) (up2 P)) (dImp (dMem none
    (up2 P)) (dImp (dgraphValue (up2 R) (some none) none) (dImp (dgraphValue (up2 R) none (some
    none)) (dEq (some none) none)))))))
  exact rep

private theorem dgreatest (P R one : α) :
    Rep.{w} (α := α) (fun _ _ E v => greatest E (v P) (v R) (v one)) := by
  have rep :=
    dAnd.{w} (α := α) (dMem one P) (dAll (dImp (dMem none (some P)) (dgraphValue (some R) none (some
    one))))
  exact rep

private theorem disForcing (P R one : α) :
    Rep.{w} (α := α) (fun _ _ E v => isForcing E (v P) (v R) (v one)) := by
  have rep :=
    dAnd.{w} (α := α) (disPoset P R) (dgreatest P R one)
  exact rep

private theorem dcompatible (P R p q : α) :
    Rep.{w} (α := α) (fun _ _ E v => compatible E (v P) (v R) (v p) (v q)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dMem none (some P)) (dAnd (dgraphValue (some R) none (some p))
    (dgraphValue (some R) none (some q))))
  exact rep

private theorem dincompatible (P R p q : α) :
    Rep.{w} (α := α) (fun _ _ E v => incompatible E (v P) (v R) (v p) (v q)) := by
  have rep :=
    dNot.{w} (α := α) (dcompatible P R p q)
  exact rep

private theorem dantichain (P R A : α) :
    Rep.{w} (α := α) (fun _ _ E v => antichain E (v P) (v R) (v A)) := by
  have rep :=
    dAnd.{w} (α := α) (dsetIncl A P) (dAll (dAll (dImp (dMem (some none) (up2 A)) (dImp (dMem none
    (up2 A)) (dImp (dNot (dEq (some none) none)) (dincompatible (up2 P) (up2 R) (some none)
    none))))))
  exact rep

private theorem disName (P x : α) :
    Rep.{w} (α := α) (fun _ _ E v => isName E (v P) (v x)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dMem (some x) none) (dAll (dImp (dMem none (some none)) (dAll (dImp (dMem
    none (some none)) (dEx (dAnd (dMem none (up3 none)) (dEx (dAnd (dMem none (up5 P)) (dkuratowski
    (some none) none (up2 none)))))))))))
  exact rep

private theorem dsubname (s x : α) :
    Rep.{w} (α := α) (fun _ _ E v => subname E (v s) (v x)) := by
  have rep :=
    dEx.{w} (α := α) (dgraphValue (some x) (some s) none)
  exact rep

private theorem dstage (F i P R B : α) :
    Rep.{w} (α := α) (fun _ _ E v => stage E (v F) (v i) (v P) (v R) (v B)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dAnd (dgraphValue (up2 F) (up2 i) (some none)) (dAnd (dkuratowski (up2 P)
    (up2 R) none) (dkuratowski none (up2 B) (some none)))))
  exact rep

private theorem dinputs (a Q S T : α) :
    Rep.{w} (α := α) (fun _ _ E v => inputs E (v a) (v Q) (v S) (v T)) := by
  have rep :=
    dAnd.{w} (α := α) (dgraphOn Q a) (dAnd (dgraphOn S a) (dgraphOn T a))
  exact rep

private theorem dpad (T i j p q : α) :
    Rep.{w} (α := α) (fun _ _ E v => pad E (v T) (v i) (v j) (v p) (v q)) := by
  have rep :=
    dAnd.{w} (α := α) (disRestriction q i p) (dAll (dImp (dMem none (some j)) (dImp (dNot (dMem none
    (some i))) (dAll (dIff (dgraphValue (up2 q) (some none) none) (dgraphValue (up2 T) (some none)
    none))))))
  exact rep

private theorem dsmall (T p : α) :
    Rep.{w} (α := α) (fun _ _ E v => small E false (v T) (v p)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dEx (dEx (dAnd (dAll (dIff (dMem none (up4 none)) (dEx (dAnd (dgraphValue
    (up6 p) (some none) none) (dNot (dgraphValue (up6 T) (some none) none)))))) (dAnd
    (dleastInductive (up2 none)) (dAnd (dMem (some none) (up2 none)) (dAnd (dgraphOn none (up3 none))
    (dAnd (dAll (dAll (dImp (dgraphValue (up2 none) (some none) none) (dMem none (up3 none))))) (dAll
    (dAll (dAll (dImp (dgraphValue (up3 none) (up2 none) none) (dImp (dgraphValue (up3 none) (some
    none) none) (dEq (up2 none) (some none)))))))))))))))
  exact rep

private theorem dcondition (X b o p : α) :
    Rep.{w} (α := α) (fun _ _ E v => Cohen.condition E (v X) (v b) (v o) (v p)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dEx (dAnd (dMem none (up2 o)) (dsameSize (some none) none))) (dAnd
    (dsetIncl none (some X)) (dfiniteSeq (some b) none (some p))))
  exact rep

private theorem dorder (P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => Cohen.order E (v P) (v R)) := by
  have rep :=
    dAll.{w} (α := α) (dIff (dMem none (some R)) (dEx (dAnd (dMem none (up2 P)) (dEx (dAnd (dMem none
    (up3 P)) (dAnd (dsetIncl none (some none)) (dkuratowski (some none) none (up2 none))))))))
  exact rep

private theorem ddata (θ o z b X B P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => Cohen.data E (v θ) (v o) (v z) (v b) (v X) (v B) (v P) (v R)) := by
  have rep :=
    dAnd.{w} (α := α) (dleastInductive o) (dAnd (dvoidSet z) (dAnd (dEx (dAnd (dnextSet (some z)
    none) (dnextSet none (some b)))) (dAnd (disProduct θ o X) (dAnd (disMaps o b B) (dAnd (dAll (dIff
    (dMem none (some P)) (dcondition (some X) (some b) (some o) none))) (dorder P R))))))
  exact rep

private theorem dinjection (D k f : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.injection E (v D) (v k) (v f)) := by
  have rep :=
    dAnd.{w} (α := α) (dgraphOn f D) (dAnd (dAll (dAll (dImp (dgraphValue (up2 f) (some none) none)
    (dMem none (up2 k))))) (dAll (dAll (dAll (dImp (dgraphValue (up3 f) (up2 none) none) (dImp
    (dgraphValue (up3 f) (some none) none) (dEq (up2 none) (some none))))))))
  exact rep

private theorem dassigned (f a i b : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.assigned E (v f) (v a) (v i) (v b)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (dkuratowski (some a) (some i) none) (dgraphValue (some f) none (some b)))
  exact rep

private theorem dschedule (k f r : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.schedule E (v k) (v f) (v r)) := by
  have rep :=
    dAnd.{w} (α := α) (dEx (dAnd (disProduct (some k) (some k) none) (dinjection none (some k) (some
    f)))) (dAnd (dinjection k k r) (dAnd (dAll (dAll (dAll (dImp (dassigned (up3 f) (up2 none) (some
    none) none) (dMem (up2 none) none))))) (dAll (dAll (dAll (dImp (dgraphValue (up3 f) (up2 none)
    none) (dImp (dgraphValue (up3 r) (some none) none) dFalse)))))))
  exact rep

private theorem dtrivial (z q s : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.trivial E (v z) (v q) (v s)) := by
  have rep :=
    dAnd.{w} (α := α) (dAll (dIff (dMem none (some q)) (dEq none (some z)))) (dAll (dIff (dMem none
    (some s)) (dkuratowski (some z) (some z) none)))
  exact rep

private theorem dcohenCopy (o l z u q s : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.cohenCopy E (v o) (v l) (v z) (v u) (v q) (v s)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dEx (dEx (dEx (dEx (dAnd (ddata (up6 u) (up6 o) (up6 z) (up5 none) (up4
    none) (up3 none) (up2 none) (some none)) (dAnd (dinjection (up2 none) (up6 l) none) (dAnd
    (disRange none (up6 q)) (dAnd (dgraphValue none (up6 z) (up6 z)) (dAnd (disForcing (up6 q) (up6
    s) (up6 z)) (dAll (dAll (dAll (dAll (dImp (dgraphValue (up4 none) (up3 none) (some none)) (dImp
    (dgraphValue (up4 none) (up2 none) none) (dIff (dgraphValue (up5 none) (up3 none) (up2 none))
    (dgraphValue (up10 s) (some none) none))))))))))))))))))
  exact rep

-- Interpret the supplied name codes without changing the codes.
private theorem dname (N : Names.Codes) (x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Names.name E N (v x) (v y)) := by
  have rep := dRel.{w} N.nameF Fin.elim0 x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only; rw [show v ∘ Fin.elim0 = Fin.elim0 by funext i; exact Fin.elim0 i]; rfl

private theorem dnameRank (N : Names.Codes) (x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Names.nameRank E N (v x) (v y)) := by
  have rep := dRel.{w} N.rankF Fin.elim0 x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only; rw [show v ∘ Fin.elim0 = Fin.elim0 by funext i; exact Fin.elim0 i]; rfl

private theorem dval (N : Names.Codes) (a x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Names.val E N (v a) (v x) (v y)) := by
  have rep := dRel.{w} N.valF (fun _ => a) x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  rfl

private theorem dgeneric (N : Names.Codes) (a x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Names.generic E N (v a) (v x) (v y)) := by
  have rep := dRel.{w} N.genericF (fun _ => a) x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  rfl

private theorem dcheck (N : Names.Codes) (a x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Names.check E N (v a) (v x) (v y)) := by
  have rep := dRel.{w} N.checkF (fun _ => a) x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  rfl

private theorem dtrName (c : ClassRec.Rel 1) (a x y : α) :
    Rep.{w} (α := α) (fun _ _ E v => Reduction.trName E c (v a) (v x) (v y)) := by
  have rep := dRel.{w} c (fun _ => a) x y
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  rfl

-- Totality and uniqueness are first-order properties of the coded relations.
private theorem dlaws (N : Names.Codes) :
    Rep.{w} (α := α) (fun _ _ E _ => Names.laws E N) := by
  have rep :=
    dAnd.{w} (α := α) (dAll (dAll (dIff (dname N (some none) none) (disName (some none) none))))
    (dAnd (dAll (dAll (dIff (dname N (some none) none) (dAll (dImp (dMem none (some none)) (dEx (dAnd
    (dname N (up3 none) none) (dEx (dAnd (dMem none (up4 none)) (dkuratowski (some none) none (up2
    none))))))))))) (dAnd (dAll (dAnd (dAll (dEx (dAnd (dcheck N (up2 none) (some none) none) (dAll
    (dImp (dcheck N (up3 none) (up2 none) none) (dEq none (some none))))))) (dAll (dAll (dImp (dcheck
    N (up2 none) (some none) none) (dAll (dIff (dMem none (some none)) (dEx (dAnd (dMem none (up3
    none)) (dEx (dAnd (dcheck N (up5 none) (some none) none) (dkuratowski none (up5 none) (up2
    none))))))))))))) (dAnd (dAll (dAnd (dAll (dEx (dAnd (dgeneric N (up2 none) (some none) none)
    (dAll (dImp (dgeneric N (up3 none) (up2 none) none) (dEq none (some none))))))) (dAll (dAll (dImp
    (dgeneric N (up2 none) (some none) none) (dAll (dIff (dMem none (some none)) (dEx (dAnd (dMem
    none (up3 none)) (dEx (dAnd (dcheck N (up5 none) (some none) none) (dkuratowski none (some none)
    (up2 none))))))))))))) (dAnd (dAll (dAnd (dAll (dEx (dAnd (dval N (up2 none) (some none) none)
    (dAll (dImp (dval N (up3 none) (up2 none) none) (dEq none (some none))))))) (dAll (dAll (dImp
    (dval N (up2 none) (some none) none) (dAll (dIff (dMem none (some none)) (dEx (dAnd (dEx (dAnd
    (dMem none (up5 none)) (dgraphValue (up4 none) (some none) none))) (dval N (up4 none) none (some
    none))))))))))) (dAnd (dAll (dEx (dAnd (dnameRank N (some none) none) (dAll (dImp (dnameRank N
    (up2 none) none) (dEq none (some none))))))) (dAll (dAll (dImp (dnameRank N (some none) none)
    (dAnd (disOrdSet none) (dAll (dIff (dMem none (some none)) (dEx (dAnd (dsubname none (up3 none))
    (dEx (dAnd (dnameRank N (some none) none) (dOr (dMem (up2 none) none) (dEq (up2 none)
    none)))))))))))))))))
  exact rep

private theorem dregular (tt : Atomic.Test) (P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => Atomic.regular E (v P) (v R) (Atomic.test E tt (v P) (v R))) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAnd (dEx (dAll (dIff (dMem none (some none)) (dAnd (dMem none (up4 P))
    (dTest tt (up4 P) (up4 R) (up3 none) (up2 none) none))))) (dAnd (dAll (dAll (dImp (dMem (some
    none) (up4 P)) (dImp (dMem none (up4 P)) (dImp (dgraphValue (up4 R) none (some none)) (dImp
    (dTest tt (up4 P) (up4 R) (up3 none) (up2 none) (some none)) (dTest tt (up4 P) (up4 R) (up3 none)
    (up2 none) none))))))) (dAll (dImp (dMem none (up3 P)) (dIff (dAll (dImp (dMem none (up4 P))
    (dImp (dgraphValue (up4 R) none (some none)) (dEx (dAnd (dMem none (up5 P)) (dAnd (dgraphValue
    (up5 R) none (some none)) (dTest tt (up5 P) (up5 R) (up4 none) (up3 none) none))))))) (dTest tt
    (up3 P) (up3 R) (up2 none) (some none) none)))))))
  exact rep

private theorem dclauses (C : Atomic.Codes) (P R : α) :
    Rep.{w} (α := α) (fun _ _ E v => Atomic.clauses E C (v P) (v R)) := by
  have rep :=
    dAnd.{w} (α := α) (dAll (dAll (dAll (dIff (dTest C.member (up3 P) (up3 R) (up2 none) (some none)
    none) (dAll (dImp (dMem none (up4 P)) (dImp (dgraphValue (up4 R) none (some none)) (dEx (dAnd
    (dMem none (up5 P)) (dAnd (dgraphValue (up5 R) none (some none)) (dEx (dEx (dAnd (dgraphValue
    (up5 none) (some none) none) (dAnd (dgraphValue (up7 R) (up2 none) none) (dTest C.equal (up7 P)
    (up7 R) (up6 none) (some none) (up2 none)))))))))))))))) (dAnd (dAll (dAll (dAll (dIff (dTest
    C.inclusion (up3 P) (up3 R) (up2 none) (some none) none) (dAll (dAll (dImp (dgraphValue (up4
    none) (some none) none) (dAll (dImp (dMem none (up6 P)) (dImp (dgraphValue (up6 R) none (up3
    none)) (dImp (dgraphValue (up6 R) none (some none)) (dTest C.member (up6 P) (up6 R) (up2 none)
    (up4 none) none)))))))))))) (dAll (dAll (dAll (dImp (dMem none (up3 P)) (dIff (dTest C.equal (up3
    P) (up3 R) (up2 none) (some none) none) (dAnd (dTest C.inclusion (up3 P) (up3 R) (up2 none) (some
    none) none) (dTest C.inclusion (up3 P) (up3 R) (some none) (up2 none) none))))))))
  exact rep

private theorem dvalid (C : Atomic.Codes) :
    Rep.{w} (α := α) (fun _ _ E _ => ∀ P R, isPreorder E P R → Mixing.valid E C P R) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dImp (disPreorder (some none) none) (dAnd (dclauses C (some none) none)
    (dAnd (dregular C.member (some none) none) (dregular C.equal (some none) none)))))
  exact rep

-- Specialize the uniform forcing formula to the tuples in the iteration.
private theorem dbelow (C : Atomic.Codes) (P R Q S x y p : α) :
    Rep.{w} (α := α) (fun _ _ E v => forces E C (v P) (v R) Set.univ ![(v S),(v Q),(v Q)] TwoStep.edge
      ![(v y),(v x)] (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C TwoStep.edge P R p ![S,Q,Q] ![y,x]
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only
  have : v ∘ ![S,Q,Q] = ![(v S),(v Q),(v Q)] := by funext i; fin_cases i <;> rfl
  rw [this]
  have : v ∘ ![y,x] = ![(v y),(v x)] := by funext i; fin_cases i <;> rfl
  rw [this]

private theorem dcccTest (C : Atomic.Codes) (P R D cw Q p : α) :
    Rep.{w} (α := α) (fun _ _ E v => forces E C (v P) (v R) Set.univ ![(v D),(v cw),(v Q)] (.ex
      Successor.number) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C (.ex Successor.number) P R p ![D,cw,Q] Fin.elim0
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only
  have : v ∘ ![D,cw,Q] = ![(v D),(v cw),(v Q)] := by funext i; fin_cases i <;> rfl
  rw [this]
  have : v ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [this]

private theorem dbranchTest (C : Atomic.Codes) (φ : Form (Fin 6)) (P R m cl cz cu q s p : α) :
    Rep.{w} (α := α) (fun _ _ E v => forces E C (v P) (v R) Set.univ ![(v m),(v cl),(v cz),(v cu),(v
      q),(v s)] (parse φ) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C (parse φ) P R p ![m,cl,cz,cu,q,s] Fin.elim0
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only
  have : v ∘ ![m,cl,cz,cu,q,s] = ![(v m),(v cl),(v cz),(v cu),(v q),(v s)] := by funext i; fin_cases i <;> rfl
  rw [this]
  have : v ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [this]

private theorem dmaTest (C : Atomic.Codes) (ψ : Form (Fin 1)) (P R c p : α) :
    Rep.{w} (α := α) (fun _ _ E v => forces E C (v P) (v R) Set.univ ![(v c)] (parse ψ) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C (parse ψ) P R p ![c] Fin.elim0
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  dsimp only
  have : v ∘ ![c] = ![(v c)] := by funext i; fin_cases i; rfl
  rw [this]
  have : v ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [this]

-- For structures, package the formulas for the fields by conjunction.
private theorem dFactor (C : Atomic.Codes) (P R Q S t : α) :
    Rep.{w} (α := α) (fun _ _ E v => TwoStep.Factor E C (v P) (v R) (v Q) (v S) (v t)) := by
  have rep :=
    dAnd.{w} (α := α) (disName P Q) (dAnd (disName P S) (dAnd (disName P t) (dAnd (dAll (dImp (dMem
    none (some P)) (dTest C.member (some P) (some R) (some t) (some Q) none))) (dAnd (dAll (dAll
    (dImp (dMem (some none) (up2 P)) (dImp (disName (up2 P) none) (dImp (dTest C.member (up2 P) (up2
    R) none (up2 Q) (some none)) (dbelow C (up2 P) (up2 R) (up2 Q) (up2 S) none (up2 t) (some
    none))))))) (dAnd (dAll (dAll (dImp (dMem (some none) (up2 P)) (dImp (disName (up2 P) none) (dImp
    (dTest C.member (up2 P) (up2 R) none (up2 Q) (some none)) (dbelow C (up2 P) (up2 R) (up2 Q) (up2
    S) none none (some none))))))) (dAll (dAll (dAll (dAll (dImp (dMem (up3 none) (up4 P)) (dImp
    (disName (up4 P) (up2 none)) (dImp (disName (up4 P) (some none)) (dImp (disName (up4 P) none)
    (dImp (dTest C.member (up4 P) (up4 R) (up2 none) (up4 Q) (up3 none)) (dImp (dTest C.member (up4
    P) (up4 R) (some none) (up4 Q) (up3 none)) (dImp (dTest C.member (up4 P) (up4 R) none (up4 Q)
    (up3 none)) (dImp (dbelow C (up4 P) (up4 R) (up4 Q) (up4 S) (up2 none) (some none) (up3 none))
    (dImp (dbelow C (up4 P) (up4 R) (up4 Q) (up4 S) (some none) none (up3 none)) (dbelow C (up4 P)
    (up4 R) (up4 Q) (up4 S) (up2 none) none (up3 none))))))))))))))))))))
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  constructor <;> rintro ⟨a0, a1, a2, a3, a4, a5, a6⟩ <;> exact ⟨a0, a1, a2, a3, a4, a5, a6⟩

private theorem dlegal (C : Atomic.Codes) (F Q i p : α) :
    Rep.{w} (α := α) (fun _ _ E v => legal E C (v F) (v Q) (v i) (v p)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dEx (dEx (dEx (dEx (dAnd (dstage (up6 F) (up6 i) (up5 none) (up4 none)
    (up3 none)) (dAnd (dgraphValue (up6 Q) (up6 i) (up2 none)) (dAnd (dgraphValue (up6 p) (up6 i)
    (some none)) (dAnd (dMem (some none) (up3 none)) (dAnd (disRestriction (up6 p) (up6 i) none)
    (dAnd (dMem none (up5 none)) (dTest C.member (up5 none) (up4 none) (some none) (up2 none)
    none))))))))))))
  exact rep

private theorem dcompares (C : Atomic.Codes) (F Q S i p q : α) :
    Rep.{w} (α := α) (fun _ _ E v => compares E C (v F) (v Q) (v S) (v i) (v p) (v q)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dEx (dEx (dEx (dEx (dEx (dEx (dAnd (dstage (up8 F) (up8 i) (up7 none) (up6
    none) (up5 none)) (dAnd (dgraphValue (up8 Q) (up8 i) (up4 none)) (dAnd (dgraphValue (up8 S) (up8
    i) (up3 none)) (dAnd (dgraphValue (up8 p) (up8 i) (up2 none)) (dAnd (dgraphValue (up8 q) (up8 i)
    (some none)) (dAnd (disRestriction (up8 p) (up8 i) none) (dbelow C (up7 none) (up6 none) (up4
    none) (up3 none) (up2 none) (some none) none))))))))))))))
  exact rep

private theorem dSystem (C : Atomic.Codes) (a Q S T F : α) :
    Rep.{w} (α := α) (fun _ _ E v => Iterations.System E C false (v a) (v Q) (v S) (v T) (v F)) := by
  have rep :=
    dAnd.{w} (α := α) (dEx (dAnd (dnextSet (some a) none) (dgraphOn (some F) none))) (dAnd (dAll
    (dImp (dOr (dMem none (some a)) (dEq none (some a))) (dEx (dEx (dEx (dstage (up4 F) (up3 none)
    (up2 none) (some none) none)))))) (dAnd (dAll (dAll (dAll (dAll (dImp (dstage (up4 F) (up3 none)
    (up2 none) (some none) none) (dAll (dIff (dMem none (up3 none)) (dAnd (dgraphOn none (up4 none))
    (dAnd (dsmall (up5 T) none) (dAll (dImp (dMem none (up5 none)) (dlegal C (up6 F) (up6 Q) none
    (some none))))))))))))) (dAnd (dAll (dAll (dAll (dAll (dImp (dstage (up4 F) (up3 none) (up2 none)
    (some none) none) (dAll (dIff (dMem none (up2 none)) (dEx (dEx (dAnd (dkuratowski (some none)
    none (up2 none)) (dAnd (dMem (some none) (up5 none)) (dAnd (dMem none (up5 none)) (dAll (dImp
    (dMem none (up7 none)) (dcompares C (up8 F) (up8 Q) (up8 S) none (up2 none) (some
    none)))))))))))))))) (dAll (dAll (dAll (dAll (dAll (dAll (dAll (dImp (dstage (up7 F) (up6 none)
    (up5 none) (up4 none) (up3 none)) (dImp (dgraphValue (up7 Q) (up6 none) (up2 none)) (dImp
    (dgraphValue (up7 S) (up6 none) (some none)) (dImp (dgraphValue (up7 T) (up6 none) none) (dImp
    (disPreorder (up5 none) (up4 none)) (dImp (dFactor C (up5 none) (up4 none) (up2 none) (some none)
    none) (dAnd (dMem none (up3 none)) (dAnd (dAll (dImp (dMem none (up4 none)) (disName (up6 none)
    none))) (dAll (dAll (dImp (dMem (some none) (up7 none)) (dImp (disName (up7 none) none) (dImp
    (dTest C.member (up7 none) (up6 none) none (up4 none) (some none)) (dEx (dAnd (dMem none (up6
    none)) (dTest C.equal (up8 none) (up7 none) (some none) none (up2 none)))))))))))))))))))))))))))
  obtain ⟨f,h⟩ := rep
  refine ⟨f, fun M _ E v => (h M E v).trans ?_⟩
  constructor <;> rintro ⟨a0, a1, a2, a3, a4⟩ <;> exact ⟨a0, a1, a2, a3, a4⟩

private theorem dfactors (C : Atomic.Codes) (F Q S T : α) :
    Rep.{w} (α := α) (fun _ _ E v => factors E C (v F) (v Q) (v S) (v T)) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dAll (dAll (dImp (dstage (up7 F) (up6 none) (up5 none)
    (up4 none) (up3 none)) (dImp (dgraphValue (up7 Q) (up6 none) (up2 none)) (dImp (dgraphValue (up7
    S) (up6 none) (some none)) (dImp (dgraphValue (up7 T) (up6 none) none) (dImp (disPreorder (up5
    none) (up4 none)) (dImp (dEx (dgreatest (up6 none) (up5 none) none)) (dFactor C (up5 none) (up4
    none) (up2 none) (some none) none)))))))))))))
  exact rep

private theorem dcoded (N : Names.Codes) (C : Atomic.Codes) (F Q T l : α) :
    Rep.{w} (α := α) (fun _ _ E v => MADensity.coded E N C (v F) (v Q) (v T) (v l)) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dAll (dAll (dImp (dstage (up7 F) (up6 none) (up5 none)
    (up4 none) (up3 none)) (dImp (dgraphValue (up7 Q) (up6 none) (up2 none)) (dImp (dgraphValue (up7
    T) (up6 none) (some none)) (dImp (disRestriction (up7 T) (up6 none) none) (dAnd (dEx (dAnd
    (dvoidSet none) (dcheck N (some none) none (up2 none)))) (dAnd (dAll (dAll (dImp (dMem (some
    none) (up9 l)) (dImp (dcheck N (up2 none) (some none) none) (dMem none (up5 none)))))) (dAll
    (dImp (dcheck N (some none) (up8 l) none) (dAll (dAll (dImp (disName (up8 none) (some none))
    (dImp (dMem none (up8 none)) (dImp (dTest C.member (up8 none) (up7 none) (some none) (up5 none)
    none) (dTest C.member (up8 none) (up7 none) (some none) (up2 none) none))))))))))))))))))))
  exact rep

private theorem dliteral (N : Names.Codes) (T l i x : α) :
    Rep.{w} (α := α) (fun _ _ E v => MADensity.literal E N (v T) (v l) (v i) (v x)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dAnd (disRestriction (up2 T) (up2 i) (some none)) (dAnd (dMem none (up2
    l)) (dcheck N (some none) none (up2 x)))))
  exact rep

private theorem dresolved (N : Names.Codes) (T l p : α) :
    Rep.{w} (α := α) (fun _ _ E v => MADensity.resolved E N (v T) (v l) (v p)) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dImp (dgraphValue (up2 p) (some none) none) (dliteral N (up2 T) (up2 l)
    (some none) none)))
  exact rep

private theorem diteration (C : Atomic.Codes) (N : Names.Codes) (l a Q S T F : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MACodes.iteration E C N (v l) (v a) (v Q) (v S) (v T) (v F)) := by
  have rep :=
    dAnd.{w} (α := α) (disOrdSet a) (dAnd (dinputs a Q S T) (dAnd (dSystem C a Q S T F) (dAnd
    (dfactors C F Q S T) (dcoded N C F Q T l))))
  exact rep

private theorem dnice (N : Names.Codes) (T l i P R X n : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MACodes.nice E N (v T) (v l) (v i) (v P) (v R) (v X) (v n)) := by
  have rep :=
    dAnd.{w} (α := α) (disName P n) (dEx (dAnd (disRestriction (some T) (some i) none) (dAnd (dAll
    (dImp (dMem none (up2 n)) (dEx (dEx (dEx (dAnd (dMem (up2 none) (up5 X)) (dAnd (dcheck N (up4
    none) (up2 none) (some none)) (dAnd (dMem none (up5 P)) (dAnd (dresolved N (up5 T) (up5 l) none)
    (dkuratowski (some none) none (up3 none))))))))))) (dAll (dAll (dImp (dMem (some none) (up3 X))
    (dImp (dcheck N (up2 none) (some none) none) (dEx (dAnd (dAll (dIff (dMem none (some none))
    (dgraphValue (up5 n) (up2 none) none))) (dantichain (up4 P) (up4 R) none))))))))))
  exact rep

private theorem dlisting (N : Names.Codes) (T l k i P R X f : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MACodes.listing E N (v T) (v l) (v k) (v i) (v P) (v R) (v
      X) (v f)) := by
  have rep :=
    dAnd.{w} (α := α) (dgraphOn f k) (dEx (dAnd (disRange (some f) none) (dAnd (dinjectsInto none
    (some k)) (dAll (dIff (dMem none (some none)) (dnice N (up2 T) (up2 l) (up2 i) (up2 P) (up2 R)
    (up2 X) none))))))
  exact rep

private theorem dforcedAnti (C : Atomic.Codes) (P R Q S D p : α) :
    Rep.{w} (α := α) (fun _ _ E v => Successor.forcedAnti E C (v P) (v R) (v Q) (v S) (v D) (v p)) := by
  have rep :=
    dAll.{w} (α := α) (dImp (dMem none (some P)) (dImp (dgraphValue (some R) none (some p)) (dAnd
    (dAll (dImp (disName (up2 P) none) (dImp (dTest C.member (up2 P) (up2 R) none (up2 D) (some
    none)) (dTest C.member (up2 P) (up2 R) none (up2 Q) (some none))))) (dAll (dAll (dAll (dImp
    (disName (up4 P) (up2 none)) (dImp (disName (up4 P) (some none)) (dImp (disName (up4 P) none)
    (dImp (dTest C.member (up4 P) (up4 R) (up2 none) (up4 D) (up3 none)) (dImp (dTest C.member (up4
    P) (up4 R) (some none) (up4 D) (up3 none)) (dImp (dTest C.member (up4 P) (up4 R) none (up4 Q)
    (up3 none)) (dImp (dbelow C (up4 P) (up4 R) (up4 Q) (up4 S) none (up2 none) (up3 none)) (dImp
    (dbelow C (up4 P) (up4 R) (up4 Q) (up4 S) none (some none) (up3 none)) (dTest C.equal (up4 P)
    (up4 R) (up2 none) (some none) (up3 none))))))))))))))))
  exact rep

private theorem dforcedCcc (C : Atomic.Codes) (P R Q S cw : α) :
    Rep.{w} (α := α) (fun _ _ E v => Successor.forcedCcc E C (v P) (v R) (v Q) (v S) (v cw)) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dImp (dMem (some none) (up2 P)) (dImp (disName (up2 P) none) (dImp
    (dforcedAnti C (up2 P) (up2 R) (up2 Q) (up2 S) none (some none)) (dcccTest C (up2 P) (up2 R) none
    (up2 cw) (up2 Q) (some none))))))
  exact rep

private theorem dcccFactors (C : Atomic.Codes) (N : Names.Codes) (o k Q S F : α) :
    Rep.{w} (α := α) (fun _ _ E v => Core.MAIteration.cccFactors E C N (v o) (v k) (v Q) (v S) (v F)) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dAll (dImp (dMem (up5 none) (up6 k)) (dImp (dstage
    (up6 F) (up5 none) (up4 none) (up3 none) (up2 none)) (dImp (dgraphValue (up6 Q) (up5 none) (some
    none)) (dImp (dgraphValue (up6 S) (up5 none) none) (dEx (dEx (dAnd (dgreatest (up6 none) (up5
    none) (some none)) (dAnd (dcheck N (some none) (up8 o) none) (dforcedCcc C (up6 none) (up5 none)
    (up3 none) (up2 none) none))))))))))))))
  exact rep

-- The translation relation is represented for each fixed external formula.
private theorem dtranslates (c : ClassRec.Rel 1) (U P e : α) :
    Rep.{w} (α := α) (fun _ _ E v => Reduction.translates E (v U) (v P) (graphValue E (v e))
      (Reduction.trName E c (v e))) := by
  have rep :=
    dAnd.{w} (α := α) (dAll (dEx (dAnd (dtrName c (up2 e) (some none) none) (dAll (dImp (dtrName c
    (up3 e) (up2 none) none) (dEq none (some none))))))) (dAll (dAll (dImp (disName (up2 U) (some
    none)) (dImp (dtrName c (up2 e) (some none) none) (dAnd (disName (up2 P) none) (dAll (dAll (dIff
    (dgraphValue (up2 none) (some none) none) (dEx (dEx (dAnd (dgraphValue (up5 none) (some none)
    none) (dAnd (dtrName c (up6 e) (some none) (up3 none)) (dgraphValue (up6 e) none (up2
    none))))))))))))))
  exact rep

private theorem dcodes (l X : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∃ B, isProduct E (v l) (v l) B ∧ isProduct E B B (v X) ∧ isCardOf
      E (v X) (v l)) := by
  have rep :=
    dEx.{w} (α := α) (dAnd (disProduct (some l) (some l) none) (dAnd (disProduct none none (some X))
    (disCardOf (some X) (some l))))
  exact rep

private theorem denumerates (N : Names.Codes) (F L T l k X : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∀ a P R D h, stage E (v F) a P R D → graphValue E (v L) a h →
      listing E N (v T) (v l) (v k) a P R (v X) h) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dImp (dstage (up5 F) (up4 none) (up3 none) (up2 none)
    (some none)) (dImp (dgraphValue (up5 L) (up4 none) none) (dlisting N (up5 T) (up5 l) (up5 k) (up4
    none) (up3 none) (up2 none) (up5 X) none)))))))
  exact rep

private theorem dreserved (N : Names.Codes) (r F T Q S o l z u : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∀ i b P R D t q s, graphValue E (v r) i b → stage E (v F) b P R D
      → isRestriction E (v T) b t → graphValue E (v Q) b q → graphValue E (v S) b s → ∃ y d, cohenCopy
      E (v o) (v l) (v z) (v u) y d ∧ check E N t y q ∧ check E N t d s) := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dAll (dAll (dAll (dImp (dgraphValue (up8 r) (up7 none)
    (up6 none)) (dImp (dstage (up8 F) (up6 none) (up5 none) (up4 none) (up3 none)) (dImp
    (disRestriction (up8 T) (up6 none) (up2 none)) (dImp (dgraphValue (up8 Q) (up6 none) (some none))
    (dImp (dgraphValue (up8 S) (up6 none) none) (dEx (dEx (dAnd (dcohenCopy (up10 o) (up10 l) (up10
    z) (up10 u) (some none) none) (dAnd (dcheck N (up4 none) (some none) (up3 none)) (dcheck N (up4
    none) none (up2 none))))))))))))))))))
  exact rep

private theorem dunused (N : Names.Codes) (r f F T Q S z : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∀ b P R D t q s, (¬ ∃ i, graphValue E (v r) i b) → (¬ ∃ x,
      graphValue E (v f) x b) → stage E (v F) b P R D → isRestriction E (v T) b t → graphValue E (v Q)
      b q → graphValue E (v S) b s → ∃ y d, trivial E (v z) y d ∧ check E N t y q ∧ check E N t d s)
      := by
  have rep :=
    dAll.{w} (α := α) (dAll (dAll (dAll (dAll (dAll (dAll (dImp (dNot (dEx (dgraphValue (up8 r) none
    (up7 none)))) (dImp (dNot (dEx (dgraphValue (up8 f) none (up7 none)))) (dImp (dstage (up7 F) (up6
    none) (up5 none) (up4 none) (up3 none)) (dImp (disRestriction (up7 T) (up6 none) (up2 none))
    (dImp (dgraphValue (up7 Q) (up6 none) (some none)) (dImp (dgraphValue (up7 S) (up6 none) none)
    (dEx (dEx (dAnd (dtrivial (up9 z) (some none) none) (dAnd (dcheck N (up4 none) (some none) (up3
    none)) (dcheck N (up4 none) none (up2 none))))))))))))))))))
  exact rep

private theorem dwitness (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)) (c : ClassRec.Rel 1)
      (U P T a b n t l z u R q s : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∃ e m cl cz cu, (∀ x y, graphValue E e x y ↔ E x (v U) ∧ E y (v
      P) ∧ pad E (v T) (v a) (v b) x y) ∧ Reduction.translates E (v U) (v P) (graphValue E e)
      (Reduction.trName E c e) ∧ Reduction.trName E c e (v n) m ∧ check E N (v t) (v l) cl ∧ check E N
      (v t) (v z) cz ∧ check E N (v t) (v u) cu ∧ forces E C (v P) (v R) Set.univ ![m,cl,cz,cu,(v
      q),(v s)] (parse φ) Fin.elim0 (v t)) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dEx (dEx (dEx (dAnd (dAll (dAll (dIff (dgraphValue (up6 none) (some none)
    none) (dAnd (dMem (some none) (up7 U)) (dAnd (dMem none (up7 P)) (dpad (up7 T) (up7 a) (up7 b)
    (some none) none)))))) (dAnd (dtranslates c (up5 U) (up5 P) (up4 none)) (dAnd (dtrName c (up4
    none) (up5 n) (up3 none)) (dAnd (dcheck N (up5 t) (up5 l) (up2 none)) (dAnd (dcheck N (up5 t)
    (up5 z) (some none)) (dAnd (dcheck N (up5 t) (up5 u) none) (dbranchTest C φ (up5 P) (up5 R) (up3
    none) (up2 none) (some none) none (up5 q) (up5 s) (up5 t))))))))))))
  exact rep

private theorem dresult (C : Atomic.Codes) (N : Names.Codes) (ψ : Form (Fin 1)) (P R T k l : α) :
    Rep.{w} (α := α) (fun _ _ E v => ∃ t c, greatest E (v P) (v R) t ∧ isRestriction E (v T) (v k) t ∧
      check E N t (v l) c ∧ forces E C (v P) (v R) Set.univ ![c] (parse ψ) Fin.elim0 t) := by
  have rep :=
    dEx.{w} (α := α) (dEx (dAnd (dgreatest (up2 P) (up2 R) (some none)) (dAnd (disRestriction (up2 T)
    (up2 k) (some none)) (dAnd (dcheck N (some none) (up2 l) none) (dmaTest C ψ (up2 P) (up2 R) none
    (some none))))))
  exact rep

variable {A H : Type w} [Nonempty A] [Nonempty H] {E : A → A → Prop} {D : H → H → Prop}
  {j : H → A}

-- The rest of the proof uses only agreement on formulas and the Skolem closure.
private def Agree (D : H → H → Prop) (E : A → A → Prop) (j : H → A) :=
  ∀ {β : Type} (p : Form β) (v : β → H),
    Core.satisfies D p v ↔ Core.satisfies E p (j ∘ v)

private theorem move (a : Agree D E j) (h : Rep P) (v : α → H) :
    P H D v ↔ P A E (j ∘ v) := by
  obtain ⟨p,hp⟩ := h
  exact (hp H D v).symm.trans ((a p v).trans (hp A E _))

private theorem sentence (a : Agree D E j) (σ : L.Sentence) :
    Core.satisfies D σ default ↔ Core.satisfies E σ default := by
  have h := a σ default
  rw [Unique.eq_default (j ∘ (default : Empty → H))] at h
  exact h

private theorem groundDown (a : Agree D E j) (C : Atomic.Codes) (N : Names.Codes)
    (o l k : H) (g : Ground E C N (j o) (j l) (j k)) : Ground D C N o l k :=
  ⟨fun σ hs => (sentence a σ).mpr (g.zf σ hs),
    (sentence a _).mpr g.ac, (sentence a _).mpr g.gch,
    (move a (dleastInductive 0) ![o]).mpr g.omega,
    (move a (disSuccessorCardinal 0 1) ![o,l]).mpr g.first,
    (move a (disSuccessorCardinal 0 1) ![l,k]).mpr g.second,
    (move a (dvalid C) (Fin.elim0 : Fin 0 → H)).mpr g.valid,
    (move a (dlaws N) (Fin.elim0 : Fin 0 → H)).mpr g.names⟩

private theorem constructionDown (h : Agree D E j) (C : Atomic.Codes) (N : Names.Codes)
    (φ : Form (Fin 6)) (o l k f r z u X I Q S T F : H)
    (g : Construction E C N φ (j o) (j l) (j k) (j f) (j r) (j z) (j u) (j X)
      (j I) (j Q) (j S) (j T) (j F)) :
    Construction D C N φ o l k f r z u X I Q S T F := by
  refine ⟨(move h (dschedule 0 1 2) ![k,f,r]).mpr g.plan,
    (move h (dvoidSet 0) ![z]).mpr g.zero,
    (move h (dnextSet 0 1) ![z,u]).mpr g.one,
    (move h (dcodes 0 1) ![l,X]).mpr g.codes,
    (move h (diteration C N 0 1 2 3 4 5) ![l,k,Q,S,T,F]).mpr g.system,
    (move h (dgraphOn 0 1) ![I,k]).mpr g.lists,
    (move h (denumerates N 0 1 2 3 4 5) ![F,I,T,l,k,X]).mpr g.enumerates,
    (move h (dcccFactors C N 0 1 2 3 4) ![o,k,Q,S,F]).mpr g.forced,
    (move h (dreserved N 0 1 2 3 4 5 6 7 8) ![r,F,T,Q,S,o,l,z,u]).mpr g.reserved,
    (move h (dunused N 0 1 2 3 4 5 6) ![r,f,F,T,Q,S,z]).mpr g.unused, ?_⟩
  -- The code c is external. Choose it in the large structure, then
  -- reflect the entire existential statement for that fixed code.
  intro a i b d n U V B P R W t q s ha hd hn hu hp ht hq hs
  obtain ⟨e,c,m,cl,cz,cu,hw⟩ := g.scheduled (j a) (j i) (j b) (j d) (j n)
    (j U) (j V) (j B) (j P) (j R) (j W) (j t) (j q) (j s)
    ((move h (dassigned 0 1 2 3) ![f,a,i,b]).mp ha)
    ((move h (dgraphValue 0 1 2) ![I,a,d]).mp hd)
    ((move h (dgraphValue 0 1 2) ![d,i,n]).mp hn)
    ((move h (dstage 0 1 2 3 4) ![F,a,U,V,B]).mp hu)
    ((move h (dstage 0 1 2 3 4) ![F,b,P,R,W]).mp hp)
    ((move h (disRestriction 0 1 2) ![T,b,t]).mp ht)
    ((move h (dgraphValue 0 1 2) ![Q,b,q]).mp hq)
    ((move h (dgraphValue 0 1 2) ![S,b,s]).mp hs)
  have hw' := (move h (dwitness C N φ c 0 1 2 3 4 5 6 7 8 9 10 11 12)
    ![U,P,T,a,b,n,t,l,z,u,R,q,s]).mpr ⟨e,m,cl,cz,cu,hw⟩
  obtain ⟨e',rest⟩ := hw'
  exact ⟨e',c,rest⟩

/-- Transfer the ground forcing clause by taking the Skolem closure of all
sixteen set parameters. The membership structure may be ill-founded. -/
theorem transfer : transfer_type.{w} := by
  intro ψ _ countableCase A _ E C N o l k g φ correct f r z u X I Q S T F cons P R B st
  let _ := Core.interpret E
  let v : Fin 16 → A := ![o,l,k,f,r,z,u,X,I,Q,S,T,F,P,R,B]
  let _ : Countable L.Symbols := by
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, PLift (n = 2)))
    infer_instance
  let _ : Countable (Σ n, (L.sum L.skolem₁).Functions n) :=
    Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
      (max_le le_rfl Cardinal.mk_le_aleph0))
  let K := Substructure.closure (L.sum L.skolem₁) (Set.range v)
  let J := K.elementarySkolem₁Reduct
  let y : Fin 16 → J := fun i => ⟨v i, Substructure.subset_closure (Set.mem_range_self i)⟩
  let _ : Nonempty J := ⟨y 0⟩
  let _ : Countable J := (Set.countable_range v).substructure_closure (L.sum L.skolem₁)
  let D : J → J → Prop := fun a b => E a.val b.val
  have h : Agree D E (fun x : J => x.val) := by
    intro β p s
    have eq : Core.interpret D = (inferInstance : L.Structure J) := by
      apply Structure.ext
      · funext n f
        exact nomatch f
      · rfl
    unfold Core.satisfies
    rw [eq]
    exact (J.subtype.map_formula p s).symm
  have gd := groundDown h C N (y 0) (y 1) (y 2) g
  have cd := constructionDown h C N φ (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
    (y 7) (y 8) (y 9) (y 10) (y 11) (y 12) cons
  have sd := (move h (dstage 0 1 2 3 4) ![y 12,y 2,y 13,y 14,y 15]).mpr st
  have result := countableCase D C N _ _ _ gd φ correct _ _ _ _ _ _ _ _ _ _ cd
    (y 13) (y 14) (y 15) sd
  exact (move h (dresult C N ψ 0 1 2 3 4) ![y 13,y 14,y 11,y 2,y 1]).mp result

end JointFoundations.FND02.MACountableTransfer
