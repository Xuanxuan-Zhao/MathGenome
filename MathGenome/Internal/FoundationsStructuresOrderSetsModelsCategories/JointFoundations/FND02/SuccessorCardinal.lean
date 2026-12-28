import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private nextEq closeNext cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private realSize buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k l o : M}

theorem successorRealize : Specs.JointFoundations.FND02.successorRealize_type.{w} := by
  intro M _ E α s k l
  let _ := interpret E
  simp only [Core.satisfies,Core.omegaTwo,Core.omegaOne,Core.successorCardinal,Core.ordinalLt,
    Core.initialOrdinal,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
    Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,realSize,
    Hartogs.ro,Option.elim,isSuccessorCardinal,isInitial,Omega.leastInductive,
    Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl,and_assoc,iff_self,and_self]

private theorem largerInitial (H : modelsZF E) (hl : isInitial E l) (h : E k l) :
    ¬ injectsInto E l k :=
  fun i => hl.2 k h (cantorBernstein E H l k i (inclusionInjection H (hl.1.1 k h)))

theorem successorUnique (H : modelsZF E) {a b : M}
    (u : isSuccessorCardinal E k a) (v : isSuccessorCardinal E k b) : a = b := by
  rcases (ordinalComparison E H a b u.2.1.1 v.2.1.1).1 with h | h | h
  · exact (v.2.2.2 a h ⟨u.2.1,u.2.2.1⟩).elim
  · exact h
  · exact (u.2.2.2 b h ⟨v.2.1,v.2.2.1⟩).elim

private theorem hartogsWitness (H : modelsZF E) (hk : isInitial E k) :
    ∃ l, isSuccessorCardinal E k l ∧
      (∀ t, isOrdSet E t → ¬ injectsInto E t k → E l t ∨ l = t) ∧
      (∀ t, E t l ↔ isOrdSet E t ∧ injectsInto E t k) := by
  obtain ⟨l,ol,noninj,least,below,_⟩ := hartogs E H k
  refine ⟨l,⟨hk,⟨ol,?_⟩,(below k).mpr ⟨hk.1,inclusionInjection H (fun _ h => h)⟩,?_⟩,
    least,below⟩
  · intro t ht e
    exact noninj (injectionTrans H (sizeInjections H e).1 ((below t).mp ht).2)
  · rintro t ht ⟨it,kt⟩
    exact largerInitial H it kt ((below t).mp ht).2

theorem hartogsSuccessor : Specs.JointFoundations.FND02.hartogsSuccessor_type.{w} := by
  intro M _ E H k hk
  obtain ⟨l,h,_⟩ := hartogsWitness H hk
  exact ⟨l,h,fun _ t => successorUnique H t h⟩

theorem successorBounds : Specs.JointFoundations.FND02.successorBounds_type.{w} := by
  intro M _ E H k l hl
  obtain ⟨a,ha,h⟩ := hartogsWitness H hl.1
  exact ⟨largerInitial H hl.2.1 hl.2.2.1,successorUnique H ha hl ▸ h⟩

-- Shift the tail starting at t one step forward.
private theorem skipPoint (H : modelsZF E) (ho : Omega.leastInductive E o) (t : M) (ht : E t o) :
    ∃ d, (∀ x, E x d ↔ E x o ∧ x ≠ t) ∧ injectsInto E o d := by
  let q : Form (Option (Fin 1)) := (Core.eq none (some 0)).not
  obtain ⟨d,hd⟩ := cut H o (fun x => x ≠ t) q (fun _ => t) (by
    intro x
    let _ := interpret E
    simp only [q,Core.satisfies,Formula.realize_not,eqReal,Option.elim,ne_eq])
  let R := fun x y => (E x t ∧ y = x) ∨ (¬ E x t ∧ Omega.nextSet E x y)
  let p : Form (Option (Option (Fin 1))) :=
    (Core.mem (some none) (some (some 0)) ⊓ Core.eq none (some none)) ⊔
    ((Core.mem (some none) (some (some 0))).not ⊓ Core.successor (some none) none)
  have hs (x y) : instanceRel E p (fun _ => t) x y ↔ R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Core.successor,univClause,Formula.realize_iff,
      Formula.realize_sup,Formula.realize_inf,Formula.realize_not,memReal,eqReal,Option.elim,
      R,Omega.nextSet]
  have fn (x) (hx : E x o) : ∃! y, R x y := by
    by_cases h : E x t
    · simp [R,h]
    · obtain ⟨s,_,ns⟩ := ho.1.2 x hx
      simpa [R,h] using (show ∃! y, Omega.nextSet E x y from
        ⟨s,ns,fun _ r => nextEq H r ns⟩)
  have tr := omegaOrder E H o ho
  have into (x y) (hx : E x o) (r : R x y) : E y d := by
    apply (hd y).mpr
    rcases r with ⟨h,rfl⟩ | ⟨h,n⟩
    · exact ⟨hx,fun e => noSelf H t (e ▸ h)⟩
    · exact ⟨closeNext H ho.1 hx n,fun e => h (e ▸ (n x).mpr (.inr rfl))⟩
  have inj (x y z) (hx : E x o) (hy : E y o) (r : R x z) (s : R y z) : x = y := by
    rcases r with ⟨h,rfl⟩ | ⟨h,n⟩
    · rcases s with ⟨_,e⟩ | ⟨g,m⟩
      · exact e
      · exact (g ((tr.2 t ht).1 _ h y ((m y).mpr (.inr rfl)))).elim
    · rcases s with ⟨g,rfl⟩ | ⟨_,m⟩
      · exact (h ((tr.2 t ht).1 _ g x ((n x).mpr (.inr rfl)))).elim
      · rcases (m x).mp ((n x).mpr (.inr rfl)) with xy | e
        · rcases (n y).mp ((m y).mpr (.inr rfl)) with yx | e
          · exact (noSelf H x ((tr.2 x hx).1 y yx x xy)).elim
          · exact e.symm
        · exact e
  exact ⟨d,hd,(buildInjection H o d R p (fun _ => t) hs fn into inj).1⟩

theorem omegaInitial (H : modelsZF E) (AC : satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) : isInitial E o := by
  have tr := omegaOrder E H o ho
  have oo := ordOfTransitiveMembers (E := E) (a := o) H tr.1 (fun x h => (tr.2 x h).1)
  obtain ⟨k,⟨card,ik⟩,_⟩ := cardinalExists E H AC o
  rcases (ordinalComparison E H k o ik.1 oo).1 with hk | hk | hk
  · obtain ⟨f,hf,range,inj⟩ := card.2.1
    rcases (tr.2 k hk).2.2.1 with zero | ⟨i,hi,n⟩
    · obtain ⟨z,hz,_⟩ := ho.1.1
      obtain ⟨y,hy,_⟩ := hf.1.2 z hz
      exact (zero y ((range y).mpr ⟨z,hy⟩)).elim
    -- Omit the preimage of the last point, then restrict the bijection.
    obtain ⟨t,ht⟩ := (range i).mp ((n i).mpr (.inr rfl))
    obtain ⟨d,hd,skip⟩ := skipPoint H ho t ((hf.1.1 t).mpr ⟨i,ht⟩)
    let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) (some none) none
    have spec (x y) : instanceRel E p (fun _ => f) x y ↔ graphValue E f x y := by
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,p,realEval,Option.elim]
    have into (x y) (hx : E x d) (h : graphValue E f x y) : E y i := by
      rcases (n y).mp ((range y).mpr ⟨x,h⟩) with e | e
      · exact e
      · exact ((hd x).mp hx).2 (inj x t i (e ▸ h) ht) |>.elim
    have di := (buildInjection H d i (graphValue E f) p (fun _ => f) spec
      (fun x hx => hf.1.2 x ((hd x).mp hx).1) into (fun x y z _ _ => inj x y z)).1
    exact (card.2.2 i ((n i).mpr (.inr rfl)) (cantorBernstein E H o i
      (injectionTrans H skip di) (inclusionInjection H (oo.1 i hi)))).elim
  · exact hk ▸ ik
  · exact (largerInitial H ik hk (sizeInjections H card.2.1).2).elim

theorem firstUncountables : Specs.JointFoundations.FND02.firstUncountables_type.{w} := by
  intro M _ E H AC o ho
  have io := omegaInitial H AC ho
  obtain ⟨a,ha,_⟩ := hartogsSuccessor E H o io
  obtain ⟨b,hb,_⟩ := hartogsSuccessor E H a ha.2.1
  obtain ⟨na,la,_⟩ := successorBounds E H o a ha
  have ob := hb.2.1.1.1 a hb.2.2.1 o ha.2.2.1
  refine ⟨io,a,b,ha,hb,⟨ha.2.1,na⟩,⟨hb.2.1,largerInitial H hb.2.1 ob⟩,
    fun t ht => la t ht.1.1 ht.2,?_⟩
  intro t ht ne
  have at' := (la t ht.1.1 ht.2).resolve_right (Ne.symm ne)
  exact (successorBounds E H a b hb).2.1 t ht.1.1 (largerInitial H ht.1 at')

end JointFoundations.FND02
