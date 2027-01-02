import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize

open FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core Core.Truth Core.Absolute Core.Omega Codes
open PC2D1.FND06.SetTheory
universe u
namespace PC2D1.FND06.Relativize

theorem restriction : Expected.restriction.{u} :=
  ⟨@interpretation, @restrictedQuantifiers, @setInterpretation, @deltaZeroAbsolute⟩

theorem parameters : Expected.parameters.{u} := by
  intro M _ E c α p s
  exact (classInterpretation E c p s).symm

theorem substitution : Expected.substitution.{u} := by
  intro M _ E c α β p t s
  let _ := Core.interpret (sub E (Core.classSet E c))
  exact (parameters E c _ s).trans (BoundedFormula.realize_subst (φ := p) (tf := t)
    (v := s) (xs := default))

theorem tables : Expected.tables.{u} := by
  refine ⟨internalTruth, ?_⟩
  intro M _ E H o ho D P l r b m e a t ht n c s h hc hs hh
  exact holdsStep (D := D) (P := P) ⟨H,ho,l,r⟩ ht hc hs hh

theorem displayed : Expected.displayed.{u} := by
  intro M _ E H o ho D P l r A
  constructor
  · intro α p f v s hs hv
    exact standardSat E H o ho D P l r A.domain A.edges A.valid
      (fun x y => Core.graphValue E A.edges x.val y.val) (fun _ _ => Iff.rfl) p f v s hs hv
  · intro n v
    exact (finiteSat E H o ho D P l r A.domain A.edges A.valid n ⊥ v).1

theorem absolute : Expected.absolute.{u} := by
  classical
  obtain ⟨P,T,hT,agree⟩ := hierarchyAbsoluteness.{u}
  refine ⟨P,insert Core.pairingAx T,?_,?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl|k
    · simp [Core.ZF]
    · exact hT k
  intro M _ E H
  obtain ⟨machines,abs⟩ := agree E H
  constructor
  · obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
    exact ⟨o,ho,machines o ho⟩
  intro S _ d hS
  obtain ⟨o,hi,ho,p,⟨D,l,r,cs,I,A,B⟩,_⟩ :=
    abs S d (fun σ h => hS σ (Finset.mem_insert_of_mem h))
  refine ⟨o,hi,ho,D,l,r,cs,I,A,B,?_⟩
  intro b m e a u t _ hu ht s hs c h
  have C : Context D P := ⟨H,ho,l,r⟩
  exact compareGraph d C A (hS _ (Finset.mem_insert_self _ _)) p hu ht hs c h

private theorem guard_iff {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {β : Type} (g : Fin c.arity → β) (v : β → M) (hv : ∀ i, v (g i) = c.params i) (x : M) :
    Core.truth E (guard c g) (fun i => i.elim x v) ↔ x ∈ Core.classSet E c := by
  let _ := Core.interpret E
  unfold Core.truth guard
  rw [Formula.realize_relabel]
  change Formula.Realize _ _ ↔ Formula.Realize c.predicate (fun i => i.elim x c.params)
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => exact hv i

private def joined {M : Type u} [Nonempty M] (E : M → M → Prop) (c : ClassCode M)
    {n : ℕ} (v : Fin n → Core.classSet E c) : Fin (n + c.arity) → M :=
  Sum.elim (Subtype.val ∘ v) c.params ∘ finSumFinEquiv.symm

theorem separate : Expected.separate.{u} := by
  intro M _ E c n p ax v a ha
  obtain ⟨b,hb⟩ := (separationSemantics E _).mp ax a (joined E c v)
  refine ⟨b,fun x => (hb x).trans (and_congr_right fun hx => ?_)⟩
  rw [exists_prop_of_true (ha x hx)]
  symm
  apply interpretation
  · intro i
    cases i <;> simp [joined]
  · apply guard_iff
    simp [joined]

theorem replace : Expected.replace.{u} := by
  intro M _ E c n p ax v a ha R funR
  let Q := fun x y => Core.satisfies E (repForm c p)
    (fun i => i.elim y (fun j => j.elim x (joined E c v)))
  have spec (x : Core.classSet E c) (y : M) :
      Q x.val y ↔ ∃ hy : y ∈ Core.classSet E c, R x ⟨y,hy⟩ := by
    let _ := Core.interpret E
    unfold Q Core.satisfies repForm
    rw [Formula.realize_inf]
    have g := guard_iff E c (fun j => some (finSumFinEquiv (Sum.inr j)))
      (fun j => j.elim x.val (joined E c v)) (by simp [joined]) y
    refine ⟨fun h => ⟨g.mp h.1,?_⟩,?_⟩
    · refine (interpretation E _ _ _ _ _ _ ?_ ?_).mpr h.2
      · rintro (_|(_|i)) <;> simp [joined]
      · apply guard_iff
        simp [joined]
    · rintro ⟨hy,h⟩
      refine ⟨g.mpr hy, (interpretation E _ _ _ _ _ _ ?_ ?_).mp h⟩
      · rintro (_|(_|i)) <;> simp [joined]
      · apply guard_iff
        simp [joined]
  have total (x : M) (hx : E x a) : ∃! y, Q x y := by
    let z : Core.classSet E c := ⟨x,ha x hx⟩
    obtain ⟨y,h,u⟩ := funR z hx
    refine ⟨y.val,(spec z _).mpr ⟨y.property,h⟩,?_⟩
    intro t ht
    obtain ⟨k,l⟩ := (spec z t).mp ht
    exact congrArg Subtype.val (u ⟨t,k⟩ l)
  obtain ⟨b,hb⟩ := (replacementSemantics E _).mp ax a (joined E c v) total
  refine ⟨b,fun y => (hb y).trans ?_⟩
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,ha x hx⟩,hx,(spec ⟨x,ha x hx⟩ y).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x.val,hx,(spec x y).mpr h⟩

end PC2D1.FND06.Relativize
