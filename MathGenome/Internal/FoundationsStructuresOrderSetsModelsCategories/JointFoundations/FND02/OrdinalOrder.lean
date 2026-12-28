import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDefs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core

private theorem realizeMember {M : Type w} (E : M → M → Prop) {α : Type}
    (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.mem x y) s ↔ E (s x) (s y) := by
  rfl

private theorem realizeEqual {M : Type w} [L.Structure M] {α : Type}
    (x y : α) (s : α → M) :
    Formula.Realize (Core.eq x y) s ↔ s x = s y := by
  rfl

theorem ordinalRealize : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a : α),
  (satisfies E (strictWellOrderOn a memRel) s ↔ memWellOrder E (s a)) ∧
  (satisfies E (ordinal a) s ↔ isOrdSet E (s a)) ∧
  (satisfies E (boundedOrdinal a) s ↔
    transSet E (s a) ∧ ∀ x, E x (s a) → transSet E x) := by
  intro M _ E α s a
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.ordinal, boundedOrdinal, Core.membershipTransitive,
    Core.strictWellOrderOn, Core.wellFoundedOn, Core.memRel, Core.relAt, Core.empty,
    Core.subset, Core.ball, Core.bex, univClause, existClause, Formula.realize_imp,
    Formula.realize_relabel, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    realizeMember, realizeEqual, Function.comp_def, Option.elim, not_forall, Classical.not_not,
    memWellOrder, isOrdSet, transSet, setIncl, and_assoc, or_assoc, and_imp, iff_self, true_and]

variable {M : Type w} [Nonempty M] {E : M → M → Prop}

private theorem extMembers (H : modelsZF E) {a b : M} (h : ∀ x, E x a ↔ E x b) : a = b :=
  (extensionalitySemantics E).mp (H _ ((memZF _).mpr (.inl rfl))) a b h

private theorem minimalMember (H : modelsZF E) (a : M) (h : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x := by
  obtain ⟨x,hx,hm⟩ := (foundationSemantics E).mp
    (H _ ((memZF _).mpr (by simp))) a h
  exact ⟨x,hx,fun y hy hyx => hm y hyx hy⟩

private theorem noSelf (H : modelsZF E) (a : M) : ¬ E a a := by
  obtain ⟨b,hb⟩ := (pairingSemantics E).mp
    (H _ ((memZF _).mpr (.inr (.inr (.inl rfl))))) a a
  have ha := (hb a).mpr (.inl rfl)
  obtain ⟨x,hx,hm⟩ := minimalMember H b ⟨a,ha⟩
  have : x = a := ((hb x).mp hx).elim id id
  subst x
  exact hm a ha

omit [Nonempty M] in
theorem ordMember {a i : M} (ha : isOrdSet E a) (hi : E i a) : isOrdSet E i := by
  obtain ⟨ht,hw,hr,hc,htr⟩ := ha
  have sub := ht i hi
  exact ⟨fun x hx y hy => htr y (ht x (sub x hx) y hy) x (sub x hx) i hi ⟨hy,hx⟩,
    fun b hb => hw b (fun x hx => sub x (hb x hx)),
    fun x hx => hr x (sub x hx),
    fun x hx y hy => hc x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => htr x (sub x hx) y (sub y hy) z (sub z hz)⟩

private theorem leastOutside (H : modelsZF E) {a b : M} (ha : isOrdSet E a)
    (hd : ∀ x, E x b → ∀ y, E y a → E y x → E y b)
    (h : ¬ setIncl E a b) :
    ∃ x, E x a ∧ ∀ y, E y x ↔ E y a ∧ E y b := by
  obtain ⟨d,hdiff,_⟩ := exactSubset E H (n := 1) (Core.mem none (some 0)).not (fun _ => b) a
  have diff (x : M) : E x d ↔ E x a ∧ ¬ E x b := by
    let _ := Core.interpret E
    simpa only [Core.satisfies, Formula.realize_not, realizeMember, Option.elim] using hdiff x
  have ne : ∃ x, E x d := by
    by_contra hn
    exact h fun x hx => Classical.byContradiction fun hn' => hn ⟨x,(diff x).mpr ⟨hx,hn'⟩⟩
  obtain ⟨x,hx,hm⟩ := minimalMember H d ne
  obtain ⟨hxa,hxb⟩ := (diff x).mp hx
  refine ⟨x,hxa,fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have hya := ha.1 x hxa y hy
    exact ⟨hya,Classical.byContradiction fun hyb => hm y ((diff y).mpr ⟨hya,hyb⟩) hy⟩
  · rintro ⟨hya,hyb⟩
    rcases ha.2.2.2.1 y hya x hxa with e | lt | gt
    · exact (hxb (e ▸ hyb)).elim
    · exact lt
    · exact (hxb (hd y hyb x hxa gt)).elim

theorem ordinalSegments : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a i : M), isOrdSet E a →
  (E i a ↔ properInitial E i a) ∧ (E i a → isOrdSet E i) := by
  intro M _ E H a i ha
  refine ⟨⟨fun hi => ?_, ?_⟩,ordMember ha⟩
  · exact ⟨ha.1 i hi,fun e => noSelf H a (e ▸ hi),
      fun x hx y _ => (ordMember ha hi).1 x hx y⟩
  · rintro ⟨sub,ne,hd⟩
    obtain ⟨x,hx,h⟩ := leastOutside H ha hd (fun ba =>
      ne (extMembers H fun t => ⟨sub t,ba t⟩))
    have e : x = i := extMembers H fun t =>
      (h t).trans ⟨And.right,fun ht => ⟨sub t ht,ht⟩⟩
    exact e ▸ hx

private theorem inclMem (H : modelsZF E) {a b : M} (ha : isOrdSet E a)
    (hb : isOrdSet E b) (h : setIncl E a b) (ne : a ≠ b) : E a b :=
  ((ordinalSegments E H b a hb).1).mpr ⟨h,ne,fun x hx y _ => ha.1 x hx y⟩

theorem ordinalComparison : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a b : M), isOrdSet E a → isOrdSet E b →
  (E a b ∨ a = b ∨ E b a) ∧ (E a b → a ≠ b ∧ ¬ E b a) ∧
  (E b a → a ≠ b) ∧ (setIncl E a b ↔ E a b ∨ a = b) ∧
  (E a b ↔ setIncl E a b ∧ a ≠ b) := by
  intro M _ E H a b ha hb
  have tri : E a b ∨ a = b ∨ E b a := by
    by_cases eq : a = b
    · exact .inr (.inl eq)
    by_cases ab : setIncl E a b
    · exact .inl (inclMem H ha hb ab eq)
    by_cases ba : setIncl E b a
    · exact .inr (.inr (inclMem H hb ha ba (Ne.symm eq)))
    obtain ⟨x,hx,px⟩ := leastOutside H ha (fun t ht y _ => hb.1 t ht y) ab
    obtain ⟨y,hy,py⟩ := leastOutside H hb (fun t ht y _ => ha.1 t ht y) ba
    have e : x = y := extMembers H fun t => (px t).trans (and_comm.trans (py t).symm)
    exact (noSelf H x ((px x).mpr ⟨hx,e.symm ▸ hy⟩)).elim
  have ne : E a b → a ≠ b := fun h e => noSelf H b (e ▸ h)
  refine ⟨tri,fun h => ⟨ne h,fun g => noSelf H b (hb.1 a h b g)⟩,
    fun h e => noSelf H b (e ▸ h),⟨fun sub => ?_,?_⟩,
    ⟨fun h => ⟨hb.1 a h,ne h⟩,fun h => inclMem H ha hb h.1 h.2⟩⟩
  · exact or_iff_not_imp_right.mpr (inclMem H ha hb sub)
  · rintro (h | rfl)
    · exact hb.1 a h
    · exact fun _ h => h

theorem ordinalsWellOrdered (H : modelsZF E) {a : M}
    (ha : ∀ x, E x a → isOrdSet E x) : memWellOrder E a := by
  refine ⟨fun b _ => minimalMember H b,fun x _ => noSelf H x,?_,
    fun x _ y _ z hz h => (ha z hz).1 y h.2 x h.1⟩
  intro x hx y hy
  rcases (ordinalComparison E H x y (ha x hx) (ha y hy)).1 with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem ordinalFamily : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a : M), (∀ x, E x a → isOrdSet E x) →
  memWellOrder E a ∧ ∃ u, (∀ t, E t u ↔ ∃ x, E x a ∧ E t x) ∧
    isOrdSet E u ∧ (∀ x, E x a → E x u ∨ x = u) ∧
    (∀ b, isOrdSet E b → (∀ x, E x a → E x b ∨ x = b) → E u b ∨ u = b) ∧
    ((∀ x, ¬ E x a) → u = a ∧ ∀ x, ¬ E x u) := by
  intro M _ E H a ha
  obtain ⟨u,hu⟩ := (unionSemantics E).mp
    (H _ ((memZF _).mpr (.inr (.inr (.inr (.inl rfl)))))) a
  have members : ∀ t, E t u → isOrdSet E t := by
    intro t ht
    obtain ⟨x,hx,htx⟩ := (hu t).mp ht
    exact ordMember (ha x hx) htx
  have ou : isOrdSet E u := by
    refine ⟨?_,ordinalsWellOrdered H members⟩
    intro t ht y hy
    obtain ⟨x,hx,htx⟩ := (hu t).mp ht
    exact (hu y).mpr ⟨x,hx,(ha x hx).1 t htx y hy⟩
  refine ⟨ordinalsWellOrdered H ha,u,hu,ou,?_,?_,?_⟩
  · intro x hx
    exact (ordinalComparison E H x u (ha x hx) ou).2.2.2.1.mp
      fun t ht => (hu t).mpr ⟨x,hx,ht⟩
  · intro b hb ub
    apply (ordinalComparison E H u b ou hb).2.2.2.1.mp
    intro t ht
    obtain ⟨x,hx,htx⟩ := (hu t).mp ht
    exact (ordinalComparison E H x b (ha x hx) hb).2.2.2.1.mpr (ub x hx) t htx
  · intro emptyA
    have emptyU : ∀ x, ¬ E x u := by
      intro t ht
      obtain ⟨x,hx,_⟩ := (hu t).mp ht
      exact emptyA x hx
    exact ⟨extMembers H fun t =>
      ⟨fun h => (emptyU t h).elim,fun h => (emptyA t h).elim⟩,emptyU⟩

/-- Foundation applied to the internal set of nonordinal members suffices,
even when membership is externally ill-founded. -/
theorem ordOfTransitiveMembers (H : modelsZF E) {a : M} (ht : transSet E a)
    (hm : ∀ x, E x a → transSet E x) : isOrdSet E a := by
  refine ⟨ht,ordinalsWellOrdered H ?_⟩
  obtain ⟨d,hd,_⟩ := exactSubset E H (n := 0) (Core.ordinal none).not Fin.elim0 a
  have bad (x : M) : E x d ↔ E x a ∧ ¬ isOrdSet E x := by
    let s : Option (Fin 0) → M := fun i => i.elim x Fin.elim0
    refine (hd x).trans (and_congr_right fun _ => ?_)
    exact (graphLogic E s id (Core.ordinal none) (Core.ordinal none) (Core.ordinal none)
      none (Core.ordinal none) (Core.ordinal none)).2.1.trans
      (not_congr (ordinalRealize E s none).2.1)
  intro x hx
  by_contra hn
  obtain ⟨y,hy,minY⟩ := minimalMember H d ⟨x,(bad x).mpr ⟨hx,hn⟩⟩
  obtain ⟨hya,ny⟩ := (bad y).mp hy
  apply ny
  refine ⟨hm y hya,ordinalsWellOrdered H ?_⟩
  intro z hz
  by_contra nz
  exact minY z ((bad z).mpr ⟨ht y hya z hz,nz⟩) hz

theorem ordinalBoundedTest : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) {α : Type} (s : α → M) (a : α),
  satisfies E (ordinal a) s ↔ satisfies E (boundedOrdinal a) s := by
  intro M _ E H α s a
  obtain ⟨_,ho,hb⟩ := ordinalRealize E s a
  rw [ho,hb]
  exact ⟨fun h => ⟨h.1,fun _ hx => (ordMember h hx).1⟩,
    fun h => ordOfTransitiveMembers H h.1 h.2⟩

end JointFoundations.FND02
