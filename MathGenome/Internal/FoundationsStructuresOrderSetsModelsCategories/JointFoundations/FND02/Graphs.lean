import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Graphs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_01

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core

private theorem memReal {M : Type w} (E : M → M → Prop) {α : Type}
    (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.mem x y) s ↔ E (s x) (s y) := by
  rfl

private theorem eqReal {M : Type w} [L.Structure M] {α : Type}
    (x y : α) (s : α → M) :
    Formula.Realize (Core.eq x y) s ↔ s x = s y := by
  rfl

theorem graphLogic : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {α β : Type} (s : α → M)
    (r : β → α) (h : Form β) (p q : Form α) (b : α) (u v : Form (Option α)),
  (satisfies E (Formula.relabel r h) s ↔ satisfies E h (s ∘ r)) ∧
  (satisfies E p.not s ↔ ¬ satisfies E p s) ∧
  (satisfies E (p ⊓ q) s ↔ satisfies E p s ∧ satisfies E q s) ∧
  (satisfies E (p ⊔ q) s ↔ satisfies E p s ∨ satisfies E q s) ∧
  (satisfies E (p.imp q) s ↔ (satisfies E p s → satisfies E q s)) ∧
  (satisfies E (p.iff q) s ↔ (satisfies E p s ↔ satisfies E q s)) ∧
  (satisfies E (univ u) s ↔ ∀ x, satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (exist u) s ↔ ∃ x, satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (ball b u) s ↔ ∀ x, E x (s b) → satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (bex b u) s ↔ ∃ x, E x (s b) ∧ satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (exactSet u b) s ↔ ∀ x, E x (s b) ↔ satisfies E u (fun i => i.elim x s)) ∧
  (∀ x, satisfies E u (fun i => i.elim x s) →
    (∀ y, satisfies E u (fun i => i.elim y s) → y = x) →
    (satisfies E (withValue u v) s ↔ satisfies E v (fun i => i.elim x s))) := by
  intro M _ E α β s r h p q b u v
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.ball, Core.bex, exactSet, withValue,
    Formula.realize_relabel, univClause, existClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    memReal, Option.elim, iff_self, true_and]
  intro x hx hu
  constructor
  · rintro ⟨y, hy, hv⟩
    rwa [← hu y hy]
  · exact fun hv => ⟨x, hx, hv⟩

theorem graphFormulas : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {α : Type} (s : α → M) (a b z : α),
  (satisfies E (pair a b z) s ↔ kuratowski E (s a) (s b) (s z)) ∧
  (satisfies E (eval a b z) s ↔ graphValue E (s a) (s b) (s z)) ∧
  (satisfies E (functionGraph a b) s ↔ graphOn E (s a) (s b)) ∧
  (satisfies E (productEntry a b z) s ↔ ∃ x, E x (s a) ∧ ∃ y, E y (s b) ∧ kuratowski E x y (s z)) ∧
  (satisfies E (domainEntry a z) s ↔ ∃ y, graphValue E (s a) (s z) y) ∧
  (satisfies E (rangeEntry a z) s ↔ ∃ x, graphValue E (s a) x (s z)) ∧
  (satisfies E (compositeEntry a b z) s ↔
    ∃ x y t, graphValue E (s a) x y ∧ graphValue E (s b) y t ∧ kuratowski E x t (s z)) ∧
  (satisfies E (restrictedEntry a b z) s ↔ E (s z) (s a) ∧ ∃ x, E x (s b) ∧ ∃ y, kuratowski E x y (s z)) ∧
  (satisfies E (mapEntry a b z) s ↔ graphOn E (s z) (s a) ∧
    ∀ w, E w (s z) → ∃ x, E x (s a) ∧ ∃ y, E y (s b) ∧ kuratowski E x y w) := by
  intro M _ E α s a b z
  let _ := Core.interpret E
  simp only [Core.satisfies, productEntry, domainEntry, rangeEntry, compositeEntry,
    restrictedEntry, mapEntry, Core.ball, Core.bex, Core.unordered, Core.functionGraph,
    Core.domain, Core.uniqueValue, Core.eval, Core.pair, graphOn, graphValue, kuratowski,
    twoSet, ExistsUnique, univClause, existClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_sup, memReal, eqReal, Option.elim, iff_self, and_self, and_assoc]

variable {M : Type w} [Nonempty M] {E : M → M → Prop}

private theorem extSet (H : modelsZF E) {a b : M} (h : ∀ t, E t a ↔ E t b) : a = b :=
  (extensionalitySemantics E).mp (H _ ((memZF _).mpr (.inl rfl))) a b h

private theorem two (H : modelsZF E) (x y : M) : ∃ z, twoSet E x y z :=
  (pairingSemantics E).mp (H _ ((memZF _).mpr (.inr (.inr (.inl rfl))))) x y

private theorem twoEq (H : modelsZF E) {a b x y : M}
    (p : twoSet E a b x) (q : twoSet E a b y) : x = y :=
  extSet H fun t => (p t).trans (q t).symm

theorem pairExists : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, kuratowski E a b z := by
  intro M _ E H a b
  obtain ⟨s, hs⟩ := two H a a
  obtain ⟨t, ht⟩ := two H a b
  obtain ⟨z, hz⟩ := two H s t
  refine ⟨z, ⟨s, hs, t, ht, hz⟩, ?_⟩
  rintro w ⟨u, hu, v, hv, hw⟩
  rw [twoEq H hu hs, twoEq H hv ht] at hw
  exact twoEq H hw hz

omit [Nonempty M] in
private theorem firstCoord {a b p : M} (h : kuratowski E a b p) (x : M) :
    (∀ t, E t p → E x t) ↔ x = a := by
  obtain ⟨s, hs, t, ht, hp⟩ := h
  constructor
  · intro k
    exact or_self_iff.mp ((hs x).mp (k s ((hp s).mpr (.inl rfl))))
  · rintro rfl y hy
    rcases (hp y).mp hy with rfl | rfl
    · exact (hs _).mpr (.inl rfl)
    · exact (ht _).mpr (.inl rfl)

omit [Nonempty M] in
private theorem coords {a b p : M} (h : kuratowski E a b p) (x : M) :
    (∃ t, E t p ∧ E x t) ↔ x = a ∨ x = b := by
  obtain ⟨s, hs, t, ht, hp⟩ := h
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact .inl (or_self_iff.mp ((hs x).mp hx))
    · exact (ht x).mp hx
  · exact fun k => ⟨t, (hp _).mpr (.inr rfl), (ht x).mpr k⟩

theorem pairEquality : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b c d p q : M),
  kuratowski E a b p → kuratowski E c d q → (p = q ↔ a = c ∧ b = d) := by
  intro M _ E H a b c d p q hp hq
  constructor
  · rintro rfl
    have ac := (firstCoord hq a).mp ((firstCoord hp a).mpr rfl)
    subst c
    refine ⟨rfl, ?_⟩
    have k (x : M) := (coords hp x).symm.trans (coords hq x)
    rcases (k b).mp (.inr rfl) with h | h
    · rcases (k d).mpr (.inr rfl) with e | e
      · exact h.trans e.symm
      · exact e.symm
    · exact h
  · rintro ⟨rfl,rfl⟩
    exact (pairExists E H a b).unique hp hq

theorem graphEvaluation : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (f a x : M), graphOn E f a → E x a → ∃! y, graphValue E f x y := by
  exact fun _ _ _ _ _ h => h.1.2 _

private theorem exactUnique (H : modelsZF E) (P : M → Prop)
    (h : ∃ b, ∀ t, E t b ↔ P t) : ∃! b, ∀ t, E t b ↔ P t := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb, fun _ k => extSet H fun t => (k t).trans (hb t).symm⟩

theorem exactSubset : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → M) (a : M),
  ∃! b, ∀ x, E x b ↔ E x a ∧ satisfies E p (fun i => i.elim x v) := by
  intro M _ E H n p v a
  apply exactUnique H
  exact (separationSemantics E p).mp (H _ (Set.mem_union_left _
    (Set.mem_union_right _ (show ∃ m, ∃ q : Form (Option (Fin m)), separation p = separation q
      from ⟨n,p,rfl⟩)))) a v

theorem exactImage : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M) (a : M),
  (∀ x, E x a → ∃! y, instanceRel E p v x y) →
  ∃! b, ∀ y, E y b ↔ ∃ x, E x a ∧ instanceRel E p v x y := by
  intro M _ E H n p v a h
  apply exactUnique H
  exact (replacementSemantics E p).mp (H _ (Set.mem_union_right _
    (show ∃ m, ∃ q : Form (Option (Option (Fin m))), replacement p = replacement q
      from ⟨n,p,rfl⟩))) a v h

private theorem unionSet (H : modelsZF E) (a : M) :
    ∃ b, ∀ t, E t b ↔ ∃ u, E u a ∧ E t u :=
  (unionSemantics E).mp (H _ ((memZF _).mpr (.inr (.inr (.inr (.inl rfl)))))) a

private theorem power (H : modelsZF E) (a : M) :
    ∃ b, ∀ t, E t b ↔ ∀ u, E u t → E u a :=
  (powerSetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inr (.inr (.inr (.inl rfl))))))) a

private abbrev Slot := Option (Fin 2)
private def env (a b z : M) (i : Slot) := i.elim z (fun j => if j = 0 then a else b)

private theorem collect (H : modelsZF E) (a b bound : M) (P : M → Prop) (p : Form Slot)
    (spec : ∀ z, satisfies E p (env a b z) ↔ P z)
    (bounded : ∀ z, P z → E z bound) : ∃! c, ∀ z, E z c ↔ P z := by
  apply exactUnique H
  obtain ⟨c,hc,_⟩ := exactSubset E H p (fun j => if j = 0 then a else b) bound
  exact ⟨c, fun z => (hc z).trans
    ⟨fun h => (spec z).mp h.2, fun h => ⟨bounded z h, (spec z).mpr h⟩⟩⟩


theorem existsProduct : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isProduct E a b z := by
  intro M _ E H a b
  obtain ⟨u,hu⟩ := two H a b
  obtain ⟨v,hv⟩ := unionSet H u
  obtain ⟨p,hp⟩ := power H v
  obtain ⟨q,hq⟩ := power H p
  refine collect H a b q _ (productEntry (some 0) (some 1) none)
    (fun z => (graphFormulas E (env a b z) (some 0) (some 1) none).2.2.2.1) ?_
  rintro z ⟨x,hx,y,hy,h⟩
  apply (hq z).mpr
  intro t ht
  apply (hp t).mpr
  intro w hw
  apply (hv w).mpr
  rcases (coords h w).mp ⟨t,ht,hw⟩ with rfl | rfl
  · exact ⟨a,(hu a).mpr (.inl rfl),hx⟩
  · exact ⟨b,(hu b).mpr (.inr rfl),hy⟩

private theorem coordBound (H : modelsZF E) (f : M) :
    ∃ u, ∀ x y, graphValue E f x y → E x u ∧ E y u := by
  obtain ⟨v,hv⟩ := unionSet H f
  obtain ⟨u,hu⟩ := unionSet H v
  refine ⟨u, ?_⟩
  rintro x y ⟨z,hz,h⟩
  have k (w : M) (hw : w = x ∨ w = y) : E w u := by
    obtain ⟨t,ht,hw'⟩ := (coords h w).mpr hw
    exact (hu w).mpr ⟨t,(hv t).mpr ⟨z,hz,ht⟩,hw'⟩
  exact ⟨k x (.inl rfl), k y (.inr rfl)⟩

theorem existsDomain : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a : M), ∃! z, isDomain E a z := by
  intro M _ E H f
  obtain ⟨u,hu⟩ := coordBound H f
  refine collect H f f u _ (domainEntry (some 0) none)
    (fun z => (graphFormulas E (env f f z) (some 0) (some 1) none).2.2.2.2.1) ?_
  rintro x ⟨y,h⟩
  exact (hu x y h).1

theorem existsRange : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a : M), ∃! z, isRange E a z := by
  intro M _ E H f
  obtain ⟨u,hu⟩ := coordBound H f
  refine collect H f f u _ (rangeEntry (some 0) none)
    (fun z => (graphFormulas E (env f f z) (some 0) (some 1) none).2.2.2.2.2.1) ?_
  rintro y ⟨x,h⟩
  exact (hu x y h).2

theorem existsComposite : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isComposite E a b z := by
  intro M _ E H f g
  obtain ⟨a,ha⟩ := coordBound H f
  obtain ⟨b,hb⟩ := coordBound H g
  obtain ⟨p,hp,_⟩ := existsProduct E H a b
  refine collect H f g p _ (compositeEntry (some 0) (some 1) none)
    (fun z => (graphFormulas E (env f g z) (some 0) (some 1) none).2.2.2.2.2.2.1) ?_
  rintro z ⟨x,y,t,h,k,l⟩
  exact (hp z).mpr ⟨x,(ha x y h).1,t,(hb y t k).2,l⟩

theorem existsRestriction : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isRestriction E a b z := by
  intro M _ E H f a
  exact collect H f a f _ (restrictedEntry (some 0) (some 1) none)
    (fun z => (graphFormulas E (env f a z) (some 0) (some 1) none).2.2.2.2.2.2.2.1) (fun _ h => h.1)

theorem existsMaps : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isMaps E a b z := by
  intro M _ E H a b
  obtain ⟨p,hp,_⟩ := existsProduct E H a b
  obtain ⟨q,hq⟩ := power H p
  refine collect H a b q _ (mapEntry (some 0) (some 1) none)
    (fun z => (graphFormulas E (env a b z) (some 0) (some 1) none).2.2.2.2.2.2.2.2) ?_
  exact fun f h => (hq f).mpr fun z hz => (hp z).mpr (h.2 z hz)

theorem mapsPower : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b p s f : M), isProduct E a b p →
  isMaps E a b s → (E f s ↔ graphOn E f a ∧ ∀ z, E z f → E z p) := by
  intro M _ E H a b p s f hp hs
  rw [hs f]
  unfold isProduct at hp
  simp only [hp]

-- Replace x by the single ordered pair (x,y) satisfying the original formula.
private def pairImage {n : ℕ} (p : Form (Option (Option (Fin n)))) :
    Form (Option (Option (Fin n))) :=
  Core.exist (applyReplacement p (some (some none)) none
    (fun i => some (some (some i))) ⊓ Core.pair (some (some none)) none (some none))

private theorem pairImageSpec {n : ℕ} (p : Form (Option (Option (Fin n))))
    (v : Fin n → M) (x z : M) :
    instanceRel E (pairImage p) v x z ↔ ∃ y, instanceRel E p v x y ∧ kuratowski E x y z := by
  let _ := Core.interpret E
  simp only [instanceRel, Core.satisfies, pairImage, applyReplacement, Core.pair, Core.unordered,
    existClause, univClause, Formula.realize_relabel, Formula.realize_inf, Formula.realize_iff,
    Formula.realize_sup, memReal, eqReal, Option.elim, kuratowski, twoSet]
  apply exists_congr
  intro y
  apply and_congr_left'
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_ | _ | i) <;> rfl

private theorem graphExt (H : modelsZF E) {a f g : M} (hf : graphOn E f a)
    (hg : graphOn E g a) (h : ∀ x y, graphValue E f x y ↔ graphValue E g x y) : f = g := by
  have sub {u v : M} (hu : graphOn E u a)
      (k : ∀ x y, graphValue E u x y → graphValue E v x y)
      (z : M) (hz : E z u) : E z v := by
    obtain ⟨x,_,y,hp⟩ := hu.2 z hz
    obtain ⟨w,hw,hq⟩ := k x y ⟨z,hz,hp⟩
    rwa [(pairExists E H x y).unique hp hq]
  exact extSet H fun z =>
    ⟨sub hf (fun x y => (h x y).mp) z, sub hg (fun x y => (h x y).mpr) z⟩

theorem exactGraph : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M) (a : M),
  (∀ x, E x a → ∃! y, instanceRel E p v x y) →
  ∃! f, graphOn E f a ∧ ∀ x y, graphValue E f x y ↔ E x a ∧ instanceRel E p v x y := by
  intro M _ E H n p v a h
  have total (x : M) (hx : E x a) : ∃! z, instanceRel E (pairImage p) v x z := by
    obtain ⟨y,hy,uy⟩ := h x hx
    obtain ⟨z,hz,uz⟩ := pairExists E H x y
    refine ⟨z, (pairImageSpec p v x z).mpr ⟨y,hy,hz⟩, ?_⟩
    intro w hw
    obtain ⟨t,ht,htw⟩ := (pairImageSpec p v x w).mp hw
    rw [uy t ht] at htw
    exact uz w htw
  obtain ⟨f,hf,_⟩ := exactImage E H (pairImage p) v a total
  simp only [pairImageSpec] at hf
  have val (x y : M) : graphValue E f x y ↔ E x a ∧ instanceRel E p v x y := by
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨u,hu,t,ht,hq⟩ := (hf z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u t z z hp hq).mp rfl
      exact ⟨hu,ht⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨z,hz,_⟩ := pairExists E H x y
      exact ⟨z,(hf z).mpr ⟨x,hx,y,hy,hz⟩,hz⟩
  have onF : graphOn E f a := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨y,hy,_⟩ := h x hx
        exact ⟨y,(val x y).mpr ⟨hx,hy⟩⟩
      · rintro ⟨y,hy⟩
        exact ((val x y).mp hy).1
    · intro x hx
      obtain ⟨y,hy,uy⟩ := h x hx
      exact ⟨y,(val x y).mpr ⟨hx,hy⟩,fun t ht => uy t ((val x t).mp ht).2⟩
    · intro z hz
      obtain ⟨x,hx,y,_,hp⟩ := (hf z).mp hz
      exact ⟨x,hx,y,hp⟩
  exact ⟨f,⟨onF,val⟩,fun g hg =>
    graphExt H hg.1 onF fun x y => (hg.2 x y).trans (val x y).symm⟩

end JointFoundations.FND02
