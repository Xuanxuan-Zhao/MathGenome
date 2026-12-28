import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CodedLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetSatisfaction
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.Los
open Omega Classical
open private extSet power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
noncomputable section
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α β : Type}

-- Definability with arbitrary finite parameter lists.
def DP (E : M → M → Prop) (P : (α → M) → Prop) :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → M) (φ : Form (α ⊕ ι)),
    ∀ v, satisfies E φ (Sum.elim v b) ↔ P v

def DT (E : M → M → Prop) (f : (α → M) → M) :=
  ∀ (β : Type) (r : α → β) (i : β), DP E fun v => v i = f (v ∘ r)

variable {P Q : (α → M) → Prop} {f g : (α → M) → M}

theorem DP.congr (h : DP E P) (e : ∀ v, P v ↔ Q v) : DP E Q :=
  (show P = Q from funext fun v => propext (e v)) ▸ h

theorem DP.both (p : DP E P) (q : DP E Q) : DP E fun v => P v ∧ Q v := by
  obtain ⟨ι,fi,b,φ,h⟩ := p
  obtain ⟨κ,fk,c,ψ,k⟩ := q
  let _ := interpret E
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim b c,
    Formula.relabel (Sum.map id Sum.inl) φ ⊓ Formula.relabel (Sum.map id Sum.inr) ψ, ?_⟩
  intro v
  dsimp only
  rw [← h v, ← k v]
  simp only [satisfies, Formula.realize_inf, Formula.realize_relabel]
  exact and_congr (by apply Iff.of_eq; apply congrArg (Formula.Realize _); funext x; cases x <;> rfl)
    (by apply Iff.of_eq; apply congrArg (Formula.Realize _); funext x; cases x <;> rfl)

theorem DP.notD (p : DP E P) : DP E fun v => ¬ P v := by
  obtain ⟨ι,fi,b,φ,h⟩ := p
  let _ := interpret E
  exact ⟨ι,fi,b,φ.not,fun v => Formula.realize_not.trans (not_congr (h v))⟩

theorem DP.impD (p : DP E P) (q : DP E Q) : DP E fun v => P v → Q v :=
  (p.both q.notD).notD.congr fun v => by simp

theorem DP.orD (p : DP E P) (q : DP E Q) : DP E fun v => P v ∨ Q v :=
  (p.notD.both q.notD).notD.congr fun v => by tauto

theorem DP.iffD (p : DP E P) (q : DP E Q) : DP E fun v => P v ↔ Q v :=
  ((p.impD q).both (q.impD p)).congr fun _ => iff_iff_implies_and_implies.symm

theorem exD {R : (α → M) → M → Prop}
    (h : DP E fun v : Option α → M => R (v ∘ some) (v none)) :
    DP E fun v => ∃ x, R v x := by
  obtain ⟨ι,fi,b,φ,hφ⟩ := h
  let _ := interpret E
  refine ⟨ι,fi,b,exist (Formula.relabel
    (Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)) φ), ?_⟩
  intro v
  simp only [satisfies, existClause, Formula.realize_relabel]
  apply exists_congr
  intro x
  refine Iff.trans ?_ (hφ (fun i => i.elim x v))
  unfold satisfies
  apply Iff.of_eq; apply congrArg (Formula.Realize _)
  funext j
  rcases j with ((_ | _) | _) <;> rfl

theorem allD {R : (α → M) → M → Prop}
    (h : DP E fun v : Option α → M => R (v ∘ some) (v none)) :
    DP E fun v => ∀ x, R v x :=
  (exD (R := fun v x => ¬ R v x) h.notD).notD.congr fun _ => by simp

theorem varD (i : α) : DT E fun v => v i := by
  intro β r j
  exact ⟨Empty, inferInstance, Empty.elim, Core.eq (.inl j) (.inl (r i)), fun _ => Iff.rfl⟩

theorem constD (a : M) : DT E fun _ : α → M => a := by
  intro β r j
  exact ⟨Unit, inferInstance, fun _ => a, Core.eq (.inl j) (.inr ()), fun _ => Iff.rfl⟩

theorem DT.ren (h : DT E f) (r : α → β) : DT E fun v => f (v ∘ r) :=
  fun _ s i => h _ (s ∘ r) i

theorem DT.bind {R : (α → M) → M → Prop} (hf : DT E f)
    (hr : DP E fun v : Option α → M => R (v ∘ some) (v none)) :
    DP E fun v => R v (f v) :=
  (exD (R := fun v x => x = f v ∧ R v x) ((hf _ some none).both hr)).congr fun _ => by simp

theorem eqD (hf : DT E f) (hg : DT E g) : DP E fun v => f v = g v :=
  hf.bind (R := fun v x => x = g v) (hg _ some none)

theorem memD (hf : DT E f) (hg : DT E g) : DP E fun v => E (f v) (g v) := by
  apply hf.bind (R := fun v x => E x (g v))
  apply (hg.ren some).bind (R := fun v y => E (v none) y)
  exact ⟨Empty,inferInstance,Empty.elim,Core.mem (.inl (some none)) (.inl none), fun _ => Iff.rfl⟩

theorem valD {t : (α → M) → M} (hf : DT E f) (hg : DT E g) (ht : DT E t) :
    DP E fun v => graphValue E (f v) (g v) (t v) := by
  apply hf.bind (R := fun v x => graphValue E x (g v) (t v))
  apply (hg.ren some).bind (R := fun v y => graphValue E (v none) y (t (v ∘ some)))
  apply ((ht.ren some).ren some).bind (R := fun v z => graphValue E (v (some none)) (v none) z)
  refine ⟨Empty,inferInstance,Empty.elim,eval (.inl (some (some none))) (.inl (some none)) (.inl none), ?_⟩
  exact fun v => (graphFormulas E (Sum.elim v Empty.elim) _ _ _).2.1

theorem onD (hf : DT E f) (hg : DT E g) : DP E fun v => graphOn E (f v) (g v) := by
  apply hf.bind (R := fun v x => graphOn E x (g v))
  apply (hg.ren some).bind (R := fun v y => graphOn E (v none) y)
  refine ⟨Empty,inferInstance,Empty.elim,functionGraph (.inl (some none)) (.inl none), ?_⟩
  exact fun v => (graphFormulas E (Sum.elim v Empty.elim) _ _ (.inl none)).2.2.1

theorem atD (hf : DT E f) (hg : DT E g) : DT E fun v => atG E (f v) (g v) := by
  intro β r i
  apply (hf.ren r).bind (R := fun v x => v i = atG E x (g (v ∘ r)))
  apply ((hg.ren r).ren some).bind (R := fun v y => v (some i) = atG E (v none) y)
  let R := fun (v : Option (Option β) → M) (z : M) =>
    graphValue E (v (some none)) (v none) z ∧
      ∀ t, graphValue E (v (some none)) (v none) t → t = z
  have aux : ∀ {δ : Type} (s : Option (Option β) → δ) (j : δ),
      DP E fun v : δ → M => R (v ∘ s) (v j) := by
    intro δ s j
    unfold R
    apply DP.both
    · exact valD (varD _) (varD _) (varD _)
    apply allD
    exact DP.impD (valD (varD _) (varD _) (varD _)) (eqD (varD _) (varD _))
  have e := exD (R := R) (aux some none)
  refine ((aux id (some (some i))).orD (e.notD.both
    (eqD (varD (some (some i))) (varD none)))).congr ?_
  intro v
  change R v (v (some (some i))) ∨ (¬ ∃ z, R v z) ∧ v (some (some i)) = v none ↔ _
  unfold atG
  split
  · next h =>
      obtain ⟨z,hz,hz'⟩ := (show ∃ z, R v z from h)
      simp only [not_true_eq_false, show (∃ z, R v z) from ⟨z,hz,hz'⟩, false_and, or_false]
      exact ⟨fun k => h.unique k.1 h.exists.choose_spec, fun k => Eq.mp (congrArg (R v) k.symm)
        (show R v h.exists.choose from ⟨h.exists.choose_spec,fun _ ht => h.unique ht h.exists.choose_spec⟩)⟩
  · next h =>
      have hn : ¬ ∃ z, R v z := h
      exact ⟨fun k => k.elim (fun l => False.elim (hn ⟨_,l⟩)) And.right,
        fun k => .inr ⟨hn,k⟩⟩

local macro "definedSet" : tactic => 
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply exD | apply allD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

theorem sectionDef (I D : M) : DP E fun v : Unit → M => Section E I D (v ()) := by
  unfold Section
  definedSet

abbrev Unary (E : M → M → Prop) (P : M → Prop) :=
  DP E fun v : Unit → M => P (v ())
abbrev Binary (E : M → M → Prop) (P : M → M → Prop) :=
  DP E fun v : Bool → M => P (v false) (v true)

variable (Z : modelsZF E)
include Z

theorem sep (a : M) (P : M → Prop) (d : Unary E P) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  obtain ⟨ι,fi,b,φ,h⟩ := d
  let e := Fintype.equivFin ι
  let r : Unit ⊕ ι → Option (Fin (Fintype.card ι)) := Sum.elim (fun _ => none) (some ∘ e)
  obtain ⟨s,hs,_⟩ := exactSubset E Z (Formula.relabel r φ) (b ∘ e.symm) a
  refine ⟨s,fun x => (hs x).trans (and_congr_right' (Iff.trans ?_ (h (fun _ => x))))⟩
  let _ := interpret E
  simp only [satisfies,Formula.realize_relabel]
  apply Iff.of_eq
  apply congrArg (Formula.Realize _)
  funext j
  cases j <;> simp [r]

theorem makeGraph (a : M) (P : M → M → Prop) (d : Binary E P)
    (u : ∀ x, E x a → ∃! y, P x y) :
    ∃ g, graphOn E g a ∧ ∀ x y, graphValue E g x y ↔ E x a ∧ P x y := by
  obtain ⟨ι,fi,b,φ,h⟩ := d
  let e := Fintype.equivFin ι
  let r : Bool ⊕ ι → Option (Option (Fin (Fintype.card ι))) :=
    Sum.elim (fun j => if j then none else some none) (some ∘ some ∘ e)
  have k (x y : M) : instanceRel E (Formula.relabel r φ) (b ∘ e.symm) x y ↔ P x y := by
    let _ := interpret E
    refine Iff.trans ?_ (h (fun j => if j then y else x))
    simp only [instanceRel,satisfies,Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg (Formula.Realize _)
    funext j
    rcases j with ((_ | _) | _) <;> simp [r]
  obtain ⟨g,hg,_⟩ := exactGraph E Z (Formula.relabel r φ) (b ∘ e.symm) a
    (fun x hx => by simp only [k]; exact u x hx)
  exact ⟨g,hg.1,fun x y => (hg.2 x y).trans (and_congr_right' (k x y))⟩

omit Z [Nonempty M] in
theorem readG {g a x : M} (hg : graphOn E g a) (hx : E x a) :
    graphValue E g x (atG E g x) := by
  have h := hg.1.2 x hx
  rw [atG, dite_eq_left h]
  exact h.exists.choose_spec

omit Z [Nonempty M] in
theorem readEq {g a x y : M} (hg : graphOn E g a) (h : graphValue E g x y) :
    atG E g x = y := by
  have hx := (hg.1.1 x).mpr ⟨_,h⟩
  exact (hg.1.2 x hx).unique (readG hg hx) h

theorem graphExt {a g h : M} (hg : graphOn E g a) (hh : graphOn E h a)
    (e : ∀ i, E i a → atG E g i = atG E h i) : g = h := by
  have sub {f k : M} (hf : graphOn E f a) (hk : graphOn E k a)
      (w : ∀ i, E i a → atG E f i = atG E k i) : incl E f k := by
    intro z hz
    obtain ⟨i,hi,y,hy⟩ := hf.2 z hz
    have l : atG E k i = y := (w i hi).symm.trans (readEq hf ⟨_,hz,hy⟩)
    obtain ⟨p,hp,hp'⟩ := readG hk hi
    rw [l] at hp'
    rwa [(pairExists E Z i y).unique hy hp']
  exact extSet Z fun z => ⟨sub hg hh e z,sub hh hg (fun i hi => (e i hi).symm) z⟩

abbrev MapDef (E : M → M → Prop) (f : M → M) :=
  DT E fun v : Unit → M => f (v ())

theorem tabSpec (a : M) (f : M → M) (d : MapDef E f) : Tabulates E a f (tab E a f) := by
  obtain ⟨g,hg,k⟩ := makeGraph Z a (fun x y => y = f x) (d Bool (fun _ => false) true)
    (fun x _ => ⟨_,rfl,fun _ h => h⟩)
  have h : ∃ g, Tabulates E a f g :=
    ⟨g,hg,fun i hi => readEq hg ((k i _).mpr ⟨hi,rfl⟩)⟩
  rw [tab,dite_eq_left h]
  exact h.choose_spec

omit Z [Nonempty M] in
theorem seqRead {a n f i : M} (hf : finiteSeq E a n f) (hi : E i n) :
    E (atG E f i) a := hf.2 _ _ (readG hf.1 hi)

omit Z [Nonempty M] in
theorem seqOf {a n f : M} (hf : graphOn E f n) (h : ∀ i, E i n → E (atG E f i) a) :
    finiteSeq E a n f := by
  refine ⟨hf,fun i y hy => ?_⟩
  rw [← readEq hf hy]
  exact h i ((hf.1.1 i).mpr ⟨_,hy⟩)

theorem sectionSet {I D : M} (hd : graphOn E D I) :
    ∃ S, ∀ f, E f S ↔ Section E I D f := by
  obtain ⟨r,hr,_⟩ := existsRange E Z D
  obtain ⟨b,hb⟩ := unionSet Z r
  obtain ⟨A,hA,_⟩ := existsMaps E Z I b
  obtain ⟨S,hS⟩ := sep Z A (Section E I D) (sectionDef I D)
  refine ⟨S,fun f => (hS f).trans (and_iff_right_of_imp ?_)⟩
  intro hf
  refine (hA f).mpr ⟨hf.1,?_⟩
  intro p hp
  obtain ⟨i,hi,y,hy⟩ := hf.1.2 p hp
  refine ⟨i,hi,y,(hb y).mpr ⟨_,(hr _).mpr ⟨i,readG hd hi⟩,?_⟩,hy⟩
  rw [← readEq hf.1 (show graphValue E f i y from ⟨_,hp,hy⟩)]
  exact hf.2 i hi

def AC (E : M → M → Prop) := satisfies E choiceAx default

omit Z in
theorem chooseSection (ac : AC E) {I D : M} (hd : graphOn E D I)
    (ne : ∀ i, E i I → ¬ voidSet E (atG E D i)) : ∃ f, Section E I D f := by
  obtain ⟨f,hf,h⟩ := (choiceSemantics E).mp ac I D ⟨hd,by
    intro i hi y hy
    rw [← readEq hd hy]
    exact Classical.byContradiction fun hn => ne i hi fun x hx => hn ⟨x,hx⟩⟩
  refine ⟨f,hf,fun i hi => ?_⟩
  obtain ⟨x,hx,k⟩ := h i hi _ (readG hd hi)
  rwa [readEq hf k]

theorem quotientExists (ac : AC E) {I D : M} (U : M) (hd : graphOn E D I)
    (ne : ∀ i, E i I → ¬ voidSet E (atG E D i)) :
    ∃ S Q π, QuotientData E I U D S Q π := by
  obtain ⟨S,hS⟩ := sectionSet Z hd
  let P := fun f c => ∀ g, E g c ↔ E g S ∧ Agree E I U f g
  have d : Binary E P := by
    unfold Binary P Agree Large
    definedSet
  have u : ∀ f, E f S → ∃! c, P f c := by
    intro f _
    obtain ⟨c,hc⟩ := sep Z S (Agree E I U f) (by unfold Unary Agree Large; definedSet)
    exact ⟨c,hc,fun y hy => extSet Z fun g => (hy g).trans (hc g).symm⟩
  obtain ⟨π,hπ,h⟩ := makeGraph Z S P d u
  obtain ⟨Q,hQ,_⟩ := existsRange E Z π
  obtain ⟨f,hf⟩ := chooseSection ac hd ne
  exact ⟨S,Q,π,hS,hπ,fun g hg => ((h g _).mp (readG hπ hg)).2,hQ,
    fun t => t _ ((hQ _).mpr ⟨f,readG hπ ((hS f).mpr hf)⟩)⟩

variable {I U S Q π D : M}
omit Z [Nonempty M] in
theorem projMem (q : QuotientData E I U D S Q π) {f : M} (hf : E f S) :
    E (atG E π f) Q := (q.2.2.2.1 _).mpr ⟨_,readG q.2.1 hf⟩

omit Z [Nonempty M] in
theorem common (hu : powerUltrafilter E I U) {P Q : M → Prop}
    (p : Large E I U P) (q : Large E I U Q) :
    ∃ c, E c U ∧ ∀ i, E i c → P i ∧ Q i := by
  obtain ⟨a,ha,h⟩ := p
  obtain ⟨b,hb,k⟩ := q
  obtain ⟨c,hc,l⟩ := hu.1.1.2.2.2 _ _ ha hb
  exact ⟨c,hc,fun i hi => ⟨((h i).mp ((l i).mp hi).1).2,((k i).mp ((l i).mp hi).2).2⟩⟩

theorem enlarge (hu : powerUltrafilter E I U) {P : M → Prop} (d : Unary E P)
    {c : M} (hc : E c U) (h : ∀ i, E i c → P i) : Large E I U P := by
  obtain ⟨b,hb⟩ := sep Z I P d
  exact ⟨b,hu.1.1.2.2.1 _ _ hc (fun i hi => ((hb i).mp hi).1)
    (fun i hi => (hb i).mpr ⟨hu.1.1.1 _ hc i hi,h i hi⟩),hb⟩

omit Z [Nonempty M] in
theorem agreeRefl (hu : powerUltrafilter E I U) (f : M) : Agree E I U f f :=
  ⟨I,hu.1.1.2.1,fun _ => ⟨fun h => ⟨h,rfl⟩,And.left⟩⟩

omit Z [Nonempty M] in
theorem agreeSymm {f g : M} (h : Agree E I U f g) : Agree E I U g f := by
  obtain ⟨c,hc,k⟩ := h
  exact ⟨c,hc,fun i => (k i).trans (and_congr_right' eq_comm)⟩

theorem agreeTrans (hu : powerUltrafilter E I U) {f g h : M}
    (p : Agree E I U f g) (q : Agree E I U g h) : Agree E I U f h := by
  obtain ⟨c,hc,k⟩ := common hu p q
  exact enlarge Z hu (by unfold Unary; definedSet) hc fun i hi =>
    ((k i hi).1).trans (k i hi).2

theorem quotientEq (hu : powerUltrafilter E I U) (q : QuotientData E I U D S Q π)
    {f g : M} (hf : E f S) (hg : E g S) :
    atG E π f = atG E π g ↔ Agree E I U f g := by
  have h := q.2.2.1
  constructor
  · intro e
    apply And.right ((h f hf g).mp _)
    rw [e]
    exact (h g hg g).mpr ⟨hg,agreeRefl hu _⟩
  · intro e
    exact extSet Z fun t => (h f hf t).trans ((and_congr_right'
      ⟨agreeTrans Z hu (agreeSymm e),agreeTrans Z hu e⟩).trans (h g hg t).symm)

omit Z in
theorem DP.ren (h : DP E P) (r : α → β) : DP E fun v => P (v ∘ r) := by
  obtain ⟨ι,fi,b,φ,k⟩ := h
  let _ := interpret E
  refine ⟨ι,fi,b,Formula.relabel (Sum.map r id) φ,fun v => Iff.trans ?_ (k (v ∘ r))⟩
  simp only [satisfies,Formula.realize_relabel]
  apply Iff.of_eq
  apply congrArg (Formula.Realize _)
  funext i
  cases i <;> rfl

theorem tabD {a : (α → M) → M} {F : (α → M) → M → M}
    (ha : DT E a) (hF : DT E fun v : Option α → M => F (v ∘ some) (v none)) :
    DT E fun v => tab E (a v) (F v) := by
  intro β r j
  have d {δ : Type} (s : α → δ) (l : δ) :
      DP E fun v : δ → M => Tabulates E (a (v ∘ s)) (F (v ∘ s)) (v l) := by
    unfold Tabulates
    apply DP.both (onD (varD _) (ha.ren s))
    apply allD
    apply DP.impD (memD (varD _) ((ha.ren s).ren some))
    exact eqD (atD (varD _) (varD _)) (hF.ren (Option.map s))
  have p := exD (R := fun v y => Tabulates E (a (v ∘ r)) (F (v ∘ r)) y) (d (some ∘ r) none)
  refine ((d r j).orD (p.notD.both (eqD (varD j) (ha.ren r)))).congr ?_
  intro v
  unfold tab
  dsimp only
  split
  · next h =>
      have t := h.choose_spec
      constructor
      · rintro (b|b)
        · exact graphExt Z b.1 t.1 fun i hi => (b.2 i hi).trans (t.2 i hi).symm
        · exact (b.1 h).elim
      · intro k
        left
        rw [k]
        exact t
  · next h =>
      exact ⟨fun k => k.elim (fun l => False.elim (h ⟨_,l⟩)) And.right,
        fun k => .inr ⟨h,k⟩⟩

omit Z in
theorem seqD {t : (α → M) → M} (hf : DT E f) (hg : DT E g) (ht : DT E t) :
    DP E fun v => finiteSeq E (f v) (g v) (t v) := by
  unfold finiteSeq
  apply DP.both (onD ht hg)
  apply allD
  apply allD
  exact DP.impD (valD ((ht.ren some).ren some) (varD _) (varD _))
    (memD (varD _) ((hf.ren some).ren some))

local macro "internal" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply exD | apply allD | apply onD | apply valD | apply seqD | apply memD | apply eqD | apply constD | apply atD | apply varD | apply tabD <;> try assumption))

theorem rowTab (n u i : M) : Tabulates E n (fun j => atG E (atG E u j) i) (row E n u i) :=
  tabSpec Z _ _ (by unfold MapDef; internal)

theorem projTab (π n u : M) : Tabulates E n (fun j => atG E π (atG E u j)) (project E π n u) :=
  tabSpec Z _ _ (by unfold MapDef; internal)

theorem rowSeq (q : QuotientData E I U D S Q π) {u n i : M} (tu : finiteSeq E S n u)
    (hi : E i I) : finiteSeq E (atG E D i) n (row E n u i) := by
  have t := rowTab Z n u i
  apply seqOf t.1
  intro j hj
  rw [t.2 j hj]
  exact ((q.1 _).mp (seqRead tu hj)).2 i hi

theorem projSeq (q : QuotientData E I U D S Q π) {u n : M} (tu : finiteSeq E S n u) :
    finiteSeq E Q n (project E π n u) := by
  have t := projTab Z π n u
  apply seqOf t.1
  intro j hj
  rw [t.2 j hj]
  exact projMem q (seqRead tu hj)

theorem tupleLift (ac : AC E) (hu : powerUltrafilter E I U) (q : QuotientData E I U D S Q π)
    {n t : M} (ht : finiteSeq E Q n t) :
    ∃ u, finiteSeq E S n u ∧ project E π n u = t := by
  have e (j) (hj : E j n) : ∃ f, E f S ∧ atG E t j = atG E π f := by
    obtain ⟨f,hf⟩ := (q.2.2.2.1 _).mp (seqRead ht hj)
    exact ⟨f,(q.2.1.1.1 f).mpr ⟨_,hf⟩,(readEq q.2.1 hf).symm⟩
  obtain ⟨u,hg,h⟩ := chooseSection ac ht.1 (by
    intro j hj
    obtain ⟨f,hf,k⟩ := e j hj
    rw [k]
    exact fun l => l f ((q.2.2.1 f hf f).mpr ⟨hf,agreeRefl hu f⟩))
  have w (j) (hj : E j n) : E (atG E u j) S ∧ atG E π (atG E u j) = atG E t j := by
    obtain ⟨f,hf,k⟩ := e j hj
    have l := h j hj
    rw [k] at l ⊢
    obtain ⟨a,b⟩ := (q.2.2.1 _ hf _).mp l
    exact ⟨a,((quotientEq Z hu q hf a).mpr b).symm⟩
  exact ⟨u,seqOf hg (fun j hj => (w j hj).1),graphExt Z (projTab Z π n u).1 ht.1
    fun j hj => ((projTab Z π n u).2 j hj).trans (w j hj).2⟩

theorem internalInduction (a : M) (P : M → Prop) (d : Unary E P)
    (step : ∀ x, E x a → (∀ y, E y x → E y a → P y) → P x) :
    ∀ x, E x a → P x := by
  obtain ⟨b,hb⟩ := sep Z a (fun x => ¬ P x) d.notD
  intro z hz
  by_contra bad
  obtain ⟨x,hx,k⟩ := (foundationSemantics E).mp
    (Z _ ((memZF _).mpr (by simp))) b ⟨z,(hb z).mpr ⟨hz,bad⟩⟩
  obtain ⟨ha,hn⟩ := (hb x).mp hx
  exact hn (step x ha fun y hy h => by_contra fun l => k y hy ((hb y).mpr ⟨h,l⟩))

variable {o : M}
theorem simultaneous (ho : leastInductive E o) (hu : powerUltrafilter E I U)
    {n u v : M} (hn : E n o) (h : ∀ j, E j n → Agree E I U (atG E u j) (atG E v j)) :
    ∃ c, E c U ∧ ∀ i, E i c → ∀ j, E j n →
      atG E (atG E u j) i = atG E (atG E v j) i := by
  let P := fun x => incl E x n → ∃ c, E c U ∧ ∀ i, E i c → ∀ j, E j x →
    atG E (atG E u j) i = atG E (atG E v j) i
  suffices ∀ x, E x o → P x from this n hn (fun _ hx => hx)
  apply internalInduction Z o P (by unfold Unary P incl; internal)
  intro x hx ih sub
  rcases ((omegaOrder E Z o ho).2 x hx).2.2.1 with z|⟨y,hy,k⟩
  · exact ⟨I,hu.1.1.2.1,fun _ _ j hj => (z j hj).elim⟩
  have yx := (k y).mpr (.inr rfl)
  obtain ⟨a,ha,r⟩ := ih y yx hy (fun j hj => sub j ((k j).mpr (.inl hj)))
  obtain ⟨b,hb,l⟩ := h y (sub y yx)
  obtain ⟨c,hc,w⟩ := hu.1.1.2.2.2 _ _ ha hb
  refine ⟨c,hc,fun i hi j hj => ?_⟩
  obtain ⟨ia,ib⟩ := (w i).mp hi
  rcases (k j).mp hj with jy|rfl
  · exact r i ia j jy
  · exact ((l i).mp ib).2

theorem rowsAgree (ho : leastInductive E o) (hu : powerUltrafilter E I U)
    (q : QuotientData E I U D S Q π) {n u v : M} (hn : E n o)
    (tu : finiteSeq E S n u) (tv : finiteSeq E S n v)
    (e : project E π n u = project E π n v) :
    ∃ c, E c U ∧ ∀ i, E i c → row E n u i = row E n v i := by
  obtain ⟨c,hc,k⟩ := simultaneous Z ho hu (u := u) (v := v) hn (by
    intro j hj
    apply (quotientEq Z hu q (seqRead tu hj) (seqRead tv hj)).mp
    exact ((projTab Z π n u).2 j hj).symm.trans ((congrArg (fun t => atG E t j) e).trans ((projTab Z π n v).2 j hj)))
  exact ⟨c,hc,fun i hi => graphExt Z (rowTab Z n u i).1 (rowTab Z n v i).1
    fun j hj => ((rowTab Z n u i).2 j hj).trans
      ((k i hi j hj).trans ((rowTab Z n v i).2 j hj).symm)⟩

theorem ultraDecides (hu : powerUltrafilter E I U) {a : M} (ha : incl E a I)
    (h : ∀ b, E b U → ∃ i, E i b ∧ E i a) : E a U := by
  obtain ⟨p,hp⟩ := power Z I
  let P := fun x => ∃ b, E b U ∧ ∀ i, E i b → E i a → E i x
  obtain ⟨F,hF⟩ := sep Z p P (by unfold Unary P; internal)
  have sub : boolSubset E U F := fun b hb => (hF b).mpr
    ⟨(hp b).mpr (hu.1.1.1 b hb),b,hb,fun _ hi _ => hi⟩
  have eq : F = U := by
    apply hu.2 F _ sub
    refine ⟨⟨fun b hb => (hp b).mp ((hF b).mp hb).1,sub _ hu.1.1.2.1,?_,?_⟩,?_⟩
    · intro x y hx hy l
      obtain ⟨b,hb,k⟩ := ((hF x).mp hx).2
      exact (hF y).mpr ⟨(hp y).mpr hy,b,hb,fun i hi m => l i (k i hi m)⟩
    · intro x y hx hy
      obtain ⟨xp,b,hb,k⟩ := (hF x).mp hx
      obtain ⟨_,c,hc,l⟩ := (hF y).mp hy
      obtain ⟨t,ht,m⟩ := hu.1.1.2.2.2 _ _ hb hc
      obtain ⟨z,hz⟩ := sep Z x (fun i => E i y) (by unfold Unary; internal)
      refine ⟨z,(hF z).mpr ⟨(hp z).mpr (fun i hi => (hp x).mp xp i ((hz i).mp hi).1),
        t,ht,fun i hi ia => (hz i).mpr ⟨k i ((m i).mp hi).1 ia,l i ((m i).mp hi).2 ia⟩⟩,hz⟩
    · intro x hx
      obtain ⟨b,hb,k⟩ := ((hF x).mp hx).2
      obtain ⟨i,hi,l⟩ := h b hb
      exact ⟨i,k i hi l⟩
  rw [← eq]
  exact (hF _).mpr ⟨(hp _).mpr ha,I,hu.1.1.2.1,fun _ _ l => l⟩

theorem build (a : M) (P : M → M → Prop) (d : Binary E P)
    (h : ∀ x, E x a → ∃! y, P x y) :
    ∃ g, graphOn E g a ∧ ∀ x, E x a → P x (atG E g x) := by
  obtain ⟨g,hg,k⟩ := makeGraph Z a P d h
  exact ⟨g,hg,fun x hx => ((k x _).mp (readG hg hx)).2⟩

theorem upLarge (hu : powerUltrafilter E I U) {P Q : M → Prop} (d : Unary E Q)
    (h : Large E I U P) (k : ∀ i, E i I → P i → Q i) : Large E I U Q := by
  obtain ⟨c,hc,t⟩ := h
  exact enlarge Z hu d hc fun i hi => k i ((t i).mp hi).1 ((t i).mp hi).2

variable {F R a b H T : M}
def opSection (E : M → M → Prop) (I H a l u : M) :=
  tab E I fun i => app E (atG E H i) l (row E (atG E a l) u i)

theorem opTab (I H a l u : M) :
    Tabulates E I (fun i => app E (atG E H i) l (row E (atG E a l) u i))
      (opSection E I H a l u) :=
  tabSpec Z _ _ (by unfold MapDef app row; internal)

omit Z [Nonempty M] in
theorem appMem {d h r l s : M} (m : Structure E F R a b d h r) (hl : E l F)
    (hs : finiteSeq E d (atG E a l) s) : E (app E h l s) d := by
  obtain ⟨t,ht,k⟩ := m.2.2.2.1 l hl
  exact seqRead k ((ht s).mpr hs)

theorem opMem (q : QuotientData E I U D S Q π) (fa : Family E I F R a b D H T)
    {l u : M} (hl : E l F) (tu : finiteSeq E S (atG E a l) u) :
    E (opSection E I H a l u) S := by
  have t := opTab Z I H a l u
  refine (q.1 _).mpr ⟨t.1,fun i hi => ?_⟩
  rw [t.2 i hi]
  exact appMem (fa.2.2.2 i hi) hl (rowSeq Z q tu hi)

def OpValue (E : M → M → Prop) (I H a S π l s y : M) :=
  ∃ u, finiteSeq E S (atG E a l) u ∧ project E π (atG E a l) u = s ∧
    y = atG E π (opSection E I H a l u)

theorem opUnique (ho : leastInductive E o) (ac : AC E)
    (hu : powerUltrafilter E I U) (q : QuotientData E I U D S Q π)
    (fa : Family E I F R a b D H T) (sg : Signature E o F R a b)
    {l s : M} (hl : E l F) (hs : finiteSeq E Q (atG E a l) s) :
    ∃! y, OpValue E I H a S π l s y := by
  obtain ⟨u,tu,rfl⟩ := tupleLift Z ac hu q hs
  refine ⟨_,⟨u,tu,rfl,rfl⟩,?_⟩
  rintro _ ⟨v,tv,e,rfl⟩
  apply (quotientEq Z hu q (opMem Z q fa hl tv) (opMem Z q fa hl tu)).mpr
  obtain ⟨c,hc,k⟩ := rowsAgree Z ho hu q (seqRead sg.1 hl) tv tu e
  apply enlarge Z hu (by unfold Unary; internal) hc
  intro i hi
  have m := hu.1.1.1 _ hc i hi
  rw [(opTab Z I H a l v).2 i m,(opTab Z I H a l u).2 i m]
  dsimp only
  rw [k i hi]

def OpTable (E : M → M → Prop) (I H a S π Q l g : M) :=
  ∃ A, (∀ s, E s A ↔ finiteSeq E Q (atG E a l) s) ∧ graphOn E g A ∧
    ∀ s, E s A → OpValue E I H a S π l s (atG E g s)

set_option maxHeartbeats 1000000 in
theorem opTables (ho : leastInductive E o) (ac : AC E)
    (hu : powerUltrafilter E I U) (q : QuotientData E I U D S Q π)
    (fa : Family E I F R a b D H T) (sg : Signature E o F R a b) :
    ∃ h, graphOn E h F ∧ ∀ l, E l F → OpTable E I H a S π Q l (atG E h l) := by
  apply build Z F (OpTable E I H a S π Q)
  · unfold Binary OpTable OpValue project opSection app row
    internal
  intro l hl
  obtain ⟨A,hA,uA⟩ := ((finiteSequences E Z o ho Q).2 _ (seqRead sg.1 hl)).1
  have u := fun s hs => opUnique Z ho ac hu q fa sg hl ((hA s).mp hs)
  obtain ⟨g,hg,k⟩ := build Z A (OpValue E I H a S π l)
    (by unfold Binary OpValue project opSection app row; internal) u
  refine ⟨g,⟨A,hA,hg,k⟩,?_⟩
  rintro f ⟨B,hB,hf,t⟩
  obtain rfl := uA B hB
  exact graphExt Z hf hg fun s hs => (u s hs).unique (t s hs) (k s hs)

def RelValue (E : M → M → Prop) (I U T b S π l s : M) :=
  ∃ u, finiteSeq E S (atG E b l) u ∧ project E π (atG E b l) u = s ∧
    Large E I U fun i => test E (atG E T i) l (row E (atG E b l) u i)

def RelTable (E : M → M → Prop) (I U T b S π Q l g : M) :=
  ∀ s, E s g ↔ finiteSeq E Q (atG E b l) s ∧ RelValue E I U T b S π l s

set_option maxHeartbeats 1000000 in
theorem relTables (ho : leastInductive E o) (I U T S π Q : M) (sg : Signature E o F R a b) :
    ∃ r, graphOn E r R ∧ ∀ l, E l R → RelTable E I U T b S π Q l (atG E r l) := by
  apply build Z R (RelTable E I U T b S π Q)
  · unfold Binary RelTable RelValue project Large test row
    internal
  intro l hl
  obtain ⟨A,hA,_⟩ := ((finiteSequences E Z o ho Q).2 _ (seqRead sg.2 hl)).1
  obtain ⟨g,hg⟩ := sep Z A (RelValue E I U T b S π l)
    (by unfold Unary RelValue project Large test row; internal)
  have k : RelTable E I U T b S π Q l g := fun s =>
    (hg s).trans (and_congr_left' (hA s))
  exact ⟨g,k,fun t ht => extSet Z fun s => (ht s).trans (k s).symm⟩

theorem lifted (ho : leastInductive E o) (ac : AC E)
    (hu : powerUltrafilter E I U) (q : QuotientData E I U D S Q π)
    (fa : Family E I F R a b D H T) (sg : Signature E o F R a b) :
    ∃ h r, Structure E F R a b Q h r ∧ Lift E I U H T F R a b S π h r := by
  obtain ⟨h,hh,k⟩ := opTables Z ho ac hu q fa sg
  obtain ⟨r,hr,t⟩ := relTables Z ho I U T S π Q sg
  refine ⟨h,r,⟨q.2.2.2.2,hh,hr,?_,fun l hl s hs => ((t l hl s).mp hs).1⟩,?_,?_⟩
  · intro l hl
    obtain ⟨A,hA,g,w⟩ := k l hl
    refine ⟨A,hA,seqOf g ?_⟩
    intro s hs
    obtain ⟨u,tu,_,e⟩ := w s hs
    rw [e]
    exact projMem q (opMem Z q fa hl tu)
  · intro l hl n u tu
    obtain ⟨A,hA,g,w⟩ := k l hl
    have hs := projSeq Z q tu
    exact ⟨opMem Z q fa hl tu,(opUnique Z ho ac hu q fa sg hl hs).unique
      (w _ ((hA _).mpr hs)) ⟨u,tu,rfl,rfl⟩⟩
  · intro l hl n u tu
    constructor
    · intro ht
      obtain ⟨v,tv,e,hv⟩ := ((t l hl _).mp ht).2
      obtain ⟨c,hc,w⟩ := rowsAgree Z ho hu q (seqRead sg.2 hl) tv tu e
      obtain ⟨d,hd,z⟩ := hv
      obtain ⟨p,hp,j⟩ := hu.1.1.2.2.2 _ _ hc hd
      apply enlarge Z hu (by unfold Unary test row; internal) hp
      intro i hi
      obtain ⟨ic,id⟩ := (j i).mp hi
      have m := ((z i).mp id).2
      dsimp only at m
      rw [w i ic] at m
      exact m
    · exact fun h' => (t l hl _).mpr ⟨projSeq Z q tu,u,tu,rfl,h'⟩

open private extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def Trace (E : M → M → Prop) (L : M → M → M → Prop) (n g : M) :=
  graphOn E g n ∧ ∀ j, E j n → L j g (atG E g j)

abbrev Triple (E : M → M → Prop) (L : M → M → M → Prop) :=
  DP E fun v : Fin 3 → M => L (v 0) (v 1) (v 2)

omit Z in
theorem tripleD {L : M → M → M → Prop} (d : Triple E L) (i j : α) :
    DP E fun v : α → M => L (v i) (v j) (atG E (v j) (v i)) :=
  (atD (E := E) (varD j) (varD i)).bind (R := fun v y => L (v i) (v j) y)
    (d.ren ![some i,some j,none])

theorem recursion (ho : leastInductive E o) {n : M} (hn : E n o)
    (L : M → M → M → Prop) (d : Triple E L)
    (congr : ∀ j, E j n → ∀ f g, (∀ i, E i j → atG E f i = atG E g i) →
      ∀ y, L j f y → L j g y)
    (step : ∀ j, E j n → ∀ f, (∀ i, E i j → L i f (atG E f i)) →
      ∃! y, L j f y) :
    ∃! g, Trace E L n g := by
  have tr := (omegaOrder E Z o ho).2
  have tn := (tr n hn).1
  let P := fun x => incl E x n → ∃ g, Trace E L x g
  have p : Unary E P := by
    unfold Unary P Trace incl
    apply DP.impD (by internal)
    apply exD
    apply DP.both (by internal)
    apply allD
    apply DP.impD (by internal)
    exact tripleD d none (some none)
  have go : ∀ x, E x o → P x := by
    apply internalInduction Z o P p
    intro x hx ih sub
    rcases (tr x hx).2.2.1 with z|⟨j,hj,k⟩
    · exact ⟨_,(tabSpec Z x (fun i => i) (varD ())).1,fun i hi => (z i hi).elim⟩
    have jn := sub j ((k j).mpr (.inr rfl))
    obtain ⟨f,hf,t⟩ := ih j ((k j).mpr (.inr rfl)) hj (tn j jn)
    obtain ⟨y,hy,_⟩ := step j jn f t
    obtain ⟨g,hg,u⟩ := extendGraph Z hf k y
    have e : ∀ i, E i j → atG E f i = atG E g i := by
      intro i hi
      obtain ⟨p,hp,l⟩ := readG hf hi
      exact (readEq u ⟨p,(hg p).mpr (.inl hp),l⟩).symm
    refine ⟨g,u,fun i hi => ?_⟩
    rcases (k i).mp hi with h|rfl
    · rw [← e i h]
      exact congr i (sub i hi) f g (fun l hl => e l ((tr j hj).1 i h l hl)) _ (t i h)
    · obtain ⟨p,hp,_⟩ := pairExists E Z i y
      rw [readEq u (show graphValue E g i y from ⟨p,(hg p).mpr (.inr hp),hp⟩)]
      exact congr i jn f g e y hy
  obtain ⟨g,hg⟩ := go n hn (fun _ h => h)
  refine ⟨g,hg,fun f hf => graphExt Z hf.1 hg.1 ?_⟩
  apply internalInduction Z n (fun j => atG E f j = atG E g j) (by unfold Unary; internal)
  intro j hj ih
  exact (step j hj g (fun i hi => hg.2 i (tn j hj i hi))).unique
    (congr j hj f g (fun i hi => ih i hi (tn j hj i hi)) _ (hf.2 j hj)) (hg.2 j hj)

omit Z in
theorem iteD {P : (α → M) → Prop} [∀ v, Decidable (P v)] {f g : (α → M) → M}
    (hp : DP E P) (hf : DT E f) (hg : DT E g) :
    DT E fun v => if P v then f v else g v := by
  intro β r i
  refine (((hp.ren r).both (hf _ r i)).orD ((hp.ren r).notD.both (hg _ r i))).congr ?_
  intro v
  dsimp only
  split <;> simp_all

omit Z in
theorem condD {P A B : (α → M) → Prop} [∀ v, Decidable (P v)]
    (hp : DP E P) (ha : DP E A) (hb : DP E B) :
    DP E fun v => if P v then A v else B v := by
  refine ((hp.both ha).orD (hp.notD.both hb)).congr ?_
  intro v
  split <;> simp_all

omit Z in
theorem falseD : DP E fun _ : α → M => False := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (eqD (E := E) (α := α) (constD x) (constD x)).notD.congr fun _ => by simp

local macro "codeDef" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply exD | apply allD | apply onD | apply valD | apply seqD | apply memD | apply eqD | apply constD | apply atD | apply varD | apply tabD <;> try assumption | apply iteD | apply condD | apply falseD))

variable {c : Code M} {d h r V W : M}
def TermRow (E : M → M → Prop) (a d h : M) (c : Code M) (j V t : M) :=
  ∃ A, (∀ s, E s A ↔ finiteSeq E d c.k s) ∧ finiteSeq E d A t ∧
    ∀ s, E s A → atG E t s = termStep E a h c V j s

def FormRow (E : M → M → Prop) (b d r : M) (c : Code M) (V j W t : M) :=
  ∀ s, E s t ↔ finiteSeq E d c.k s ∧ formulaStep E b d r c V W j s

set_option maxHeartbeats 1500000 in
theorem termDef (a d h : M) (c : Code M) : Triple E (TermRow E a d h c) := by
  unfold Triple TermRow termStep app arguments value
  dsimp only
  codeDef

set_option maxHeartbeats 1500000 in
theorem formDef (b d r : M) (c : Code M) (V : M) : Triple E (FormRow E b d r c V) := by
  unfold Triple FormRow formulaStep value test arguments holds update
  dsimp only
  codeDef

theorem argTab (V s p n : M) :
    Tabulates E n (fun i => value E V (atG E p i) s) (arguments E V s p n) :=
  tabSpec Z _ _ (by unfold MapDef value; internal)

theorem argCongr {j p n : M} (hp : finiteSeq E j n p) {V V' : M}
    (e : ∀ i, E i j → atG E V i = atG E V' i) (s : M) :
    arguments E V s p n = arguments E V' s p n := by
  have l := argTab Z V s p n
  have k := argTab Z V' s p n
  apply graphExt Z l.1 k.1
  intro i hi
  rw [l.2 i hi,k.2 i hi]
  exact congrArg (fun t => atG E t s) (e _ (seqRead hp hi))

omit Z [Nonempty M] in
theorem termMem {j s t : M} (l : TermRow E a d h c j V t) (hs : finiteSeq E d c.k s) :
    E (atG E t s) d := by
  obtain ⟨A,hA,g,_⟩ := l
  exact seqRead g ((hA s).mpr hs)

theorem termTrace (ho : leastInductive E o) (vc : Valid E o F R a b c)
    (m : Structure E F R a b d h r) :
    ∃! V, Trace E (TermRow E a d h c) c.m V := by
  obtain ⟨A,hA,uA⟩ := ((finiteSequences E Z o ho d).2 _ vc.1).1
  have legal := vc.2.2.2.2.2.2.2.1
  apply recursion Z ho vc.2.1 _ (termDef Z a d h c)
  · intro j hj f g e t w
    obtain ⟨B,hB,k,l⟩ := w
    refine ⟨B,hB,k,fun s hs => (l s hs).trans ?_⟩
    have v := legal j hj
    unfold termStep
    dsimp only at v ⊢
    split at v <;> simp only [*,ite_true,ite_false]
    rw [argCongr Z v.2 e s]
  · intro j hj f ih
    have t := tabSpec Z A (termStep E a h c f j) (by
      unfold MapDef termStep app arguments value
      dsimp only
      codeDef)
    refine ⟨_,⟨A,hA,seqOf t.1 ?_,t.2⟩,?_⟩
    · intro s hs
      rw [t.2 s hs]
      have v := legal j hj
      unfold termStep
      dsimp only at v ⊢
      split at v
      · rw [ite_eq_left ‹_›]
        exact seqRead ((hA s).mp hs) v
      · rw [ite_eq_right ‹_›]
        apply appMem m v.1
        have k := argTab Z f s (atG E c.args j) (atG E a (atG E c.sym j))
        apply seqOf k.1
        intro i hi
        rw [k.2 i hi]
        exact termMem (ih _ (seqRead v.2 hi)) ((hA s).mp hs)
    · rintro y ⟨B,hB,g,l⟩
      obtain rfl := uA B hB
      exact graphExt Z g.1 t.1 fun s hs => (l s hs).trans (t.2 s hs).symm

omit Z [Nonempty M] in
theorem formCongr (vc : Valid E o F R a b c) {j : M} (hj : E j c.n)
    {f g : M} (e : ∀ i, E i j → atG E f i = atG E g i) (s : M) :
    formulaStep E b d r c V f j s ↔ formulaStep E b d r c V g j s := by
  have v := vc.2.2.2.2.2.2.2.2 j hj
  unfold formulaStep holds
  dsimp only at v ⊢
  split at v
  · simp [*]
  next he =>
    rw [ite_eq_right he,ite_eq_right he]
    split at v
    · simp [*]
    next hr =>
      rw [ite_eq_right hr,ite_eq_right hr]
      split at v
      · simp [*, e _ v]
      next hn =>
        rw [ite_eq_right hn,ite_eq_right hn]
        split at v
        · simp [*,e _ v.1,e _ v.2]
        · simp [*,e _ v.2]

set_option maxHeartbeats 1200000 in
theorem formTrace (ho : leastInductive E o) (vc : Valid E o F R a b c) (d r V : M) :
    ∃! W, Trace E (FormRow E b d r c V) c.n W := by
  obtain ⟨A,hA,_⟩ := ((finiteSequences E Z o ho d).2 _ vc.1).1
  apply recursion Z ho vc.2.2.1 _ (formDef Z b d r c V)
  · intro j hj f g e t w s
    exact (w s).trans (and_congr_right' (formCongr vc hj e s))
  · intro j hj f _
    obtain ⟨t,ht⟩ := sep Z A (formulaStep E b d r c V f j) (by
      unfold Unary formulaStep value test arguments holds update
      dsimp only
      codeDef)
    have k : FormRow E b d r c V j f t := fun s => (ht s).trans (and_congr_left' (hA s))
    exact ⟨t,k,fun y hy => extSet Z fun s => (hy s).trans (k s).symm⟩

def Terms (E : M → M → Prop) (a d h : M) (c : Code M) (V : M) :=
  Trace E (TermRow E a d h c) c.m V
def Forms (E : M → M → Prop) (b d r : M) (c : Code M) (V W : M) :=
  Trace E (FormRow E b d r c V) c.n W

omit Z [Nonempty M] in
theorem evalOf (tv : Terms E a d h c V) (tw : Forms E b d r c V W) :
    Eval E a b d h r c V W := ⟨tv.1,tw.1,tv.2,tw.2⟩

set_option maxHeartbeats 1800000 in
theorem familyEval (ho : leastInductive E o) (vc : Valid E o F R a b c)
    (fa : Family E I F R a b D H T) :
    ∃ vs ws, graphOn E vs I ∧ graphOn E ws I ∧
      ∀ i, E i I → Eval E a b (atG E D i) (atG E H i) (atG E T i) c
        (atG E vs i) (atG E ws i) := by
  obtain ⟨vs,hv,t⟩ := build Z I (fun i v => Terms E a (atG E D i) (atG E H i) c v)
    (by
      unfold Binary Terms Trace TermRow termStep app arguments value
      dsimp only
      codeDef) (fun i hi => termTrace Z ho vc (fa.2.2.2 i hi))
  obtain ⟨ws,hw,l⟩ := build Z I (fun i w => Forms E b (atG E D i) (atG E T i) c (atG E vs i) w)
    (by
      unfold Binary Forms Trace FormRow formulaStep value test arguments holds update
      dsimp only
      codeDef) (fun i _ => formTrace Z ho vc _ _ _)
  exact ⟨vs,ws,hv,hw,fun i hi => evalOf (t i hi) (l i hi)⟩

variable {vs ws u : M}

structure Comparison (E : M → M → Prop) (o I U S Q π D F R a b H T h r : M)
    (c : Code M) (V W vs ws : M) : Prop where
  ho : leastInductive E o
  ac : AC E
  hu : powerUltrafilter E I U
  q : QuotientData E I U D S Q π
  lift : Lift E I U H T F R a b S π h r
  vc : Valid E o F R a b c
  ev : Eval E a b Q h r c V W
  coord : ∀ i, E i I → Eval E a b (atG E D i) (atG E H i) (atG E T i) c
    (atG E vs i) (atG E ws i)

def column (E : M → M → Prop) (I vs k u j : M) :=
  tab E I fun i => value E (atG E vs i) j (row E k u i)

theorem colTab (I vs k u j : M) :
    Tabulates E I (fun i => value E (atG E vs i) j (row E k u i)) (column E I vs k u j) :=
  tabSpec Z _ _ (by unfold MapDef value row; internal)

omit Z [Nonempty M] in
theorem evalTerm (t : Eval E a b d h r c V W) {j s : M} (hj : E j c.m)
    (hs : finiteSeq E d c.k s) : value E V j s = termStep E a h c V j s := by
  obtain ⟨A,hA,_,k⟩ := t.2.2.1 j hj
  exact k s ((hA s).mpr hs)

omit Z [Nonempty M] in
theorem evalFormula (t : Eval E a b d h r c V W) {j s : M} (hj : E j c.n)
    (hs : finiteSeq E d c.k s) : holds E W j s ↔ formulaStep E b d r c V W j s :=
  (t.2.2.2 j hj s).trans (and_iff_right hs)

def TermAt (E : M → M → Prop) (I S π V vs k u j : M) :=
  E (column E I vs k u j) S ∧
    value E V j (project E π k u) = atG E π (column E I vs k u j)

theorem argTransfer {n p j k : M} (hp : finiteSeq E j n p)
    (ih : ∀ l, E l j → TermAt E I S π V vs k u l) :
    ∃ t, finiteSeq E S n t ∧
      arguments E V (project E π k u) p n = project E π n t ∧
      ∀ i, E i I → arguments E (atG E vs i) (row E k u i) p n = row E n t i := by
  let f := fun l => column E I vs k u (atG E p l)
  let t := tab E n f
  have g : Tabulates E n f t := tabSpec Z _ _ (by unfold MapDef f column value row; internal)
  refine ⟨t,seqOf g.1 ?_,?_,?_⟩
  · intro l hl
    rw [g.2 l hl]
    exact (ih _ (seqRead hp hl)).1
  · have w := argTab Z V (project E π k u) p n
    have z := projTab Z π n t
    apply graphExt Z w.1 z.1
    intro l hl
    rw [w.2 l hl,z.2 l hl]
    dsimp only
    rw [g.2 l hl]
    exact (ih _ (seqRead hp hl)).2
  · intro i hi
    have w := argTab Z (atG E vs i) (row E k u i) p n
    have z := rowTab Z n t i
    apply graphExt Z w.1 z.1
    intro l hl
    rw [w.2 l hl,z.2 l hl]
    dsimp only
    rw [g.2 l hl]
    exact ((colTab Z I vs k u _).2 i hi).symm

variable (C : Comparison E o I U S Q π D F R a b H T h r c V W vs ws)
include C
theorem transferTerms (tu : finiteSeq E S c.k u) :
    ∀ j, E j c.m → TermAt E I S π V vs c.k u j := by
  have tm := ((omegaOrder E Z o C.ho).2 _ C.vc.2.1).1
  apply internalInduction Z c.m (TermAt E I S π V vs c.k u)
    (by unfold Unary TermAt column value row project; internal)
  intro j hj ih
  have v := C.vc.2.2.2.2.2.2.2.1 j hj
  have w := colTab Z I vs c.k u j
  have coord (i) (hi : E i I) := (w.2 i hi).trans
    (evalTerm (C.coord i hi) hj (rowSeq Z C.q tu hi))
  unfold TermAt
  rw [evalTerm C.ev hj (projSeq Z C.q tu)]
  unfold termStep at coord ⊢
  dsimp only at v coord ⊢
  split at v
  · next tag =>
      simp only [tag,ite_true] at coord ⊢
      have eq := graphExt Z w.1 ((C.q.1 _).mp (seqRead tu v)).1
        fun i hi => (coord i hi).trans ((rowTab Z c.k u i).2 _ v)
      rw [eq]
      exact ⟨seqRead tu v,(projTab Z π c.k u).2 _ v⟩
  · next tag =>
      simp only [tag,ite_false] at coord ⊢
      obtain ⟨t,ht,eq,rows⟩ := argTransfer Z v.2 (fun l hl => ih l hl (tm j hj l hl))
      have p := opTab Z I H a (atG E c.sym j) t
      have e := graphExt Z w.1 p.1 (by
        intro i hi
        rw [coord i hi,rows i hi]
        exact (p.2 i hi).symm)
      rw [eq,e]
      exact C.lift.1 _ v.1 t ht

omit C in
theorem largeNot (hu : powerUltrafilter E I U) {P : M → Prop} (d : Unary E P) :
    Large E I U (fun i => ¬ P i) ↔ ¬ Large E I U P := by
  constructor
  · intro p q
    obtain ⟨c,hc,k⟩ := common hu p q
    obtain ⟨i,hi⟩ := hu.1.2 c hc
    exact (k i hi).1 (k i hi).2
  · intro p
    obtain ⟨a,ha⟩ := sep Z I (fun i => ¬ P i) d.notD
    refine ⟨a,ultraDecides Z hu (fun i hi => ((ha i).mp hi).1) ?_,ha⟩
    intro b hb
    by_contra hn
    apply p
    apply enlarge Z hu d hb
    intro i hi
    by_contra h
    exact hn ⟨i,hi,(ha i).mpr ⟨hu.1.1.1 _ hb i hi,h⟩⟩

omit C in
theorem largeAnd (hu : powerUltrafilter E I U) {P R : M → Prop} (d : Unary E P)
    (e : Unary E R) : Large E I U (fun i => P i ∧ R i) ↔ Large E I U P ∧ Large E I U R := by
  constructor
  · exact fun p => ⟨upLarge Z hu d p fun _ _ h => h.1,upLarge Z hu e p fun _ _ h => h.2⟩
  · rintro ⟨p,q⟩
    obtain ⟨c,hc,k⟩ := common hu p q
    exact enlarge Z hu (d.both e) hc k

omit C Z [Nonempty M] in
theorem largeCongr {P R : M → Prop} (h : ∀ i, E i I → (P i ↔ R i)) :
    Large E I U P ↔ Large E I U R := by
  unfold Large
  exact exists_congr fun b => and_congr_right' (forall_congr' fun i =>
    iff_congr Iff.rfl (and_congr_right (h i)))

omit C in
theorem selectWitness (ac : AC E) (q : QuotientData E I U D S Q π)
    (P : M → M → Prop) (d : Binary E P) {a : M}
    (h : ∀ i, E i I → E i a → ∃ v, E v (atG E D i) ∧ P i v) :
    ∃ f, E f S ∧ ∀ i, E i I → E i a → P i (atG E f i) := by
  let B := fun i b => ∀ v, E v b ↔ E v (atG E D i) ∧ (E i a → P i v)
  have db : Binary E B := by
    unfold Binary B
    apply allD
    apply DP.iffD (by internal)
    apply DP.both (by internal)
    apply DP.impD (by internal)
    exact d.ren (fun j => if j then none else some false)
  obtain ⟨A,g,t⟩ := build Z I B db (by
    intro i _
    obtain ⟨b,hb⟩ := sep Z (atG E D i) (fun v => E i a → P i v) (by
      unfold Unary
      apply DP.impD (by internal)
      -- Substitute the parameter i for the first slot.
      apply (constD (E := E) (α := Unit) i).bind (R := fun v x => P x (v ()))
      exact d.ren (fun j => if j then some () else none))
    exact ⟨b,hb,fun y hy => extSet Z fun v => (hy v).trans (hb v).symm⟩)
  have n : ∀ i, E i I → ¬ voidSet E (atG E A i) := by
    intro i hi z
    by_cases ia : E i a
    · obtain ⟨v,hv,k⟩ := h i hi ia
      exact z v ((t i hi v).mpr ⟨hv,fun _ => k⟩)
    · have ne : ¬ voidSet E (atG E D i) := by
        have l := q.2.2.2.2
        by_contra e
        apply l
        intro y hy
        obtain ⟨x,hx⟩ := (q.2.2.2.1 y).mp hy
        exact e _ (((q.1 x).mp ((q.2.1.1.1 x).mpr ⟨_,hx⟩)).2 i hi)
      exact ne fun v hv => z v ((t i hi v).mpr ⟨hv,fun k => (ia k).elim⟩)
  obtain ⟨f,hf,k⟩ := chooseSection ac g n
  exact ⟨f,(q.1 f).mpr ⟨hf,fun i hi => ((t i hi _).mp (k i hi)).1⟩,
    fun i hi => ((t i hi _).mp (k i hi)).2⟩

omit C in
theorem updTab (k u x v : M) :
    Tabulates E k (fun i => if i = x then v else atG E u i) (update E k u x v) :=
  tabSpec Z _ _ (by unfold MapDef; codeDef)

omit C in
theorem updSeq {k v : M} (tu : finiteSeq E S k u) (x : M) (hv : E v S) :
    finiteSeq E S k (update E k u x v) := by
  have t := updTab Z k u x v
  apply seqOf t.1
  intro i hi
  rw [t.2 i hi]
  dsimp only
  split
  · exact hv
  · exact seqRead tu hi

omit C in
theorem updProj (π k u x v : M) :
    project E π k (update E k u x v) = update E k (project E π k u) x (atG E π v) := by
  have l := projTab Z π k (update E k u x v)
  have t := updTab Z k (project E π k u) x (atG E π v)
  apply graphExt Z l.1 t.1
  intro i hi
  simp only [l.2 i hi,t.2 i hi,(updTab Z k u x v).2 i hi,(projTab Z π k u).2 i hi]
  split <;> rfl

omit C in
theorem updRow (k u x v i : M) :
    row E k (update E k u x v) i = update E k (row E k u i) x (atG E v i) := by
  have l := rowTab Z k (update E k u x v) i
  have t := updTab Z k (row E k u i) x (atG E v i)
  apply graphExt Z l.1 t.1
  intro j hj
  simp only [l.2 j hj,t.2 j hj,(updTab Z k u x v).2 j hj,(rowTab Z k u i).2 j hj]
  split <;> rfl

def FormAt (E : M → M → Prop) (I U S π W ws k j : M) :=
  ∀ u, finiteSeq E S k u → (holds E W j (project E π k u) ↔
    Large E I U fun i => holds E (atG E ws i) j (row E k u i))

theorem transferEx (tu : finiteSeq E S c.k u) {y : M}
    (ih : FormAt E I U S π W ws c.k y) (x : M) :
    (∃ v, E v Q ∧ holds E W y (update E c.k (project E π c.k u) x v)) ↔
    Large E I U (fun i => ∃ v, E v (atG E D i) ∧
      holds E (atG E ws i) y (update E c.k (row E c.k u i) x v)) := by
  let P := fun i v => holds E (atG E ws i) y (update E c.k (row E c.k u i) x v)
  have e (f) (hf : E f S) :
      holds E W y (update E c.k (project E π c.k u) x (atG E π f)) ↔
        Large E I U fun i => P i (atG E f i) := by
    rw [← updProj Z,ih _ (updSeq Z tu x hf)]
    apply largeCongr
    intro i _
    rw [updRow Z]
  constructor
  · rintro ⟨v,hv,w⟩
    obtain ⟨f,k⟩ := (C.q.2.2.2.1 v).mp hv
    have hf := (C.q.2.1.1.1 f).mpr ⟨v,k⟩
    rw [← readEq C.q.2.1 k] at w
    apply upLarge Z C.hu (by unfold Unary holds update row; codeDef) ((e f hf).mp w)
    exact fun i hi p => ⟨_,((C.q.1 _).mp hf).2 i hi,p⟩
  · rintro ⟨A,hA,k⟩
    obtain ⟨f,hf,t⟩ := selectWitness Z C.ac C.q P
      (by unfold Binary P holds update row; codeDef)
      (a := A) (fun i _ hi => ((k i).mp hi).2)
    refine ⟨_,projMem C.q hf,(e f hf).mpr ?_⟩
    exact enlarge Z C.hu (by unfold Unary P holds update row; codeDef)
      hA fun i hi => t i ((k i).mp hi).1 hi

theorem transferEq (tu : finiteSeq E S c.k u) {x y : M} (hx : E x c.m) (hy : E y c.m) :
    (value E V x (project E π c.k u) = value E V y (project E π c.k u)) ↔
    Large E I U fun i =>
      value E (atG E vs i) x (row E c.k u i) = value E (atG E vs i) y (row E c.k u i) := by
  have p := transferTerms Z C tu x hx
  have l := transferTerms Z C tu y hy
  rw [p.2,l.2,quotientEq Z C.hu C.q p.1 l.1]
  apply largeCongr
  intro i hi
  exact iff_of_eq (congrArg₂ Eq ((colTab Z I vs c.k u x).2 i hi) ((colTab Z I vs c.k u y).2 i hi))

theorem transferRel (tu : finiteSeq E S c.k u) {x y : M} (hx : E x R)
    (hy : finiteSeq E c.m (atG E b x) y) :
    test E r x (arguments E V (project E π c.k u) y (atG E b x)) ↔
    Large E I U fun i =>
      test E (atG E T i) x (arguments E (atG E vs i) (row E c.k u i) y (atG E b x)) := by
  obtain ⟨t,ht,eq,k⟩ := argTransfer Z hy (transferTerms Z C tu)
  rw [eq,C.lift.2 x hx t ht]
  apply largeCongr
  intro i hi
  rw [k i hi]

theorem transferFormulas : ∀ j, E j c.n → FormAt E I U S π W ws c.k j := by
  have tn := ((omegaOrder E Z o C.ho).2 _ C.vc.2.2.1).1
  apply internalInduction Z c.n (FormAt E I U S π W ws c.k)
    (by unfold Unary FormAt holds Large project row; internal)
  intro j hj prev u tu
  have ih := fun i hi => prev i hi (tn j hj i hi)
  have v := C.vc.2.2.2.2.2.2.2.2 j hj
  rw [evalFormula C.ev hj (projSeq Z C.q tu)]
  refine Iff.trans ?_ (largeCongr (P := fun i =>
    formulaStep E b (atG E D i) (atG E T i) c (atG E vs i) (atG E ws i) j (row E c.k u i))
      (fun i hi => (evalFormula (C.coord i hi) hj (rowSeq Z C.q tu hi)).symm))
  unfold formulaStep
  dsimp only at v ⊢
  split at v
  · next he =>
      simp only [he,ite_true]
      exact transferEq Z C tu v.1 v.2
  next he =>
    simp only [he,ite_false]
    split at v
    · next hr =>
        simp only [hr,ite_true]
        exact transferRel Z C tu v.1 v.2
    next hr =>
      simp only [hr,ite_false]
      split at v
      · next hn =>
          simp only [hn,ite_true]
          rw [ih _ v u tu]
          exact (largeNot Z C.hu (by unfold Unary holds row; internal)).symm
      next hn =>
        simp only [hn,ite_false]
        split at v
        · next hc =>
            simp only [hc,ite_true]
            rw [ih _ v.1 u tu,ih _ v.2 u tu]
            exact (largeAnd Z C.hu (by unfold Unary holds row; internal)
              (by unfold Unary holds row; internal)).symm
        · next hc =>
            simp only [hc,ite_false]
            exact transferEx Z C tu (ih _ v.2) _

end
end JointFoundations.FND02.Core.Los

namespace JointFoundations.FND02
open Core Core.Omega Core.Los

theorem codedLos : Specs.JointFoundations.FND02.codedLos_type.{w} := by
  intro M _ E zfc o ho I U _ hu F R a b sg D H T fa
  have Z : modelsZF E := fun σ h => zfc σ ((memZFC _).mpr (.inr h))
  have ac : AC E := zfc _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨S,Q,π,q⟩ := quotientExists Z ac U fa.1 (fun i hi => (fa.2.2.2 i hi).1)
  obtain ⟨h,r,m,l⟩ := lifted Z ho ac hu q fa sg
  refine ⟨S,Q,π,h,r,q,m,l,fun _ _ _ t => tupleLift Z ac hu q t,?_⟩
  intro c vc
  obtain ⟨V,tv,_⟩ := termTrace Z ho vc m
  obtain ⟨W,tw,_⟩ := formTrace Z ho vc Q r V
  obtain ⟨vs,ws,hv,hw,t⟩ := familyEval Z ho vc fa
  have ev := evalOf tv tw
  have C : Comparison E o I U S Q π D F R a b H T h r c V W vs ws :=
    ⟨ho,ac,hu,q,l,vc,ev,t⟩
  exact ⟨V,W,vs,ws,ev,hv,hw,t,fun u tu =>
    ⟨transferTerms Z C tu,fun j hj => transferFormulas Z C j hj u tu⟩⟩

end JointFoundations.FND02

