import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w t z i l
namespace JointFoundations.FND03
open BF
open private typeEq ofTypeEq paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
namespace Witness
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type l} [L.Structure N] [Nonempty N] {κ : Cardinal.{w}} {T : L.Theory}
  {β : Type z} {A : Set M}
set_option linter.unusedSectionVars false

def Match (L : Language.{u,v}) {X : Type*} {Y : Type*} [L.Structure X] [L.Structure Y]
    (a : β → X) (b : β → Y) : Prop :=
  ∀ φ : L.Formula β, φ.Realize a ↔ φ.Realize b

lemma Match.comp {a : β → M} {b : β → N} (h : Match L a b)
    {γ : Type*} (p : γ → β) : Match L (a ∘ p) (b ∘ p) := by
  intro φ
  simpa only [Formula.realize_relabel] using h (φ.relabel p)

lemma Match.good {a : β → M} {b : β → N} (h : Match L a b) :
    Good L (range fun j => (a j,b j)) := by
  intro n x y hxy φ
  choose p hp using hxy
  have hx : a ∘ p = x := funext fun j => congrArg Prod.fst (hp j)
  have hy : b ∘ p = y := funext fun j => congrArg Prod.snd (hp j)
  rw [← hx, ← hy]
  exact h.comp p φ

lemma Match.move {a b : β → M} (h : Match L a b) (hm : IsAmbient T M κ)
    (hs : Below κ β) : ∃ e : M ≃[L] M, ∀ j, e (a j) = b j := by
  choose r hr using fun x : range a => x.property
  have g := h.good
  have pair (x : range a) : (x.val,(b ∘ r) x) ∈ range (fun j => (a j,b j)) :=
    ⟨r x,Prod.ext (hr x) rfl⟩
  have hf : IsPartialElementary L (range a) (b ∘ r) :=
    fun {_} c φ => g _ _ (fun j => pair (c j)) φ
  obtain ⟨e,he⟩ := hm.2.2.2.2 _ (by simpa [Below] using hs.rng a) _ hf
  refine ⟨e,fun j => (he ⟨a j,j,rfl⟩).trans ?_⟩
  exact (g.eq (pair ⟨a j,j,rfl⟩) ⟨j,rfl⟩).mp rfl

lemma raw {a b : β → M} (h : (namedTheory L A).typeOf a = (namedTheory L A).typeOf b) :
    Match L a b := by
  intro φ
  simpa only [LHom.realize_onFormula] using ofTypeEq h ((L.lhomWithConstants A).onFormula φ)

lemma one {I : Type*} [LinearOrder I] (i : I) : StrictMono (fun _ : Fin 1 => i) :=
  fun x y h => (ne_of_lt h (Subsingleton.elim x y)).elim

lemma single {I : Type*} [LinearOrder I] {s : I → β → M}
    (h : IsIndiscernibleOver L A s) (i j : I) :
    (namedTheory L A).typeOf (s i) = (namedTheory L A).typeOf (s j) := by
  apply typeEq
  intro φ
  have g := ofTypeEq (h 1 _ _ (one i) (one j)) (φ.relabel fun a => ((0 : Fin 1),a))
  rw [Formula.realize_relabel,Formula.realize_relabel] at g
  exact g

lemma based {I : Type*} [LinearOrder I] {s : I → β → M} {r : ℕ → β → M}
    (h : IsFinitelyBasedOver L A s r) (j : ℕ) (φ : L[[A]].Formula β) :
    ∃ i, φ.Realize (r j) ↔ φ.Realize (s i) := by
  classical
  let ψ := φ.relabel fun a => ((0 : Fin 1),a)
  let d := (ψ,decide (φ.Realize (r j)))
  obtain ⟨x,_,hx⟩ := h 1 _ (one j) [d] (by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    simp only [d,ψ,Formula.realize_relabel,decide_eq_true_eq]
    rfl)
  have g := hx d (by simp)
  simp only [d,ψ,Formula.realize_relabel,decide_eq_true_eq] at g
  exact ⟨x 0,g.symm⟩

lemma pull (hm : IsAmbient T M κ) (hs : Below κ β) (r : ℕ → β → N) (b : β → M)
    (h : Match L (r 0) b) :
    ∃ (d : ℕ → β → M) (S : Set (N × M)), Good L S ∧ d 0 = b ∧
      ∀ j a, (r j a,d j a) ∈ S := by
  let f : ℕ × β → N := fun p => r p.1 p.2
  have hn : Below κ (ℕ × β) := by
    unfold Below at *
    rw [mk_prod,lift_mul]
    simp only [lift_lift,mk_denumerable,lift_aleph0]
    have ha : ℵ₀ < lift.{z} κ := by simpa using lift_lt.{_,z}.mpr hm.2.2.1
    exact mul_lt_of_lt ha.le ha hs
  obtain ⟨S,g,sub,_,cov⟩ := Ambient.extendLeft h.good hm.2.2.2.1 (hs.rng _) _ (hn.rng f)
  choose d hd using fun j a => cov (r j a) ⟨(j,a),rfl⟩
  exact ⟨d,S,g,funext fun a => (g.eq (hd 0 a) (sub ⟨a,rfl⟩)).mp rfl,hd⟩

lemma indisc {d : ℕ → A ⊕ β → M} (fix : ∀ j (a : A), d j (.inl a) = a.val)
    (h : ∀ (m : ℕ) (x y : Fin m → ℕ), StrictMono x → StrictMono y →
      Match L (subtuple d x) (subtuple d y)) :
    IsIndiscernibleOver L A (fun j a => d j (.inr a)) := by
  intro m x y hx hy
  cases m with
  | zero => rw [Subsingleton.elim x y]
  | succ m =>
    apply typeEq
    intro φ
    let p : A ⊕ (Fin (m+1) × β) → Fin (m+1) × (A ⊕ β) :=
      Sum.elim (fun a => (0,.inl a)) (fun q => (q.1,.inr q.2))
    have eq (z : Fin (m+1) → ℕ) : subtuple d z ∘ p =
        Sum.elim (fun a : A => a.val) (subtuple (fun j a => d j (.inr a)) z) := by
      funext a
      cases a with
      | inl a => exact fix _ _
      | inr q => rfl
    have g := (h _ x y hx hy).comp p (BoundedFormula.constantsVarsEquiv φ)
    rw [eq,eq] at g
    exact (paramRealize φ _).trans (g.trans (paramRealize φ _).symm)

lemma fixed {I : Type*} [LinearOrder I] {s : I → β → M} {r : ℕ → β → M}
    (h : IsFinitelyBasedOver L A s r) (a : A) (b : β) (hs : ∀ i, s i b = a.val)
    (j : ℕ) : r j b = a.val := by
  let ψ : L.Formula (A ⊕ β) := (Term.var (.inr b)).equal (Term.var (.inl a))
  obtain ⟨i,hi⟩ := based h j (BoundedFormula.constantsVarsEquiv.symm ψ)
  rw [paramRealize,paramRealize,Equiv.apply_symm_apply] at hi
  simpa [ψ] using hi.mpr (by simpa [ψ] using hs i)

lemma smallSum (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β) :
    Below κ (A ⊕ β) := by
  unfold Below at *
  rw [mk_sum,lift_add]
  simp only [lift_lift]
  rw [lift_umax.{w,z}]
  exact add_lt_of_lt (by simpa using lift_le.{z}.mpr hm.2.2.1.le) (lift_lt.mpr ha) hb

lemma inconsistent (hm : IsAmbient T M κ) {I : Type*} [LinearOrder I]
    {n k : ℕ} {α : Type t} (φ : L.Formula (α ⊕ Fin n))
    (s : I → Fin n → M) (d : ℕ → Fin n → M)
    (bad : ∀ j : Fin k → I, Function.Injective j →
      ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r))))
    (h : ∀ y : Fin k → ℕ, StrictMono y →
      ∃ x : Fin k → I, StrictMono x ∧ Match L (subtuple d y) (subtuple s x)) :
    ∀ j : Fin k → ℕ, Function.Injective j →
      ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (d (j r))) := by
  rintro j hj ⟨a,ha⟩
  let f := Finset.univ.image j
  have hf : f.card = k := by
    unfold f
    rw [Finset.card_image_of_injective _ hj, Finset.card_univ,Fintype.card_fin]
  let y := f.orderEmbOfFin hf
  obtain ⟨x,hx,g⟩ := h y y.strictMono
  have small : Below κ (Fin k × Fin n) := by
    unfold Below
    simpa using (natCast_lt_aleph0 (n := Fintype.card (Fin k × Fin n))).trans hm.2.2.1
  obtain ⟨e,he⟩ := g.move hm small
  apply bad x hx.injective
  refine ⟨e ∘ a,fun r => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (f.orderEmbOfFin_mem hf r)
  have eq : Sum.elim (⇑e ∘ a) (s (x r)) = ⇑e ∘ Sum.elim a (d (j i)) := by
    rw [hi]
    funext z
    cases z with
    | inl => rfl
    | inr q => exact (he (r,q)).symm
  rw [eq,StrongHomClass.realize_formula]
  exact ha i

lemma liftEntries (hm : IsAmbient T M κ) (ha : #A < κ)
    {n : ℕ} (b : β → M) (p : Fin n → A ⊕ β)
    {I : Type*} [LinearOrder I] (s : I → Fin n → M) (i₀ : I)
    (h0 : s i₀ = Sum.elim Subtype.val b ∘ p) (hs : IsIndiscernibleOver L A s) :
    ∃ c : I → A ⊕ β → M, (∀ i, c i ∘ p = s i) ∧
      (∀ i (a : A), c i (.inl a) = a.val) ∧
      ∀ i, Match L (c i) (Sum.elim Subtype.val b) := by
  have hom : IsStronglyHomogeneous L M κ := by
    intro B f hf hb
    exact hm.2.2.2.2 B (by simpa using hb) f hf
  choose e fix he using fun i => transportTuple hm.2.2.1.le hom A (by simpa using ha)
    (s i₀) (s i) (single hs i₀ i)
  refine ⟨fun i => e i ∘ Sum.elim Subtype.val b, ?_, fix,
    fun i φ => StrongHomClass.realize_formula (e i) φ⟩
  intro i
  rw [Function.comp_assoc,← h0]
  exact funext (he i)

end Witness
open Witness

/-- Lift an arbitrary uniform dividing witness to a full tuple, preserving the bound. -/
theorem fullWitness {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} (hm : IsAmbient T M κ)
    (A : Set M) (ha : #A < κ) {β : Type z} (hb : lift.{w} (#β) < lift.{z} κ)
    (b : β → M) {α : Type t} {n : ℕ} (φ : L.Formula (α ⊕ Fin n))
    (p : Fin n → A ⊕ β) {I : Type i} [LinearOrder I] [Infinite I]
    (s : I → Fin n → M) (i₀ : I)
    (h0 : s i₀ = Sum.elim Subtype.val b ∘ p)
    (hs : IsIndiscernibleOver L A s)
    (k : ℕ) (bad : ∀ j : Fin k → I, Function.Injective j →
      ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))) :
    ∃ d : ℕ → β → M, d 0 = b ∧ IsIndiscernibleOver L A d ∧
      ∀ j : Fin k → ℕ, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r,
          φ.Realize (Sum.elim a (Sum.elim Subtype.val (d (j r)) ∘ p)) := by
  obtain ⟨c,cp,ca,cb⟩ := liftEntries hm ha b p s i₀ h0 hs
  obtain ⟨N,str,ne,e,r,ir,br,_,_,stretch⟩ := extractIndiscernible L A c ℕ
  -- All lifted singletons have the same type, hence so does the first extracted one.
  have start : Match L (r 0) (Sum.elim Subtype.val b) := by
    intro ψ
    obtain ⟨i,hi⟩ := based br 0 ((L.lhomWithConstants (e '' A)).onFormula ψ)
    simp only [LHom.realize_onFormula,ElementaryEmbedding.map_formula] at hi
    exact hi.trans (cb i ψ)
  obtain ⟨d,S,g,hd,pair⟩ := pull hm (smallSum hm ha hb) r _ start
  have fix (j : ℕ) (a : A) : d j (.inl a) = a.val := by
    have eq (m : ℕ) : r m (.inl a) = e a.val :=
      fixed br ⟨e a.val,a.val,a.property,rfl⟩ (.inl a)
        (fun i => congrArg e (ca i a)) m
    exact ((g.eq (pair j (.inl a)) (pair 0 (.inl a))).mp
      ((eq j).trans (eq 0).symm)).trans (congrFun hd (.inl a))
  refine ⟨fun j a => d j (.inr a),funext fun a => congrFun hd (.inr a),
    indisc fix ?_, ?_⟩
  · intro m x y hx hy ψ
    have h (z : Fin m → ℕ) := g.all (subtuple r z) (subtuple d z)
      (fun q => pair _ _) ψ
    exact (h x).symm.trans ((raw (ir m x y hx hy) ψ).trans (h y))
  · have eq (j : ℕ) : Sum.elim (Subtype.val : A → M) (fun a => d j (.inr a)) = d j := by
      funext a
      cases a with
      | inl a => exact (fix j a).symm
      | inr => rfl
    simp only [eq]
    apply inconsistent hm φ s (fun j => d j ∘ p) bad
    intro y hy
    have ci : IsIndiscernibleOver L A (fun i => c i ∘ p) := by
      simp only [cp]
      exact hs
    obtain ⟨⟨x,hx⟩,h⟩ := stretch n p ci k y hy
    refine ⟨x,hx,fun ψ => ?_⟩
    have tr := g.all (subtuple (fun j => r j ∘ p) y)
      (subtuple (fun j => d j ∘ p) y) (fun q => pair _ _) ψ
    have he : subtuple (fun i => e ∘ c i ∘ p) x = e ∘ subtuple s x := by
      simp only [cp]
      rfl
    exact tr.symm.trans ((raw (h x hx) ψ).trans (by rw [he,e.map_formula]))

end JointFoundations.FND03
