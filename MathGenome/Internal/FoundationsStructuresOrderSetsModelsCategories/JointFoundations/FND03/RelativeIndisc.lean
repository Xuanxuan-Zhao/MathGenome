import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FullWitness
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set Filter
universe u v w t z l i
namespace JointFoundations.FND03
open BF Witness
open private typeEq ofTypeEq paramRealize sampling from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open private realizeInst instF finiteRealizations from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork

namespace Relative
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B : Set M} {α : Type t} {β : Type z} {I : Type w} [LinearOrder I]
  {a : α → M} {b : β → M}

lemma over {x y : β → M} :
    (namedTheory L A).typeOf x = (namedTheory L A).typeOf y ↔
    Match L (Sum.elim (Subtype.val : A → M) x) (Sum.elim Subtype.val y) := by
  constructor
  · intro h φ
    have g := ofTypeEq h (BoundedFormula.constantsVarsEquiv.symm φ)
    rwa [paramRealize,paramRealize,Equiv.apply_symm_apply] at g
  · intro h
    apply typeEq
    intro φ
    rw [paramRealize,paramRealize]
    exact h _

lemma enlarge (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β) (b : β → M) :
    #(↥(A ∪ range b)) < κ := by
  apply (mk_union_le _ _).trans_lt
  exact add_lt_of_lt hm.2.2.1.le ha (by simpa [Below] using hb.rng b)

lemma prodSmall (hm : IsAmbient T M κ) (hi : #I < κ) (hb : Below κ β) :
    Below κ (I × β) := by
  unfold Below at *
  rw [mk_prod,lift_mul]
  simp only [lift_lift]
  rw [lift_umax.{w,z}]
  exact mul_lt_of_lt (by simpa using lift_le.{z}.mpr hm.2.2.1.le) (lift_lt.mpr hi) hb

lemma move (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {x y : β → M} (h : (namedTheory L A).typeOf x = (namedTheory L A).typeOf y) :
    ∃ e : M ≃[L] M, (∀ m ∈ A, e m = m) ∧ ⇑e ∘ x = y := by
  obtain ⟨e,he⟩ := (over.mp h).move hm (smallSum hm ha hb)
  exact ⟨e,fun m h => he (.inl ⟨m,h⟩),funext fun j => he (.inr j)⟩

lemma byAuto (e : M ≃[L] M) (h : ∀ m ∈ A, e m = m) {x y : β → M}
    (he : ⇑e ∘ x = y) : (namedTheory L A).typeOf x = (namedTheory L A).typeOf y := by
  apply over.mpr
  have eq : Sum.elim (Subtype.val : A → M) y = ⇑e ∘ Sum.elim Subtype.val x := by
    funext j
    cases j with
    | inl m => exact (h _ m.property).symm
    | inr j => exact (congrFun he j).symm
  rw [eq]
  exact fun φ => (StrongHomClass.realize_formula e φ).symm

lemma mem {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (p : Fin n → B) :
    instanceSentence φ p ∈ (namedTheory L B).typeOf a ↔
      φ.Realize (Sum.elim a (Subtype.val ∘ p)) := by
  change Formula.equivSentence (instF φ p) ∈ _ ↔ _
  rw [Theory.CompleteType.formula_mem_typeOf]
  exact realizeInst φ p a

lemma param (A : Set M) (b : β → M) (m : ↥(A ∪ range b)) :
    ∃ j : A ⊕ β, Sum.elim Subtype.val b j = m.val := by
  rcases m.property with h|⟨j,h⟩
  · exact ⟨.inl ⟨_,h⟩,rfl⟩
  · exact ⟨.inr j,h⟩

lemma project (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {s : I → β → M} (hs : IsIndiscernibleOver L A s)
    {γ : Type*} (p : γ → A ⊕ β) :
    IsIndiscernibleOver L A (fun j => Sum.elim Subtype.val (s j) ∘ p) := by
  intro n x y hx hy
  obtain ⟨e,fix,he⟩ := move hm ha (show Below κ (Fin n × β) from by
    unfold Below at *
    rw [mk_prod,lift_mul]
    simp only [lift_lift,mk_fin,lift_natCast]
    exact mul_lt_of_lt (by simpa using lift_le.{z}.mpr hm.2.2.1.le)
      (natCast_lt_aleph0.trans (by simpa using lift_lt.{_,z}.mpr hm.2.2.1)) hb) (hs n x y hx hy)
  apply byAuto e fix
  funext q
  change e (Sum.elim Subtype.val (s (x q.1)) (p q.2)) =
    Sum.elim Subtype.val (s (y q.1)) (p q.2)
  cases p q.2 with
  | inl m => exact fix _ m.property
  | inr j => exact congrFun he (q.1,j)

lemma compress (φ : L.Formula (α ⊕ β)) :
    ∃ (n : ℕ) (p : Fin n → β) (ψ : L.Formula (α ⊕ Fin n)),
      ∀ (x : α → M) (y : β → M), ψ.Realize (Sum.elim x (y ∘ p)) ↔
        φ.Realize (Sum.elim x y) := by
  classical
  let S := {j : β | Sum.inr j ∈ φ.freeVarFinset}
  have hs : S.Finite := φ.freeVarFinset.finite_toSet.preimage Sum.inr_injective.injOn
  let := hs.fintype
  let e := Fintype.equivFin S
  let f : φ.freeVarFinset → α ⊕ Fin (Fintype.card S)
    | ⟨.inl j,_⟩ => .inl j
    | ⟨.inr j,h⟩ => .inr (e ⟨j,h⟩)
  refine ⟨_,Subtype.val ∘ e.symm,φ.restrictFreeVar f,fun x y => ?_⟩
  apply BoundedFormula.realize_restrictFreeVar
  rintro ⟨j,hj⟩
  cases j <;> simp [f]

lemma consistent [Infinite I] (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    (nd : ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a))
    (hi : #I < κ) (s : I → β → M) (o : I) (ho : ∀ j, o ≤ j) (h0 : s o = b)
    (hs : IsIndiscernibleOver L A s) (φ : L.Formula (α ⊕ (A ⊕ β)))
    (hφ : φ.Realize (Sum.elim a (Sum.elim Subtype.val b))) (d : Finset I) :
    ∃ x : α → M, ∀ j ∈ d, φ.Realize (Sum.elim x (Sum.elim Subtype.val (s j))) := by
  obtain ⟨n,p,ψ,hψ⟩ := compress (M := M) φ
  let r := fun j => Sum.elim (Subtype.val : A → M) (s j) ∘ p
  have hr := project hm ha hb hs p
  let q : Fin n → ↥(A ∪ range b) := fun k => ⟨r o k, by
    simp only [r,h0,Function.comp_apply]
    cases p k with
    | inl m => exact Or.inl m.property
    | inr j => exact Or.inr (mem_range_self j)⟩
  have h : ¬ DividesOver L κ A ψ (r o) := by
    intro hh
    apply nd
    refine ⟨n,ψ,q,(mem ψ q).mpr ?_,hh⟩
    change ψ.Realize (Sum.elim a (r o))
    simpa only [r,h0] using (hψ a _).mpr hφ
  have sat := not_not.mp (mt (inconsistent_iff_uniform ψ hr).mp
    (fun bad => h ⟨I,inferInstance,inferInstance,hi,r,o,ho,rfl,hr,bad⟩))
  let f := fun j => instF ψ (fun k => (⟨r j k,mem_univ _⟩ : (univ : Set M)))
  obtain ⟨x,hx⟩ := (finiteRealizations M f).mp sat d
  exact ⟨x,fun j hj => (hψ x _).mp ((realizeInst ψ _ x).mp (hx j hj))⟩

/-- Realize an ultralimit of small tuples over a small parameter set inside M. -/
lemma limit (hm : IsAmbient T M κ) (ha : #A < κ) (hb : Below κ β)
    {D : Type i} (U : Ultrafilter D) (x : D → β → M) :
    ∃ y : β → M, ∀ φ : L.Formula (A ⊕ β),
      φ.Realize (Sum.elim Subtype.val y) ↔
        ∀ᶠ d in (U : Filter D), φ.Realize (Sum.elim Subtype.val (x d)) := by
  let N := Filter.Product (U : Filter D) (fun _ => M)
  let c : A → N := fun a => ((fun _ : D => a.val) : N)
  let r : β → N := fun j => ((fun d => x d j) : N)
  have h : Match L c (Subtype.val : A → M) := fun φ =>
    (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
      φ (fun a _ => a.val)).trans eventually_const
  have small : Below κ A := by simpa [Below] using ha
  obtain ⟨S,g,sub,_,cov⟩ := Ambient.extendLeft h.good hm.2.2.2.1
    (small.rng _) _ (hb.rng r)
  choose y hy using fun j => cov (r j) (mem_range_self j)
  refine ⟨y,fun φ => ?_⟩
  let f : A ⊕ β → D → M := Sum.elim (fun a _ => a.val) (fun j d => x d j)
  have pair : ∀ j, ((f j : N),Sum.elim Subtype.val y j) ∈ S := by
    rintro (j|j)
    · exact sub ⟨j,rfl⟩
    · exact hy j
  refine (g.all _ _ pair φ).symm.trans
    ((Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) φ f).trans ?_)
  apply eventually_congr
  filter_upwards with d
  rw [show (fun j => f j d) = Sum.elim Subtype.val (x d) by funext j; cases j <;> rfl]

abbrev pack (A : Set M) (a : α → M) (b : β → M) :=
  Sum.elim a (Sum.elim (Subtype.val : A → M) b)

lemma common [Infinite I] (hm : IsAmbient T M κ) (ha : #A < κ)
    (hx : Below κ α) (hb : Below κ β)
    (nd : ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a))
    (hi : #I < κ) (s : I → β → M) (o : I) (ho : ∀ j, o ≤ j) (h0 : s o = b)
    (hs : IsIndiscernibleOver L A s) :
    ∃ x : α → M, ∀ j, Match L (pack A x (s j)) (pack A a b) := by
  classical
  let Q := {φ : L.Formula (α ⊕ (A ⊕ β)) // φ.Realize (pack A a b)}
  let D := Finset I × Finset Q
  let U := Ultrafilter.of (atTop : Filter D)
  choose x h using fun d : D => consistent hm ha hb nd hi s o ho h0 hs
    (Formula.iInf fun q : d.2 => q.val.val)
    (Formula.realize_iInf.mpr fun q => q.val.property) d.1
  let B := A ∪ range (Function.uncurry s)
  obtain ⟨y,hy⟩ := limit (A := B) hm (enlarge hm ha (prodSmall hm hi hb) (Function.uncurry s)) hx U x
  refine ⟨y,fun j φ => ?_⟩
  have pos (ψ : L.Formula (α ⊕ (A ⊕ β))) (hp : ψ.Realize (pack A a b)) :
      ψ.Realize (pack A y (s j)) := by
    let p : α ⊕ (A ⊕ β) → B ⊕ α := Sum.elim Sum.inr
      (Sum.elim (fun m => .inl ⟨m.val,Or.inl m.property⟩)
        (fun k => .inl ⟨s j k,Or.inr ⟨(j,k),rfl⟩⟩))
    have eq (z : α → M) : Sum.elim Subtype.val z ∘ p = pack A z (s j) := by
      funext k
      rcases k with _|(_|_) <;> rfl
    have g := hy (ψ.relabel p)
    simp only [Formula.realize_relabel,eq] at g
    apply g.mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    let q : Q := ⟨ψ,hp⟩
    filter_upwards [eventually_ge_atTop (({j},{q}) : D)] with d hd
    exact Formula.realize_iInf.mp (h d j (hd.1 (Finset.mem_singleton_self j)))
      ⟨q,hd.2 (Finset.mem_singleton_self q)⟩
  refine ⟨fun hφ => ?_,pos φ⟩
  by_contra hn
  exact (Formula.realize_not.mp (pos φ.not (Formula.realize_not.mpr hn))) hφ

lemma whole {s r : I → β → M} (o : I)
    (h : ∀ n (x : Fin n → I), StrictMono x →
      (namedTheory L A).typeOf (subtuple r x) = (namedTheory L A).typeOf (subtuple s x)) :
    (namedTheory L A).typeOf (Function.uncurry r) =
      (namedTheory L A).typeOf (Function.uncurry s) := by
  classical
  apply over.mpr
  let R := range fun j : A ⊕ (I × β) =>
    (Sum.elim Subtype.val (Function.uncurry r) j,Sum.elim Subtype.val (Function.uncurry s) j)
  have good : Good L R := by
    intro n a b hab φ
    choose p hp using hab
    let f : A ⊕ (I × β) → I := Sum.elim (fun _ => o) Prod.fst
    let d := Finset.univ.image (f ∘ p)
    let x := d.orderEmbOfFin rfl
    have ex (j : Fin n) : ∃ k, x k = f (p j) := by
      change f (p j) ∈ range (d.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem (f ∘ p) (Finset.mem_univ j)
    choose k hk using ex
    apply (over.mp (h _ x x.strictMono)).good.all a b _ φ
    intro j
    rw [← hp j]
    have hj := hk j
    cases he : p j with
    | inl m => exact ⟨.inl m,rfl⟩
    | inr q =>
      rw [he] at hj
      change x (k j) = q.1 at hj
      refine ⟨.inr (k j,q.2),?_⟩
      simp [subtuple,hj,Function.uncurry]
  exact good.all _ _ (fun j => ⟨j,rfl⟩)

lemma sample [Infinite I] (hm : IsAmbient T M κ) (ha : #A < κ)
    (hb : Below κ β) (hi : #I < κ) (s : I → β → M) :
    ∃ r : I → β → M, IsIndiscernibleOver L A r ∧
    ∀ n (x : Fin n → I), StrictMono x → ∀ φ : L.Formula (A ⊕ (Fin n × β)),
      ∃ y : Fin n → I, StrictMono y ∧
        (φ.Realize (Sum.elim Subtype.val (subtuple r x)) ↔
          φ.Realize (Sum.elim Subtype.val (subtuple s y))) := by
  classical
  let Q := Σ n : ℕ, L.Formula (A ⊕ (Fin n × β))
  let test (q : Q) (x : Fin q.1 → I) := q.2.Realize (Sum.elim Subtype.val (subtuple s x))
  obtain ⟨U,f,hf,ht⟩ := sampling I Sigma.fst test
  obtain ⟨z,hz⟩ := limit hm ha (prodSmall hm hi hb) U
    (fun d => Function.uncurry (s ∘ f d))
  let r := Function.curry z
  have ev (n) (x : Fin n → I) (φ : L.Formula (A ⊕ (Fin n × β))) :
      φ.Realize (Sum.elim Subtype.val (subtuple r x)) ↔
        ∀ᶠ d in (U : Filter _), test ⟨n,φ⟩ (f d ∘ x) := by
    let p := Sum.map (id : A → A) (Prod.map x (id : β → β))
    have eq (w : I × β → M) : Sum.elim Subtype.val w ∘ p =
        Sum.elim Subtype.val (subtuple (Function.curry w) x) := by
      funext j
      cases j <;> rfl
    have g := hz (φ.relabel p)
    simp only [Formula.realize_relabel,eq] at g
    exact g
  refine ⟨r,?_,?_⟩
  · intro n x y hx hy
    apply over.mpr
    intro φ
    exact (ev n x φ).trans ((eventually_congr (ht ⟨n,φ⟩ x y hx hy)).trans (ev n y φ).symm)
  · intro n x hx φ
    by_cases h : φ.Realize (Sum.elim Subtype.val (subtuple r x))
    · obtain ⟨d,hd,g⟩ := ((hf n x hx).and ((ev n x φ).mp h)).exists
      exact ⟨_,hd,iff_of_true h g⟩
    · obtain ⟨d,hd,g⟩ := ((hf n x hx).and (Ultrafilter.eventually_not.mpr
        (mt (ev n x φ).mpr h))).exists
      exact ⟨_,hd,iff_of_false h g⟩

lemma sumSmall (hm : IsAmbient T M κ) (hx : Below κ α) (hb : Below κ β) :
    Below κ (α ⊕ β) := by
  unfold Below at *
  rw [mk_sum,lift_add]
  simp only [lift_lift]
  apply add_lt_of_lt (by simpa using lift_le.{max t z}.mpr hm.2.2.1.le)
  · simpa only [lift_lift] using lift_lt.{_,z}.mpr hx
  · simpa only [lift_lift] using lift_lt.{_,t}.mpr hb

lemma sampleOver [Infinite I] (hm : IsAmbient T M κ) (ha : #A < κ)
    (hx : Below κ α) (hb : Below κ β) (hi : #I < κ) (s : I → β → M) (o : I)
    (hs : IsIndiscernibleOver L A s) (x : α → M)
    (g : ∀ j, Match L (pack A x (s j)) (pack A a b)) :
    ∃ r : I → β → M, IsIndiscernibleOver L (A ∪ range x) r ∧
      (namedTheory L A).typeOf (Function.uncurry r) =
        (namedTheory L A).typeOf (Function.uncurry s) ∧
      Match L (pack A x (r o)) (pack A a b) := by
  obtain ⟨r,hr,h⟩ := sample hm (enlarge hm ha hx x) hb hi s
  refine ⟨r,hr,whole o ?_,?_⟩
  · intro n y hy
    apply over.mpr
    intro φ
    let p := Sum.map (Set.inclusion (subset_union_left : A ⊆ A ∪ range x))
      (id : Fin n × β → Fin n × β)
    obtain ⟨z,hz,hφ⟩ := h n y hy (φ.relabel p)
    have eq (d : Fin n × β → M) : Sum.elim Subtype.val d ∘ p =
        Sum.elim Subtype.val d := by funext j; cases j <;> rfl
    simp only [Formula.realize_relabel,eq] at hφ
    exact hφ.trans (over.mp (hs n z y hz hy) φ)
  · intro φ
    let p : α ⊕ (A ⊕ β) → ↥(A ∪ range x) ⊕ (Fin 1 × β) :=
      Sum.elim (fun j => .inl ⟨x j,Or.inr (mem_range_self j)⟩)
        (Sum.elim (fun m => .inl ⟨m.val,Or.inl m.property⟩) (fun j => .inr (0,j)))
    obtain ⟨z,_,hφ⟩ := h 1 _ (one o) (φ.relabel p)
    have eq (d : Fin 1 × β → M) : Sum.elim Subtype.val d ∘ p =
        pack A x (fun j => d (0,j)) := by funext j; rcases j with _|(_|_) <;> rfl
    simp only [Formula.realize_relabel,eq] at hφ
    exact hφ.trans (g (z 0) φ)

lemma imageIndisc {s : I → β → M} (hs : IsIndiscernibleOver L A s)
    (e : M ≃[L] M) (sub : ∀ m ∈ B, e.symm m ∈ A) :
    IsIndiscernibleOver L B (fun i => ⇑e ∘ s i) := by
  intro n x y hx hy
  apply over.mpr
  intro φ
  let p := Sum.map (fun m : B => (⟨e.symm m.val,sub _ m.property⟩ : A))
    (id : Fin n × β → Fin n × β)
  have eq (d : Fin n × β → M) : Sum.elim Subtype.val (⇑e ∘ d) =
      ⇑e ∘ (Sum.elim Subtype.val d ∘ p) := by
    funext j
    cases j with
    | inl m => exact (e.apply_symm_apply m.val).symm
    | inr => rfl
  change φ.Realize (Sum.elim Subtype.val (⇑e ∘ subtuple s x)) ↔
    φ.Realize (Sum.elim Subtype.val (⇑e ∘ subtuple s y))
  rw [eq,eq,StrongHomClass.realize_formula,StrongHomClass.realize_formula]
  simpa only [Formula.realize_relabel] using over.mp (hs n x y hx hy) (φ.relabel p)

lemma replaceSeq [Infinite I] (hm : IsAmbient T M κ) (ha : #A < κ)
    (hx : Below κ α) (hb : Below κ β)
    (nd : ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a))
    (hi : #I < κ) (s : I → β → M) (o : I) (ho : ∀ j, o ≤ j) (h0 : s o = b)
    (hs : IsIndiscernibleOver L A s) :
    ∃ r : I → β → M, r o = b ∧
      (namedTheory L (A ∪ range b)).typeOf (Function.uncurry r) =
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry s) ∧
      IsIndiscernibleOver L (A ∪ range a) r := by
  obtain ⟨x,g⟩ := common hm ha hx hb nd hi s o ho h0 hs
  obtain ⟨r,hr,he,h⟩ := sampleOver hm ha hx hb hi s o hs x g
  obtain ⟨e,ee⟩ := h.move hm (sumSmall hm hx (smallSum hm ha hb))
  have fix : ∀ m ∈ A, e m = m := fun m hm => ee (.inr (.inl ⟨m,hm⟩))
  let d := fun i => ⇑e ∘ r i
  have hd : d o = b := funext fun j => ee (.inr (.inr j))
  refine ⟨d,hd,?_,imageIndisc hr e ?_⟩
  · have eq : (namedTheory L A).typeOf (Function.uncurry d) =
        (namedTheory L A).typeOf (Function.uncurry s) :=
      (byAuto e fix (x := Function.uncurry r) (y := Function.uncurry d) rfl).symm.trans he
    obtain ⟨f,hf,hfs⟩ := move hm ha (prodSmall hm hi hb) eq
    apply byAuto f _ hfs
    rintro m (hm|⟨j,rfl⟩)
    · exact hf m hm
    · have hh : f (d o j) = s o j := congrFun hfs (o,j)
      rwa [hd,h0] at hh
  · rintro m (hm|⟨j,rfl⟩)
    · rw [← fix m hm,e.symm_apply_apply]
      exact Or.inl hm
    · exact Or.inr ⟨j,by rw [← show e (x j) = a j from ee (.inl j),e.symm_apply_apply]⟩

lemma mapInstance {n : ℕ} {p q : Fin n → M} {x y : α → M}
    (e : M ≃[L] M) (hx : ∀ j, e (x j) = y j) (hp : ∀ j, e (p j) = q j)
    (φ : L.Formula (α ⊕ Fin n)) (h : φ.Realize (Sum.elim x p)) :
    φ.Realize (Sum.elim y q) := by
  have eq : Sum.elim y q = ⇑e ∘ Sum.elim x p := by
    funext j
    cases j with
    | inl j => exact (hx j).symm
    | inr j => exact (hp j).symm
  rwa [eq,StrongHomClass.realize_formula]

lemma projectEq {n : ℕ} (p : Fin n → A ⊕ β) {x y : β → M}
    (e : M ≃[L] M) (fix : ∀ m ∈ A, e m = m) (h : ∀ j, e (x j) = y j) :
    ∀ j, e ((Sum.elim Subtype.val x ∘ p) j) = (Sum.elim Subtype.val y ∘ p) j := by
  intro j
  simp only [Function.comp_apply]
  cases p j with
  | inl m => exact fix _ m.property
  | inr j => exact h j

lemma obstruction (hm : IsAmbient T M κ) (ha : #A < κ)
    (hx : Below κ α) (hb : Below κ β)
    (div : TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a)) :
    ∃ s : ULift.{w} ℕ → β → M, s ⟨0⟩ = b ∧ IsIndiscernibleOver L A s ∧
      ∀ r : ULift.{w} ℕ → β → M, r ⟨0⟩ = b →
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry r) =
          (namedTheory L (A ∪ range b)).typeOf (Function.uncurry s) →
        ¬ IsIndiscernibleOver L (A ∪ range a) r := by
  obtain ⟨n,φ,q,hq,J,ord,inf,_,t,o,_,ht,it,k,_,bad⟩ := div
  choose p hp using fun j => param A b (q j)
  have eq : Sum.elim (Subtype.val : A → M) b ∘ p = Subtype.val ∘ q := funext hp
  have real := (mem φ q).mp hq
  rw [← eq] at real
  obtain ⟨d,hd,idis,inc⟩ := fullWitness hm A ha hb b φ p t o (ht.trans eq.symm) it k bad
  let s := fun i : ULift.{w} ℕ => d i.down
  refine ⟨s,hd,?_,?_⟩
  · intro n x y h1 h2
    exact idis n (ULift.down ∘ x) (ULift.down ∘ y) (fun _ _ h => h1 h) (fun _ _ h => h2 h)
  intro r hr he ir
  have small : #(ULift.{w} ℕ) < κ := by simpa using hm.2.2.1
  obtain ⟨e,fix,er⟩ := move hm (enlarge hm ha hb b) (prodSmall hm small hb) he
  apply inc Fin.val Fin.val_injective
  refine ⟨⇑e ∘ a,fun j => ?_⟩
  let i : ULift.{w} ℕ := ⟨j.val⟩
  have h : (namedTheory L (A ∪ range a)).typeOf b =
      (namedTheory L (A ∪ range a)).typeOf (r i) := hr ▸ single ir ⟨0⟩ i
  obtain ⟨f,hf,fb⟩ := move hm (enlarge hm ha hx a) hb h
  have real' : φ.Realize (Sum.elim a (Sum.elim Subtype.val (r i) ∘ p)) :=
    mapInstance f (fun m => hf _ (Or.inr (mem_range_self m)))
      (projectEq p f (fun m hm => hf m (Or.inl hm)) (congrFun fb)) φ real
  exact mapInstance e (fun _ => rfl)
    (projectEq p e (fun m hm => fix m (Or.inl hm)) (fun l => congrFun er (i,l))) φ real'

end Relative
open Relative

theorem relativeIndisc {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{w}} (hm : IsAmbient T M κ) (A : Set M) (ha : #A < κ)
    {α : Type t} {β : Type z} (hx : lift.{w} (#α) < lift.{t} κ)
    (hb : lift.{w} (#β) < lift.{z} κ) (a : α → M) (b : β → M) :
    (¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf a)) ↔
    ∀ {I : Type w} [LinearOrder I] [Infinite I], #I < κ →
      ∀ (s : I → β → M) (i₀ : I), (∀ i, i₀ ≤ i) → s i₀ = b →
      IsIndiscernibleOver L A s →
      ∃ r : I → β → M, r i₀ = b ∧
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry r) =
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry s) ∧
        IsIndiscernibleOver L (A ∪ range a) r := by
  constructor
  · intro nd J ord inf
    exact replaceSeq hm ha hx hb nd
  · intro h div
    obtain ⟨s,h0,hs,bad⟩ := obstruction hm ha hx hb div
    obtain ⟨r,hr,he,ir⟩ := h (by simpa using hm.2.2.1) s ⟨0⟩
      (fun j => Nat.zero_le j.down) h0 hs
    exact bad r hr he ir

theorem concatNondividing {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{w}} (hm : IsAmbient T M κ)
    (A B : Set M) (sub : A ⊆ B) (hB : #B < κ) {α : Type t} {β : Type z}
    (hx : lift.{w} (#α) < lift.{t} κ) (hy : lift.{w} (#β) < lift.{z} κ)
    (a : α → M) (d : β → M)
    (ha : ¬ TypeDividesOver L κ A ((namedTheory L B).typeOf a))
    (hd : ¬ TypeDividesOver L κ (A ∪ range a) ((namedTheory L (B ∪ range a)).typeOf d)) :
    ¬ TypeDividesOver L κ A ((namedTheory L B).typeOf (Sum.elim a d)) := by
  let b : B → M := Subtype.val
  have hb : Below κ B := by simpa [Below] using hB
  have hA := (mk_le_mk_of_subset sub).trans_lt hB
  have hAa := enlarge hm hA hx a
  have eq : A ∪ range b = B := by simp [b,Set.union_eq_self_of_subset_left sub]
  have eq' : A ∪ range a ∪ range b = B ∪ range a := by
    rw [union_right_comm,eq]
  have e := relativeIndisc hm A hA (sumSmall hm hx hy) hb (Sum.elim a d) b
  rw [eq] at e
  apply e.mpr
  intro I ord inf hi s o ho h0 hs
  have first := relativeIndisc hm A hA hx hb a b
  rw [eq] at first
  obtain ⟨r,hr,er,ir⟩ := first.mp ha hi s o ho h0 hs
  have second := relativeIndisc hm (A ∪ range a) hAa hy hb d b
  rw [eq'] at second
  obtain ⟨q,hq,eqr,iq⟩ := second.mp hd hi r o ho hr ir
  obtain ⟨f,hf,hfr⟩ := move hm (enlarge hm hB hx a) (prodSmall hm hi hb) eqr
  refine ⟨q,hq,(byAuto f (fun m h => hf m (Or.inl h)) hfr).trans er,?_⟩
  have sets : A ∪ range (Sum.elim a d) = A ∪ range a ∪ range d := by
    rw [union_assoc]
    congr 1
    ext m
    constructor
    · rintro ⟨j,rfl⟩
      cases j with
      | inl j => exact Or.inl (mem_range_self j)
      | inr j => exact Or.inr (mem_range_self j)
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact ⟨.inl j,rfl⟩
      · exact ⟨.inr j,rfl⟩
  rwa [sets]

theorem dividesOver_union {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] {κ : Cardinal.{w}} (hm : IsAmbient T M κ)
    (A : Set M) (ha : #A < κ) {α : Type t} {β : Type z}
    (hc : lift.{w} (#β) < lift.{z} κ) (c : β → M) {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) (div : DividesOver L κ A φ b)
    (nd : ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ range b)).typeOf c)) :
    DividesOver L κ (A ∪ range c) φ b := by
  obtain ⟨I,ord,inf,hi,s,o,ho,h0,hs,k,hk,bad⟩ := div
  have hb : Below κ (Fin n) := by
    simpa [Below] using (natCast_lt_aleph0 (n := n)).trans hm.2.2.1
  obtain ⟨r,hr,he,ir⟩ := (relativeIndisc hm A ha hc hb c b).mp nd hi s o ho h0 hs
  obtain ⟨e,_,er⟩ := move hm (enlarge hm ha hb b) (prodSmall hm hi hb) he
  refine ⟨I,ord,inf,hi,r,o,ho,hr,ir,k,hk,?_⟩
  rintro j hj ⟨a,h⟩
  exact bad j hj ⟨⇑e ∘ a,fun l =>
    mapInstance e (fun _ => rfl) (fun m => congrFun er (j l,m)) φ (h l)⟩

end JointFoundations.FND03
