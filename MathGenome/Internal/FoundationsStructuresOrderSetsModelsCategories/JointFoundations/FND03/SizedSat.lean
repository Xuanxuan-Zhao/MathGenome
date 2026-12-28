import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DirectLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SizedSat
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t r
namespace JointFoundations.FND03
namespace Sized

structure Bounds (L : Language.{u,v}) (κ μ : Cardinal.{z}) : Prop where
  reg : κ.IsRegular
  le : κ ≤ μ
  pow : μ ^< κ = μ
  lang : lift.{z} (2 ^ max L.card ℵ₀) ≤ lift.{max u v} μ

variable {L : Language.{u,v}} {κ μ : Cardinal.{z}} {X : Type z}

theorem Bounds.inf (h : Bounds L κ μ) : ℵ₀ ≤ μ := h.reg.aleph0_le.trans h.le

theorem smallSets (h : Bounds L κ μ) (hx : #X = μ) :
    #{A : Set X // #A < κ} ≤ μ := by
  let D := Σ i : κ.ord.ToType, i.toOrd.val.ToType → X
  let f : D → {A : Set X // #A < κ} := fun d =>
    ⟨Set.range d.2, mk_range_le.trans_lt (by
      rw [mk_toType, ← lt_ord]; exact d.1.toOrd.property)⟩
  have hf : Function.Surjective f := by
    rintro ⟨A,ha⟩
    let i : κ.ord.ToType := Ordinal.ToType.mk ⟨(#A).ord, ord_lt_ord.mpr ha⟩
    have hi : #i.toOrd.val.ToType = #A := by
      simp [i, Ordinal.ToType.toOrd]
    obtain ⟨e⟩ := Cardinal.eq.mp hi
    refine ⟨⟨i, Subtype.val ∘ e⟩, Subtype.ext ?_⟩
    change Set.range (Subtype.val ∘ e) = A
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  apply (mk_le_of_surjective hf).trans
  unfold D
  rw [mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  refine mul_le_of_le h.inf (by rw [mk_ord_toType]; exact h.le) (ciSup_le' fun i => ?_)
  rw [mk_arrow, lift_id, lift_id, hx, mk_toType]
  exact (le_powerlt μ (lt_ord.mp i.toOrd.property)).trans h.pow.le

theorem typeCount [L.Structure X] (A : Set X) :
    #(TypesOver L A 1) ≤ 2 ^ max (lift.{z} (max L.card ℵ₀)) (lift.{max u v} #A) := by
  let f : TypesOver L A 1 → Set (L[[A]].Formula (Fin 1)) :=
    fun p => Formula.equivSentence ⁻¹' p.toTheory
  have hf : Function.Injective f := by
    intro p q he
    apply SetLike.ext
    intro σ
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    exact Set.ext_iff.mp he φ
  apply (mk_le_of_injective hf).trans
  rw [mk_set, lift_max, lift_aleph0]
  apply power_le_power_left (by simp)
  apply (mk_le_of_injective (f := fun φ : L[[A]].Formula (Fin 1) =>
    (⟨0,φ⟩ : Σ n, L[[A]].BoundedFormula (Fin 1) n)) (by intro a b hab; exact eq_of_heq (Sigma.mk.inj hab).2)).trans
  apply BoundedFormula.card_le.trans
  have hi : ℵ₀ ≤ max (max (lift.{z} L.card) ℵ₀) (lift.{max u v} #A) :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine max_le hi (add_le_of_le hi ?_ ?_)
  · rw [mk_fin, lift_natCast]
    exact natCast_lt_aleph0.le.trans hi
  · rw [lift_id', withConstants, card_sum, card_constantsOn]
    exact add_le_of_le hi ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

abbrev Req (L : Language.{u,v}) (X : Type z) [L.Structure X] (κ : Cardinal.{z}) :=
  Σ A : {A : Set X // #A < κ}, TypesOver L A.val 1

theorem requests [L.Structure X] (h : Bounds L κ μ) (hx : #X = μ) :
    #(Req L X κ) ≤ lift.{max u v} μ := by
  unfold Req
  rw [mk_sigma]
  apply (sum_le_lift_mk_mul_iSup _).trans
  refine mul_le_of_le (by simpa using h.inf) ?_ (ciSup_le' fun A => ?_)
  · simpa only [lift_umax, lift_le] using (lift_le.{max u v}.mpr (smallSets h hx))
  apply (typeCount A.val).trans
  rcases max_choice (lift.{z} (max L.card ℵ₀)) (lift.{max u v} #A.val) with e | e
  · rw [e, ← lift_two_power]; exact h.lang
  · rw [e, ← lift_two_power, lift_le]
    exact (power_le_power_right (natCast_lt_aleph0.le.trans h.inf : (2 : Cardinal) ≤ μ)).trans
      ((le_powerlt μ A.property).trans h.pow.le)

variable {Y : Type z}

/-- For parameters drawn from the source, every one-type witnessed in a further
extension is already witnessed in the target. Indexing parameters by a tuple
allows precomposition with any earlier elementary embedding. -/
def Full [L.Structure X] [L.Structure Y] (κ : Cardinal.{z}) (e : X ↪ₑ[L] Y) : Prop :=
  ∀ {P : Type (max u v z)} [L.Structure P] [Nonempty P] (g : Y ↪ₑ[L] P)
    {α : Type z} (a : α → X), #α < κ → ∀ b : Fin 1 → P,
    ∃ c : Fin 1 → Y, ∀ φ : L.Formula (α ⊕ Fin 1),
      φ.Realize (Sum.elim (g ∘ e ∘ a) b) → φ.Realize (Sum.elim (e ∘ a) c)

theorem mapSum {M : Type w} {N : Type t} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {α : Type r} (a : α → M) (b : Fin 1 → M)
    (φ : L.Formula (α ⊕ Fin 1)) :
    φ.Realize (Sum.elim (e ∘ a) (e ∘ b)) ↔ φ.Realize (Sum.elim a b) := by
  rw [← Sum.comp_elim, e.map_formula]

theorem Bounds.language (h : Bounds L κ μ) : lift.{z} L.card ≤ lift.{max u v} μ :=
  (lift_le.mpr ((le_max_left _ _).trans (cantor _).le)).trans h.lang

/-- Keep the image and the chosen witnesses, then transport the substructure
to the prescribed carrier for the next stage. -/
theorem retain [L.Structure X] (h : Bounds L κ μ) (hx : #X = μ) (hy : #Y = μ)
    {P : Type (max u v z)} [L.Structure P] [Nonempty P] (f : X ↪ₑ[L] P)
    (b : Req L X κ → Fin 1 → P) :
    ∃ (_ : L.Structure Y) (e : X ↪ₑ[L] Y) (g : Y ↪ₑ[L] P),
      (∀ x, g (e x) = f x) ∧ ∀ i, ∃ c : Fin 1 → Y, g ∘ c = b i := by
  let d : Req L X κ × Fin 1 → P := fun i => b i.1 i.2
  have hf := mk_range_eq_of_injective f.injective
  rw [lift_id'.{z,max u v}, lift_umax.{z,max u v}, hx] at hf
  have hd : #(Set.range d) ≤ lift.{max u v} μ := by
    apply mk_range_le.trans
    rw [mk_prod, lift_id', mk_fin, lift_natCast]
    exact mul_le_of_le (by simpa using h.inf) (requests h hx)
      (natCast_lt_aleph0.le.trans (by simpa using h.inf))
  obtain ⟨T, ht, htμ⟩ := downwardExact (L := L) (Set.range f ∪ Set.range d) μ h.inf h.language
    (by
      rw [lift_id'.{z,max u v}, lift_umax.{z,max u v}]
      exact (mk_union_le _ _).trans (add_le_of_le (by simpa using h.inf) hf.le hd))
    (by
      rw [lift_id'.{z,max u v}, lift_umax.{z,max u v}, ← hf]
      exact mk_subtype_le _)
  rw [← hy] at htμ
  obtain ⟨q⟩ := lift_mk_eq'.mp htμ
  let := q.inducedStructure (L := L)
  let iso := q.inducedStructureEquiv (L := L)
  let e₀ : X ↪ₑ[L] T := {
    toFun := fun x => ⟨f x, ht (.inl ⟨x,rfl⟩)⟩
    map_formula' := by
      intro n φ a
      rw [← T.subtype.map_formula]
      exact f.map_formula φ a }
  refine ⟨inferInstance, iso.toElementaryEmbedding.comp e₀,
    T.subtype.comp iso.symm.toElementaryEmbedding, ?_, ?_⟩
  · intro x
    change T.subtype (iso.symm (iso (e₀ x))) = _
    rw [iso.symm_apply_apply]; rfl
  · intro i
    let a : Fin 1 → T := fun j => ⟨b i j, ht (.inr ⟨(i,j),rfl⟩)⟩
    refine ⟨iso ∘ a, funext fun j => ?_⟩
    change T.subtype (iso.symm (iso (a j))) = _
    rw [iso.symm_apply_apply]; rfl

theorem partialOfType [L.Structure X] [Nonempty X] {A : Set X} (p : TypesOver L A 1) :
    IsPartialTypeOver L A (Formula.equivSentence ⁻¹' p.toTheory) :=
  p.isMaximal.1.mono (Set.union_subset p.subset (Set.image_preimage_subset _ _))

theorem step [L.Structure X] [Nonempty X] (h : Bounds L κ μ) (hx : #X = μ)
    (hy : #Y = μ) : ∃ (_ : L.Structure Y) (e : X ↪ₑ[L] Y), Full κ e := by
  let s := fun i : Req L X κ => Formula.equivSentence ⁻¹' i.2.toTheory
  obtain ⟨P,S,ne,f,b,hb⟩ := realizeFamily L (fun i : Req L X κ => i.1.val)
    (fun _ => Fin 1) s (fun i => partialOfType i.2)
  obtain ⟨T,e,g,he,hc⟩ := retain h hx hy f b
  refine ⟨T,e,?_⟩
  intro Q _ _ j α a ha y
  let A := Set.range a
  obtain ⟨p,hp⟩ := extensionTupleType (j.comp e) A y
  let i : Req L X κ := ⟨⟨A,mk_range_le.trans_lt ha⟩,p⟩
  obtain ⟨c,ec⟩ := hc i
  refine ⟨c,?_⟩
  intro φ hφ
  let l : α ⊕ Fin 1 → A ⊕ Fin 1 := Sum.map (Set.rangeFactorization a) id
  let ψ : L[[A]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (φ.relabel l)
  have eqψ : BoundedFormula.constantsVarsEquiv ψ = φ.relabel l :=
    BoundedFormula.constantsVarsEquiv.apply_symm_apply _
  have hm : ψ ∈ s i := by
    let := constantsOn.structure (fun x : A => j (e x.val))
    apply (hp ψ).mpr
    apply BoundedFormula.realize_constantsVarsEquiv.mp
    rw [eqψ]
    apply Formula.realize_relabel.mpr
    have eqv : Sum.elim (fun x : A => (L.con x : Q)) y ∘ l = Sum.elim (j ∘ e ∘ a) y :=
      funext fun x => by cases x <;> rfl
    exact (congrArg φ.Realize eqv).mpr hφ
  let := constantsOn.structure (fun x : A => f x.val)
  have hh := BoundedFormula.realize_constantsVarsEquiv.mpr (hb i ψ hm)
  rw [eqψ] at hh
  rw [← mapSum g, ec]
  have eqv : Sum.elim (fun x : A => (L.con x : P)) (b i) ∘ l =
      Sum.elim (g ∘ e ∘ a) (b i) := by
    funext x
    cases x with
    | inl x => exact (he (a x)).symm
    | inr x => rfl
  rw [← eqv]
  exact Formula.realize_relabel.mp hh


variable {I J : Type z}

/-- All stages use copies of X. The incoming maps are stored as functions,
with elementarity and coherence on the relevant indices imposed by Chain. -/
structure Stage (L : Language.{u,v}) (I X : Type z) where
  str : L.Structure X
  inc : I → X → X

def Stage.Dom (_ : Stage L I X) := X
instance (s : Stage L I X) : L.Structure s.Dom := s.str
instance [Nonempty X] (s : Stage L I X) : Nonempty s.Dom := ‹Nonempty X›

structure Chain [LinearOrder J] (κ : Cardinal.{z}) (l : J → I) (D : J → Stage L I X) : Prop where
  self : ∀ i x, (D i).inc (l i) x = x
  comp : ∀ i j k, i ≤ j → j ≤ k → ∀ x,
    (D k).inc (l j) ((D j).inc (l i) x) = (D k).inc (l i) x
  emb : ∀ i j, i < j → ∃ e : (D i).Dom ↪ₑ[L] (D j).Dom,
    (∀ x, e x = (D j).inc (l i) x) ∧ Full κ e

theorem cone [LinearOrder J] [Nonempty J] [Nonempty X] (h : Bounds L κ μ)
    (hx : #X = μ) (hj : #J ≤ μ) {l : J → I} {D : J → Stage L I X}
    (c : Chain κ l D) :
    ∃ (Z : Type z) (_ : L.Structure Z) (_ : Nonempty Z) (e : ∀ j, (D j).Dom ↪ₑ[L] Z),
      #Z = μ ∧ (∀ i j, i ≤ j → ∀ x, e j ((D j).inc (l i) x) = e i x) ∧
      ∀ y : Z, ∃ i x, e i x = y := by
  let G := fun j => (D j).Dom
  have ex : ∀ i j, i ≤ j → ∃ e : G i ↪ₑ[L] G j, ∀ x, e x = (D j).inc (l i) x := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact ⟨ElementaryEmbedding.refl L _, fun x => (c.self i x).symm⟩
    obtain ⟨e,he,_⟩ := c.emb i j hlt
    exact ⟨e,he⟩
  choose f hf using ex
  let g := fun i j h => (f i j h).toEmbedding
  have ds : DirectedSystem G (fun i j h => (f i j h).toEmbedding) := by
    constructor
    · intro i x
      exact (hf i i le_rfl x).trans (c.self i x)
    · intro k j i hij hjk x
      change f j k hjk (f i j hij x) = f i k (hij.trans hjk) x
      rw [hf, hf, hf]
      exact c.comp i j k hij hjk x
  obtain ⟨ne,he⟩ := directLimitElementary G f
  choose e he using he
  let Z := Language.DirectLimit G g
  have cov : ∀ y : Z, ∃ i x, e i x = y := by
    intro y
    obtain ⟨i,x,hy⟩ := Language.DirectLimit.exists_of y
    exact ⟨i,x,(he i x).trans hy⟩
  refine ⟨Z,inferInstance,ne,e,?_,?_,cov⟩
  · obtain ⟨j⟩ := ‹Nonempty J›
    apply le_antisymm
    · have sur : Function.Surjective (fun p : J × X => e p.1 p.2) := by
        intro y
        obtain ⟨i,x,rfl⟩ := cov y
        exact ⟨(i,x),rfl⟩
      apply (mk_le_of_surjective sur).trans
      rw [mk_prod, lift_id, lift_id]
      exact mul_le_of_le h.inf hj hx.le
    · exact hx.ge.trans (mk_le_of_injective (e j).injective)
  · intro i j hij x
    rw [← hf i j hij x]
    exact (he j _).trans ((Language.DirectLimit.of_f (f := g) (hij := hij) (x := x)).trans
      (he i x).symm)

variable [LinearOrder I] [L.Structure X]

structure Good (κ : Cardinal.{z}) (i : I) (D : Set.Iio i → Stage L I X)
    (s : Stage L I X) : Prop where
  self : ∀ x, s.inc i x = x
  base : IsEmpty (Set.Iio i) → Nonempty (X ↪ₑ[L] s.Dom)
  comp : ∀ j k : Set.Iio i, j ≤ k → ∀ x,
    s.inc k.val ((D k).inc j.val x) = s.inc j.val x
  emb : ∀ j : Set.Iio i, ∃ e : (D j).Dom ↪ₑ[L] s.Dom,
    (∀ x, e x = s.inc j.val x) ∧ Full κ e

def Copy (X : Type z) := X

/-- At a noninitial index take the direct limit of all predecessors and then
realize its small types. This works at both successors and limits. -/
theorem extendChain [Nonempty X] (h : Bounds L κ μ) (hx : #X = μ) (hi : #I ≤ μ)
    (i : I) (D : Set.Iio i → Stage L I X) (c : Chain κ Subtype.val D) :
    ∃ s, Good κ i D s := by
  classical
  cases isEmpty_or_nonempty (Set.Iio i) with
  | inl he =>
    exact ⟨⟨inferInstance, fun _ => id⟩, fun _ => rfl, fun _ =>
      ⟨ElementaryEmbedding.refl L X⟩, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  | inr hn =>
    obtain ⟨Z,S,ne,e,hz,he,_⟩ := cone h hx ((mk_subtype_le _).trans hi) c
    obtain ⟨T,f,hf⟩ := step (Y := Copy X) h hz hx
    let s : Stage L I X := ⟨T,fun j => if hj : j < i then
      fun x => f (e ⟨j,hj⟩ x) else id⟩
    have eqs (j : Set.Iio i) (x : X) : s.inc j.val x = f (e j x) := by
      simp [s, show j.val < i from j.property]
      rfl
    refine ⟨s, ?_, fun he => (he.false (Classical.choice hn)).elim, ?_, ?_⟩
    · simp [s]
    · intro j k hj x
      rw [eqs, eqs, he j k hj x]
    · intro j
      refine ⟨f.comp (e j), fun x => (eqs j x).symm, ?_⟩
      intro P _ _ g α a ha b
      exact hf g (e j ∘ a) ha b

theorem chainOfGood [LinearOrder J] {l : J → I} (hl : StrictMono l)
    (D : I → Stage L I X)
    (h : ∀ j, Good κ (l j) (fun k => D k.val) (D (l j))) :
    Chain κ l (D ∘ l) := by
  refine ⟨fun i => (h i).self, ?_, ?_⟩
  · intro i j k hij hjk x
    rcases hjk.eq_or_lt with rfl | hjk
    · exact (h j).self _
    exact (h k).comp ⟨l i,hl (hij.trans_lt hjk)⟩ ⟨l j,hl hjk⟩ (hl.monotone hij) x
  · intro i j hij
    exact (h j).emb ⟨l i,hl hij⟩

/-- Choose each stage from its predecessors by well-founded recursion.
Induction shows that the fallback for incoherent input is never needed. -/
theorem build [WellFoundedLT I] [Nonempty X] (h : Bounds L κ μ) (hx : #X = μ)
    (hi : #I ≤ μ) : ∃ D : I → Stage L I X,
      ∀ i, Good κ i (fun j => D j.val) (D i) := by
  classical
  let F (i : I) (d : ∀ j : I, j < i → Stage L I X) : Stage L I X :=
    if hc : Chain κ Subtype.val (fun j : Set.Iio i => d j.val j.property) then
      (extendChain h hx hi i _ hc).choose
    else ⟨inferInstance, fun _ => id⟩
  let D := wellFounded_lt.fix (C := fun _ : I => Stage L I X) F
  refine ⟨D, ?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hc : Chain κ Subtype.val (fun j : Set.Iio i => D j.val) :=
      chainOfGood (l := fun j : Set.Iio i => j.val) (fun _ _ h => h) D (fun j => ih j.val j.property)
    have eqD : D i = F i (fun j _ => D j) := WellFounded.fix_eq _ _ _
    rw [eqD]
    unfold F
    rw [dite_eq_left hc]
    exact (extendChain h hx hi i _ hc).choose_spec

theorem upper {α : Type z} (f : α → I) (ha : #α < Order.cof I) :
    ∃ i, ∀ a, f a < i := by
  by_contra! h
  have hc : IsCofinal (Set.range f) := by
    intro i
    obtain ⟨a,ha⟩ := h i
    exact ⟨_,⟨a,rfl⟩,ha⟩
  exact ha.not_ge ((Order.cof_le hc).trans mk_range_le)

theorem realizeAt [L.Structure Y] {Z : Type z} [L.Structure Z] [Nonempty Z]
    (e : X ↪ₑ[L] Y) (he : Full κ e) (g : Y ↪ₑ[L] Z)
    (A : Set Z) (ha : #A < κ) (a : A → X) (eqA : ∀ x, g (e (a x)) = x.val)
    (p : TypesOver L A 1) : ∃ b : Fin 1 → Z, (namedTheory L A).typeOf b = p := by
  obtain ⟨P,S,ne,f,b,hb⟩ := realizeFamily L (fun _ : Unit => A) (fun _ => Fin 1)
    (fun _ => Formula.equivSentence ⁻¹' p.toTheory) (fun _ => partialOfType p)
  obtain ⟨c,hc⟩ := he (f.comp g) a ha (b ())
  let q := (namedTheory L A).typeOf (g ∘ c)
  have sub (σ) (hσ : σ ∈ p) : σ ∈ q := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    apply Theory.CompleteType.formula_mem_typeOf.mpr
    apply BoundedFormula.realize_constantsVarsEquiv.mp
    have eqv : g ∘ e ∘ a = (Subtype.val : A → Z) := funext eqA
    change Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
      (Sum.elim (Subtype.val : A → Z) (g ∘ c))
    rw [← eqv, mapSum]
    apply hc
    let := constantsOn.structure (fun x : A => f x.val)
    have eqf : f.comp g ∘ e ∘ a = fun x : A => f x.val :=
      funext fun x => congrArg f (eqA x)
    rw [eqf]
    exact BoundedFormula.realize_constantsVarsEquiv.mpr (hb () φ hσ)
  refine ⟨g ∘ c, SetLike.ext fun σ => ⟨?_,sub σ⟩⟩
  intro hσ
  exact (p.mem_or_not_mem σ).resolve_right fun hn => (q.not_mem_iff σ).mp (sub _ hn) hσ

omit [L.Structure X] in
theorem saturated {D : I → Stage L I X} (c : Chain κ id D)
    (hr : κ.IsRegular) (hi : Order.cof I = κ)
    {Z : Type z} [L.Structure Z] [Nonempty Z] (e : ∀ i, (D i).Dom ↪ₑ[L] Z)
    (he : ∀ i j, i ≤ j → ∀ x, e j ((D j).inc i x) = e i x)
    (cov : ∀ y : Z, ∃ i x, e i x = y) : IsSaturated L Z κ := by
  refine ⟨hr.aleph0_le, ?_⟩
  intro A ha p
  rw [lift_id,lift_id] at ha
  choose r x hx using fun a : A => cov a.val
  obtain ⟨i,hi'⟩ := upper r (by rw [hi]; exact ha)
  obtain ⟨j,hj⟩ := upper (fun _ : ULift.{z} (Fin 1) => i) (by rw [hi,mk_uLift,mk_fin,lift_natCast]; exact hr.nat_lt _)
  obtain ⟨f,hf,full⟩ := c.emb i j (hj ⟨0⟩)
  refine realizeAt f full (e j) A ha (fun a => (D i).inc (r a) (x a)) ?_ p
  intro a
  exact (congrArg (e j) (hf _)).trans ((he i j (hj ⟨0⟩).le _).trans
    ((he (r a) i (hi' a).le _).trans (hx a)))

theorem finish [Nonempty X] (h : Bounds L κ μ) (hx : #X = μ) :
    ∃ (Z : Type z) (_ : L.Structure Z) (_ : Nonempty Z),
      Nonempty (X ↪ₑ[L] Z) ∧ #Z = μ ∧ IsSaturated L Z κ := by
  let J := κ.ord.ToType
  have hj : #J = κ := mk_ord_toType _
  have ne : Nonempty J := by
    by_contra! he
    exact h.reg.pos.ne' (hj.symm.trans (mk_eq_zero_iff.mpr he))
  obtain ⟨D,hD⟩ := build h hx (hj.le.trans h.le)
  have c : Chain κ id D := chainOfGood strictMono_id D hD
  obtain ⟨Z,S,n,e,hz,he,cov⟩ := cone h hx (hj.le.trans h.le) c
  have cof : Order.cof J = κ := (Ordinal.cof_toType _).trans h.reg.cof_ord
  let i := wellFounded_lt.min (Set.univ : Set J) Set.univ_nonempty
  have empty : IsEmpty (Set.Iio i) :=
    ⟨fun j => wellFounded_lt.not_lt_min Set.univ (Set.mem_univ j.val) j.property⟩
  obtain ⟨f⟩ := (hD i).base empty
  exact ⟨Z,S,n,⟨(e i).comp f⟩,hz,saturated c h.reg cof e he cov⟩

end Sized

theorem sizedSat {L : Language.{u,v}} {M : Type w} [L.Structure M] [Infinite M]
    (κ μ : Cardinal.{z}) (hr : κ.IsRegular) (hle : κ ≤ μ)
    (hm : lift.{z} #M ≤ lift.{w} μ) (hp : μ ^< κ = μ)
    (hl : lift.{z} (2 ^ max L.card ℵ₀) ≤ lift.{max u v} μ) :
    ∃ (N : Type z) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ #N = μ ∧ IsSaturated L N κ := by
  have h : Sized.Bounds L κ μ := ⟨hr,hle,hp,hl⟩
  obtain ⟨X,⟨f⟩,hx⟩ := upwardExact μ h.language hm
  have : Nonempty X := Nonempty.map f inferInstance
  obtain ⟨N,S,n,⟨e⟩,hn,sat⟩ := Sized.finish h hx
  exact ⟨N,S,n,⟨e.comp f⟩,hn,sat⟩

end JointFoundations.FND03

