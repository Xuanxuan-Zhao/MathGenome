import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeConstruction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth
import Batteries.Tactic.OpenPrivate
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z t
namespace JointFoundations.FND03
open private basic_realized from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeConstruction
open BF
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {A B : Set M} {n : ℕ}

/-- A least A-definable superset of D exists. -/
private def Hull (L : Language.{u,v}) [L.Structure M] (A : Set M)
    (D : Set (Fin n → M)) : Prop :=
  ∃ E, A.Definable L E ∧ D ⊆ E ∧ ∀ F, A.Definable L F → D ⊆ F → E ⊆ F

private lemma isoHull (b : Fin n → M) :
    IsIsolatedType (tupleTypeOver L A b) ↔ Hull L A {b} := by
  let T := namedTheory L A
  constructor
  · rintro ⟨φ,hφ⟩
    change typeBasic T φ = {T.typeOf b} at hφ
    refine ⟨Set.ofPred φ.Realize,⟨φ,rfl⟩,singleton_subset_iff.mpr
      ((typeOf_mem_typeBasic T b φ).mp (by rw [hφ]; exact rfl)),?_⟩
    rintro _ ⟨ψ,rfl⟩ hψ c hc
    have he := (typeOf_mem_typeBasic T c φ).mpr hc
    rw [hφ, mem_singleton_iff] at he
    apply (typeOf_mem_typeBasic T c ψ).mp
    rw [he]
    exact (typeOf_mem_typeBasic T b ψ).mpr (hψ rfl)
  · rintro ⟨_,⟨φ,rfl⟩,hb,hmin⟩
    refine ⟨φ, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr
      ((typeOf_mem_typeBasic T b φ).mpr (hb rfl)))⟩
    intro p hp
    change p = T.typeOf b
    by_contra hn
    obtain ⟨ψ,hb',hp',hd⟩ := typeBasic_separates _ _ (Ne.symm hn)
    have he : p ∈ typeBasic T (φ ⊓ ψ.not) := by
      rw [(typeBasic_boolean T _ _).1]
      exact ⟨hp,hp'⟩
    obtain ⟨c,hc⟩ := basic_realized (L := L) (B := A) (φ := φ ⊓ ψ.not) ⟨p,he⟩
    rw [Formula.realize_inf, Formula.realize_not] at hc
    exact hc.2 (hmin _ ⟨ψ,rfl⟩ (singleton_subset_iff.mpr
      ((typeOf_mem_typeBasic T b ψ).mp hb')) hc.1)

private def Reduces (L : Language.{u,v}) [L.Structure M] (A B : Set M) : Prop :=
  ∀ {n : ℕ} {D : Set (Fin n → M)}, B.Definable L D → Hull L A D

omit [Nonempty M] in
-- Replace x by a variable and project along its isolating set. Minimality follows
-- because inclusion of the fiber in any B-definable F is itself B-definable.
private lemma stepHull {x : M}
    (hx : Hull L B {fun _ : Fin 1 => x}) : Reduces L B (insert x B) := by
  classical
  intro n D hD
  obtain ⟨E,hE,hxE,hmin⟩ := hx
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hD
  let k : (↥(insert x B) ⊕ Fin n) → (B ⊕ (Fin n ⊕ Fin 1)) :=
    Sum.elim (fun y => if h : y.val ∈ B then .inl ⟨y,h⟩ else .inr (.inr 0))
      (fun j => .inr (.inl j))
  let R := {v : Fin n ⊕ Fin 1 → M | (φ.relabel k).Realize (Sum.elim Subtype.val v)}
  have hr : B.Definable L R := definable_iff_exists_formula_sum.mpr ⟨_,rfl⟩
  let c := fun _ : Fin 1 => x
  have eq (v : Fin n → M) : Sum.elim v c ∈ R ↔ φ.Realize (Sum.elim Subtype.val v) := by
    simp only [R,mem_ofPred_eq,Formula.realize_relabel]
    suffices Sum.elim (Subtype.val : B → M) (Sum.elim v c) ∘ k =
        Sum.elim (Subtype.val : ↥(insert x B) → M) v by rw [this]
    funext j
    rcases j with y|j
    · by_cases h : y.val ∈ B
      · simp [k,h]
      · simp [k,h,c]; exact ((mem_insert_iff.mp y.property).resolve_right h).symm
    · rfl
  refine ⟨_,(hr.inter (hE.preimage_comp Sum.inr)).exists_of_finite,
    fun v hv => ⟨c,(eq v).mpr hv,hxE rfl⟩,?_⟩
  rintro F hF hsub v ⟨u,hu,he⟩
  let G := {w : Fin 1 → M | ∀ t : Fin n → M, Sum.elim t w ∈ R → t ∈ F}
  have hg : B.Definable L G := by
    have hh := ((hr.preimage_comp Sum.swap).himp
      (hF.preimage_comp (Sum.inr : Fin n → Fin 1 ⊕ Fin n))).forall_of_finite
    have es (w : Fin 1 → M) (t : Fin n → M) :
        Sum.elim w t ∘ Sum.swap = Sum.elim t w := by funext i; cases i <;> rfl
    simp only [Set.mem_himp_iff,mem_preimage,es] at hh
    exact hh
  exact hmin G hg (singleton_subset_iff.mpr (fun t ht => hsub ((eq t).mp ht))) he v hu


variable {I : Type t} [LinearOrder I]

omit [Nonempty M] in
private lemma reduceLimit (a : I → M) (D : Set I)
    (h : ∀ i ∈ D, Reduces L A (insert (a i) (A ∪ a '' Iio i))) :
    Reduces L A (A ∪ a '' D) := by
  intro n X hX
  rcases D.eq_empty_or_nonempty with e|e
  · simp only [e,image_empty,union_empty] at hX
    exact ⟨X,hX,Subset.rfl,fun _ _ hf => hf⟩
  obtain ⟨s,hs,hd⟩ := definable_iff_finitely_definable.mp hX
  have : Nonempty D := e.to_subtype
  have ex : ∀ y : s, ∃ k : D, y.val ∈ A ∨ y.val = a k := by
    intro y
    rcases hs y.property with hy|⟨k,hk,hy⟩
    · exact ⟨Classical.arbitrary _,.inl hy⟩
    · exact ⟨⟨k,hk⟩,.inr hy.symm⟩
  choose k hk using ex
  obtain ⟨m,hm⟩ := (directed_id : Directed (· ≤ ·) (id : D → D)).finite_le k
  apply h m m.property (hd.mono ?_)
  intro y hy
  let z : s := ⟨y,hy⟩
  rcases hk z with ha|ha
  · exact mem_insert_of_mem _ (.inl ha)
  change z.val ∈ _
  rw [ha]
  rcases (show (k z).val ≤ m.val from hm z).eq_or_lt with he|he
  · rw [he]; exact mem_insert _ _
  exact mem_insert_of_mem _ (.inr ⟨_,he,rfl⟩)

private lemma reduceAll (wf : WellFounded ((· < ·) : I → I → Prop)) (a : I → M)
    (hi : ∀ i, IsIsolatedType (tupleTypeOver L (A ∪ a '' Iio i) (fun _ : Fin 1 => a i))) :
    Reduces L A (A ∪ range a) := by
  rw [← image_univ]
  apply reduceLimit
  intro i _
  induction i using wf.induction with
  | h i ih =>
    have prev : Reduces L A (A ∪ a '' Iio i) := reduceLimit (L := L) (A := A) a (Iio i) (fun j hj => ih j hj trivial)
    intro n X hX
    obtain ⟨E,hE,hs,hm⟩ := stepHull ((isoHull _).mp (hi i)) hX
    obtain ⟨F,hF,ht,hn⟩ := prev hE
    exact ⟨F,hF,hs.trans ht,fun G hg hG => hn G hg (hm G (hg.mono subset_union_left) hG)⟩

omit [Nonempty M] in
private lemma tupleSingle (b : Fin n → M) (hb : ∀ i, b i ∈ A) :
    A.Definable L {b} := by
  have he : ({b} : Set (Fin n → M)) = ⋂ i, {v | v i = b i} := by
    ext v
    simp [funext_iff]
  rw [he]
  exact definable_iInter_of_finite fun i =>
    Set.Definable.preimage_comp (fun _ : Fin 1 => i) (Set.Definable.singleton_of_mem L (hb i))


variable {N : Type z} [L.Structure N] [Nonempty N]

private lemma addIsolated {R : Set (M × N)} (h : Good L R)
    (dom : Prod.fst '' R = B) (x : M)
    (hi : IsIsolatedType (tupleTypeOver L B (fun _ : Fin 1 => x))) :
    ∃ y : N, Good L (insert (x,y) R) := by
  have ex : ∀ b : B, ∃ y, (b.val,y) ∈ R := by
    intro b
    obtain ⟨⟨m,y⟩,hy,e⟩ := (show b.val ∈ Prod.fst '' R by rw [dom]; exact b.property)
    exact ⟨y,by rw [← e]; exact hy⟩
  choose f hf using ex
  let := constantsOn.structure f
  let T := namedTheory L B
  have : N ⊨ namedTheory L B := by
    constructor
    intro σ hσ
    exact (Formula.realize_equivSentence_symm_con N σ).mp
      ((h.all Subtype.val f hf (Formula.equivSentence.symm σ)).mp
        ((Formula.realize_equivSentence_symm_con M σ).mpr hσ))
  let c : Fin 1 → M := fun _ => x
  obtain ⟨φ,hφ⟩ := hi
  change typeBasic T φ = {T.typeOf c} at hφ
  have hc := (typeOf_mem_typeBasic T c φ).mp (by rw [hφ]; exact rfl)
  have hex : M ⊨ φ.exClosure := by
    let := constantsOn.structure c
    exact Formula.realize_exClosure_of_realize_equivSentence
      ((Formula.realize_equivSentence M φ).mpr hc)
  obtain ⟨d,hd⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr
    ((realize_iff_of_model_completeTheory M N φ.exClosure).mpr hex)
  let := constantsOn.structure d
  have eq := (typeOf_mem_typeBasic T d φ).mpr ((Formula.realize_equivSentence N φ).mp hd)
  rw [hφ,mem_singleton_iff] at eq
  refine ⟨d 0,?_⟩
  intro n s t hst ψ
  have liftPair : ∀ j, ∃ k : B ⊕ Fin 1, Sum.elim Subtype.val c k = s j ∧
      Sum.elim f d k = t j := by
    intro j
    rcases mem_insert_iff.mp (hst j) with e|e
    · exact ⟨.inr 0,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
    · let b : B := ⟨s j,by rw [← dom]; exact ⟨_,e,rfl⟩⟩
      exact ⟨.inl b,rfl,(h.eq (hf b) e).mp rfl⟩
  choose k hk hk' using liftPair
  let θ : L[[B]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (ψ.relabel k)
  have ht : θ.Realize c ↔ θ.Realize d := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T),
        ← Theory.CompleteType.formula_mem_typeOf (T := T), eq]
  have he : (ψ.relabel k).Realize (Sum.elim Subtype.val c) ↔
      (ψ.relabel k).Realize (Sum.elim f d) :=
    (variablesToNames (L := L) c default (ψ.relabel k)).symm.trans
      (ht.trans (variablesToNames (L := L) d default (ψ.relabel k)))
  rw [Formula.realize_relabel,Formula.realize_relabel,
    show Sum.elim (Subtype.val : B → M) c ∘ k = s from funext hk,
    show Sum.elim f d ∘ k = t from funext hk'] at he
  exact he


private lemma extendAll (wf : WellFounded ((· < ·) : I → I → Prop)) (a : I → M)
    (hi : ∀ i, IsIsolatedType (tupleTypeOver L (A ∪ a '' Iio i) (fun _ : Fin 1 => a i)))
    (S : L.ElementarySubstructure M) (hA : A ⊆ (S : Set M))
    (hs : (S : Set M) = A ∪ range a) (f : A → N) (hf : IsPartialElementary L A f) :
    ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x := by
  classical
  let R := graph f
  have hr : Good L R := graph_good hf
  have step (i : I) (v : ∀ j, j < i → N) :
      ∃ y : N, let U := R ∪ range (fun j : Iio i => (a j,v j j.property))
               Good L U → Good L (insert (a i,y) U) := by
    let U := R ∪ range (fun j : Iio i => (a j,v j j.property))
    by_cases h : Good L U
    · have hd : Prod.fst '' U = A ∪ a '' Iio i := by
        ext x
        simp [U,R,graph, image_union,Set.mem_image]
      obtain ⟨y,hy⟩ := addIsolated h hd _ (hi i)
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun g => (h g).elim⟩
  choose F hF using step
  let b := wf.fix (C := fun _ => N) F
  let p := fun j => (a j,b j)
  have good (i : I) : Good L (insert (p i) (R ∪ p '' Iio i)) := by
    induction i using wf.induction with
    | h i ih =>
      have g := hr.limit p (Iio i) (fun j hj => ih j hj)
      have h := hF i (fun j _ => b j)
      dsimp only at h
      rw [show range (fun j : Iio i => (a j,b j)) = p '' Iio i from
        (image_eq_range p (Iio i)).symm,
        ← show b i = F i (fun j _ => b j) from wf.fix_eq F i] at h
      exact h g
  have allGood := hr.limit p univ (fun j _ => good j)
  have cover (x : S) : ∃ y, (x.val,y) ∈ R ∪ p '' univ := by
    rcases (show x.val ∈ A ∪ range a by rw [← hs]; exact x.property) with hx|⟨i,he⟩
    · exact ⟨f ⟨x,hx⟩,.inl ⟨⟨x,hx⟩,rfl⟩⟩
    exact ⟨b i,.inr ⟨i,trivial,Prod.ext he rfl⟩⟩
  choose g hg using cover
  refine ⟨⟨g,fun {_} φ t => (allGood (S.subtype ∘ t) (g ∘ t)
    (fun j => hg _) φ).symm.trans (S.subtype.map_formula φ t)⟩,?_⟩
  intro x
  exact (allGood.eq (hg (inclusion hA x))
    (show (x.val,f x) ∈ R ∪ p '' univ from .inl ⟨x,rfl⟩)).mp rfl


omit [Nonempty M] [Nonempty N] in
private lemma pullHull (e : N ↪ₑ[L] M) (g : A → N) (hg : ∀ x, e (g x) = x.val)
    (b : Fin n → N) (h : Hull L A {e ∘ b}) : Hull L (range g) {b} := by
  obtain ⟨E,hE,hb,hm⟩ := h
  refine ⟨(fun v => e ∘ v) ⁻¹' E,?_,singleton_subset_iff.mpr (hb rfl),?_⟩
  · obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hE
    let k : A → range g := rangeFactorization g
    apply definable_iff_exists_formula_sum.mpr
    refine ⟨φ.relabel (Sum.map k id),?_⟩
    ext v
    have he : Sum.elim (Subtype.val : A → M) (e ∘ v) =
        e ∘ (Sum.elim (Subtype.val : range g → N) v ∘ Sum.map k id) := by
      funext j
      cases j with
      | inl x => exact (hg x).symm
      | inr => rfl
    simp only [mem_preimage,mem_ofPred_eq,Formula.realize_relabel,he,e.map_formula]
  intro F hf hs
  obtain ⟨ψ,rfl⟩ := definable_iff_exists_formula_sum.mp hf
  let k : range g → A := fun y => ⟨e y,by
    obtain ⟨x,hx⟩ := y.property
    rw [← hx,hg]; exact x.property⟩
  let G := {v : Fin n → M | (ψ.relabel (Sum.map k id)).Realize (Sum.elim Subtype.val v)}
  have hd : A.Definable L G := definable_iff_exists_formula_sum.mpr ⟨_,rfl⟩
  have he (v : Fin n → N) : e ∘ v ∈ G ↔ ψ.Realize (Sum.elim Subtype.val v) := by
    have eq : Sum.elim (Subtype.val : A → M) (e ∘ v) ∘ Sum.map k id =
        e ∘ Sum.elim (Subtype.val : range g → N) v := by funext j; cases j <;> rfl
    simp only [G,mem_ofPred_eq,Formula.realize_relabel,eq,e.map_formula]
  exact fun v hv => (he v).mp (hm G hd (singleton_subset_iff.mpr ((he b).mpr (hs rfl))) hv)


theorem constructedPrimeAtomic :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) (S : L.ElementarySubstructure M) (I : Type t)
    (r : I → I → Prop) [IsWellOrder I r] (a : I → M)
    (hA : A ⊆ (S : Set M)),
    (S : Set M) = A ∪ range a →
    (∀ i, IsIsolatedType (tupleTypeOver L
      (A ∪ a '' {j | r j i}) (fun _ : Fin 1 => a i))) →
    (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary L A f →
      ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
    (∀ n (b : Fin n → S), IsIsolatedType (tupleTypeOver L A (Subtype.val ∘ b))) := by
  intro L M _ _ A S I r wo a hA hs hi
  let := IsWellOrder.linearOrder r
  have wf : WellFounded ((· < ·) : I → I → Prop) := wo.wf
  constructor
  · intro N _ _ f hf
    exact extendAll wf a hi S hA hs f hf
  intro n b
  apply (isoHull _).mpr
  apply reduceAll wf a hi
  exact tupleSingle _ fun i => by rw [← hs]; exact (b i).property

theorem existsPrimeAtomic :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    L.card ≤ ℵ₀ → IsTotallyTranscendental L M → ∀ A : Set M,
    ∃ (S : L.ElementarySubstructure M) (hA : A ⊆ (S : Set M)), #S ≤ #A + ℵ₀ ∧
    (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary L A f →
      ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
    (∀ n (b : Fin n → S), IsIsolatedType (tupleTypeOver L A (Subtype.val ∘ b))) := by
  intro L M _ _ hL ht A
  obtain ⟨S,I,r,a,hA,hsize,_,wo,hs,hi⟩ := primeConstruction hL ht A
  exact ⟨S,hA,hsize,constructedPrimeAtomic A S I r a hA hs hi⟩

theorem primeOverAtomic :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    L.card ≤ ℵ₀ → IsTotallyTranscendental L M → ∀ (A : Set M)
    (P : Type z) [L.Structure P] [Nonempty P] (g : A → P),
    (∀ (N : Type w) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary L A f →
      ∃ e : P ↪ₑ[L] N, ∀ x : A, e (g x) = f x) →
    ∀ n (b : Fin n → P), IsIsolatedType (tupleTypeOver L (range g) b) := by
  intro L M _ _ hL ht A P _ _ g hp n b
  obtain ⟨S,I,r,a,hA,_,_,wo,hs,hi⟩ := primeConstruction hL ht A
  have hf : IsPartialElementary (N := ↥S) L A (inclusion hA) :=
    fun _ t φ => S.subtype.map_formula φ (inclusion hA ∘ t)
  obtain ⟨e,he⟩ := hp S (inclusion hA) hf
  have hi' := (constructedPrimeAtomic.{u,v,w,w,w} A S I r a hA hs hi).2 n (e ∘ b)
  exact (isoHull _).mpr (pullHull (S.subtype.comp e) g (fun x => congrArg Subtype.val (he x))
    b ((isoHull _).mp hi'))

end JointFoundations.FND03
