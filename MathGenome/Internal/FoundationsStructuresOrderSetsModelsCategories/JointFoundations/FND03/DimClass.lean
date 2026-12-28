import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimClass
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Minimal
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open Specs.JointFoundations.FND03
universe u v w z
namespace JointFoundations.FND03
open private isoHull from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
open private sameTests FreeTuple from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C05_04
open private asFiber fiber_one from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Minimal
variable {L : Language.{u,v}} {T : L.Theory} {M N : Type w}
  [L.Structure M] [Nonempty M] [L.Structure N] [Nonempty N] {n : ℕ}
  {δ : TupleFormula L (n+1)} {b : Fin n → M} {d : Fin n → N}

private lemma emptyMap {N : Type z} [L.Structure N] [Nonempty N] [M ⊨ T] [N ⊨ T] (ht : T.IsComplete) (f : (∅ : Set M) → N) :
    IsPartialElementary L ∅ f := by
  intro k a φ
  cases k with
  | succ k => exact False.elim (a 0).property
  | zero =>
    let ψ : L.Sentence := φ.relabel Fin.elim0
    have h := (ht.realize_sentence_iff ψ M).trans (ht.realize_sentence_iff ψ N).symm
    rw [Sentence.Realize,Sentence.Realize, Formula.realize_relabel,Formula.realize_relabel] at h
    rwa [Subsingleton.elim (fun i => (a i).val) ((default : Empty → M) ∘ Fin.elim0),
      Subsingleton.elim (f ∘ a) ((default : Empty → N) ∘ Fin.elim0)]

theorem primeMinimal : primeMinimal_type.{u,v,w} := by
  intro L T h X _ _ _
  obtain ⟨S,_,_,hp,_⟩ := existsPrimeAtomic.{u,v,w,max u v w} h.2.1
    (h.2.2.1 X) ∅
  let : Infinite S := (model_infiniteTheory_iff L).mp
    ((S.subtype.theory_model_iff _).mpr ((model_infiniteTheory_iff L).mpr inferInstance))
  refine ⟨S,inferInstance,inferInstance,inferInstance,?_,
    existsStronglyMinimal T h.2.2.2 S (h.2.2.1 S)⟩
  intro Y
  exact ⟨(hp Y _ (emptyMap h.1 (fun x => False.elim x.property))).choose⟩


private lemma primeIsolated [M ⊨ T] (h : UnidimensionalHyp.{u,v,w} T)
    (hp : IsPrimeModel T M) (b : Fin n → M) : IsIsolatedType (T.typeOf b) := by
  have hi := primeOverAtomic h.2.1 (h.2.2.1 M) ∅ M Subtype.val (by
    intro Y _ _ f hf
    let : Y ⊨ T := by
      rw [Theory.model_iff]
      intro φ hφ
      have hs := (BF.graph_good hf).all (default : Empty → M) (default : Empty → Y)
        (fun j => j.elim) φ
      exact hs.mp (T.realize_sentence_of_mem hφ)
    exact ⟨(hp.embeds Y).some,fun x => False.elim x.property⟩) n b
  rw [Subtype.range_val] at hi
  obtain ⟨E,he,hb,hm⟩ := (isoHull b).mp hi
  obtain ⟨φ,rfl⟩ := empty_definable_iff.mp he
  refine ⟨φ,Subset.antisymm ?_ (singleton_subset_iff.mpr
    ((typeOf_mem_typeBasic T b φ).mpr (hb rfl)))⟩
  intro p hp'
  change p = T.typeOf b
  by_contra hn
  obtain ⟨ψ,hb',hpψ,_⟩ := typeBasic_separates _ _ (Ne.symm hn)
  let χ := φ ⊓ ψ.not
  have hx : p ∈ typeBasic T χ := (typeBasic_boolean T φ ψ.not).1.symm ▸
    (show p ∈ typeBasic T φ ∩ typeBasic T ψ.not from ⟨hp',hpψ⟩)
  obtain ⟨Y,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let := constantsOn.structure a
  have ht : Y ⊨ χ.exClosure := Formula.realize_exClosure_of_realize_equivSentence
    ((Formula.realize_equivSentence Y χ).mpr ((typeOf_mem_typeBasic _ a χ).mp hx))
  obtain ⟨x,hx⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr
    ((h.1.realize_sentence_iff χ.exClosure M).mpr ((h.1.realize_sentence_iff _ Y).mp ht))
  let := constantsOn.structure x
  have hx' := (Formula.realize_equivSentence M χ).mp hx
  rw [show χ = φ ⊓ ψ.not from rfl,Formula.realize_inf,Formula.realize_not] at hx'
  exact hx'.2 (hm _ (empty_definable_iff.mpr ⟨ψ,rfl⟩)
    (singleton_subset_iff.mpr ((typeOf_mem_typeBasic T b ψ).mp hb')) hx'.1)

omit [Nonempty M] in
private lemma onLocus {Y : Type z} [L.Structure Y] (e : M ↪ₑ[L] Y)
    (δ : TupleFormula L (n+1)) (b : Fin n → M) (x : M) :
    e x ∈ unarySolutions δ (e ∘ b) ↔ x ∈ unarySolutions δ b := by
  simp only [unarySolutions,mem_ofPred_eq,← Fin.comp_cons,e.map_formula]

private lemma ontoLocus [M ⊨ T] [N ⊨ T] (h : UnidimensionalHyp.{u,v,w} T)
    (e : M ↪ₑ[L] N) (hd : (unarySolutions δ d).Infinite)
    (hr : range d ⊆ range e) (hs : unarySolutions δ d ⊆ range e) :
    Function.Surjective e := by
  choose c hc using fun i => hr (show d i ∈ range d from ⟨i,rfl⟩)
  have eq : e ∘ c = d := funext hc
  subst d
  have im : e '' unarySolutions δ c = unarySolutions δ (e ∘ c) := by
    refine Subset.antisymm (image_subset_iff.mpr (fun x hx => (onLocus e δ c x).mpr hx)) ?_
    intro y hy
    obtain ⟨x,rfl⟩ := hs hy
    exact ⟨x,(onLocus e δ c x).mp hy,rfl⟩
  by_contra hn
  apply h.2.2.2 M N e 1 n (asFiber δ) c
  unfold IsVaughtPair_value
  rw [fiber_one,fiber_one]
  refine ⟨hn,Set.Infinite.image (fun _ _ _ _ he => congrFun he 0)
    (fun hf => hd (im ▸ hf.image e)),?_⟩
  rw [← im,image_image,image_image]
  rfl

private lemma commonTuple [M ⊨ T] [N ⊨ T] (he : T.typeOf b = T.typeOf d)
    {Y : Type (max u v w)} [L.Structure Y] [Nonempty Y] (i : N ↪ₑ[L] Y) :
    ∃ (Z : Type (max u v w)) (_ : L.Structure Z) (_ : Nonempty Z)
      (j : Y ↪ₑ[L] Z) (e : M ↪ₑ[L] Z), e ∘ b = j ∘ i ∘ d := by
  let κ := Order.succ (max ℵ₀ (#M))
  obtain ⟨Z,s,ne,⟨j⟩,hs,_⟩ := ambientExtension L Y κ
    ((le_max_left _ _).trans (Order.le_succ _))
  let t := j.comp i
  choose r hr using fun x : range b => x.property
  have test (φ : L.Formula (Fin n)) : φ.Realize b ↔ φ.Realize d := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T),
      ← Theory.CompleteType.formula_mem_typeOf (T := T),he]
  have hf : IsPartialElementary L (range b) (t ∘ d ∘ r) := by
    intro k a φ
    have ht := test (φ.relabel (r ∘ a))
    rw [Formula.realize_relabel,Formula.realize_relabel,
      show b ∘ (r ∘ a) = fun l => (a l).val from funext fun l => hr _] at ht
    exact ht.trans (t.map_formula φ _).symm
  obtain ⟨e,he'⟩ := embedSmallOver hs (M := M)
    (lift_lt.mpr ((le_max_right _ _).trans_lt (Order.lt_succ _))) _ _ hf
  refine ⟨Z,s,ne,j,e,funext fun l => ?_⟩
  let x : range b := ⟨b l,l,rfl⟩
  have h := (test ((Term.var (r x)).equal (Term.var l))).mp
    (by simpa using hr x)
  have hd : d (r x) = d l := by simpa using h
  exact (he' x).trans (congrArg t hd)

private lemma transferMinimal [M ⊨ T] [N ⊨ T] (he : T.typeOf b = T.typeOf d)
    (h : StronglyMinimal δ b) : StronglyMinimal δ d := by
  constructor
  · obtain ⟨Y,s,ne,⟨i⟩,_⟩ := ambientExtension L N (ℵ₀ : Cardinal.{w}) le_rfl
    obtain ⟨Z,s',ne',j,e,eq⟩ := commonTuple he i
    intro hf
    have hi := hf.image (j.comp i)
    rw [finiteSolutions_image L (j.comp i) δ d hf] at hi
    change (unarySolutions δ (j ∘ i ∘ d)).Finite at hi
    rw [← eq] at hi
    exact h.1 ((hi.preimage e.injective.injOn).subset fun x hx => (onLocus e δ b x).mpr hx)
  intro Y _ _ i k ψ a
  obtain ⟨Z,s,ne,j,e,eq⟩ := commonTuple he i
  have hi := h.2 Z e k ψ (j ∘ a)
  rw [eq] at hi
  rcases hi with hi|hi
  · exact Or.inl ((hi.preimage j.injective.injOn).subset fun x hx =>
      ⟨(onLocus j δ _ x).mpr hx.1,(onLocus j ψ a x).mpr hx.2⟩)
  · exact Or.inr ((hi.preimage j.injective.injOn).subset fun x hx =>
      ⟨(onLocus j δ _ x).mpr hx.1,mt (onLocus j ψ a x).mp hx.2⟩)

-- An elementary submodel containing A already contains its algebraic closure.
-- If A spans the locus, no proper such submodel can exist.
private lemma primeSpan [M ⊨ T] (h : UnidimensionalHyp.{u,v,w} T)
    (hi : (unarySolutions δ b).Infinite) (A : Set M) (hb : range b ⊆ A)
    (hd : unarySolutions δ b ⊆ acl L A) :
    #M ≤ #A + ℵ₀ ∧
    ∀ (Y : Type z) [L.Structure Y] [Nonempty Y] (f : A → Y),
      IsPartialElementary L A f → ∃ e : M ↪ₑ[L] Y, ∀ x : A, e x = f x := by
  obtain ⟨S,ha,hs,hp,_⟩ := existsPrimeAtomic.{u,v,w,z} h.2.1 (h.2.2.1 M) A
  have sub : A ⊆ range S.subtype := fun x hx => ⟨⟨x,ha hx⟩,rfl⟩
  have sur := ontoLocus h S.subtype hi (hb.trans sub)
    (hd.trans (acl_subset_range L S.subtype A sub))
  refine ⟨(mk_le_of_surjective sur).trans hs,?_⟩
  intro Y _ _ f hf
  obtain ⟨e,he⟩ := hp Y f hf
  choose g hg using sur
  let j : M ↪ₑ[L] S := ⟨g,by
    intro k φ a
    rw [← S.subtype.map_formula,← Function.comp_assoc,
      show S.subtype ∘ g = id from funext hg,Function.id_comp]⟩
  refine ⟨e.comp j,fun x => (congrArg e ?_).trans (he x)⟩
  exact S.subtype.injective (hg x)

private lemma dimSize [M ⊨ T] (h : UnidimensionalHyp.{u,v,w} T)
    (hm : StronglyMinimal δ b) (hu : ℵ₀ < #M) : HasDim δ b (#M) := by
  obtain ⟨B,hB⟩ := (minimalGeometry hm _ Subset.rfl).2.1
  refine ⟨hm,Subset.rfl,B,hB,le_antisymm (mk_set_le _) ?_⟩
  have sz := (primeSpan.{u,v,w,w} h hm.1 (B ∪ range b) subset_union_right
    (fun x hx => (hB.2.2 hx).1)).1
  have hr : #(range b) ≤ ℵ₀ := mk_le_aleph0
  have hle : #M ≤ #B + ℵ₀ + ℵ₀ :=
    sz.trans (add_le_add ((mk_union_le _ _).trans (add_le_add le_rfl hr)) le_rfl)
  rw [add_assoc,aleph0_add_aleph0,add_eq_max' le_rfl] at hle
  exact (le_max_iff.mp hle).resolve_right (not_le.mpr hu)

private lemma freeImage {Y : Type z} [L.Structure Y] [Nonempty Y] (e : M ↪ₑ[L] Y)
    {B : Set M} (hB : DBasis δ b B) {k : ℕ} (a : Fin k → B) :
    FreeTuple L (unarySolutions δ (e ∘ b)) (range (e ∘ b)) (e ∘ Subtype.val ∘ a) := by
  intro i
  refine ⟨(onLocus e δ b _).mpr (hB.1 (a i).property),?_⟩
  let A := (B \ {(a i).val}) ∪ range b
  have sub : (range (e ∘ Subtype.val ∘ a) \ {(e (a i))}) ∪ range (e ∘ b) ⊆ e '' A := by
    rintro _ (⟨⟨l,rfl⟩,hn⟩|⟨l,rfl⟩)
    · exact ⟨a l,Or.inl ⟨(a l).property,fun he => hn (congrArg e he)⟩,rfl⟩
    · exact ⟨b l,Or.inr ⟨l,rfl⟩,rfl⟩
  intro hx
  have ha := acl_mono L sub hx
  rw [acl_image L e] at ha
  obtain ⟨x,hx,eq⟩ := ha
  have eq2 : x = (a i).val := e.injective eq
  exact hB.2.1 _ (a i).property ⟨by rw [eq2] at hx; exact hx,hB.1 (a i).property⟩

private lemma finiteTest [M ⊨ T] [N ⊨ T] (he : T.typeOf b = T.typeOf d)
    (hb : StronglyMinimal δ b) {B : Set M} {C : Set N}
    (hB : DBasis δ b B) (hC : DBasis δ d C) (f : B ≃ C)
    {k : ℕ} (a : Fin k → B) (ha : Function.Injective a)
    (φ : L.Formula (Fin n ⊕ Fin k)) :
    φ.Realize (Sum.elim b (Subtype.val ∘ a)) ↔
    φ.Realize (Sum.elim d (Subtype.val ∘ f ∘ a)) := by
  obtain ⟨Y,s,ne,⟨i⟩,_⟩ := ambientExtension L N (ℵ₀ : Cardinal.{w}) le_rfl
  obtain ⟨Z,s',ne',j,e,eq⟩ := commonTuple he i
  let t := j.comp i
  have eq' : t ∘ d = e ∘ b := eq.symm
  have hm : StronglyMinimal δ (e ∘ b) := by
    refine ⟨?_,fun W _ _ g => hb.2 W (g.comp e)⟩
    exact (hb.1.image e.injective.injOn).mono (image_subset_iff.mpr
      fun x hx => (onLocus e δ b x).mpr hx)
  have hc := freeImage t hC (f ∘ a)
  rw [eq'] at hc
  have ht := sameTests hm _ _
    (e.injective.comp (Subtype.val_injective.comp ha))
    (t.injective.comp (Subtype.val_injective.comp (f.injective.comp ha)))
    (freeImage e hB a) hc φ
  rw [← e.map_formula, ← t.map_formula φ (Sum.elim d _),Sum.comp_elim,Sum.comp_elim,eq']
  exact ht

-- Enumerate only the distinct basis elements used by a finite test.
-- Relabeling recovers arbitrary repetitions and parameter positions.
private lemma basisGood [M ⊨ T] [N ⊨ T] (he : T.typeOf b = T.typeOf d)
    (hb : StronglyMinimal δ b) {B : Set M} {C : Set N}
    (hB : DBasis δ b B) (hC : DBasis δ d C) (f : B ≃ C) :
    BF.Good L (range (Sum.elim (fun i => (b i,d i)) (fun x : B => (x.val,(f x).val)))) := by
  classical
  intro k a a' ha φ
  choose r hr using ha
  let S : Set B := Sum.inr ⁻¹' range r
  have hS : S.Finite := (finite_range r).preimage Sum.inr_injective.injOn
  let := hS.fintype
  let p := Fintype.equivFin S
  let g : Fin (Fintype.card S) → B := Subtype.val ∘ p.symm
  let x := Sum.elim b (Subtype.val ∘ g)
  let y := Sum.elim d (Subtype.val ∘ f ∘ g)
  have rep (i : Fin k) : ∃ j, x j = a i ∧ y j = a' i := by
    have h := hr i
    cases hri : r i with
    | inl l =>
      rw [hri] at h
      exact ⟨Sum.inl l,congrArg Prod.fst h,congrArg Prod.snd h⟩
    | inr l =>
      rw [hri] at h
      let l' : S := ⟨l,i,hri⟩
      refine ⟨Sum.inr (p l'),?_⟩
      simp only [x,y,Sum.elim_inr,Function.comp_apply,g,Equiv.symm_apply_apply]
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  choose q hq using rep
  have ht := finiteTest he hb hB hC f g (Subtype.val_injective.comp p.symm.injective)
    (φ.relabel q)
  rw [Formula.realize_relabel,Formula.realize_relabel,
    show x ∘ q = a from funext fun i => (hq i).1,
    show y ∘ q = a' from funext fun i => (hq i).2] at ht
  exact ht

private lemma basisIso [M ⊨ T] [N ⊨ T] (h : UnidimensionalHyp.{u,v,w} T)
    (he : T.typeOf b = T.typeOf d) (hb : StronglyMinimal δ b)
    {B : Set M} {C : Set N} (hB : DBasis δ b B) (hC : DBasis δ d C) (f : B ≃ C) :
    ∃ e : M ≃[L] N, (∀ i, e (b i) = d i) ∧ ∀ x : B, e x = f x := by
  let R := range (Sum.elim (fun i => (b i,d i)) (fun x : B => (x.val,(f x).val)))
  have good : BF.Good L R := basisGood he hb hB hC f
  let A := B ∪ range b
  have cov (x : A) : ∃ y, (x.val,y) ∈ R := by
    rcases x with ⟨x,hx|⟨i,rfl⟩⟩
    · exact ⟨f ⟨x,hx⟩,Sum.inr ⟨x,hx⟩,rfl⟩
    · exact ⟨d i,Sum.inl i,rfl⟩
  choose g hg using cov
  have partialG : IsPartialElementary L A g :=
    fun _ a => good _ _ (fun i => hg (a i))
  obtain ⟨e,he'⟩ := (primeSpan h hb.1 A subset_union_right (fun x hx => (hB.2.2 hx).1)).2
    N g partialG
  have eb (i) : e (b i) = d i := by
    let x : A := ⟨b i,Or.inr ⟨i,rfl⟩⟩
    exact (he' x).trans ((good.eq (hg x) (show (b i,d i) ∈ R from ⟨Sum.inl i,rfl⟩)).mp rfl)
  have ef (l : B) : e l = f l := by
    let x : A := ⟨l,Or.inl l.property⟩
    exact (he' x).trans ((good.eq (hg x)
      (show (l.val,(f l).val) ∈ R from ⟨Sum.inr l,rfl⟩)).mp rfl)
  have sub : range d ⊆ range e := by
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,eb i⟩
  have sub' : C ⊆ range e := by
    intro y hy
    obtain ⟨l,hl⟩ := f.surjective ⟨y,hy⟩
    exact ⟨l,(ef l).trans (congrArg Subtype.val hl)⟩
  have sur := ontoLocus h e (transferMinimal he hb).1 sub
    (fun x hx => acl_subset_range L e _ (union_subset sub' sub) (hC.2.2 hx).1)
  exact ⟨⟨_root_.Equiv.ofBijective e ⟨e.injective,sur⟩,
    fun {_} => e.toEmbedding.map_fun,fun {_} => e.toEmbedding.map_rel⟩,eb,ef⟩

theorem dimensionClassification : dimensionClassification_type.{u,v,w,z} := by
  intro L T h P _ _ _ hp n δ c hc
  have prime : IsPrimeModel T P := hp
  refine ⟨primeIsolated h prime c,?_⟩
  intro M _ _ _
  obtain ⟨e⟩ := prime.embeds M
  constructor
  · refine ⟨e ∘ c,SetLike.ext fun φ => ?_⟩
    obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective φ
    rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf,
      e.map_formula]
  intro b hb
  have hm := transferMinimal hb.symm (show StronglyMinimal δ c from hc)
  refine ⟨hm,(primeSpan.{u,v,w,z} h hm.1 _ subset_union_right
    (subset_union_left.trans (subset_acl L _))).2,dimSize h hm,?_⟩
  intro N _ _ _ d hd B C hB hC f
  exact basisIso h (hb.trans hd.symm) hm hB hC f

end JointFoundations.FND03
