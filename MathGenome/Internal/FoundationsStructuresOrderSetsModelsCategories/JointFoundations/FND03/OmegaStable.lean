import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory}

private theorem smallTypesModel [Countable L.Symbols] (hT : CompleteWithInfiniteModel T)
    (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ) :
    ∃ E : Theory.ModelType.{u,v,max u v w} T, #E = lift.{max u v} κ ∧
      ∀ B : Set E, B.Countable →
        (Set.range (fun x : Fin 1 → E => (namedTheory L B).typeOf x)).Countable := by
  obtain ⟨P,hP⟩ := hT.2
  let a := Infinite.natEmbedding P
  obtain ⟨M,st,ne,e,s,hs,_,hi,_⟩ :=
    extractIndiscernible L ∅ (fun i (_ : Unit) => a i) ℕ
  rw [Set.image_empty] at hs
  have : M ⊨ T := (e.theory_model_iff T).mp P.is_model
  have : Infinite κ.ord.ToType := aleph0_le_mk_iff.mp (by rwa [mk_ord_toType])
  obtain ⟨hK,N,stN,neN,r,hr,inj,_,hn,_,_,he,_,hc,_⟩ :=
    stretchSkeleton T hT.1 P (fun i => s i ()) hs κ.ord.ToType
  let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
  let _ := ι.reduct N
  let H := Substructure.closure (L.sum L.skolem₁) (Set.range r)
  let E : L.ElementarySubstructure N := ⟨ι.substructureReduct H,he⟩
  have hE : #E = lift.{max u v} κ := by
    simpa only [mk_ord_toType] using! hc (inj (hi () a.injective))
  have : Infinite E := aleph0_le_mk_iff.mp (by rw [hE]; simpa using lift_le.{max u v}.mpr hκ)
  refine ⟨Theory.ModelType.of T E,hE,fun B hB => ?_⟩
  exact ordinalHullTypes (L := L) r hr he B hB 1

private theorem embedSmall [Countable L.Symbols] {κ : Cardinal.{w}}
    (hκ : ℵ₀ < κ) (hcat : κ.Categorical T)
    (E : Theory.ModelType.{u,v,max u v w} T) (hE : #E = lift.{max u v} κ)
    (S : Type (max u v)) [L.Structure S] [S ⊨ T] [Infinite S] (hS : #S ≤ ℵ₁) :
    Nonempty (S ↪ₑ[L] E) := by
  have hl : L.card ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have hk : ℵ₁ ≤ lift.{max u v} κ := aleph_one_le_iff.mpr (by simpa using lift_lt.{w,max u v}.mpr hκ)
  obtain ⟨N,⟨e⟩,hn⟩ := upwardExact (L := L) (M := S) κ
    ((lift_le_aleph0.mpr hl).trans (aleph0_lt_aleph_one.le.trans hk))
    ((lift_le_aleph_one.mpr hS).trans hk)
  have : Nonempty N := e.elementarilyEquivalent.nonempty
  have : N ⊨ T := (e.theory_model_iff T).mp inferInstance
  obtain ⟨g⟩ : Nonempty (E ≃ κ.out) := lift_mk_eq'.mp (by simp [hE])
  let D := Theory.ModelType.equivInduced (M := E) g
  have d : E ≃[L] D := g.inducedStructureEquiv
  obtain ⟨f⟩ := hcat (Theory.ModelType.of T N) D hn (mk_out κ)
  exact ⟨d.symm.toElementaryEmbedding.comp (f.toElementaryEmbedding.comp e)⟩

open private ofTypeEq paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open private infiniteOfComplete from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Skeleton

private theorem sameDiagram {E : Type w} [L.Structure E] [Nonempty E]
    {A : Type t} (b : A → E) {x y : Fin 1 → E}
    (h : (namedTheory L (Set.range b)).typeOf x =
      (namedTheory L (Set.range b)).typeOf y)
    (φ : L.Formula (A ⊕ Fin 1)) :
    φ.Realize (Sum.elim b x) ↔ φ.Realize (Sum.elim b y) := by
  let B := Set.range b
  let g : A ⊕ Fin 1 → B ⊕ Fin 1 := Sum.map (Set.rangeFactorization b) id
  let ψ : L[[B]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (φ.relabel g)
  have aux (z : Fin 1 → E) : ψ.Realize z ↔ φ.Realize (Sum.elim b z) := by
    rw [paramRealize]
    simp only [ψ, Equiv.apply_symm_apply, Formula.realize_relabel]
    have eq : Sum.elim (fun a : B => a.val) z ∘ g = Sum.elim b z := by
      funext i
      cases i <;> rfl
    rw [eq]
  exact (aux x).symm.trans ((ofTypeEq h ψ).trans (aux y))

private theorem realizesDiagram {M : Type z} [L.Structure M] [Nonempty M]
    (A : Set M) {I : Type t} (p : I → TypesOver L A 1) :
    ∃ (N : Type (max u v z t)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (a : I → Fin 1 → N), ∀ i j,
      (∀ φ : L.Formula (A ⊕ Fin 1),
        φ.Realize (Sum.elim (fun b : A => e b.val) (a i)) ↔
        φ.Realize (Sum.elim (fun b : A => e b.val) (a j))) → p i = p j := by
  let s := fun i => Formula.equivSentence ⁻¹' (p i).toTheory
  have hs (i) : IsPartialTypeOver L A (s i) := by
    apply (p i).isMaximal.1.mono
    exact Set.union_subset (p i).subset (Set.image_preimage_subset _ _)
  obtain ⟨N,st,ne,e,a,ha⟩ := realizeFamily L (fun _ => A) (fun _ => Fin 1) s hs
  refine ⟨N,st,ne,e,a,fun i j h => ?_⟩
  let := constantsOn.structure (fun b : A => e b.val)
  have mem (k : I) (σ) (hm : σ ∈ p k) :
      letI := constantsOn.structure (a k)
      N ⊨ σ := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    let := constantsOn.structure (a k)
    exact (Formula.realize_equivSentence N φ).mpr (ha k φ hm)
  have iff (k : I) (σ) : σ ∈ p k ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
        (Sum.elim (fun b : A => e b.val) (a k)) := by
    let := constantsOn.structure (a k)
    refine Iff.trans (b := N ⊨ σ) ⟨mem k σ, fun ht =>
      ((p k).mem_or_not_mem σ).resolve_right fun hn => (mem k _ hn) ht⟩ ?_
    exact (Formula.realize_equivSentence_symm_con N σ).symm.trans
      BoundedFormula.realize_constantsVarsEquiv.symm
  exact SetLike.ext fun σ => (iff i σ).trans ((h _).trans (iff j σ).symm)

theorem omegaStable_of_categorical {L : Language.{u,v}} [Countable L.Symbols]
    (T : L.Theory) (hT : CompleteWithInfiniteModel T)
    (κ : Cardinal.{w}) (hκ : ℵ₀ < κ) (hcat : CategoricalIn T κ) : OmegaStable T := by
  have hl : L.card ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  refine ⟨by simp [tau, hl], ?_⟩
  intro M A hA
  rw [lift_aleph0] at hA ⊢
  by_contra! h
  let I := (ℵ₁ : Cardinal.{max u v}).out
  have hI : #I = ℵ₁ := mk_out _
  obtain ⟨p⟩ : Nonempty (I ↪ TypesOver L A 1) :=
    (show #I ≤ #(TypesOver L A 1) from hI.le.trans (aleph_one_le_iff.mpr h))
  obtain ⟨N,st,ne,e,a,ha⟩ := realizesDiagram A p
  have : N ⊨ T := (e.theory_model_iff T).mp M.is_model
  let b : A → N := fun i => e i.val
  let U := Set.range b ∪ Set.range (fun i => a i 0)
  have hU : #U ≤ ℵ₁ := by
    refine (mk_union_le _ _).trans ?_
    exact (add_le_add (mk_range_le.trans (hA.trans aleph0_lt_aleph_one.le))
      (mk_range_le.trans hI.le)).trans (add_eq_self aleph0_lt_aleph_one.le).le
  obtain ⟨S,hsub,hS⟩ := downwardBound (L := L) U
  simp only [lift_id] at hS
  have hs : #S ≤ ℵ₁ := hS.trans (max_le (max_le (hl.trans aleph0_lt_aleph_one.le) hU)
    aleph0_lt_aleph_one.le)
  obtain ⟨P,hP⟩ := hT.2
  have : Infinite S := infiniteOfComplete hT.1 P S
  obtain ⟨E,hE,hc⟩ := smallTypesModel hT κ hκ.le
  obtain ⟨f⟩ := embedSmall hκ hcat.2 E hE S hs
  let c : A → S := fun i => ⟨b i,hsub (.inl ⟨i,rfl⟩)⟩
  let d : I → Fin 1 → S := fun i j => ⟨a i j,hsub (.inr ⟨i,by rw [Subsingleton.elim j 0]⟩)⟩
  let B := Set.range (f ∘ c)
  have : Countable A := mk_le_aleph0_iff.mp hA
  let F := fun x : Fin 1 → E => (namedTheory L B).typeOf x
  have : Countable (Set.range F) := (hc B (Set.countable_range _)).to_subtype
  let G : I → Set.range F := fun i => Set.rangeFactorization F (f ∘ d i)
  have hinj : Function.Injective G := by
    intro i j hij
    apply p.injective
    apply ha
    intro φ
    have aux (k : I) : φ.Realize (Sum.elim b (a k)) ↔
        φ.Realize (Sum.elim (f ∘ c) (f ∘ d k)) := by
      have h₁ : Sum.elim b (a k) = S.subtype ∘ Sum.elim c (d k) := by
        funext x
        cases x <;> rfl
      have h₂ : Sum.elim (f ∘ c) (f ∘ d k) = f ∘ Sum.elim c (d k) := by
        funext x
        cases x <;> rfl
      rw [h₁,h₂,S.subtype.map_formula,f.map_formula]
    exact (aux i).trans ((sameDiagram (f ∘ c) (x := f ∘ d i) (y := f ∘ d j)
      (congrArg Subtype.val hij) φ).trans (aux j).symm)
  have hi := mk_le_aleph0_iff.mpr (Function.Injective.countable hinj)
  rw [hI] at hi
  exact aleph0_lt_aleph_one.not_ge hi

end JointFoundations.FND03
