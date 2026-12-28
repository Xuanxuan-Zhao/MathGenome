import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PairOmega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PairGrow
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Crowded
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Minimal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TT
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.OmegaStable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z r
namespace JointFoundations.FND03
open PairConstruction
namespace TwoCardinal
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
  {U : Type z} [L.Structure U] {n m : ℕ}

def Thin (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → U)
    (F : Set (Fin n → U)) (s : Set U) : Prop :=
  ∀ x ∈ formulaFiber δ p, range x ⊆ s → x ∈ F

lemma thinRange (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A)
    {F : Set (Fin n → U)} (h : ∀ x ∈ formulaFiber δ p, d ∘ x ∈ F) :
    Thin δ (d ∘ p) F (range d) := by
  intro x hx hr
  choose y hy using fun i => hr (mem_range_self i)
  have e : d ∘ y = x := funext hy
  rw [← e] at hx ⊢
  exact h _ ((fiberMap d δ p y).mp hx)

lemma countFiber (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A)
    {F : Set (Fin n → U)} (hc : F.Countable) {s : Set U} (hs : range d ⊆ s)
    (h : Thin δ (d ∘ p) F s) : (formulaFiber δ p).Countable := by
  apply MapsTo.countable_of_injOn (f := fun a => d ∘ a) _ _ hc
  · intro a ha
    exact h _ ((fiberMap d δ p a).mpr ha) ((range_comp_subset_range _ _).trans hs)
  · exact fun a _ b _ he => funext fun i => d.injective (congrFun he i)

lemma meetsRange (d : A ↪ₑ[L] U) : L.MeetsDefinable (range d) := by
  obtain ⟨S,hS⟩ := OmegaPair.elementary (L := L) (A := A) (s := range d)
    (fun _ _ ht => ⟨d,ht,Subset.rfl⟩)
  rw [← hS]
  exact S.meetsDefinable

lemma maximalThin (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A)
    {F : Set (Fin n → U)} (h : Thin δ (d ∘ p) F (range d)) :
    ∃ S : L.ElementarySubstructure U, range d ⊆ (S : Set U) ∧
      Maximal (fun s => L.MeetsDefinable s ∧ Thin δ (d ∘ p) F s) (S : Set U) := by
  suffices ∃ s : Set U, range d ⊆ s ∧
      Maximal (fun s => L.MeetsDefinable s ∧ Thin δ (d ∘ p) F s) s by
    obtain ⟨s,hs,hm⟩ := this
    refine ⟨hm.1.1.toElementarySubstructure,?_⟩
    have he : (hm.1.1.toElementarySubstructure : Set U) = s := hm.1.1.closure_eq_self
    rw [he]
    exact ⟨hs,hm⟩
  apply zorn_subset_nonempty {s | L.MeetsDefinable s ∧ Thin δ (d ∘ p) F s} _
    (range d) ⟨meetsRange d,h⟩
  intro c hc hchain hn
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ hr => subset_sUnion_of_mem hr⟩
  · intro D hd hdef
    obtain ⟨t,ht,hd'⟩ := definable_iff_finitely_definable.mp hdef
    obtain ⟨r,hr,tr⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hn
      t.finite_toSet ht
    obtain ⟨x,hx,hxr⟩ := (hc hr).1 D hd (hd'.mono tr)
    exact ⟨x,hx,subset_sUnion_of_mem hr hxr⟩
  · intro x hx hr
    obtain ⟨r,hc',tr⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hn
      (finite_range x) hr
    exact (hc hc').2 x hx tr

variable [Nonempty U]

lemma extendOver {B : Type z} [L.Structure B] [Nonempty B] {κ : Cardinal.{z}}
    (sat : IsSaturated L U κ) (small : #B < κ)
    (S : L.ElementarySubstructure U) (j : S ↪ₑ[L] B) :
    ∃ g : B ↪ₑ[L] U, ∀ x : S, g (j x) = x.val := by
  let f := S.subtype ∘ rangeSplitting j
  have hf : IsPartialElementary L (range j) f := by
    intro k a φ
    have he : j ∘ (rangeSplitting j ∘ a) = fun i => (a i).val :=
      funext fun i => apply_rangeSplitting _ _
    rw [← he]
    exact (j.map_formula φ _).trans (S.subtype.map_formula φ (rangeSplitting j ∘ a)).symm
  obtain ⟨g,hg⟩ := embedSmallOver sat (by simpa only [lift_id] using small) _ f hf
  exact ⟨g,fun x => (hg (rangeFactorization j x)).trans
    (congrArg S.subtype (rightInverse_rangeSplitting j.injective x))⟩

lemma large {T : L.Theory} [U ⊨ T] (hT : CompleteWithInfiniteModel T)
    (ho : OmegaStable T) (hl : L.card ≤ ℵ₀) {κ : Cardinal.{z}}
    (sat : IsSaturated L U κ) (S : L.ElementarySubstructure U) [Uncountable S]
    (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → S)
    {F : Set (Fin n → U)} (hc : F.Countable)
    (hm : Maximal (fun s => L.MeetsDefinable s ∧ Thin δ (S.subtype ∘ p) F s) (S : Set U)) :
    κ ≤ #S := by
  by_contra! small
  have ht : ∀ (N : Type z) [L.Structure N] [Nonempty N], (S ↪ₑ[L] N) →
      IsTotallyTranscendental L N := by
    intro N st ne i
    have : N ⊨ T := (i.theory_model_iff T).mp inferInstance
    exact ho.totallyTranscendental hT N
  obtain ⟨_,_,_,N,st,ne,e,a,_,B,_,j,_,proper,card,_,_,keep⟩ :=
    pairGrow.{u,v,z,z} (M := S) hl ht
  obtain ⟨g,hg⟩ := extendOver sat (card.trans_lt small) S j
  have sub : (S : Set U) ⊆ range g := fun x hx => ⟨_,hg ⟨x,hx⟩⟩
  have ct := countFiber S.subtype δ p hc (by rintro _ ⟨x,rfl⟩; exact x.property) hm.1.2
  have thin : Thin δ (S.subtype ∘ p) F (range g) := by
    have he : g ∘ (j ∘ p) = S.subtype ∘ p := funext fun i => hg _
    rw [← he]
    apply thinRange
    rw [← keep n m δ p ct]
    rintro _ ⟨x,hx,rfl⟩
    have eq : g ∘ (j ∘ x) = S.subtype ∘ x := funext fun i => hg _
    rw [eq]
    exact hm.1.2 _ ((fiberMap S.subtype δ p x).mpr hx)
      (by rintro _ ⟨i,rfl⟩; exact (x i).property)
  have rev := hm.2 ⟨meetsRange g,thin⟩ sub
  apply proper
  intro y
  let x : S := ⟨g y,rev (mem_range_self y)⟩
  exact ⟨x,g.injective (hg x)⟩

lemma trim {T : L.Theory} [U ⊨ T] (hl : L.card ≤ ℵ₀)
    (κ : Cardinal.{r}) (hk : ℵ₀ < κ) (hu : lift.{z} κ ≤ lift.{r} #U)
    (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → U)
    (hc : (formulaFiber δ p).Countable) (hi : (formulaFiber δ p).Infinite) :
    ∃ (C : Theory.ModelType.{u,v,r} T) (q : Fin m → C),
      #C = κ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L p q := by
  have := (finite_range p).countable.to_subtype
  obtain ⟨R,hr,hcard⟩ := downwardExact (L := L) (range p) κ hk.le
    ((lift_le_aleph0.mpr hl).trans (by simpa using lift_le.{max u v,r}.mpr hk.le))
    ((lift_le_aleph0.mpr mk_le_aleph0).trans (by simpa using lift_le.{z,r}.mpr hk.le)) hu
  let a : Fin m → R := fun i => ⟨p i,hr (mem_range_self _)⟩
  have ir : (formulaFiber δ a).Infinite := Crowded.reflectInfinite R.subtype δ a hi
  obtain ⟨b⟩ : Nonempty (R ≃ κ.out) := lift_mk_eq'.mp (by rw [mk_out]; exact hcard)
  let C := Theory.ModelType.equivInduced (M := Theory.ModelType.of T R) b
  let e : R ≃[L] C := b.inducedStructureEquiv
  let q := e ∘ a
  let j := R.subtype.comp e.symm.toElementaryEmbedding
  have eq : j ∘ q = p := funext fun i => congrArg Subtype.val (e.symm_apply_apply (a i))
  have ct : (formulaFiber δ q).Countable := by
    apply MapsTo.countable_of_injOn (f := fun x => j ∘ x) _ _ hc
    · intro x hx
      rw [← eq]
      exact (fiberMap j δ q x).mpr hx
    · exact fun x _ y _ h => funext fun i => j.injective (congrFun h i)
  have := ct.to_subtype
  have : Infinite (formulaFiber δ q) := (fiberInf e.toElementaryEmbedding δ a ir).to_subtype
  exact ⟨C,q,mk_out κ,mk_eq_aleph0 _,fun φ => eq ▸ j.map_formula φ q⟩

lemma grow {T : L.Theory} (hT : CompleteWithInfiniteModel T) (ho : OmegaStable T)
    (hl : L.card ≤ ℵ₀) (κ : Cardinal.{r}) (hk : ℵ₀ < κ)
    (C : Theory.ModelType.{u,v,max u v r} T) (δ : L.Formula (Fin n ⊕ Fin m))
    (p : Fin m → C) (hC : #C = ℵ₁) (hp : #(formulaFiber δ p) = ℵ₀) :
    ∃ (D : Theory.ModelType.{u,v,r} T) (q : Fin m → D),
      #D = κ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L p q := by
  let μ := lift.{max u v} κ
  obtain ⟨V,st,ne,⟨d⟩,sat⟩ := saturatedExtension L C μ
    (by simpa [μ] using lift_le.{max u v,r}.mpr hk.le)
  have : V ⊨ T := (d.theory_model_iff T).mp inferInstance
  let F := (fun x : Fin n → C => d ∘ x) '' formulaFiber δ p
  have hc : F.Countable := (countable_coe_iff.mp (mk_le_aleph0_iff.mp hp.le)).image _
  obtain ⟨S,hs,hm⟩ := maximalThin d δ p (F := F)
    (thinRange d δ p (fun x hx => ⟨x,hx,rfl⟩))
  have : Uncountable S := aleph0_lt_mk_iff.mp (calc
    ℵ₀ < #(range d) := by rw [mk_range_eq _ d.injective,hC]; exact aleph0_lt_aleph_one
    _ ≤ #S := mk_le_mk_of_subset hs)
  let a : Fin m → S := fun i => ⟨d (p i),hs (mem_range_self _)⟩
  have big := large hT ho hl sat S δ a hc hm
  have ct := countFiber S.subtype δ a hc (by rintro _ ⟨x,rfl⟩; exact x.property) hm.1.2
  have hi : (formulaFiber δ p).Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp hp.ge)
  have ia := Crowded.reflectInfinite S.subtype δ a (fiberInf d δ p hi)
  obtain ⟨D,q,hD,hq,h⟩ := trim (T := T) hl κ hk (by rw [lift_umax.{r,max u v},lift_id'.{r,max u v}]; exact big) δ a ct ia
  exact ⟨D,q,hD,hq,fun φ => (d.map_formula φ p).symm.trans
    ((S.subtype.map_formula φ a).trans (h φ))⟩

end TwoCardinal

theorem vaughtModels : Specs.JointFoundations.FND03.vaughtModels_type.{u,v,w,z,r} := by
  intro L cnt T hT ht M st ne mod N stN neN e n m δ b hp κ hk
  have hl : L.card ≤ ℵ₀ := mk_le_aleph0
  have ho := (ttIffOmegaStable (T := T) hT hl).mp ht
  refine ⟨?_,existsCrowded T hT.1 hl hT.2 κ hk⟩
  obtain ⟨C,p,hC,hp',hs⟩ := pairOmega.{u,v,w,z,max u v r} T e δ b hp
  obtain ⟨D,q,hD,hq,h⟩ := TwoCardinal.grow hT ho hl κ hk C δ p hC hp'
  exact ⟨D,q,hD,hq,fun φ => (hs φ).trans (h φ)⟩

theorem categoricalNoPair :
    Specs.JointFoundations.FND03.categoricalNoPair_type.{u,v,w,z,r} := by
  intro L cnt T hT κ hk cat M st ne mod N stN neN e n m δ b hp
  have ho := omegaStable_of_categorical T hT κ hk cat
  have ht := (ttIffOmegaStable (T := T) hT mk_le_aleph0).mpr ho
  obtain ⟨⟨C,p,hC,hp',_⟩,⟨D,hD,hd⟩⟩ := vaughtModels T hT ht e δ b hp κ hk
  obtain ⟨g⟩ := cat.2 C D hC hD
  have hi : (formulaFiber δ p).Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp hp'.ge)
  have hc := hd n m δ (g ∘ p) (fiberInf g.toElementaryEmbedding δ p hi)
  have le : #(formulaFiber δ (g ∘ p)) ≤ #(formulaFiber δ p) := by
    let j := g.symm.toElementaryEmbedding
    have eq : j ∘ (g ∘ p) = p := funext fun i => g.symm_apply_apply _
    refine mk_le_of_injective (f := fun x : formulaFiber δ (g ∘ p) => (⟨j ∘ x.val,?_⟩ : formulaFiber δ p)) ?_
    · have hx := (fiberMap j δ (g ∘ p) x.val).mpr x.property
      rw [eq] at hx
      exact hx
    · intro x y h
      exact Subtype.ext (funext fun i => j.injective (congrFun (congrArg Subtype.val h) i))
  rw [hc,hD,hp'] at le
  exact hk.not_ge le

open private infiniteOfComplete from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Skeleton

theorem minimalOfNoPair :
    Specs.JointFoundations.FND03.minimalOfNoPair_type.{u,v,w} := by
  intro L cnt T hT ht noPair P st ne mod
  have ho := (ttIffOmegaStable (T := T) hT mk_le_aleph0).mp ht
  obtain ⟨A,ha⟩ := hT.2
  have : Infinite P := infiniteOfComplete hT.1 A P
  exact existsStronglyMinimal T noPair P (ho.totallyTranscendental hT P)

end JointFoundations.FND03
