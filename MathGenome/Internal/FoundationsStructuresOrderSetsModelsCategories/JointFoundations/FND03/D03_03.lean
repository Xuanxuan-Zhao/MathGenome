import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimInvariant
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open Specs.JointFoundations.FND03
universe u v w r
namespace JointFoundations.FND03
namespace Spectrum
open DimInvariant
open private newPoint closedModel from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimChain
open private dimExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimAdd
open private primeIsolated from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimClass

variable {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory}
  (ht : CompleteWithInfiniteModel T)
  (cat : ∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn T κ)
  {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T]
  (hp : IsPrimeModel T P) {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → P}
  (hc : StronglyMinimal δ c)
  {M N : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    [L.Structure N] [Nonempty N] [N ⊨ T]

include ht cat in
lemma stableTheory : Stable T := by
  obtain ⟨κ,hκ,catκ⟩ := cat
  exact ⟨ℵ₀,omegaStable_of_categorical T ht κ hκ catκ⟩

include ht cat hp hc in
lemma mono (e : M ↪ₑ[L] N) {κ μ} (a : SpectrumDim T δ c M κ)
    (d : SpectrumDim T δ c N μ) : κ ≤ μ := by
  obtain ⟨b,hb,db⟩ := a
  obtain ⟨x,hx,dx⟩ := d
  have ad := dimAdd ht (stableTheory ht cat) (show StronglyMinimal δ b from db.1)
    (Theory.ModelType.of T M) e b (fun _ => Iff.rfl)
  obtain ⟨_,ν,ρ,_,dr,de⟩ := ad.1
  have eq := dimInvariant T ht cat hp hc N _ _ ((mapType e b).trans hb) hx ρ μ de dx
  have add : ρ = κ + ν := by simpa using ad.2 κ ν ρ db dr de
  rw [← eq,add]
  exact self_le_add_right _ _

omit [Countable L.Symbols] [M ⊨ T] in
def inc {S Q : L.ElementarySubstructure M} (le : S ≤ Q) : S ↪ₑ[L] Q :=
  ⟨inclusion le,fun {_} φ t =>
    (Q.subtype.map_formula φ (inclusion le ∘ t)).symm.trans (S.subtype.map_formula φ t)⟩

include ht cat hp hc in
lemma nextDim (h : UnidimensionalHyp.{u,v,w} T) (big : SpectrumDim T δ c M ℵ₀)
    (S : L.ElementarySubstructure M) (k : ℕ) (d : SpectrumDim T δ c S k) :
    ∃ Q : L.ElementarySubstructure M, S < Q ∧ SpectrumDim T δ c Q ↑(k+1) := by
  have lt : S < ⊤ := by
    refine lt_of_le_of_ne (fun _ _ => trivial) ?_
    intro eq
    subst S
    let f : M ↪ₑ[L] (⊤ : L.ElementarySubstructure M) :=
      ⟨fun x => ⟨x,trivial⟩, fun {_} φ t =>
        ((⊤ : L.ElementarySubstructure M).subtype.map_formula φ (fun i => ⟨t i,trivial⟩)).symm⟩
    exact natCast_lt_aleph0.not_ge (mono ht cat hp hc f big d)
  obtain ⟨a,ha,da⟩ := d
  let b := S.subtype ∘ a
  have hs : StronglyMinimal δ a := da.1
  have hb : StronglyMinimal δ b := hs.of_same_type (fun φ => (S.subtype.map_formula φ a).symm)
  have sub : range b ⊆ (S : Set M) := by rintro _ ⟨i,rfl⟩; exact (a i).property
  obtain ⟨x,hx,_,out⟩ := newPoint δ b hb (fun A B => h.2.2.2 A B) sub lt
  have na : x ∉ acl L (S : Set M) := fun hx => out (closedModel S _ Subset.rfl hx)
  obtain ⟨Q,hQ,_,_,_,basis⟩ := primePrefix.{u,v,w,w} δ b S h.2.1 (h.2.2.1 M) hb sub
    {x} (singleton_subset_iff.mpr hx) (by
      rintro y (rfl : y = x) hy
      exact na (by simpa using hy.1))
  have le : S ≤ Q := fun _ hy => hQ (.inr hy)
  let e := inc le
  let y : Q := ⟨x,hQ (.inl rfl)⟩
  have im : Q.subtype '' range e = (S : Set M) := by
    rw [← range_comp]
    exact Subtype.range_coe
  have rel : HasDimOver δ (e ∘ a) (range e) 1 := by
    refine ⟨hs.of_same_type (fun φ => (e.map_formula φ a).symm),
      range_comp_subset_range _ _,{y},⟨?_,?_,?_⟩,by simp⟩
    · apply singleton_subset_iff.mpr
      change δ.Realize (Fin.cons y (e ∘ a))
      rw [← Q.subtype.map_formula,Fin.comp_cons]
      exact hx
    · rintro z (rfl : z = y) hz
      have alg : y ∈ acl L (range e) := by simpa using hz.1
      apply na
      rw [← im,acl_image]
      exact ⟨y,alg,rfl⟩
    · intro z hz
      refine ⟨Q.subtype.injective.mem_set_image.mp ?_,hz⟩
      rw [← acl_image,image_union,image_singleton,im]
      have hd := (Q.subtype.map_formula δ (Fin.cons z (e ∘ a))).mpr hz
      rw [Fin.comp_cons] at hd
      exact (basis.2.2 ⟨hd,z.property⟩).1
  have ad := dimAdd ht (stableTheory ht cat) hs (Theory.ModelType.of T S) e a (fun _ => Iff.rfl)
  obtain ⟨_,_,ρ,_,_,de⟩ := ad.1
  have eq : ρ = ↑(k+1) := by simpa using ad.2 k 1 ρ da rel de
  exact ⟨Q,lt_of_le_not_ge le (fun back => out (back y.property)),e ∘ a,
    (mapType e a).trans ha,eq ▸ de⟩

include ht cat hp hc in
lemma existsDim (X : Type w) [L.Structure X] [Nonempty X] [X ⊨ T] :
    ∃ κ, SpectrumDim T δ c X κ := by
  have mor := morleyCategoricity.{u,v,w,r} T ht
  have h := mor.2.mp (mor.1.mp cat)
  have cl := ((morleyPointed.{u,v,w,w} T ht h).2 hp hc).2 X
  obtain ⟨b,hb⟩ := cl.1
  obtain ⟨κ,hκ⟩ := dimExists ((cl.2 b hb).1) Subset.rfl
  exact ⟨κ,b,hb,hκ⟩

omit [Countable L.Symbols] in
lemma bound {κ} (d : SpectrumDim T δ c M κ) : κ ≤ #M := by
  obtain ⟨_,_,_,_,B,_,rfl⟩ := d
  exact mk_set_le B

include ht cat hp hc in
lemma same {κ μ} (e : M ≃[L] N) (a : SpectrumDim T δ c M κ)
    (d : SpectrumDim T δ c N μ) : κ = μ :=
  le_antisymm (mono ht cat hp hc e.toElementaryEmbedding a d)
    (mono ht cat hp hc e.symm.toElementaryEmbedding d a)

include ht cat hp hc in
lemma buildChain (h : UnidimensionalHyp.{u,v,w} T)
    (Y : Theory.ModelType.{u,v,w} T) (hy : #Y = ℵ₀) (big : SpectrumDim T δ c Y ℵ₀)
    (k : ℕ) (dk : HasDim δ c k) : SpectrumChain T δ c k := by
  obtain ⟨e⟩ := hp.embeds Y
  let A : L.ElementarySubstructure Y := ⟨e.toEmbedding.toHom.range,
    (elementaryIffRange e.toEmbedding).mp (fun {_} φ t => e.map_formula φ t)⟩
  let iso : P ≃[L] A := e.toEmbedding.equivRange
  obtain ⟨ρ,dρ⟩ := existsDim ht cat hp hc A
  have eq := same ht cat hp hc iso (κ := ↑k) ⟨c,rfl,dk⟩ dρ
  let F := fun i : ℕ => {S : L.ElementarySubstructure Y // SpectrumDim T δ c S ↑(k+i)}
  have step (i : ℕ) (s : F i) : ∃ t : F (i+1), s.val < t.val := by
    obtain ⟨Q,lt,d⟩ := nextDim ht cat hp hc h big s.val (k+i) s.property
    exact ⟨⟨Q,d⟩,lt⟩
  choose f hf using step
  let seq : ∀ i, F i := Nat.rec (motive := F) ⟨A,eq.symm ▸ dρ⟩ f
  let S := fun i => (seq i).val
  have sm : StrictMono S := strictMono_nat_of_lt_succ fun i => hf i (seq i)
  obtain ⟨U,hu⟩ := PairConstruction.unionElem S sm.monotone
  have size (B : L.ElementarySubstructure Y) : #B = ℵ₀ := by
    have : Infinite B := DimInvariant.inf (M := B) ht
    exact le_antisymm ((mk_le_of_injective B.subtype.injective).trans hy.le) (aleph0_le_mk B)
  obtain ⟨μ,du⟩ := existsDim ht cat hp hc U
  have em : μ = ℵ₀ := by
    apply le_antisymm ((bound du).trans (size U).le)
    by_contra! small
    obtain ⟨j,rfl⟩ := lt_aleph0.mp small
    have le : S (j+1) ≤ U := by
      intro x hx
      change x ∈ (U : Set Y)
      rw [hu]
      exact mem_iUnion.mpr ⟨j+1,hx⟩
    have := Nat.cast_le.mp (mono ht cat hp hc (inc le) (seq (j+1)).property du)
    omega
  subst μ
  refine ⟨Y,S,U,⟨iso⟩,sm,fun i => ⟨size _,(seq i).property⟩,hu,size _,du,?_⟩
  obtain ⟨b,hb,db⟩ := du
  exact (dimensionSaturation T ht cat hp hc U (size U) b hb).1.mp db

end Spectrum

open Spectrum
open private dimExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimAdd
open private primeIsolated from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimClass

theorem baldwinLachlan : baldwinLachlan_type.{u,v,w,r} := by
  intro L cnt T ht cat P _ _ _ hp n δ c hc
  change IsPrimeModel T P at hp
  have mor := morleyCategoricity.{u,v,w,r} T ht
  have h := mor.2.mp (mor.1.mp cat)
  have cl := ((morleyPointed.{u,v,w,w} T ht h).2 hp hc).2
  have small : ∀ (Y : Theory.ModelType.{u,v,w} T) (A : Set Y), A.Finite →
      Countable (TypesOver L A 1) := by
    intro Y A ha
    exact mk_le_aleph0_iff.mp (typesBoundOfTT (h.2.2.1 Y)
      (lift_le_aleph0.mpr (max_le h.2.1 le_rfl)) A
      (lift_le_aleph0.mpr (lt_aleph0_iff_set_finite.mpr ha).le) 1)
  obtain ⟨Y,hy,sy⟩ := SmallSat.build h.2.1 ht.2 small
  have : Infinite P := DimInvariant.inf (M := P) ht
  have sz : #P = ℵ₀ := le_antisymm
    ((mk_le_of_injective (hp.embeds Y).some.injective).trans hy.le) (aleph0_le_mk P)
  refine ⟨sz,?_,?_,?_⟩
  · intro M _ _ _
    obtain ⟨κ,a,ha,da⟩ := existsDim ht cat hp hc M
    refine ⟨⟨a,ha⟩,κ,?_,?_⟩
    · intro b hb μ
      constructor
      · exact fun db => dimInvariant T ht cat hp hc M b a hb ha μ κ db da
      rintro rfl
      obtain ⟨ν,dν⟩ := dimExists (((cl M).2 b hb).1) Subset.rfl
      exact (dimInvariant T ht cat hp hc M b a hb ha ν μ dν da) ▸ dν
    intro hm
    rw [← (dimensionSaturation T ht cat hp hc M hm a ha).1]
    exact ⟨fun eq => eq ▸ da, fun d => DimInvariant.unique da d⟩
  · intro M N _ _ _ _ _ _ κ μ dm dn
    refine ⟨?_,fun ⟨e⟩ => same ht cat hp hc e dm dn⟩
    rintro rfl
    obtain ⟨a,ha,da⟩ := dm
    obtain ⟨b,hb,db⟩ := dn
    obtain ⟨e,_⟩ := ((cl M).2 a ha).2.2.2 N b hb κ da db
    exact ⟨e⟩
  obtain ⟨ρ,dρ⟩ := dimExists (show StronglyMinimal δ c from hc) Subset.rfl
  have dp : SpectrumDim T δ c P ρ := ⟨c,rfl,dρ⟩
  have low (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (κ)
      (dm : SpectrumDim T δ c M κ) : ρ ≤ κ :=
    Spectrum.mono ht cat hp hc (hp.embeds M).some dp dm
  refine ⟨ρ,dρ,low,?_⟩
  rcases ((Spectrum.bound dp).trans sz.le).eq_or_lt with eq|lt
  · subst ρ
    have sp := (dimensionSaturation T ht cat hp hc P sz c rfl).1.mp dρ
    refine Or.inl ⟨rfl,(engelerRyllNardzewskiSvenonius T ht).1.mpr ?_,sp⟩
    intro m p
    obtain ⟨X,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
    obtain ⟨R,b,g,_,hb⟩ := BF.Good.many sp a (SmallSat.emptyGood ht.1 X P)
      (by simp [BF.Below,aleph0_pos])
    have eq : T.typeOf a = T.typeOf b := by
      apply SetLike.ext
      intro φ
      rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
      exact g a b hb _
    rw [eq]
    exact primeIsolated h hp b
  obtain ⟨k,rfl⟩ := lt_aleph0.mp lt
  obtain ⟨b,hb⟩ := (cl Y).1
  have big : SpectrumDim T δ c Y ℵ₀ :=
    ⟨b,hb,(dimensionSaturation T ht cat hp hc Y hy b hb).1.mpr sy⟩
  have chain := buildChain ht cat hp hc h Y hy big k dρ
  refine Or.inr ⟨k,rfl,chain,fun κ => ⟨?_,?_⟩⟩
  · rintro ⟨M,hm,dm⟩
    exact ⟨low M κ dm,(Spectrum.bound dm).trans hm.le⟩
  rintro ⟨lo,hi⟩
  rcases hi.eq_or_lt with rfl|lt'
  · exact ⟨Y,hy,big⟩
  obtain ⟨j,rfl⟩ := lt_aleph0.mp lt'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.mp lo)
  obtain ⟨Z,S,_,_,_,ds,_⟩ := chain
  exact ⟨Theory.ModelType.of T (S i),ds i⟩

end JointFoundations.FND03
