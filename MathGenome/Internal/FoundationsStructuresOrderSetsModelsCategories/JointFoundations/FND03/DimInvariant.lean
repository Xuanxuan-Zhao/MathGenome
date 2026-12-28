import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimInvariant
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimChain
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimAdd
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Clopen
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open Specs.JointFoundations.FND03
universe u v w r
namespace JointFoundations.FND03
namespace DimInvariant
variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ}
  {M N : Type w} [L.Structure M] [Nonempty M] [L.Structure N] [Nonempty N]
  {δ : TupleFormula L (n+1)}

open private dimGeometry from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DimAdd

lemma unique {b : Fin n → M} {k l : Cardinal.{w}} (a : HasDim δ b k)
    (d : HasDim δ b l) : k = l := by
  obtain ⟨h,_,B,hB,rfl⟩ := a
  obtain ⟨_,_,C,hC,rfl⟩ := d
  exact (dimGeometry h Subset.rfl).basisCardinal hB hC

lemma mapType [M ⊨ T] [N ⊨ T] (e : M ↪ₑ[L] N) (b : Fin n → M) :
    T.typeOf (e ∘ b) = T.typeOf b := by
  apply SetLike.ext
  intro φ
  simp only [Theory.CompleteType.mem_typeOf]
  exact e.map_formula _ _

lemma inf [M ⊨ T] (ht : CompleteWithInfiniteModel T) : Infinite M := by
  obtain ⟨ht,B,hb⟩ := ht
  have e : ElementarilyEquivalent L B M := by
    rw [ElementarilyEquivalent, ← ht.eq_complete_theory, ← ht.eq_complete_theory]
  exact e.infinite

lemma cut [M ⊨ T] [N ⊨ T] (ht : CompleteWithInfiniteModel T) (st : Stable T)
    (h : UnidimensionalHyp.{u,v,w} T) (e : M ↪ₑ[L] N) (b d : Fin n → M)
    {k l : ℕ} (a : HasDim δ (e ∘ b) k) (c : HasDim δ (e ∘ d) l) :
    ∃ i j : ℕ, HasDim δ b i ∧ HasDim δ d j ∧ (k : ℤ) - l = (i : ℤ) - j := by
  let S : L.ElementarySubstructure N := ⟨e.toEmbedding.toHom.range,
    (elementaryIffRange e.toEmbedding).mp (fun {_} φ t => e.map_formula φ t)⟩
  have one (x : Fin n → M) (m : ℕ) (hx : HasDim δ (e ∘ x) m) :
      ∃ i r : ℕ, HasDim δ x i ∧ m = i + r ∧
        IsGreatest {k | ElementarySteps S k ⊤} r := by
    obtain ⟨r,hr,gr⟩ := dimChain δ (e ∘ x) S h.2.1 (h.2.2.1 N)
      (fun A B => h.2.2.2 A B) (range_comp_subset_range x e) m hx
    have ad := dimAdd ht st hx.1 (Theory.ModelType.of T M) e x (fun φ => e.map_formula φ x)
    obtain ⟨μ,_,_,hm,_⟩ := ad.1
    have eq : (m : Cardinal.{w}) = μ + r := by
      simpa using ad.2 μ r m hm hr hx
    obtain ⟨i,rfl⟩ := lt_aleph0.mp (show μ < ℵ₀ from
      lt_of_le_of_lt (self_le_add_right _ _ : μ ≤ μ + r) (eq ▸ natCast_lt_aleph0))
    exact ⟨i,r,hm,Nat.cast_injective (R := Cardinal.{w}) (by rw [Nat.cast_add,eq]),gr⟩
  obtain ⟨i,r,hi,ei,gi⟩ := one b k a
  obtain ⟨j,s,hj,ej,gj⟩ := one d l c
  have := gi.unique gj
  exact ⟨i,j,hi,hj,by omega⟩


def Delta (T : L.Theory) (δ : TupleFormula L (n+1)) (b d : Fin n → M) (z : ℤ) : Prop :=
  ∃ (Y : Theory.ModelType.{u,v,w} T) (x y : Fin n → Y) (i j : ℕ),
    BF.Good L (range (fun t => (b t,x t)) ∪ range (fun t => (d t,y t))) ∧
    HasDim δ x i ∧ HasDim δ y j ∧ z = (i : ℤ) - j

lemma partialOfGood {R : Set (M × N)} (g : BF.Good L R) (A : Set M)
    (cov : ∀ x : A, ∃ y, (x.val,y) ∈ R) :
    ∃ f : A → N, IsPartialElementary L A f ∧ ∀ x : A, ∀ y, (x.val,y) ∈ R → f x = y := by
  choose f hf using cov
  exact ⟨f,fun _ a => g _ _ (fun i => hf (a i)),fun x _ h => (g.eq (hf x) h).mp rfl⟩

lemma deltaUnique [M ⊨ T] (ht : CompleteWithInfiniteModel T) (st : Stable T)
    (h : UnidimensionalHyp.{u,v,w} T) {b d : Fin n → M} {z z' : ℤ}
    (a : Delta T δ b d z) (a' : Delta T δ b d z') : z = z' := by
  let A := range b ∪ range d
  obtain ⟨S,ha,_,pr,_⟩ := existsPrimeAtomic.{u,v,w,w} h.2.1 (h.2.2.1 M) A
  let x : Fin n → S := fun i => inclusion ha ⟨b i,.inl ⟨i,rfl⟩⟩
  let y : Fin n → S := fun i => inclusion ha ⟨d i,.inr ⟨i,rfl⟩⟩
  have one (v : ℤ) (hv : Delta T δ b d v) :
      ∃ i j : ℕ, HasDim δ x i ∧ HasDim δ y j ∧ v = (i : ℤ) - j := by
    obtain ⟨Y,p,q,k,l,g,hp,hq,rfl⟩ := hv
    obtain ⟨f,hf,ef⟩ := partialOfGood g A (by
      rintro ⟨_,⟨i,rfl⟩|⟨i,rfl⟩⟩
      · exact ⟨p i,.inl ⟨i,rfl⟩⟩
      · exact ⟨q i,.inr ⟨i,rfl⟩⟩)
    obtain ⟨e,he⟩ := pr Y f hf
    have ep : e ∘ x = p := funext fun i => (he _).trans (ef _ _ (.inl ⟨i,rfl⟩))
    have eq : e ∘ y = q := funext fun i => (he _).trans (ef _ _ (.inr ⟨i,rfl⟩))
    rw [← ep] at hp
    rw [← eq] at hq
    exact cut ht st h e x y hp hq
  obtain ⟨i,j,hi,hj,rfl⟩ := one z a
  obtain ⟨k,l,hk,hl,rfl⟩ := one z' a'
  rw [Nat.cast_injective (R := Cardinal.{w}) (unique hi hk),
    Nat.cast_injective (R := Cardinal.{w}) (unique hj hl)]


/-- A minimal compact subsystem has an isolated point by Baire.
The positive orbit of that point is dense in the subsystem. -/
lemma periodic {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {K : Set X} (hc : IsClosed K) (hn : K.Nonempty) (ct : K.Countable)
    {f : X → X} (hf : Continuous f) (hm : MapsTo f K K) :
    ∃ x ∈ K, ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  let C := {s : Set X | IsClosed s ∧ s.Nonempty ∧ MapsTo f s s}
  have chain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ C, ∀ s ∈ c, lb ⊆ s := by
    intro c h g e
    have := e.to_subtype
    refine ⟨⋂ s : c, s.val,⟨isClosed_iInter (fun s => (h s.property).1),?_,?_⟩,
      fun s hs => iInter_subset _ (⟨s,hs⟩ : c)⟩
    · apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · intro a b
        rcases g.total a.property b.property with ab|ba
        · exact ⟨a,Subset.rfl,ab⟩
        · exact ⟨b,ba,Subset.rfl⟩
      · exact fun s => (h s.property).2.1
      · exact fun s => (h s.property).1.isCompact
      · exact fun s => (h s.property).1
    · intro x hx
      exact mem_iInter.mpr fun s => (h s.property).2.2 (mem_iInter.mp hx s)
  obtain ⟨s,sk,⟨cs,ns,ms⟩,mi⟩ := zorn_superset_nonempty C chain K ⟨hc,hn,hm⟩
  have := ns.to_subtype
  have := (ct.mono sk).to_subtype
  have := isCompact_iff_compactSpace.mp cs.isCompact
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun p : s => {p}) (fun _ => isClosed_singleton) (eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p,rfl⟩)
  have ey : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst x
  have op : IsOpen ({y} : Set s) := by
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)
  obtain ⟨U,ou,eu⟩ := isOpen_induced_iff.mp op
  let a := fun i : ℕ => f^[i] (f y)
  have sub : range a ⊆ s := range_subset_iff.mpr fun i => ms.iterate i (ms y.property)
  have full : s ⊆ closure (range a) := by
    apply mi _ (closure_minimal sub cs)
    refine ⟨isClosed_closure,(range_nonempty a).mono subset_closure, MapsTo.closure ?_ hf⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,Function.iterate_succ_apply' f i _⟩
  have uy : y.val ∈ U := show y ∈ Subtype.val ⁻¹' U by rw [eu]; exact mem_singleton _
  obtain ⟨_,hu,i,rfl⟩ := mem_closure_iff.mp (full y.property) U ou uy
  have he : (⟨a i,sub ⟨i,rfl⟩⟩ : s) ∈ Subtype.val ⁻¹' U := hu
  rw [eu] at he
  exact ⟨y,sk y.property,i+1,Nat.succ_pos _,congrArg Subtype.val (show _ = y from he)⟩


abbrev Pattern (L : Language.{u,v}) (n : ℕ) := L.Formula (Fin n ⊕ Fin n) → Bool

noncomputable def profile (L : Language.{u,v}) [L.Structure M] (x y : Fin n → M) :
    Pattern L n := fun φ => {a | φ.Realize (Sum.elim a y)}.boolIndicator x

omit [Nonempty M] in
lemma profile_iff (x y : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin n)) :
    profile L x y φ = true ↔ φ.Realize (Sum.elim x y) :=
  (mem_iff_boolIndicator _ _).symm

lemma profileCover {I : Type} (b : I → Fin n → M) {A : Set M}
    (ha : ∀ i, range (b i) ⊆ A) :
    ∃ f : TypesOver L A n → I → Pattern L n, IsClosed (range f) ∧
      ∀ x : Fin n → M, f ((namedTheory L A).typeOf x) = fun i => profile L x (b i) := by
  let t (i : I) (j : Fin n) : A := ⟨b i j,ha i ⟨j,rfl⟩⟩
  let U (i : I) (φ : L.Formula (Fin n ⊕ Fin n)) :=
    typeBasic (namedTheory L A) (localInstance φ (t i))
  let f := fun p : TypesOver L A n => fun i φ => (U i φ).boolIndicator p
  have co : Continuous f := continuous_pi fun i => continuous_pi fun φ =>
    (continuous_boolIndicator_iff_isClopen _).mpr (typeBasic_clopen _ _)
  refine ⟨f,(isCompact_range co).isClosed,?_⟩
  intro x
  funext i φ
  apply Bool.eq_iff_iff.mpr
  rw [profile_iff]
  change (U i φ).boolIndicator _ = true ↔ _
  rw [← mem_iff_boolIndicator]
  unfold U
  rw [typeOf_mem_typeBasic,localInstance]
  refine (variablesToNames (L := L) x default _).trans ?_
  change Formula.Realize (φ.relabel _) _ ↔ _
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (funext fun j => by cases j <;> rfl))

omit [Nonempty M] [Nonempty N] in
lemma goodPair {x y : Fin n → M} {z t : Fin n → N}
    (he : ∀ φ : L.Formula (Fin n ⊕ Fin n),
      φ.Realize (Sum.elim x y) ↔ φ.Realize (Sum.elim z t)) :
    BF.Good L (range (fun i => (x i,z i)) ∪ range (fun i => (y i,t i))) := by
  intro k a b hab ψ
  have ex (i : Fin k) : ∃ j, Sum.elim x y j = a i ∧ Sum.elim z t j = b i := by
    rcases hab i with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨.inl j,Prod.mk.inj h⟩
    · exact ⟨.inr j,Prod.mk.inj h⟩
  choose f hf using ex
  have hh := he (ψ.relabel f)
  rwa [Formula.realize_relabel,Formula.realize_relabel,
    show Sum.elim x y ∘ f = a from funext fun i => (hf i).1,
    show Sum.elim z t ∘ f = b from funext fun i => (hf i).2] at hh


/-- Record all joint formulas with successive translates of b₀. The closure of
these records is countable by total transcendence, since each record in the
closure comes from a type over M. A periodic record restricts to the two
endpoint tuples, where saturation realizes it inside M. -/
lemma repeatPair [M ⊨ T] (h : UnidimensionalHyp.{u,v,w} T) (hm : #M = ℵ₀)
    (sat : IsSaturated L M (ℵ₀ : Cardinal.{0})) (b : ℕ → Fin n → M)
    (iso : IsIsolatedType (T.typeOf (b 0))) (g : M ≃[L] M)
    (step : ∀ i, b (i+1) = g ∘ b i) :
    ∃ k : ℕ, 0 < k ∧ ∃ x : Fin n → M, T.typeOf x = T.typeOf (b 0) ∧
      profile L x (b 0) = profile L x (b k) := by
  let D := {x : Fin n → M // T.typeOf x = T.typeOf (b 0)}
  have : Nonempty D := ⟨⟨b 0,rfl⟩⟩
  let F := fun x : D => fun i => profile L x.val (b i)
  let shift := fun y : ℕ → Pattern L n => fun i => y (i+1)
  have co : Continuous shift := continuous_pi fun i => continuous_apply _
  have maps : MapsTo shift (range F) (range F) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨g.symm ∘ x.val,(mapType g.symm.toElementaryEmbedding x.val).trans x.property⟩,?_⟩
    funext i φ
    apply Bool.eq_iff_iff.mpr
    change profile L (g.symm ∘ x.val) (b i) φ = true ↔ profile L x.val (b (i+1)) φ = true
    rw [profile_iff,profile_iff,step]
    have he := g.toElementaryEmbedding.map_formula φ (Sum.elim (g.symm ∘ x.val) (b i))
    refine he.symm.trans (iff_of_eq (congrArg φ.Realize ?_))
    funext j
    cases j <;> simp
  have ct : (closure (range F)).Countable := by
    obtain ⟨f,cf,hf⟩ := profileCover (L := L) b (A := univ) (fun i => subset_univ _)
    have : Countable (TypesOver L (univ : Set M) n) :=
      mk_le_aleph0_iff.mp (typesBoundOfTT (h.2.2.1 M)
        (lift_le_aleph0.mpr (max_le h.2.1 le_rfl)) _
        (lift_le_aleph0.mpr ((mk_set_le _).trans hm.le)) n)
    have sub : range F ⊆ range f := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,hf x.val⟩
    exact (countable_range f).mono (closure_minimal sub cf)
  obtain ⟨y,hy,k,hk,ey⟩ := periodic isClosed_closure
    ((range_nonempty F).mono subset_closure) ct co (maps.closure co)
  have rep : y 0 = y k := by
    have e (j i : ℕ) : shift^[j] y i = y (i+j) := by
      induction j generalizing i with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (ih (i+1)).trans (congrArg y (by omega))
    simpa [ey] using e k 0
  let A := range (b 0) ∪ range (b k)
  let idx := fun t : Bool => if t then k else 0
  obtain ⟨f,cf,hf⟩ := profileCover (L := L) (b ∘ idx) (A := A) (by
    intro i
    cases i
    · exact subset_union_left
    · exact subset_union_right)
  let proj := fun p : ℕ → Pattern L n => p ∘ idx
  have pm : MapsTo proj (range F) (range f) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hf x.val⟩
  obtain ⟨q,eq⟩ := pm.closure_left (continuous_pi fun _ => continuous_apply _) cf hy
  obtain ⟨x,rfl⟩ := sat.realizeTuple A (by simp) n q
  rw [hf] at eq
  have e0 : profile L x (b 0) = y 0 := congrFun eq false
  have ek : profile L x (b k) = y k := congrFun eq true
  refine ⟨k,hk,x,?_,e0.trans (rep.trans ek.symm)⟩
  obtain ⟨φ,hφ⟩ := iso
  have test (a : Fin n → M) :
      profile L a (b 0) (φ.relabel Sum.inl) = true ↔ T.typeOf a = T.typeOf (b 0) := by
    rw [profile_iff,Formula.realize_relabel]
    change φ.Realize a ↔ _
    rw [← typeOf_mem_typeBasic T, typeBasic_eq,hφ]
    rfl
  apply (test x).mp
  rw [e0]
  have sub : range F ⊆ {p | p 0 (φ.relabel Sum.inl) = true} :=
    range_subset_iff.mpr fun a => (test a.val).mpr a.property
  exact closure_minimal sub (isClosed_eq
    ((continuous_apply _).comp (continuous_apply _)) continuous_const) hy


omit [Nonempty M] in
lemma witness [N ⊨ T] {x y : Fin n → M} {z t : Fin n → N}
    (he : profile L x y = profile L z t)
    {i j : ℕ} (hz : HasDim δ z i) (ht : HasDim δ t j) :
    Delta T δ x y ((i : ℤ) - j) := by
  refine ⟨Theory.ModelType.of T N,z,t,i,j,goodPair (N := N) ?_,hz,ht,rfl⟩
  intro φ
  exact (profile_iff x y φ).symm.trans ((iff_of_eq (congrArg (fun p : Pattern L n => p φ = true) he)).trans (profile_iff z t φ))

omit [Nonempty M] [Nonempty N] in
lemma profileMap (e : M ↪ₑ[L] N) (x y : Fin n → M) :
    profile L (e ∘ x) (e ∘ y) = profile L x y := by
  funext φ
  apply Bool.eq_iff_iff.mpr
  rw [profile_iff,profile_iff,← e.map_formula φ (Sum.elim x y)]
  exact iff_of_eq (congrArg φ.Realize (funext fun j => by cases j <;> rfl))

variable [Countable L.Symbols] {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T]
  {c : Fin n → P}

lemma finiteBase [M ⊨ T] (ht : CompleteWithInfiniteModel T)
    (cat : ∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn T κ)
    (h : UnidimensionalHyp.{u,v,w} T) (hp : IsPrimeModel T P) (hc : StronglyMinimal δ c)
    (nc : ¬ CategoricalIn T (ℵ₀ : Cardinal.{max u v})) (A : Set M) (fa : A.Finite) :
    ∃ (S : L.ElementarySubstructure M) (_ : A ⊆ (S : Set M)),
      ∀ x : Fin n → S, T.typeOf x = T.typeOf c → ∃ i : ℕ, HasDim δ x i := by
  obtain ⟨S,ha,sz,pr,_⟩ := existsPrimeAtomic.{u,v,w,w} h.2.1 (h.2.2.1 M) A
  have : Infinite S := inf (M := S) ht
  have sm : #S = ℵ₀ := by
    apply le_antisymm _ (aleph0_le_mk S)
    exact sz.trans ((add_le_add_left (lt_aleph0_iff_set_finite.mpr fa).le _).trans
      (by simp))
  have := fa.to_subtype
  refine ⟨S,ha,fun x hx => (dimensionSaturation T ht cat hp hc S sm x hx).2 nc
    (range (inclusion ha)) (finite_range _) ?_⟩
  intro Y _ _ f hf
  let j : A → range (inclusion ha) := fun a => ⟨inclusion ha a,a,rfl⟩
  have good : IsPartialElementary L A (f ∘ j) := by
    intro k a φ
    exact (S.subtype.map_formula φ (inclusion ha ∘ a)).trans (hf k (j ∘ a) φ)
  obtain ⟨e,he⟩ := pr Y _ good
  refine ⟨e,?_⟩
  rintro ⟨_,a,rfl⟩
  exact he a


/-- Compute all differences in a single model prime over the finite segment
and the extra tuple. Equal endpoint profiles force equal endpoint dimensions. -/
lemma telescope [M ⊨ T] (ht : CompleteWithInfiniteModel T) (st : Stable T)
    (cat : ∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn T κ)
    (h : UnidimensionalHyp.{u,v,w} T) (hp : IsPrimeModel T P) (hc : StronglyMinimal δ c)
    (nc : ¬ CategoricalIn T (ℵ₀ : Cardinal.{max u v}))
    (b : ℕ → Fin n → M) (hb : ∀ i, T.typeOf (b i) = T.typeOf c)
    (z : ℤ) (steps : ∀ i, Delta T δ (b i) (b (i+1)) z)
    (k : ℕ) (hk : 0 < k) (x : Fin n → M) (hx : T.typeOf x = T.typeOf (b 0))
    (eq : profile L x (b 0) = profile L x (b k)) : z = 0 := by
  let A := range x ∪ ⋃ i ∈ Iic k, range (b i)
  have fa : A.Finite := (finite_range _).union ((finite_Iic k).biUnion (fun _ _ => finite_range _))
  obtain ⟨S,ha,fin⟩ := finiteBase ht cat h hp hc nc A fa
  let y : Fin n → S := fun j => ⟨x j,ha (.inl ⟨j,rfl⟩)⟩
  let d (i : ℕ) (hi : i ≤ k) (j : Fin n) : S :=
    ⟨b i j,ha (.inr (mem_iUnion₂.mpr ⟨i,hi,⟨j,rfl⟩⟩))⟩
  obtain ⟨m,hm⟩ := fin y ((mapType S.subtype y).symm.trans (hx.trans (hb 0)))
  choose a ha' using fun i hi => fin (d i hi) ((mapType S.subtype (d i hi)).symm.trans (hb i))
  have e (i : ℕ) (hi : i ≤ k) : (a 0 hk.le : ℤ) - a i hi = i * z := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ii : i ≤ k := by omega
      have w := witness (T := T) (profileMap S.subtype (d i ii) (d (i+1) hi))
        (ha' i ii) (ha' (i+1) hi)
      have he := deltaUnique ht st h (steps i) w
      rw [Nat.cast_succ,add_mul,one_mul,← ih ii]
      omega
  have p := witness (T := T) (profileMap S.subtype y (d 0 hk.le)) hm (ha' 0 hk.le)
  have q := witness (T := T) (N := S) (eq.trans (profileMap S.subtype y (d k le_rfl)))
    hm (ha' k le_rfl)
  have same := deltaUnique ht st h p q
  have zero : (k : ℤ) * z = 0 := by rw [← e k le_rfl]; omega
  exact (mul_eq_zero.mp zero).resolve_left (by omega)


omit [Countable L.Symbols] in
lemma automorphism [M ⊨ T] (sat : IsSaturated L M (ℵ₀ : Cardinal.{0})) (hm : #M = ℵ₀)
    {a b : Fin n → M} (he : T.typeOf a = T.typeOf b) :
    ∃ g : M ≃[L] M, g ∘ a = b := by
  have good : BF.Good L (range fun i => (a i,b i)) := by
    intro m x y h φ
    choose f hf using h
    have eq : (φ.relabel f).Realize a ↔ (φ.relabel f).Realize b := by
      rw [← Theory.CompleteType.formula_mem_typeOf (T := T),
        ← Theory.CompleteType.formula_mem_typeOf (T := T),he]
    rwa [Formula.realize_relabel,Formula.realize_relabel,
      show a ∘ f = x from funext fun i => (Prod.mk.inj (hf i)).1,
      show b ∘ f = y from funext fun i => (Prod.mk.inj (hf i)).2] at eq
  obtain ⟨f,hf,ef⟩ := partialOfGood good (range a) (by
    rintro ⟨_,i,rfl⟩
    exact ⟨b i,i,rfl⟩)
  obtain ⟨g,hg⟩ := hf.extendEquiv sat sat (by simp [hm]) (by simp [hm])
    (by simp)
  exact ⟨g,funext fun i => (hg ⟨a i,i,rfl⟩).trans (ef _ _ ⟨i,rfl⟩)⟩

omit [Countable L.Symbols] in
lemma copyPair [M ⊨ T] [N ⊨ T] (ht : T.IsComplete)
    (sat : IsSaturated L N (ℵ₀ : Cardinal.{0})) (a d : Fin n → M) :
    ∃ x y : Fin n → N, T.typeOf x = T.typeOf a ∧ T.typeOf y = T.typeOf d ∧
      profile L x y = profile L a d := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  obtain ⟨R,t,g,_,r⟩ := BF.Good.many sat (Sum.elim a d ∘ e.symm)
    (SmallSat.emptyGood ht M N) (by simp [BF.Below,aleph0_pos])
  let x := t ∘ e ∘ Sum.inl
  let y := t ∘ e ∘ Sum.inr
  have rel (i : Fin n ⊕ Fin n) : (Sum.elim a d i,Sum.elim x y i) ∈ R := by
    have h := r (e i)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at h
    cases i <;> exact h
  refine ⟨x,y,SetLike.ext fun φ => ?_,SetLike.ext fun φ => ?_,?_⟩
  · rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
    exact (g a x (fun i => rel (.inl i)) _).symm
  · rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
    exact (g d y (fun i => rel (.inr i)) _).symm
  funext φ
  apply Bool.eq_iff_iff.mpr
  rw [profile_iff,profile_iff]
  exact (g.all _ _ rel _).symm

lemma finiteEqual [M ⊨ T] [N ⊨ T] (ht : CompleteWithInfiniteModel T)
    (cat : ∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn T κ)
    (h : UnidimensionalHyp.{u,v,w} T) (hp : IsPrimeModel T P) (hc : StronglyMinimal δ c)
    (nc : ¬ CategoricalIn T (ℵ₀ : Cardinal.{max u v}))
    (sat : IsSaturated L N (ℵ₀ : Cardinal.{0})) (hn : #N = ℵ₀)
    (a d : Fin n → M) (ha : T.typeOf a = T.typeOf c) (hd : T.typeOf d = T.typeOf c)
    {i j : ℕ} (hi : HasDim δ a i) (hj : HasDim δ d j) : i = j := by
  obtain ⟨x,y,hx,hy,pr⟩ := copyPair ht.1 sat a d
  obtain ⟨g,eg⟩ := automorphism sat hn ((hx.trans ha).trans (hy.trans hd).symm)
  let b : ℕ → Fin n → N := Nat.rec x (fun _ t => g ∘ t)
  have step (m : ℕ) : b (m+1) = g ∘ b m := rfl
  have hb (m) : T.typeOf (b m) = T.typeOf c := by
    induction m with
    | zero => exact hx.trans ha
    | succ m ih => exact (mapType g.toElementaryEmbedding (b m)).trans ih
  have he (m) : profile L (b m) (b (m+1)) = profile L a d := by
    induction m with
    | zero => exact (congrArg (profile L x) eg).trans pr
    | succ m ih => exact (profileMap g.toElementaryEmbedding (b m) (b (m+1))).trans ih
  have iso : IsIsolatedType (T.typeOf (b 0)) := by
    rw [hb]
    exact ((morleyPointed.{u,v,w,w} T ht h).2 hp hc).1
  obtain ⟨k,hk,t,ht',et⟩ := repeatPair h hn sat b iso g step
  have st : Stable T := by
    obtain ⟨κ,hκ,catκ⟩ := cat
    exact ⟨ℵ₀,omegaStable_of_categorical T ht κ hκ catκ⟩
  have := telescope ht st cat h hp hc nc b hb ((i : ℤ) - j)
    (fun m => witness (he m) hi hj) k hk t ht' et
  omega


end DimInvariant
open DimInvariant

/-- Independence of the parameter in the dimension spectrum, FND03-D03-03. -/
theorem dimInvariant : dimInvariant_type.{u,v,w,r} := by
  intro L cnt T ht cat P _ _ _ hp n δ c hc M _ _ _ b d hb hd κ μ hk hm
  have mor := morleyCategoricity.{u,v,w,r} T ht
  have h := mor.2.mp (mor.1.mp cat)
  have cl := (((morleyPointed.{u,v,w,w} T ht h).2 hp hc).2 M).2
  have : Infinite M := DimInvariant.inf (M := M) ht
  rcases (aleph0_le_mk M).eq_or_lt with size|big
  case inr =>
    exact (unique hk ((cl b hb).2.2.1 big)).trans (unique ((cl d hd).2.2.1 big) hm)
  have sm := size.symm
  have sb := (dimensionSaturation T ht cat hp hc M sm b hb).1
  have sd := (dimensionSaturation T ht cat hp hc M sm d hd).1
  by_cases sat : IsSaturated L M (ℵ₀ : Cardinal.{0})
  · exact (unique hk (sb.mpr sat)).trans (unique (sd.mpr sat) hm)
  have small : ∀ (Y : Theory.ModelType.{u,v,w} T) (A : Set Y), A.Finite →
      Countable (TypesOver L A 1) := by
    intro Y A ha
    exact mk_le_aleph0_iff.mp (typesBoundOfTT (h.2.2.1 Y)
      (lift_le_aleph0.mpr (max_le h.2.1 le_rfl)) A
      (lift_le_aleph0.mpr (lt_aleph0_iff_set_finite.mpr ha).le) 1)
  obtain ⟨Y,hy,sy⟩ := SmallSat.build h.2.1 ht.2 small
  have nc : ¬ CategoricalIn T (ℵ₀ : Cardinal.{max u v}) := by
    intro cc
    have iso := (engelerRyllNardzewskiSvenonius T ht).1.mp cc
    have : Countable M := mk_le_aleph0_iff.mp sm.le
    have : Countable Y := mk_le_aleph0_iff.mp hy.le
    obtain ⟨e⟩ := atomic_iso (M := Y) (N := M) ht.1 (fun i a => iso i (T.typeOf a))
      (fun i a => iso i (T.typeOf a))
    exact sat (DimSat.satIso e sy)
  have fin {a : Fin n → M} {ν} (ha : HasDim δ a ν)
      (s : HasDim δ a ℵ₀ ↔ IsSaturated L M (ℵ₀ : Cardinal.{0})) : ν < ℵ₀ := by
    obtain ⟨B,_,rfl⟩ := ha.2.2
    exact lt_of_le_of_ne ((mk_set_le B).trans sm.le) fun he => sat (s.mp (he ▸ ha))
  obtain ⟨i,rfl⟩ := lt_aleph0.mp (fin hk sb)
  obtain ⟨j,rfl⟩ := lt_aleph0.mp (fin hm sd)
  exact congrArg Nat.cast (finiteEqual ht cat h hp hc nc sy hy b d hb hd hk hm)

end JointFoundations.FND03

