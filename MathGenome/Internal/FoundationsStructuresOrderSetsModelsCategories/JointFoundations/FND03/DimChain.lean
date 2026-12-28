import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimChain
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pair
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_03
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z
namespace JointFoundations.FND03
open private isoHull tupleSingle from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
open private algebraicPack from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
variable {L : Language.{u,v}} {N : Type w} [L.Structure N] [Nonempty N]
  {n : ℕ} (δ : TupleFormula L (n+1)) (b : Fin n → N) (M : L.ElementarySubstructure N)

private lemma locusInfinite (h : StronglyMinimal δ b) (hb : range b ⊆ (M : Set N)) :
    (unarySolutions δ b ∩ (M : Set N)).Infinite := by
  let a : Fin n → M := fun i => ⟨b i,hb ⟨i,rfl⟩⟩
  intro hf
  have fin : (unarySolutions δ a).Finite := by
    apply (hf.preimage M.subtype.injective.injOn).subset
    intro x hx
    refine ⟨?_,x.property⟩
    change δ.Realize (Fin.cons (M.subtype x) (M.subtype ∘ a))
    rw [← Fin.comp_cons,M.subtype.map_formula]
    exact hx
  exact h.1 ((finiteSolutions_image L M.subtype δ a fin) ▸
    (fin.image M.subtype) : (unarySolutions δ (M.subtype ∘ a)).Finite)

omit [Nonempty N] in
private lemma unaryDef {A : Set N} {E : Set (Fin 1 → N)} (he : A.Definable L E) :
    ∃ (k : ℕ) (ψ : TupleFormula L (k+1)) (d : Fin k → N), range d ⊆ A ∧
      ∀ y, y ∈ unarySolutions ψ d ↔ (fun _ => y) ∈ E := by
  classical
  obtain ⟨F,hF,hD⟩ := definable_iff_finitely_definable.mp he
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hD
  let e := Fintype.equivFin ↥F
  let d := (Subtype.val : ↥F → N) ∘ e.symm
  refine ⟨_,φ.relabel (Sum.elim (fun i => (e i).succ) (fun _ => 0)),d,
    range_subset_iff.mpr (fun i => hF (e.symm i).property),?_⟩
  intro y
  change (φ.relabel _).Realize (Fin.cons y d) ↔ φ.Realize _
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp [d]

private lemma cutAlg {A : Set N} (hb : range b ⊆ A)
    {k : ℕ} (ψ : TupleFormula L (k+1)) (d : Fin k → N) (hd : range d ⊆ A)
    {x : N} (hx : x ∈ unarySolutions δ b ∩ unarySolutions ψ d)
    (hf : (unarySolutions δ b ∩ unarySolutions ψ d).Finite) : x ∈ acl L A := by
  let p : L.Formula (Option (Fin n ⊕ Fin k)) :=
    δ.relabel (Fin.cons none (some ∘ Sum.inl)) ⊓ ψ.relabel (Fin.cons none (some ∘ Sum.inr))
  let a := Sum.elim b d
  have eq : {y | p.Realize (fun i => i.elim y a)} = unarySolutions δ b ∩ unarySolutions ψ d := by
    ext y
    have hl : (fun i : Option (Fin n ⊕ Fin k) => i.elim y a) ∘
        Fin.cons none (some ∘ Sum.inl) = Fin.cons y b := by
      funext i; cases i using Fin.cases <;> simp [a]
    have hr : (fun i : Option (Fin n ⊕ Fin k) => i.elim y a) ∘
        Fin.cons none (some ∘ Sum.inr) = Fin.cons y d := by
      funext i; cases i using Fin.cases <;> simp [a]
    simp only [p,mem_ofPred_eq,Formula.realize_inf,Formula.realize_relabel,hl,hr]
    rfl
  apply algebraicPack p a
  · rintro (i|i)
    · exact hb ⟨i,rfl⟩
    · exact hd ⟨i,rfl⟩
  · exact (show x ∈ {y | p.Realize (fun i => i.elim y a)} by rw [eq]; exact hx)
  · rw [eq]; exact hf

theorem genericNonisolated :
  StronglyMinimal δ b → range b ⊆ (M : Set N) →
  ∀ (A : Set N), (M : Set N) ⊆ A → ∀ x ∈ unarySolutions δ b, x ∉ acl L A →
    ¬ IsIsolatedType (tupleTypeOver L A (fun _ : Fin 1 => x)) := by
  intro h hb A hM x hx ha hi
  obtain ⟨E,he,hs,hm⟩ := (isoHull _).mp hi
  obtain ⟨k,ψ,d,hd,eq⟩ := unaryDef he
  have co := h.inExtension (ElementaryEmbedding.refl L N) ψ d
  rcases co with hf|hf
  · exact ha (cutAlg δ b (hb.trans hM) ψ d hd ⟨hx,(eq x).mpr (hs rfl)⟩ hf)
  obtain ⟨y,⟨hy,hym⟩,hn⟩ := ((locusInfinite δ b M h hb).sdiff hf).nonempty
  have hyE := (eq y).mp (by by_contra hn'; exact hn ⟨hy,hn'⟩)
  have hyA := hM hym
  have hyx : x ≠ y := fun e => ha (subset_acl L A (e.symm ▸ hyA))
  apply hm _ (tupleSingle (L := L) (fun _ : Fin 1 => y) (fun _ => hyA)).compl _ hyE rfl
  rintro _ rfl heq
  exact hyx (congrFun heq 0)

theorem primePrefix :
  L.card ≤ ℵ₀ → IsTotallyTranscendental L N →
  StronglyMinimal δ b → range b ⊆ (M : Set N) →
  ∀ I : Set N, I ⊆ unarySolutions δ b →
    ClIndependent (fun X => acl L (X ∪ (M : Set N)) ∩ unarySolutions δ b) I →
    let A := I ∪ (M : Set N)
    ∃ (P : L.ElementarySubstructure N) (hA : A ⊆ (P : Set N)), #P ≤ #A + ℵ₀ ∧
      (∀ (Q : Type z) [L.Structure Q] [Nonempty Q] (f : A → Q),
        IsPartialElementary L A f →
        ∃ e : P ↪ₑ[L] Q, ∀ x : A, e (inclusion hA x) = f x) ∧
      (∀ k (a : Fin k → P), IsIsolatedType (tupleTypeOver L A (Subtype.val ∘ a))) ∧
      let D := unarySolutions δ b ∩ (P : Set N)
      ClBasis (fun X => acl L (X ∪ (M : Set N)) ∩ D) D I := by
  intro hL ht h hb I hi hind A
  obtain ⟨P,hA,hsize,hp,hat⟩ := existsPrimeAtomic.{u,v,w,z} hL ht A
  refine ⟨P,hA,hsize,hp,hat,fun x hx => ⟨hi hx,hA (.inl hx)⟩,
    fun x hx hc => hind x hx ⟨hc.1,hc.2.1⟩,?_⟩
  intro x hx
  refine ⟨?_,hx⟩
  by_contra hn
  exact genericNonisolated δ b M h hb A subset_union_right x hx.1 hn
    (hat 1 (fun _ => ⟨x,hx.2⟩))

private abbrev NoPair (L : Language.{u,v}) (N : Type w) [L.Structure N] [Nonempty N] :=
  ∀ (S T : L.ElementarySubstructure N) (e : S ↪ₑ[L] T)
    (i j : ℕ) (φ : L.Formula (Fin i ⊕ Fin j)) (a : Fin j → S), ¬ IsVaughtPair e φ a

private lemma newPoint (h : StronglyMinimal δ b) (nv : NoPair L N)
    {S T : L.ElementarySubstructure N} (hb : range b ⊆ (S : Set N)) (lt : S < T) :
    ∃ x ∈ unarySolutions δ b, x ∈ T ∧ x ∉ S := by
  by_contra! bad
  let e : S ↪ₑ[L] T := ⟨inclusion lt.le,fun {_} φ t =>
    (T.subtype.map_formula φ (inclusion lt.le ∘ t)).symm.trans (S.subtype.map_formula φ t)⟩
  let a : Fin n → S := fun i => ⟨b i,hb ⟨i,rfl⟩⟩
  let φ : L.Formula (Fin 1 ⊕ Fin n) := δ.relabel (Fin.cons (.inl 0) Sum.inr)
  have eq (P : L.ElementarySubstructure N) (c : Fin n → P) (hc : P.subtype ∘ c = b)
      (t : Fin 1 → P) : t ∈ formulaFiber φ c ↔ (t 0).val ∈ unarySolutions δ b := by
    change φ.Realize (Sum.elim t c) ↔ δ.Realize (Fin.cons (P.subtype (t 0)) b)
    unfold φ
    rw [Formula.realize_relabel,← hc,← Fin.comp_cons,P.subtype.map_formula]
    have eq' : Sum.elim t c ∘ Fin.cons (Sum.inl 0 : Fin 1 ⊕ Fin n) Sum.inr =
        Fin.cons (t 0) c := by funext i; cases i using Fin.cases <;> simp
    rw [eq']
  apply nv S T e 1 n φ a
  refine ⟨?_,?_,Subset.antisymm ?_ ?_⟩
  · intro sur
    apply lt.not_ge
    intro x hx
    obtain ⟨y,hy⟩ := sur ⟨x,hx⟩
    exact (show y.val = x from congrArg Subtype.val hy) ▸ y.property
  · intro fin
    apply locusInfinite δ b S h hb
    apply (fin.image (fun t => (t 0).val)).subset
    rintro x ⟨hx,hs⟩
    exact ⟨fun _ => ⟨x,hs⟩,(eq S a rfl _).mpr hx,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (eq T _ rfl (e ∘ t)).mpr ((eq S a rfl _).mp ht)
  · intro t ht
    have hd := (eq T (e ∘ a) rfl t).mp ht
    refine ⟨fun _ => ⟨_,bad _ hd (t 0).property⟩,(eq S a rfl _).mpr hd,?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    rfl

private lemma closedModel (A : Set N) (ha : A ⊆ (M : Set N)) :
    acl L A ⊆ (M : Set N) := by
  intro x hx
  obtain ⟨y,rfl⟩ := acl_subset_range L M.subtype A (fun y hy => ⟨⟨y,ha hy⟩,rfl⟩) hx
  exact y.property

private abbrev relCl (X : Set N) := acl L (X ∪ (M : Set N)) ∩ unarySolutions δ b

private lemma geometryOn (h : StronglyMinimal δ b) (hb : range b ⊆ (M : Set N)) :
    IsPregeometryOn (unarySolutions δ b) (relCl δ b M) := by
  obtain ⟨bd,ex,mo,idem,fin,sw⟩ := aclPregeometry h M hb
  refine ⟨fun {_} _ => bd _,fun {_} => ex _,?_,?_,fun _ _ hy => sw _ _ _ hy⟩
  · intro X Y _ _ sub
    exact (mo sub).trans (idem Y).subset
  · intro X x _ hx
    obtain ⟨F,hf,hs,hm⟩ := (fin X x).mp hx
    exact ⟨F,hs,hf,hm⟩

private lemma addPoint {α : Type*} {D : Set α} {cl : Set α → Set α}
    (g : IsPregeometryOn D cl) {B : Set α} (bd : B ⊆ D) (bi : ClIndependent cl B)
    {x : α} (hx : x ∈ D) (hn : x ∉ cl B) : ClIndependent cl (insert x B) := by
  intro y hy dep
  apply hn
  rcases mem_insert_iff.mp hy with rfl | hyB
  · exact g.mono (by grind) bd dep
  have small : B \ {y} ⊆ D := sdiff_subset.trans bd
  have rel : y ∈ cl (insert x (B \ {y})) :=
    g.mono (by grind) (insert_subset hx small) dep
  have rev := g.exchange small (bd hyB) hx rel (bi y hyB)
  exact g.mono (insert_subset hyB sdiff_subset) bd rev

private lemma chainPoints (h : StronglyMinimal δ b) (hb : range b ⊆ (M : Set N))
    (nv : NoPair L N) {k : ℕ} {S : L.ElementarySubstructure N}
    (c : ElementarySteps M k S) :
    M ≤ S ∧ ∃ I : Set N, I ⊆ unarySolutions δ b ∧ I ⊆ (S : Set N) ∧
      ClIndependent (relCl δ b M) I ∧ #I = k := by
  induction k generalizing S with
  | zero =>
    change S = M at c
    subst S
    exact ⟨le_rfl,∅,empty_subset _,empty_subset _,fun _ hx => hx.elim,by simp⟩
  | succ k ih =>
    obtain ⟨P,hP,lt⟩ := c
    obtain ⟨mp,I,hd,hi,ind,sz⟩ := ih hP
    obtain ⟨x,hx,hs,hn⟩ := newPoint δ b h nv (hb.trans mp) lt
    refine ⟨mp.trans lt.le,insert x I,insert_subset hx hd,insert_subset hs (hi.trans lt.le),
      addPoint (geometryOn δ b M h hb) hd ind hx (fun hc =>
        hn (closedModel P _ (union_subset hi mp) hc.1)),?_⟩
    rw [mk_insert (fun hx => hn (hi hx)),sz,Nat.cast_succ]

/-- Embed the prime model in a prescribed upper model and transport
the spanning property along the embedding fixing the parameters. -/
private lemma insidePrime (hL : L.card ≤ ℵ₀) (ht : IsTotallyTranscendental L N)
    (h : StronglyMinimal δ b) (hb : range b ⊆ (M : Set N))
    {I : Set N} (hd : I ⊆ unarySolutions δ b) (ind : ClIndependent (relCl δ b M) I)
    (S : L.ElementarySubstructure N) (hs : I ∪ (M : Set N) ⊆ (S : Set N)) :
    ∃ P : L.ElementarySubstructure N, P ≤ S ∧ I ∪ (M : Set N) ⊆ (P : Set N) ∧
      unarySolutions δ b ∩ (P : Set N) ⊆ acl L (I ∪ (M : Set N)) := by
  let A := I ∪ (M : Set N)
  obtain ⟨Q,hA,_,hp,_,basis⟩ := primePrefix.{u,v,w,w} δ b M hL ht h hb I hd ind
  have hf : IsPartialElementary (N := ↥S) L A (inclusion hs) :=
    fun _ t φ => S.subtype.map_formula φ (inclusion hs ∘ t)
  obtain ⟨e,he⟩ := hp S (inclusion hs) hf
  let f := S.subtype.comp e
  let P : L.ElementarySubstructure N := ⟨f.toEmbedding.toHom.range,
    (elementaryIffRange f.toEmbedding).mp (fun {_} φ t => f.map_formula φ t)⟩
  have fixA (x : A) : f (inclusion hA x) = x.val := congrArg Subtype.val (he x)
  refine ⟨P,?_,fun x hx => ⟨_,fixA ⟨x,hx⟩⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (e x).property
  rintro _ ⟨hx,⟨x,rfl⟩⟩
  let a : Fin n → Q := fun i => inclusion hA ⟨b i,.inr (hb ⟨i,rfl⟩)⟩
  have eq : f ∘ a = b := funext fun i => fixA _
  have hx' : x.val ∈ unarySolutions δ b := by
    change δ.Realize (Fin.cons (f x) b) at hx
    rw [← eq,← Fin.comp_cons,f.map_formula] at hx
    have hr := (Q.subtype.map_formula δ (Fin.cons x a)).mpr hx
    rw [Fin.comp_cons] at hr
    exact hr
  have halg : Q.subtype x ∈ acl L A := (basis.2.2 ⟨hx',x.property⟩).1
  let B : Set Q := range (inclusion hA)
  have eqQ : Q.subtype '' B = A := by
    ext y
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact t.property
    exact fun hy => ⟨_,⟨⟨y,hy⟩,rfl⟩,rfl⟩
  rw [← eqQ,acl_image] at halg
  obtain ⟨t,ht',het⟩ := halg
  have xt : t = x := Q.subtype.injective het
  have sub : f '' B ⊆ A := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    rw [fixA]
    exact t.property
  apply acl_mono L sub
  rw [acl_image]
  exact ⟨t,ht',congrArg f xt⟩

private lemma realizeLength (hL : L.card ≤ ℵ₀) (ht : IsTotallyTranscendental L N)
    (h : StronglyMinimal δ b) (hb : range b ⊆ (M : Set N)) (nv : NoPair L N)
    {I : Set N} (fin : I.Finite) (hd : I ⊆ unarySolutions δ b)
    (ind : ClIndependent (relCl δ b M) I)
    (S : L.ElementarySubstructure N) (hs : I ∪ (M : Set N) ⊆ (S : Set N))
    (span : unarySolutions δ b ∩ (S : Set N) ⊆ acl L (I ∪ (M : Set N))) :
    ∃ d : ℕ, #I = d ∧ ElementarySteps M d S := by
  induction I, fin using Set.Finite.induction_on generalizing S with
  | empty =>
    refine ⟨0,by simp,?_⟩
    change S = M
    have le : M ≤ S := fun _ hx => hs (.inr hx)
    rcases le.eq_or_lt with he|lt
    · exact he.symm
    obtain ⟨x,hx,hsx,hn⟩ := newPoint δ b h nv hb lt
    exact (hn (closedModel M _ (union_subset (empty_subset _) Subset.rfl)
      (span ⟨hx,hsx⟩))).elim
  | @insert x I hn _ ih =>
    have sub := subset_insert x I
    have hi := sub.trans hd
    have hind := (geometryOn δ b M h hb).independentSubset hd ind sub
    obtain ⟨P,le,hp,sp⟩ := insidePrime δ b M hL ht h hb hi hind S
      ((union_subset_union_left _ sub).trans hs)
    obtain ⟨d,sz,c⟩ := ih hi hind P hp sp
    refine ⟨d+1,by rw [mk_insert hn,sz,Nat.cast_succ],P,c,lt_of_le_not_ge le ?_⟩
    intro rev
    have hx := hd (mem_insert x I)
    have ha := sp ⟨hx,rev (hs (.inl (mem_insert x I)))⟩
    apply ind x (mem_insert x I)
    exact ⟨acl_mono L (union_subset_union_left _ (by grind)) ha,hx⟩

theorem dimChain :
  L.card ≤ ℵ₀ → IsTotallyTranscendental L N →
  (∀ (S T : L.ElementarySubstructure N) (e : S ↪ₑ[L] T)
    (i j : ℕ) (φ : L.Formula (Fin i ⊕ Fin j)) (a : Fin j → S), ¬ IsVaughtPair e φ a) →
  range b ⊆ (M : Set N) → ∀ r : ℕ, HasDim δ b r →
  ∃ d : ℕ, HasDimOver δ b (M : Set N) d ∧
    IsGreatest {k | ElementarySteps M k ⊤} d := by
  intro hL ht nv hb r hr
  obtain ⟨h,_,B,base,sz⟩ := hr
  have g := geometryOn δ b M h hb
  obtain ⟨I,_,hi⟩ := g.extendBasis (empty_subset _) (fun _ hx => hx.elim)
  have bound : #I ≤ #B := by
    apply g.cardinalComparison hi.1 hi.2.1 base.1
    intro x hx
    have hm := base.2.2 (hi.1 hx)
    exact ⟨acl_mono L (union_subset_union_right _ hb) hm.1,hm.2⟩
  have fin := lt_aleph0_iff_set_finite.mp
    (bound.trans_lt (sz.symm ▸ natCast_lt_aleph0 : #B < ℵ₀))
  obtain ⟨d,eq,c⟩ := realizeLength δ b M hL ht h hb nv fin hi.1 hi.2.1 ⊤
    (subset_univ _) (fun _ hx => (hi.2.2 hx.1).1)
  refine ⟨d,⟨h,hb,I,hi,eq⟩,c,?_⟩
  intro k ck
  obtain ⟨_,J,hj,_,ind,ej⟩ := chainPoints δ b M h hb nv (S := ⊤) (k := k) ck
  have le := g.cardinalComparison hj ind hi.1 (hj.trans hi.2.2)
  rw [ej,eq] at le
  exact Nat.cast_le.mp le

end JointFoundations.FND03
