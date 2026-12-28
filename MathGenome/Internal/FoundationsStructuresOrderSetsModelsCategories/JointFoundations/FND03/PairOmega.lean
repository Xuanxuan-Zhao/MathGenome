import Mathlib.Order.Ideal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PairHomogeneous
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PairOmega
import Mathlib.Order.Zorn

/-!
## The first uncountable model of a Vaught pair

Work in an ultrapower of the countable homogeneous model A. Order subsets
by inclusion, requiring that every finite subset lie in an elementary copy
of A inside the subset and that all solutions come from the diagonal A.
These conditions pass to unions of nonempty chains. The first condition
gives elementarity by Tarski–Vaught and, for countable subsets, an
isomorphism with A over the named parameters by back-and-forth.

A countable maximal subset would therefore admit the proper extension
provided by the pair. The diagonal argument in `prolong` embeds this
extension into the same ultrapower over the entire subset. This proves
uncountability. Downward Löwenheim–Skolem retains the diagonal copy and
gives the required cardinality.
-/

open FirstOrder FirstOrder.Language Set Filter Cardinal
universe u v w z r
namespace JointFoundations.FND03
open PairConstruction
namespace OmegaPair
section
open scoped Classical
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
  {B : Type z} [L.Structure B]

def Matches (L : Language.{u,v}) {A B : Type*} [L.Structure A] [L.Structure B]
    (R : Set (A × B)) : Prop :=
  ∀ (k : ℕ) (x : Fin k → A) (y : Fin k → B),
    (∀ i, (x i,y i) ∈ R) → SameFiniteType L x y

lemma matches_range {ι : Type} {a : ι → A} {b : ι → B} (h : SameFiniteType L a b) :
    Matches L (range fun i => (a i,b i)) := by
  intro k x y hxy φ
  choose f hf using hxy
  have ha : a ∘ f = x := funext fun i => congrArg Prod.fst (hf i)
  have hb : b ∘ f = y := funext fun i => congrArg Prod.snd (hf i)
  simpa only [Formula.realize_relabel, ha, hb] using h (φ.relabel f)

lemma forth {s : Set A} {t : Set B} (h : Requests L s t t)
    {R : Set (A × B)} (hr : R.Finite) (hm : Matches L R) (hs : R ⊆ s ×ˢ t)
    {x : A} (hx : x ∈ s) : ∃ y ∈ t, Matches L (insert (x,y) R) := by
  let := hr.fintype
  let e := (Fintype.equivFin R).symm
  let a := fun i => (e i).val.1
  let b := fun i => (e i).val.2
  obtain ⟨d,hd,ht⟩ := h _ 1 a b (fun _ => x) (fun i => (hs (e i).property).1)
    (fun i => (hs (e i).property).2) (fun _ => hx) (hm _ a b fun i => (e i).property)
  refine ⟨d 0, hd 0, fun k u v huv => matches_range ht k u v fun i => ?_⟩
  rcases huv i with hi|hi
  · exact ⟨Sum.inr 0, hi.symm⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨_,hi⟩
  exact ⟨Sum.inl j, congrArg Subtype.val hj⟩

lemma back {s : Set A} {t : Set B} (h : Requests L t s s)
    {R : Set (A × B)} (hr : R.Finite) (hm : Matches L R) (hs : R ⊆ s ×ˢ t)
    {y : B} (hy : y ∈ t) : ∃ x ∈ s, Matches L (insert (x,y) R) := by
  have he : Matches L (Prod.swap '' R) := by
    intro k a b hab φ
    refine (hm k b a (fun i => ?_) φ).symm
    obtain ⟨⟨x,z⟩,h1,h2⟩ := hab i
    rw [← show x = b i from congrArg Prod.snd h2, ← show z = a i from congrArg Prod.fst h2]
    exact h1
  have ht : Prod.swap '' R ⊆ t ×ˢ s := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hs hp).2,(hs hp).1⟩
  obtain ⟨x,hx,h'⟩ := forth h (hr.image Prod.swap) he ht hy
  refine ⟨x,hx,fun k a b hab φ => (h' k b a (fun i => ?_) φ).symm⟩
  rcases hab i with hi|hi
  · exact Or.inl (congrArg Prod.swap hi)
  exact Or.inr ⟨_,hi,rfl⟩

lemma backForth [Countable A] {t : Set B} (ct : t.Countable)
    (h : Requests L (Set.univ : Set A) t t) (h' : Requests L t (Set.univ : Set A) Set.univ)
    {m : ℕ} (a : Fin m → A) (b : Fin m → B) (hb : ∀ i, b i ∈ t)
    (ht : SameFiniteType L a b) :
    ∃ g : A ↪ₑ[L] B, range g = t ∧ g ∘ a = b := by
  let P := {R : Set (A × B) // R.Finite ∧ Matches L R ∧ R ⊆ Set.univ ×ˢ t}
  let p : P := ⟨_,finite_range _,matches_range ht,by
    rintro _ ⟨i,rfl⟩
    exact ⟨trivial,hb i⟩⟩
  let D : A ⊕ t → Order.Cofinal P
    | .inl x => ⟨{R | ∃ y, (x,y) ∈ R.val},by
      intro R
      obtain ⟨y,hy,hm⟩ := forth h R.property.1 R.property.2.1 R.property.2.2 (mem_univ x)
      exact ⟨⟨_,R.property.1.insert _,hm,insert_subset ⟨trivial,hy⟩ R.property.2.2⟩,
        ⟨y,mem_insert _ _⟩,subset_insert _ _⟩⟩
    | .inr y => ⟨{R | ∃ x, (x,y.val) ∈ R.val},by
      intro R
      obtain ⟨x,hx,hm⟩ := back h' R.property.1 R.property.2.1 R.property.2.2 y.property
      exact ⟨⟨_,R.property.1.insert _,hm,insert_subset ⟨hx,y.property⟩ R.property.2.2⟩,
        ⟨x,mem_insert _ _⟩,subset_insert _ _⟩⟩
  have := ct.to_subtype
  let := Encodable.ofCountable (A ⊕ t)
  let s := Order.sequenceOfCofinals p D
  let R := ⋃ i, (s i).val
  have hm : Matches L R := by
    intro k x y hxy
    obtain ⟨j,hj⟩ := capture (s := fun i => (s i).val)
      (fun _ _ hij => Order.sequenceOfCofinals.monotone p D hij)
      (fun i => (x i,y i)) hxy
    exact (s j).property.2.1 k x y hj
  have hl (x : A) : ∃ y, (x,y) ∈ R := by
    obtain ⟨y,hy⟩ := Order.sequenceOfCofinals.encode_mem p D (.inl x)
    exact ⟨y,mem_iUnion.mpr ⟨_,hy⟩⟩
  choose g hg using hl
  have uniq {x y} (hy : (x,y) ∈ R) : g x = y := by
    have he := hm 2 (fun _ => x) (fun i => if i = 0 then g x else y)
      (fun i => by split <;> first | exact hg x | exact hy)
      ((Term.var 0).equal (Term.var 1))
    simpa [Formula.realize_equal] using he
  let f : A ↪ₑ[L] B := ⟨g,fun k φ x => (hm k x (g ∘ x) (fun i => hg _) φ).symm⟩
  refine ⟨f,Subset.antisymm ?_ ?_,funext fun i => uniq (mem_iUnion.mpr ⟨0,mem_range_self i⟩)⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hg x)
    exact ((s j).property.2.2 hj).2
  · intro y hy
    obtain ⟨x,hx⟩ := Order.sequenceOfCofinals.encode_mem p D (.inr ⟨y,hy⟩)
    exact ⟨x,uniq (mem_iUnion.mpr ⟨_,hx⟩)⟩

lemma cross (h : ExtendsFiniteMaps L A A)
    (ba : ∀ k (x : Fin k → B), ∃ y : Fin k → A, SameFiniteType L x y) :
    Requests L (Set.univ : Set B) (Set.univ : Set A) Set.univ := by
  intro n k a b c _ _ _ ht
  let e := Fintype.equivFin (Fin n ⊕ Fin k)
  obtain ⟨y,hy⟩ := ba _ (Sum.elim a c ∘ e.symm)
  let u := y ∘ e ∘ Sum.inl
  let v := y ∘ e ∘ Sum.inr
  have ht' : SameFiniteType L (Sum.elim a c) (Sum.elim u v) := by
    have he : y ∘ e = Sum.elim u v := by funext i; cases i <;> rfl
    intro φ
    simpa only [Formula.realize_relabel,Function.comp_assoc,Equiv.symm_comp_self,
      Function.comp_id,he] using hy (φ.relabel e)
  have hu : SameFiniteType L u b := by
    intro φ
    apply Iff.trans _ (ht φ)
    simpa only [Formula.realize_relabel,Sum.elim_comp_inl] using
      (ht' (φ.relabel Sum.inl)).symm
  obtain ⟨d,hd⟩ := h n k u b hu v
  exact ⟨d,fun _ => trivial,fun φ => (ht' φ).trans (hd φ)⟩

variable [Countable A] [Countable B] [Nonempty A]

/-- Realize an entire countable elementary diagram over a prescribed copy of A.
Finite pieces can be matched by back-and-forth fixing just the named points. -/
lemma prolong [Countable L.Symbols] (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ atTop)
    (f : A ↪ₑ[L] B) (g : A ↪ₑ[L] Power D A)
    (ba : Requests L (Set.univ : Set B) (Set.univ : Set A) Set.univ)
    (ab : Requests L (Set.univ : Set A) (Set.univ : Set B) Set.univ) :
    ∃ j : B ↪ₑ[L] Power D A, ∀ x, j (f x) = g x := by
  let I := A ⊕ (Σ n : ℕ, (Fin n → B) × L.Formula (Fin n))
  let P : I → ℕ → (B → A) → Prop
    | .inl a, i, x => x (f a) = rep D (g a) i
    | .inr ⟨_,b,φ⟩, _, x => φ.Realize (x ∘ b) ↔ φ.Realize b
  have hp (s : Set I) (hs : s.Finite) : ∀ᶠ i in D, ∃ x, ∀ p ∈ s, P p i x := by
    let t := Sum.inl ⁻¹' s
    have ht : t.Finite := hs.preimage Sum.inl_injective.injOn
    let := ht.fintype
    let a := Subtype.val ∘ (Fintype.equivFin t).symm
    obtain ⟨l,_,hl⟩ := backForth (countable_univ (α := A)) ba ab (f ∘ a) a
      (fun _ => trivial) (fun φ => f.map_formula φ a)
    let j := g.comp l
    let X := fun i b => rep D (j b) i
    have H : ∀ᶠ i in D, ∀ p ∈ s, P p i (X i) := by
      apply hs.eventually_all.mpr
      intro p h
      rcases p with x|⟨n,b,φ⟩
      · have hx : l (f x) = x := by
          simpa [Function.comp_def,a] using congrFun hl (Fintype.equivFin t ⟨x,h⟩)
        exact Eventually.of_forall fun i => congrArg (fun y => rep D (g y) i) hx
      · by_cases he : φ.Realize b
        · exact ((losRep D φ _).mp ((j.map_formula φ b).mpr he)).mono fun i hi =>
            iff_of_true hi he
        · have hn := (j.map_formula φ.not b).mpr (Formula.realize_not.mpr he)
          exact ((losRep D φ.not _).mp hn).mono fun i hi =>
            iff_of_false (Formula.realize_not.mp hi) he
    exact H.mono fun i hi => ⟨_,hi⟩
  obtain ⟨x,hx⟩ := diagonalize D hD P hp
  let J := fun b => cls D (fun i => x i b)
  have hj (n : ℕ) (φ : L.Formula (Fin n)) (b : Fin n → B) :
      φ.Realize (J ∘ b) ↔ φ.Realize b := by
    refine (los D φ (fun k i => x i (b k))).trans ?_
    exact (eventually_congr (hx (.inr ⟨n,b,φ⟩))).trans eventually_const
  exact ⟨⟨J,hj⟩,fun a => Eq.trans (Quotient.sound (hx (.inl a))) (cls_rep D (g a))⟩

end

variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
  {U : Type z} [L.Structure U]

/-- Every finite tuple is contained in a copy contained in the set. -/
def Covered (L : Language.{u,v}) (A : Type w) [L.Structure A] {U : Type z}
    [L.Structure U] (s : Set U) : Prop :=
  ∀ t : Set U, t.Finite → t ⊆ s → ∃ g : A ↪ₑ[L] U, t ⊆ range g ∧ range g ⊆ s

lemma liftTuple {ι : Type} [Finite ι] {s : Set U} (h : Covered L A s)
    (b : ι → U) (hb : ∀ i, b i ∈ s) :
    ∃ (g : A ↪ₑ[L] U) (a : ι → A), g ∘ a = b ∧ range g ⊆ s := by
  obtain ⟨g,hg,hs⟩ := h _ (finite_range b) (range_subset_iff.mpr hb)
  choose a ha using fun i => hg (mem_range_self i)
  exact ⟨g,a,funext ha,hs⟩

lemma coveredIso [Countable A] (aa : ExtendsFiniteMaps L A A)
    {s : Set U} (h : Covered L A s) (hs : s.Countable)
    {m : ℕ} (p : Fin m → A) (q : Fin m → U) (hq : ∀ i, q i ∈ s)
    (ht : SameFiniteType L p q) :
    ∃ g : A ↪ₑ[L] U, range g = s ∧ g ∘ p = q := by
  refine backForth hs ?_ ?_ p q hq ht
  · intro n k a b c _ hb _ hab
    obtain ⟨g,y,rfl,hg⟩ := liftTuple h b hb
    obtain ⟨d,hd⟩ := aa n k a y (fun φ => (hab φ).trans (g.map_formula φ y)) c
    refine ⟨g ∘ d,fun i => hg (mem_range_self _),fun φ => (hd φ).trans ?_⟩
    simpa only [Sum.comp_elim] using (g.map_formula φ (Sum.elim y d)).symm
  · intro n k a b c ha _ hc hab
    obtain ⟨g,y,hy,_⟩ := liftTuple h (Sum.elim a c) (by rintro (i|i); exact ha i; exact hc i)
    let x := y ∘ Sum.inl
    let z := y ∘ Sum.inr
    have he : g ∘ x = a := funext fun i => congrFun hy (.inl i)
    have hz : g ∘ z = c := funext fun i => congrFun hy (.inr i)
    rw [← he] at hab
    obtain ⟨d,hd⟩ := aa n k x b (fun φ => (g.map_formula φ x).symm.trans (hab φ)) z
    refine ⟨d,fun _ => trivial,fun φ => Iff.trans ?_ (hd φ)⟩
    simpa only [Sum.comp_elim,he,hz] using g.map_formula φ (Sum.elim x z)

lemma elementary {s : Set U} (h : Covered L A s) :
    ∃ S : L.ElementarySubstructure U, (S : Set U) = s := by
  let B : L.Substructure U := ⟨s,by
    intro n f b hb
    obtain ⟨g,a,rfl,hg⟩ := liftTuple h b hb
    exact hg ⟨_,g.map_fun f a⟩⟩
  refine ⟨⟨B,Substructure.isElementary_of_exists B ?_⟩,rfl⟩
  intro n φ x a ha
  obtain ⟨g,y,hy,hg⟩ := liftTuple h (fun i => (x i).val) (fun i => (x i).property)
  have he := g.map_boundedFormula φ.ex default y
  rw [Unique.eq_default (_ ∘ (default : Empty → A)),hy] at he
  obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.mp (he.mp (BoundedFormula.realize_ex.mpr ⟨a,ha⟩))
  have ht := (g.map_boundedFormula φ default (Fin.snoc y b)).mpr hb
  rw [Unique.eq_default (_ ∘ (default : Empty → A)), Fin.comp_snoc,hy] at ht
  exact ⟨⟨_,hg (mem_range_self b)⟩,ht⟩

variable {n m : ℕ}

def Preserves (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m))
    (p : Fin m → A) (s : Set U) : Prop :=
  ∀ x ∈ formulaFiber δ (d ∘ p), range x ⊆ s → range x ⊆ range d

lemma maximalCopy (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A) :
    ∃ s : Set U, range d ⊆ s ∧ Maximal
      (fun t => Covered L A t ∧ Preserves d δ p t) s := by
  apply zorn_subset_nonempty {t | Covered L A t ∧ Preserves d δ p t} _
    (range d) ⟨fun _ _ ht => ⟨d,ht,Subset.rfl⟩,fun _ _ h => h⟩
  intro c hc hchain hn
  refine ⟨⋃₀ c,⟨?_,?_⟩, fun _ h => subset_sUnion_of_mem h⟩
  · intro t ht h
    obtain ⟨r,hr,tr⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hn ht h
    obtain ⟨g,hg,hg'⟩ := (hc hr).1 t ht tr
    exact ⟨g,hg,hg'.trans (subset_sUnion_of_mem hr)⟩
  · intro x hx h
    obtain ⟨r,hr,tr⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hn
      (finite_range x) h
    exact (hc hr).2 x hx tr

variable {B : Type z} [L.Structure B] [Countable A] [Countable B] [Nonempty A] [Nonempty B]

lemma uncountableCopy [Countable L.Symbols] (f : A ↪ₑ[L] B)
    (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A) (hp : IsVaughtPair f δ p)
    (aa : ExtendsFiniteMaps L A A) (bb : ExtendsFiniteMaps L B B)
    (tr : ∀ k (x : Fin k → B), ∃ y : Fin k → A, SameFiniteType L x y)
    (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ atTop) :
    ∃ S : L.ElementarySubstructure (Power D A),
      range (diag D L A) ⊆ (S : Set _) ∧ Preserves (diag D L A) δ p S ∧ ¬ Countable S := by
  let d := diag D L A
  obtain ⟨s,hs,hm⟩ := maximalCopy d δ p
  obtain ⟨S,hS⟩ := elementary hm.1.1
  refine ⟨S,hS.symm ▸ hs,by rw [hS]; exact hm.1.2,?_⟩
  intro ct
  have cs : s.Countable := by
    rw [← hS]
    apply Set.Countable.mono _ (countable_range (S.subtype : S → Power D A))
    intro x hx
    exact ⟨(⟨x,hx⟩ : S),rfl⟩
  obtain ⟨g,hg,hq⟩ := coveredIso aa hm.1.1 cs p (d ∘ p)
    (fun i => hs (mem_range_self _)) (fun φ => (d.map_formula φ p).symm)
  have ba := cross aa tr
  have ab := cross bb (A := B) (B := A) (fun k x => ⟨f ∘ x,fun φ => (f.map_formula φ x).symm⟩)
  obtain ⟨j,hj⟩ := prolong D hD f g ba ab
  obtain ⟨l,hl,_⟩ := backForth (countable_univ (α := B)) ab ba p (f ∘ p)
    (fun _ => trivial) (fun φ => (f.map_formula φ p).symm)
  have hsub : s ⊆ range j := by
    rw [← hg]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hj x⟩
  have hc : Covered L A (range j) := by
    have he : range (j.comp l) = range j := by
      change range (j ∘ l) = _
      rw [range_comp,hl,image_univ]
    exact fun _ _ ht => ⟨j.comp l,he.symm ▸ ht,he.subset⟩
  have hpres : Preserves d δ p (range j) := by
    intro x hx hxr
    apply hm.1.2 x hx
    choose y hy using fun i => hxr (mem_range_self i)
    have he : j ∘ y = x := funext hy
    have he' : j ∘ (f ∘ p) = d ∘ p := (funext fun i => hj (p i)).trans hq
    have hy' := (fiberMap j δ (f ∘ p) y).mp (by rw [he,he']; exact hx)
    rw [← hp.2.2] at hy'
    obtain ⟨a,_,rfl⟩ := hy'
    rw [← he,← hg]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(hj (a i)).symm⟩
  have hjs := hm.2 ⟨hc,hpres⟩ hsub
  apply hp.1
  intro y
  have hy := hjs (mem_range_self y)
  rw [← hg] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,j.injective ((hj x).trans hx)⟩


lemma resize [Countable L.Symbols] {X : Type w} [L.Structure X] [Nonempty X]
    (h : ¬ Countable X) (s : Set X) (hs : s.Countable) :
    ∃ (Y : Type r) (_ : L.Structure Y) (k : Y ↪ₑ[L] X), #Y = ℵ₁ ∧ s ⊆ range k := by
  have hL : L.card ≤ ℵ₀ := mk_le_aleph0
  have := hs.to_subtype
  have hx : ℵ₁ ≤ #X := aleph_one_le_iff.mpr (lt_of_not_ge (fun he => h (mk_le_aleph0_iff.mp he)))
  obtain ⟨R,hR,hc⟩ := downwardExact (L := L) s (ℵ₁ : Cardinal.{w}) aleph0_lt_aleph_one.le
    (by rw [lift_aleph,Ordinal.lift_one]; apply le_trans _ aleph0_lt_aleph_one.le; simpa using lift_le.{w}.mpr hL)
    (by simpa using (mk_le_aleph0 (α := s)).trans aleph0_lt_aleph_one.le)
    (lift_le.mpr hx)
  let Y := (ℵ₁ : Cardinal.{r}).out
  have hy : #Y = ℵ₁ := mk_out _
  have hr : #R = ℵ₁ := lift_inj.mp hc
  obtain ⟨b⟩ : Nonempty (R ≃ Y) := lift_mk_eq'.mp (by rw [hr,hy]; simp)
  let := b.inducedStructure (L := L)
  let e : Y ≃[L] R := b.inducedStructureEquiv.symm
  refine ⟨Y,_,R.subtype.comp e.toElementaryEmbedding,hy,?_⟩
  intro x hx'
  obtain ⟨y,hy'⟩ := e.surjective ⟨x,hR hx'⟩
  exact ⟨y,congrArg Subtype.val hy'⟩

lemma finish [Countable L.Symbols] (T : L.Theory) [A ⊨ T]
    (d : A ↪ₑ[L] U) (δ : L.Formula (Fin n ⊕ Fin m)) (p : Fin m → A)
    (hp : (formulaFiber δ p).Infinite) (S : L.ElementarySubstructure U)
    (hs : range d ⊆ (S : Set U)) (hpres : Preserves d δ p S) (hc : ¬ Countable S) :
    ∃ (C : Theory.ModelType.{u,v,r} T) (q : Fin m → C),
      #C = ℵ₁ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L p q := by
  let a : A → S := fun x => ⟨d x, hs (mem_range_self x)⟩
  have : Nonempty S := Nonempty.map a inferInstance
  obtain ⟨Y,hY,k,hy,hk⟩ := resize.{u,v,z,r} (L := L) hc (range a) (countable_range a)
  choose l hl using fun x => hk (mem_range_self x)
  let j := S.subtype.comp k
  have he (x : A) : j (l x) = d x := congrArg Subtype.val (hl x)
  let e : A ↪ₑ[L] Y := ⟨l,by
    intro n φ x
    have ht : j ∘ (l ∘ x) = d ∘ x := funext fun i => he _
    exact (j.map_formula φ (l ∘ x)).symm.trans (ht ▸ d.map_formula φ x)⟩
  have : Nonempty Y := Nonempty.map l inferInstance
  have hm := (e.theory_model_iff T).mp (inferInstance : A ⊨ T)
  have hf : (formulaFiber δ (e ∘ p)).Countable := by
    apply Set.Countable.mono _ (countable_range (fun x : Fin n → A => e ∘ x))
    intro x hx
    have hq : j ∘ (e ∘ p) = d ∘ p := funext fun i => he _
    have hx' := (fiberMap j δ (e ∘ p) x).mpr hx
    rw [hq] at hx'
    have hsub : range (j ∘ x) ⊆ (S : Set U) := by
      rintro _ ⟨i,rfl⟩
      exact (k (x i)).property
    choose b hb using fun i => hpres _ hx' hsub (mem_range_self i)
    exact ⟨b,funext fun i => j.injective ((he _).trans (hb i))⟩
  have := hf.to_subtype
  have := (fiberInf e δ p hp).to_subtype
  exact ⟨hm.bundled,e ∘ p,hy,mk_eq_aleph0 (formulaFiber δ (e ∘ p)),
    fun φ => (e.map_formula φ p).symm⟩

end OmegaPair

theorem pairOmega {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M)
    (h : IsVaughtPair e δ b) :
    ∃ (C : Theory.ModelType.{u,v,r} T) (q : Fin m → C),
      #C = ℵ₁ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L b q := by
  obtain ⟨A,B,f,p,ca,cb,hp,ht,aa,bb,tr⟩ := pairHomogeneous T e δ b h
  let D := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨S,hs,hpres,hc⟩ := OmegaPair.uncountableCopy f δ p hp aa bb tr D (Ultrafilter.of_le _)
  obtain ⟨C,q,hC,hq,ht'⟩ := OmegaPair.finish.{u,v,w,w,r} T (diag D L A) δ p hp.2.1 S hs hpres hc
  exact ⟨C,q,hC,hq,fun φ => (ht φ).trans (ht' φ)⟩

end JointFoundations.FND03
