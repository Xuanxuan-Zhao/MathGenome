import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PairHomogeneous
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pair
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Encoding

/-!
For the reduction in FND03-C05-05 we use the image of an elementary
embedding as the smaller model. Taking both ultrapowers over the same
ultrafilter preserves the embedding and the assertion that every solution
is in its image. This avoids a separate syntactic expansion by a predicate.

In these ultrapowers a diagonal argument realizes each finite-map request.
We then shrink both models together, closing under witnesses and ensuring
that the preimage of the larger submodel is exactly the smaller submodel.
-/

open FirstOrder FirstOrder.Language Filter Set
universe u v w z
namespace JointFoundations.FND03
namespace PairConstruction

noncomputable section
open scoped Classical
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N]

abbrev Power (D : Ultrafilter ℕ) (X : Type*) := (D : Filter ℕ).Product (fun _ => X)
variable (D : Ultrafilter ℕ)

def cls {X : Type*} (x : ℕ → X) : Power D X := Quotient.mk _ x

theorem los {ι : Type} (φ : L.Formula ι) (a : ι → ℕ → M) :
    φ.Realize (cls D ∘ a) ↔ ∀ᶠ i in D, φ.Realize (fun j => a j i) :=
  Ultraproduct.realize_formula_cast (M := fun _ : ℕ => M) (u := D) φ a

def diag (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] Power D M where
  toFun x := cls D (fun _ => x)
  map_formula' _ φ a := (los D φ (fun j _ => a j)).trans eventually_const

def rep {X : Type*} (x : Power D X) : ℕ → X := Quotient.out x

@[simp] theorem cls_rep {X : Type*} (x : Power D X) : cls D (rep D x) = x :=
  Quotient.out_eq x

theorem losRep {ι : Type} (φ : L.Formula ι) (a : ι → Power D M) :
    φ.Realize a ↔ ∀ᶠ i in D, φ.Realize (fun j => rep D (a j) i) := by
  simpa only [Function.comp_def, cls_rep] using los D φ (rep D ∘ a)

def up (e : M ↪ₑ[L] N) : Power D M ↪ₑ[L] Power D N where
  toFun x := cls D (e ∘ rep D x)
  map_formula' _ φ a := by
    refine (los D φ (fun j => e ∘ rep D (a j))).trans ?_
    exact (eventually_congr (Eventually.of_forall fun i =>
      e.map_formula φ (fun j => rep D (a j) i))).trans (losRep D φ a).symm

theorem up_cls (e : M ↪ₑ[L] N) (x : ℕ → M) :
    up D e (cls D x) = cls D (e ∘ x) := by
  have h : rep D (cls D x) =ᶠ[D] x := Quotient.exact (cls_rep D (cls D x))
  exact Quotient.sound (h.mono fun i hi => congrArg e hi)


/-- At coordinate i, satisfy the longest feasible initial segment up to i.
Every fixed finite segment is feasible on a filter-large set. -/
theorem diagonalize (hD : (D : Filter ℕ) ≤ atTop)
    {I X : Type*} [Countable I] [Nonempty X] (P : I → ℕ → X → Prop)
    (h : ∀ s : Set I, s.Finite → ∀ᶠ i in D, ∃ x, ∀ p ∈ s, P p i x) :
    ∃ x : ℕ → X, ∀ p, ∀ᶠ i in D, P p i (x i) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let R (i k : ℕ) (x : X) := ∀ p, f p ≤ k → P p i x
  have hr (k : ℕ) : ∀ᶠ i in D, ∃ x, R i k x :=
    h (f ⁻¹' Iic k) ((finite_Iic k).preimage hf.injOn)
  let Q (i k : ℕ) := ∃ x, R i k x
  let g (i : ℕ) := Nat.findGreatest (Q i) i
  refine ⟨fun i => Classical.epsilon (R i (g i)), fun p => ?_⟩
  filter_upwards [hr (f p), (eventually_ge_atTop (f p)).filter_mono hD] with i hi hle
  exact Classical.epsilon_spec (Nat.findGreatest_spec (P := Q i) hle hi) p
    (Nat.le_findGreatest (P := Q i) hle hi)

theorem losBlock {n k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (a : Fin n → Power D M) (c : ℕ → Fin k → M) :
    φ.Realize (Sum.elim a (fun j => cls D (fun i => c i j))) ↔
    ∀ᶠ i in D, φ.Realize (Sum.elim (fun j => rep D (a j) i) (c i)) := by
  have e : cls D ∘ Sum.elim (rep D ∘ a) (fun j i => c i j) =
      Sum.elim a (fun j => cls D (fun i => c i j)) := by
    funext j
    cases j <;> simp [Function.comp_def]
  rw [← e, los]
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  apply iff_of_eq
  apply congrArg φ.Realize
  funext j
  cases j <;> rfl

omit [Nonempty M] in
/-- Transfer existential closures of finite conjunctions to the target tuple.
Diagonalization realizes all true formulas, including negations. -/
theorem extendsPower [Countable L.Symbols] (hD : (D : Filter ℕ) ≤ atTop) :
    ExtendsFiniteMaps L (Power D M) (Power D N) := by
  intro n k a b hab c
  let I := {φ : L.Formula (Fin n ⊕ Fin k) // φ.Realize (Sum.elim a c)}
  let P (p : I) (i : ℕ) (x : Fin k → N) :=
    p.val.Realize (Sum.elim (fun j => rep D (b j) i) x)
  have h (s : Set I) (hs : s.Finite) : ∀ᶠ i in D, ∃ x, ∀ p ∈ s, P p i x := by
    have := hs.to_subtype
    let ψ := Formula.iInf (fun p : s => p.val.val)
    have ha : (ψ.iExs (Fin k)).Realize a :=
      Formula.realize_iExs.mpr ⟨c, Formula.realize_iInf.mpr fun p => p.val.property⟩
    filter_upwards [(losRep D _ b).mp ((hab _).mp ha)] with i hi
    obtain ⟨x,hx⟩ := Formula.realize_iExs.mp hi
    exact ⟨x, fun p hp => Formula.realize_iInf.mp hx ⟨p,hp⟩⟩
  obtain ⟨x,hx⟩ := diagonalize D hD P h
  have ht (φ : L.Formula (Fin n ⊕ Fin k)) (hφ : φ.Realize (Sum.elim a c)) :=
    (losBlock D φ b x).mpr (hx ⟨φ,hφ⟩)
  refine ⟨fun j => cls D (fun i => x i j), fun φ => ⟨ht φ, fun hφ => ?_⟩⟩
  by_contra hn
  exact Formula.realize_not.mp (ht φ.not (Formula.realize_not.mpr hn)) hφ


open Cardinal in
theorem hull [Countable L.Symbols] (s : Set M) (hs : s.Countable) :
    ∃ A : L.ElementarySubstructure M, Countable A ∧ s ⊆ A := by
  obtain ⟨A,hA,h⟩ := downwardBound (L := L) s
  have hL : L.card ≤ ℵ₀ := mk_le_aleph0
  have := hs.to_subtype
  refine ⟨A, mk_le_aleph0_iff.mp ?_, hA⟩
  have h1 : Cardinal.lift.{w} L.card ≤ ℵ₀ := by simpa using (Cardinal.lift_le.{w}.mpr hL)
  have h2 : Cardinal.lift.{max u v} #s ≤ ℵ₀ := by simp
  simpa using h.trans (max_le (max_le h1 h2) le_rfl)

theorem capture {X : Type*} {ι : Type} [Finite ι] {s : ℕ → Set X}
    (hs : Monotone s) (x : ι → X) (hx : ∀ i, x i ∈ ⋃ j, s j) :
    ∃ j, ∀ i, x i ∈ s j := by
  choose f hf using fun i => mem_iUnion.mp (hx i)
  obtain ⟨j,hj⟩ := (finite_range f).exists_le
  exact ⟨j, fun i => hs (hj _ (mem_range_self i)) (hf i)⟩

omit [Nonempty M] in
theorem unionElem (S : ℕ → L.ElementarySubstructure M) (hs : Monotone S) :
    ∃ A : L.ElementarySubstructure M, (A : Set M) = ⋃ j, (S j : Set M) := by
  let s : ℕ → Set M := fun j => S j
  have hm : Monotone s := fun _ _ h => hs h
  let B : L.Substructure M := ⟨⋃ j, s j, by
    intro n f x hx
    obtain ⟨j,hj⟩ := capture hm x hx
    exact mem_iUnion.mpr ⟨j, (S j).toSubstructure.fun_mem f x hj⟩⟩
  refine ⟨⟨B, Substructure.isElementary_of_exists B ?_⟩, rfl⟩
  intro n φ x a ha
  obtain ⟨j,hj⟩ := capture hm (fun i => (x i).val) (fun i => (x i).property)
  let y : Fin n → S j := fun i => ⟨_,hj i⟩
  have h := (S j).subtype.map_boundedFormula φ.ex default y
  rw [Unique.eq_default (_ ∘ (default : Empty → S j))] at h
  obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.mp (h.mp (BoundedFormula.realize_ex.mpr ⟨a,ha⟩))
  have ht := ((S j).subtype.map_boundedFormula φ default (Fin.snoc y b)).mpr hb
  rw [Unique.eq_default (_ ∘ (default : Empty → S j)), Fin.comp_snoc] at ht
  exact ⟨⟨b.val, mem_iUnion.mpr ⟨j,b.property⟩⟩,ht⟩

def Requests (L : Language.{u,v}) {X : Type*} [L.Structure X]
    {Y : Type*} [L.Structure Y] (s : Set X) (t r : Set Y) : Prop :=
  ∀ (n k : ℕ) (a : Fin n → X) (b : Fin n → Y) (c : Fin k → X),
    (∀ i, a i ∈ s) → (∀ i, b i ∈ t) → (∀ i, c i ∈ s) → SameFiniteType L a b →
    ∃ d : Fin k → Y, (∀ i, d i ∈ r) ∧ SameFiniteType L (Sum.elim a c) (Sum.elim b d)

omit [Nonempty M] in
theorem witnesses (h : ExtendsFiniteMaps L M N) (s : Set M) (t : Set N)
    (hs : s.Countable) (ht : t.Countable) :
    ∃ r : Set N, r.Countable ∧ Requests L s t r := by
  have := hs.to_subtype
  have := ht.to_subtype
  let F (n k : ℕ) (a : Fin n → s) (b : Fin n → t) (c : Fin k → s) :=
    Classical.epsilon fun d : Fin k → N =>
      SameFiniteType L (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ c))
        (Sum.elim (Subtype.val ∘ b) d)
  refine ⟨⋃ n, ⋃ k, ⋃ a, ⋃ b, ⋃ c, range (F n k a b c), ?_, ?_⟩
  · exact countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
      countable_iUnion fun _ => countable_iUnion fun _ => countable_range _
  intro n k a b c ha hb hc hab
  let a' : Fin n → s := fun i => ⟨_,ha i⟩
  let b' : Fin n → t := fun i => ⟨_,hb i⟩
  let c' : Fin k → s := fun i => ⟨_,hc i⟩
  refine ⟨F n k a' b' c', fun i => ?_, Classical.epsilon_spec (h n k a b hab c)⟩
  simp only [mem_iUnion]
  exact ⟨n,k,a',b',c',i,rfl⟩


omit [Nonempty M] [Nonempty N] in
theorem limitRequests {S : ℕ → L.ElementarySubstructure M}
    {R : ℕ → L.ElementarySubstructure N} (hs : Monotone S) (hr : Monotone R)
    {A : L.ElementarySubstructure M} {B : L.ElementarySubstructure N}
    (ha : (A : Set M) = ⋃ j, (S j : Set M)) (hb : (B : Set N) = ⋃ j, (R j : Set N))
    (h : ∀ j, Requests L (S j : Set M) (R j : Set N) (R (j+1) : Set N)) :
    ExtendsFiniteMaps L A B := by
  intro n k a b hab c
  have hS : Monotone (fun j => (S j : Set M)) := fun _ _ e => hs e
  have hR : Monotone (fun j => (R j : Set N)) := fun _ _ e => hr e
  obtain ⟨i,hi⟩ := capture hS (A.subtype ∘ a) (fun l => ha ▸ (a l).property)
  obtain ⟨j,hj⟩ := capture hR (B.subtype ∘ b) (fun l => hb ▸ (b l).property)
  obtain ⟨l,hl⟩ := capture hS (A.subtype ∘ c) (fun r => ha ▸ (c r).property)
  obtain ⟨d,hd,ht⟩ := h (i+j+l) n k (A.subtype ∘ a) (B.subtype ∘ b) (A.subtype ∘ c)
    (fun r => hs (show i ≤ i+j+l by omega) (hi r))
    (fun r => hr (show j ≤ i+j+l by omega) (hj r))
    (fun r => hs (show l ≤ i+j+l by omega) (hl r))
    (fun φ => (A.subtype.map_formula φ a).trans ((hab φ).trans (B.subtype.map_formula φ b).symm))
  let d' : Fin k → B := fun r => ⟨d r, by
    change d r ∈ (B : Set N)
    rw [hb]
    exact mem_iUnion.mpr ⟨_,hd r⟩⟩
  refine ⟨d',fun φ => (A.subtype.map_formula φ _).symm.trans
    (Iff.trans ?_ (B.subtype.map_formula φ _))⟩
  rw [Sum.comp_elim, Sum.comp_elim]
  exact ht φ

structure Stage (L : Language.{u,v}) (M : Type w) [L.Structure M]
    (N : Type z) [L.Structure N] where
  A : L.ElementarySubstructure M
  B : L.ElementarySubstructure N
  ca : Countable A
  cb : Countable B

structure Step (e : M ↪ₑ[L] N) (s t : Stage L M N) : Prop where
  ma : s.A ≤ t.A
  mb : s.B ≤ t.B
  forth : ∀ x ∈ s.A, e x ∈ t.B
  back : ∀ x, e x ∈ s.B → x ∈ t.A
  aa : Requests L (s.A : Set M) (s.A : Set M) (t.A : Set M)
  bb : Requests L (s.B : Set N) (s.B : Set N) (t.B : Set N)
  ba : Requests L (s.B : Set N) (s.A : Set M) (t.A : Set M)

/-- Include witnesses in each model and for transfers from large to small.
The image and inverse image requirements synchronize the two unions. -/
theorem advance [Countable L.Symbols] (e : M ↪ₑ[L] N)
    (aa : ExtendsFiniteMaps L M M) (bb : ExtendsFiniteMaps L N N)
    (ba : ExtendsFiniteMaps L N M) (s : Stage L M N) : ∃ t, Step e s t := by
  have ca : (s.A : Set M).Countable := s.ca
  have cb : (s.B : Set N).Countable := s.cb
  obtain ⟨x,cx,hx⟩ := witnesses aa _ _ ca ca
  obtain ⟨y,cy,hy⟩ := witnesses bb _ _ cb cb
  obtain ⟨z,cz,hz⟩ := witnesses ba _ _ cb ca
  obtain ⟨A,cA,hA⟩ := hull (L := L) _ ((ca.union (cb.preimage e.injective)).union (cx.union cz))
  obtain ⟨B,cB,hB⟩ := hull (L := L) _ ((cb.union (ca.image e)).union cy)
  refine ⟨⟨A,B,cA,cB⟩, fun _ h => hA (.inl (.inl h)), fun _ h => hB (.inl (.inl h)),
    fun a h => hB (.inl (.inr ⟨a,h,rfl⟩)), fun _ h => hA (.inl (.inr h)), ?_, ?_, ?_⟩
  · intro n k a b c ha hb hc hab
    obtain ⟨d,hd,ht⟩ := hx n k a b c ha hb hc hab
    exact ⟨d, fun i => hA (.inr (.inl (hd i))), ht⟩
  · intro n k a b c ha hb hc hab
    obtain ⟨d,hd,ht⟩ := hy n k a b c ha hb hc hab
    exact ⟨d, fun i => hB (.inr (hd i)), ht⟩
  · intro n k a b c ha hb hc hab
    obtain ⟨d,hd,ht⟩ := hz n k a b c ha hb hc hab
    exact ⟨d, fun i => hA (.inr (.inr (hd i))), ht⟩


theorem closePair [Countable L.Symbols] (e : M ↪ₑ[L] N)
    (aa : ExtendsFiniteMaps L M M) (bb : ExtendsFiniteMaps L N N)
    (ba : ExtendsFiniteMaps L N M) (s : Set M) (t : Set N)
    (cs : s.Countable) (ct : t.Countable) :
    ∃ (A : L.ElementarySubstructure M) (B : L.ElementarySubstructure N),
      Countable A ∧ Countable B ∧ s ⊆ A ∧ t ⊆ B ∧ (∀ x, x ∈ A ↔ e x ∈ B) ∧
      ExtendsFiniteMaps L A A ∧ ExtendsFiniteMaps L B B ∧ ExtendsFiniteMaps L B A := by
  obtain ⟨A₀,ca,ha⟩ := hull (L := L) s cs
  obtain ⟨B₀,cb,hb⟩ := hull (L := L) t ct
  choose F hF using advance e aa bb ba
  let S : ℕ → Stage L M N := Nat.rec ⟨A₀,B₀,ca,cb⟩ (fun _ => F)
  have step (j : ℕ) : Step e (S j) (S (j+1)) := hF _
  have ma : Monotone (fun j => (S j).A) := monotone_nat_of_le_succ fun j => (step j).ma
  have mb : Monotone (fun j => (S j).B) := monotone_nat_of_le_succ fun j => (step j).mb
  obtain ⟨A,hA⟩ := unionElem _ ma
  obtain ⟨B,hB⟩ := unionElem _ mb
  refine ⟨A,B,?_,?_,?_,?_,?_,limitRequests ma ma hA hA (fun j => (step j).aa),
    limitRequests mb mb hB hB (fun j => (step j).bb),
    limitRequests mb ma hB hA (fun j => (step j).ba)⟩
  · change (A : Set M).Countable
    rw [hA]
    exact countable_iUnion fun j => (S j).ca
  · change (B : Set N).Countable
    rw [hB]
    exact countable_iUnion fun j => (S j).cb
  · rw [hA]
    exact fun _ h => mem_iUnion.mpr ⟨0,ha h⟩
  · rw [hB]
    exact fun _ h => mem_iUnion.mpr ⟨0,hb h⟩
  · intro x
    change x ∈ (A : Set M) ↔ e x ∈ (B : Set N)
    rw [hA,hB,mem_iUnion,mem_iUnion]
    exact ⟨fun ⟨j,h⟩ => ⟨j+1,(step j).forth x h⟩, fun ⟨j,h⟩ => ⟨j+1,(step j).back x h⟩⟩

omit [Nonempty M] [Nonempty N] in
theorem fiberMap (e : M ↪ₑ[L] N) {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → M) (a : Fin n → M) :
    e ∘ a ∈ formulaFiber δ (e ∘ b) ↔ a ∈ formulaFiber δ b := by
  change δ.Realize (Sum.elim (e ∘ a) (e ∘ b)) ↔ δ.Realize (Sum.elim a b)
  simpa only [Sum.comp_elim] using e.map_formula δ (Sum.elim a b)

omit [Nonempty M] [Nonempty N] in
theorem fiberInf (e : M ↪ₑ[L] N) {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → M) (h : (formulaFiber δ b).Infinite) :
    (formulaFiber δ (e ∘ b)).Infinite := by
  apply (h.image (f := fun a => e ∘ a) (fun a _ c _ h' =>
    funext fun i => e.injective (congrFun h' i))).mono
  rintro _ ⟨a,ha,rfl⟩
  exact (fiberMap e δ b a).mpr ha

/-- Lift a solution coordinatewise on the set where the formula holds. -/
theorem powerPair (e : M ↪ₑ[L] N) {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → M) (h : IsVaughtPair e δ b) :
    IsVaughtPair (up D e) δ (diag D L M ∘ b) := by
  refine ⟨?_,fiberInf (diag D L M) δ b h.2.1,Subset.antisymm ?_ ?_⟩
  · intro hs
    apply h.1
    intro y
    obtain ⟨x,hx⟩ := hs (diag D L N y)
    have he : (fun i => e (rep D x i)) =ᶠ[D] (fun _ => y) := Quotient.exact hx
    obtain ⟨i,hi⟩ := he.exists
    exact ⟨_,hi⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (fiberMap (up D e) _ _ a).mpr ha
  intro a ha
  let x := Sum.elim (rep D ∘ a) (fun j (_ : ℕ) => e (b j))
  have he : cls D ∘ x = Sum.elim a (up D e ∘ (diag D L M ∘ b)) := by
    funext j
    cases j with
    | inl i => exact cls_rep D (a i)
    | inr i => exact (up_cls D e (fun _ => b i)).symm
  have ht := (los D δ x).mp (he.symm ▸ (show δ.Realize (Sum.elim a
    (up D e ∘ (diag D L M ∘ b))) from ha))
  let r (i : ℕ) (j : Fin n) := rep D (a j) i
  have hr : ∀ᶠ i in D, ∃ c : Fin n → M, e ∘ c = r i := by
    filter_upwards [ht] with i hi
    have eq : (fun j => x j i) = Sum.elim (r i) (e ∘ b) := by
      funext j
      cases j <;> rfl
    rw [eq] at hi
    have hm : r i ∈ formulaFiber δ (e ∘ b) := hi
    rw [← h.2.2] at hm
    obtain ⟨c,_,hc⟩ := hm
    exact ⟨c,hc⟩
  let c (i : ℕ) := Classical.epsilon (fun d : Fin n → M => e ∘ d = r i)
  let d (j : Fin n) := cls D (fun i => c i j)
  have hd : up D e ∘ d = a := by
    funext j
    change up D e (cls D _) = a j
    rw [up_cls]
    apply Eq.trans _ (cls_rep D (a j))
    apply Quotient.sound
    exact hr.mono fun i hi => congrFun (Classical.epsilon_spec hi) j
  exact ⟨d, (fiberMap (up D e) δ _ d).mp (by rw [hd]; exact ha),hd⟩


omit [Nonempty M] [Nonempty N] in
theorem transfer (e : M ↪ₑ[L] N) (ba : ExtendsFiniteMaps L N M)
    (k : ℕ) (c : Fin k → N) : ∃ d : Fin k → M, SameFiniteType L c d := by
  let a : Fin 0 → M := Fin.elim0
  obtain ⟨d,hd⟩ := ba 0 k (e ∘ a) a (fun φ => e.map_formula φ a) c
  refine ⟨d, fun φ => ?_⟩
  simpa only [Formula.realize_relabel, Sum.elim_comp_inr] using
    hd (φ.relabel Sum.inr)

/-- Seed the construction with a point outside the image, the parameters,
and the coordinates of countably many distinct solutions. -/
theorem countablePair [Countable L.Symbols] (T : L.Theory) [M ⊨ T]
    (e : M ↪ₑ[L] N) {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M)
    (h : IsVaughtPair e δ b)
    (aa : ExtendsFiniteMaps L M M) (bb : ExtendsFiniteMaps L N N)
    (ba : ExtendsFiniteMaps L N M) :
    ∃ (A : Theory.ModelType.{u,v,w} T) (B : Theory.ModelType.{u,v,z} T)
      (f : A ↪ₑ[L] B) (p : Fin m → A),
      Countable A ∧ Countable B ∧ IsVaughtPair f δ p ∧ SameFiniteType L b p ∧
      ExtendsFiniteMaps L A A ∧ ExtendsFiniteMaps L B B ∧
      ∀ (k : ℕ) (c : Fin k → B), ∃ d : Fin k → A, SameFiniteType L c d := by
  obtain ⟨y,hy⟩ := not_forall.mp h.1
  let g := h.2.1.natEmbedding _
  let x := Classical.arbitrary M
  let s := insert x (range b ∪ ⋃ i : ℕ, range (g i).val)
  have cs : s.Countable := ((countable_range b).union
    (countable_iUnion fun i => countable_range (g i).val)).insert x
  obtain ⟨A,B,ca,cb,sa,tb,ab,hAA,hBB,hBA⟩ :=
    closePair e aa bb ba s {y} cs (countable_singleton _)
  have na : Nonempty A := ⟨⟨x,sa (mem_insert _ _)⟩⟩
  have nb : Nonempty B := ⟨⟨y,tb rfl⟩⟩
  have ma : A ⊨ T := (A.theory_model_iff T).mpr inferInstance
  have mb : B ⊨ T := (B.theory_model_iff T).mpr ((e.theory_model_iff T).mp inferInstance)
  let f : A ↪ₑ[L] B := {
    toFun := fun a => ⟨e a.val, (ab _).mp a.property⟩
    map_formula' := by
      intro l φ a
      exact (B.subtype.map_formula φ _).symm.trans
        ((e.map_formula φ (A.subtype ∘ a)).trans (A.subtype.map_formula φ a)) }
  let p : Fin m → A := fun j => ⟨b j, sa (Or.inr (Or.inl (mem_range_self j)))⟩
  refine ⟨ma.bundled,mb.bundled,f,p,ca,cb,?_,fun φ => A.subtype.map_formula φ p,
    hAA,hBB,transfer f hBA⟩
  change IsVaughtPair f δ p
  refine ⟨?_,?_,Subset.antisymm ?_ ?_⟩
  · intro hs
    obtain ⟨a,ha⟩ := hs ⟨y,tb rfl⟩
    exact hy ⟨a.val,congrArg Subtype.val ha⟩
  · let q : ℕ → Fin n → A := fun i j =>
      ⟨(g i).val j,sa (Or.inr (Or.inr (mem_iUnion.mpr ⟨i,mem_range_self j⟩)))⟩
    have hq : Function.Injective q := by
      intro i j hij
      exact g.injective (Subtype.ext (congrArg (fun a => A.subtype ∘ a) hij))
    apply (infinite_range_of_injective hq).mono
    rintro _ ⟨i,rfl⟩
    exact (fiberMap A.subtype δ p (q i)).mp (g i).property
  · rintro _ ⟨a,ha,rfl⟩
    exact (fiberMap f δ p a).mpr ha
  intro a ha
  have hm : B.subtype ∘ a ∈ formulaFiber δ (e ∘ b) :=
    (fiberMap B.subtype δ (f ∘ p) a).mpr ha
  rw [← h.2.2] at hm
  obtain ⟨c,hc,he⟩ := hm
  have hcA (i : Fin n) : c i ∈ A := by
    apply (ab _).mpr
    change (e ∘ c) i ∈ B
    change e ∘ c = B.subtype ∘ a at he
    rw [he]
    exact (a i).property
  let d : Fin n → A := fun i => ⟨c i,hcA i⟩
  exact ⟨d,(fiberMap A.subtype δ p d).mp hc,funext fun i => Subtype.ext (congrFun he i)⟩

end
end PairConstruction

open PairConstruction

/-- Reduce a Vaught pair to countable homogeneous models with the same
realized finite types, preserving the type of the witnessing parameters. -/
theorem pairHomogeneous {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M)
    (h : IsVaughtPair e δ b) :
    ∃ (A : Theory.ModelType.{u,v,w} T) (B : Theory.ModelType.{u,v,z} T)
      (f : A ↪ₑ[L] B) (p : Fin m → A),
      Countable A ∧ Countable B ∧ IsVaughtPair f δ p ∧ SameFiniteType L b p ∧
      ExtendsFiniteMaps L A A ∧ ExtendsFiniteMaps L B B ∧
      ∀ (k : ℕ) (c : Fin k → B), ∃ d : Fin k → A, SameFiniteType L c d := by
  let D := Ultrafilter.of (atTop : Filter ℕ)
  have hD : (D : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm : Power D M ⊨ T := ((diag D L M).theory_model_iff T).mp inferInstance
  obtain ⟨A,B,f,p,ca,cb,hp,ht,aa,bb,ba⟩ :=
    countablePair T (up D e) δ _ (powerPair D e δ b h)
      (extendsPower D hD) (extendsPower D hD) (extendsPower D hD)
  exact ⟨A,B,f,p,ca,cb,hp,fun φ => ((diag D L M).map_formula φ b).symm.trans (ht φ),
    aa,bb,ba⟩

end JointFoundations.FND03

