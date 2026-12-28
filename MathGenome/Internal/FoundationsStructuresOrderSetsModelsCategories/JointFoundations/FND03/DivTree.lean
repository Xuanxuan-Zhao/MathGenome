import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DivTree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z t
namespace JointFoundations.FND03
open private closureRealize realizeInst instF finiteRealizations from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
namespace DivTree

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {m d k : ℕ}

lemma extendTuple {κ : Cardinal.{t}} (hs : IsSaturated L N κ)
    (hm : lift.{t} (#M) < lift.{w} κ) {α : Type*} (x : α → M) (y : α → N)
    (test : ∀ φ : L.Formula α, φ.Realize x ↔ φ.Realize y) :
    ∃ e : M ↪ₑ[L] N, ∀ i, e (x i) = y i := by
  choose r hr using fun a : range x => a.property
  have h : IsPartialElementary L (range x) (y ∘ r) := by
    intro n a φ
    have g := test (φ.relabel (r ∘ a))
    rw [Formula.realize_relabel, Formula.realize_relabel,
      show x ∘ (r ∘ a) = fun i => (a i).val from funext fun _ => hr _] at g
    exact g
  obtain ⟨e,he⟩ := embedSmallOver hs hm _ _ h
  refine ⟨e,fun i => ?_⟩
  let a : range x := ⟨x i,i,rfl⟩
  refine (he a).trans ?_
  have g := test ((Term.var (r a)).equal (Term.var i))
  simpa using g.mp (by simpa using hr a)

lemma testOver {A : Set M} {α : Type*} {x y : α → M}
    (h : (namedTheory L A).typeOf x = (namedTheory L A).typeOf y)
    (φ : L.Formula (A ⊕ α)) :
    φ.Realize (Sum.elim Subtype.val x) ↔ φ.Realize (Sum.elim Subtype.val y) := by
  let ψ : L[[A]].Formula α := BoundedFormula.constantsVarsEquiv.symm φ
  have g : ψ.Realize x ↔ ψ.Realize y := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),
      ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),h]
  exact (variablesToNames (L := L) x default φ).symm.trans
    (g.trans (variablesToNames (L := L) y default φ))

lemma joint (φ : L.Formula (Fin m ⊕ Fin d)) (x : Fin k × Fin d → M) :
    (Formula.equivSentence.symm (Formula.iInf (fun r : Fin k =>
      instF φ (fun i => (r,i)))).exClosure).Realize x ↔
      ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (fun i => x (r,i))) := by
  classical
  let := constantsOn.structure x
  rw [Formula.realize_equivSentence_symm M _ x, closureRealize]
  apply exists_congr
  intro a
  rw [Formula.realize_iInf]
  exact forall_congr' fun r => realizeInst φ _ a

lemma moveBad (φ : L.Formula (Fin m ⊕ Fin d)) (x : Fin k × Fin d → M)
    (y : Fin k × Fin d → N)
    (test : ∀ ψ : L.Formula (Fin k × Fin d), ψ.Realize x ↔ ψ.Realize y)
    (h : ¬ ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (fun i => x (r,i)))) :
    ¬ ∃ a : Fin m → N, ∀ r, φ.Realize (Sum.elim a (fun i => y (r,i))) := by
  rw [← joint] at h ⊢
  exact mt (test _).mpr h

variable (C : Chain L M m) (J : Type (max u v w))

lemma stretch [LinearOrder J] [Infinite J] (n : ℕ) :
    ∃ (X : Type (max u v w)) (_ : L.Structure X) (_ : Nonempty X)
      (e : M ↪ₑ[L] X) (r : J → Fin (C.d n) → X),
      (∀ j (ψ : L.Formula (C.F n ⊕ Fin (C.d n))),
        ψ.Realize (Sum.elim Subtype.val (C.b n)) ↔
        ψ.Realize (Sum.elim (e ∘ Subtype.val) (r j))) ∧
      ∀ j : Fin (C.k n) → J, Function.Injective j →
        ¬ ∃ a : Fin m → X, ∀ i, (C.φ n).Realize (Sum.elim a (r (j i))) := by
  classical
  obtain ⟨I,lo,inf,s,i,_,hi,hs,hbad⟩ := C.witness n
  obtain ⟨X,S,ne,e,r,_,_,_,h,_⟩ := extractIndiscernible L (C.F n) s J
  have st := h hs
  refine ⟨X,S,ne,e,r,?_,?_⟩
  · intro j ψ
    have eq := (st 1 (fun _ => j) (by intro a b h; exact (not_lt_of_ge (Subsingleton.elim b a).le h).elim)).2
      (fun _ => i) (by intro a b h; exact (not_lt_of_ge (Subsingleton.elim b a).le h).elim)
    let f : C.F n ⊕ Fin (C.d n) → (e '' C.F n) ⊕ (Fin 1 × Fin (C.d n)) :=
      Sum.map (fun x => ⟨e x,x,x.property,rfl⟩) (fun a => (0,a))
    have g := testOver eq.symm (ψ.relabel f)
    rw [Formula.realize_relabel,Formula.realize_relabel] at g
    rw [← hi, ← e.map_formula]
    convert g using 1 <;> apply iff_of_eq <;> congr 1 <;> funext z <;> cases z <;> rfl
  · intro j hj
    let D := Finset.univ.image j
    have hd : D.card = C.k n := by
      simp [D, Finset.card_image_of_injective _ hj]
    let y := D.orderEmbOfFin hd
    obtain ⟨⟨x,hx⟩,ht⟩ := st _ y y.strictMono
    have eq := ht x hx
    have bad := moveBad (C.φ n) (subtuple s x) (subtuple r y)
      (by
        intro ψ
        have g := testOver eq.symm
          (ψ.relabel (Sum.inr : _ → (e '' C.F n) ⊕ _))
        rw [Formula.realize_relabel,Formula.realize_relabel] at g
        exact (e.map_formula ψ (subtuple s x)).symm.trans g)
      (hbad x hx.injective)
    rintro ⟨a,ha⟩
    apply bad
    refine ⟨a,fun q => ?_⟩
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (D.orderEmbOfFin_mem hd q)
    change (C.φ n).Realize (Sum.elim a (r (y q)))
    rw [show y q = j b from hb.symm]
    exact ha b


/-- Choose one stretch per level. At a node, embed that stretch over the parent
copy, then extend each successor tuple to an elementary copy of the source. -/
lemma build [LinearOrder J] [Infinite J] :
    ∃ (P : Type (max u v w)) (_ : L.Structure P) (_ : Nonempty P)
      (A : Set P), Nonempty (Tree C J A) ∧ #A ≤ #J := by
  classical
  choose X S ne e r test bad using stretch C J
  let κ := Order.succ (max ℵ₀ (max (lift.{max u v w} (#M)) (⨆ n, #(X n))))
  have hk : ℵ₀ ≤ κ := (le_max_left _ _).trans (Order.le_succ _)
  have hm : lift.{max u v w} (#M) < lift.{w} κ := by
    rw [lift_id'.{w,max u v} κ]
    exact (le_max_of_le_right (le_max_left _ _)).trans_lt (Order.lt_succ _)
  obtain ⟨P,T,np,⟨root⟩,sat,_⟩ := ambientExtension L M κ hk
  have step (n : ℕ) (p : M ↪ₑ[L] P) :
      ∃ q : J → M ↪ₑ[L] P, (∀ j x, x ∈ C.F n → q j x = p x) ∧
        ∀ j : Fin (C.k n) → J, Function.Injective j →
          ¬ ∃ a : Fin m → P, ∀ i, (C.φ n).Realize (Sum.elim a (q (j i) ∘ C.b n)) := by
    let := S n
    let := ne n
    have hx : lift.{max u v w} (#(X n)) < lift.{max u v w} κ := by
      simp only [lift_id]
      exact (le_max_of_le_right (le_max_of_le_right
        (le_ciSup (f := fun i => #(X i)) bddAbove_of_small n))).trans_lt (Order.lt_succ _)
    obtain ⟨g,hg⟩ := extendTuple sat hx (e n) p
      (fun ψ => ((e n).map_formula ψ id).trans (p.map_formula ψ id).symm)
    have one (j : J) := extendTuple sat hm (Sum.elim (Subtype.val : C.F n → M) (C.b n))
      (g ∘ Sum.elim (e n ∘ Subtype.val) (r n j))
      (fun ψ => (test n j ψ).trans (g.map_formula ψ _).symm)
    choose q hq using one
    refine ⟨q,fun j x h => (hq j (.inl ⟨x,h⟩)).trans (hg x),?_⟩
    intro j hj
    have eq (i) : q (j i) ∘ C.b n = g ∘ r n (j i) :=
      funext fun a => hq (j i) (.inr a)
    simp_rw [eq]
    exact moveBad (C.φ n) (subtuple (r n) j) (g ∘ subtuple (r n) j)
      (fun ψ => (g.map_formula ψ _).symm) (bad n j hj)
  choose nextCopy agree inconsistent using step
  let copy : List J → M ↪ₑ[L] P := List.rec root (fun j l p => nextCopy l.length p j)
  let B (l : List J) := copy l '' C.F l.length
  refine ⟨P,T,np,⋃ l, B l,⟨⟨copy,fun l j => agree _ (copy l) j,
    fun l x hx => mem_iUnion.mpr ⟨l,x,hx,rfl⟩,fun l => inconsistent _ (copy l)⟩⟩,?_⟩
  apply (mk_iUnion_le B).trans
  rw [mk_list_eq_mk]
  refine (mul_le_mul' le_rfl ?_).trans (mul_eq_self (aleph0_le_mk J)).le
  apply ciSup_le'
  intro l
  have := ((C.finite l.length).image (copy l)).fintype
  exact mk_le_aleph0.trans (aleph0_le_mk J)


variable {C J} {P : Type (max u v w)} [L.Structure P] [Nonempty P] {A : Set P}

omit [Nonempty P] in
lemma Tree.agree (t : Tree C J A) (f : ℕ → J) {i j : ℕ} (h : i ≤ j)
    (x : M) (hx : x ∈ C.F i) : t.copy (node f j) x = t.copy (node f i) x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    exact (t.coherent (node f j) (f j) x (by rw [node_length]; exact C.mono h hx)).trans ih

lemma Tree.path (t : Tree C J A) (f : ℕ → J) : ∃ p, t.Fits p f := by
  classical
  let g := fun n => instF (C.φ n) (t.edge f n)
  have fin : ∀ D : Finset ℕ, ∃ a : Fin m → P, ∀ n ∈ D, (g n).Realize a := by
    intro D
    obtain ⟨a,ha⟩ := C.consistent D
    let e := t.copy (node f (D.sup id + 1))
    refine ⟨e ∘ a,fun n hn => ?_⟩
    have eq : (fun i => (t.edge f n i).val) = e ∘ C.b n :=
      funext fun i => (t.agree f (Nat.succ_le_succ (Finset.le_sup (f := id) hn))
        _ (C.mem n i)).symm
    apply (realizeInst (C.φ n) (t.edge f n) _).mpr
    change (C.φ n).Realize (Sum.elim (e ∘ a) (fun i => (t.edge f n i).val))
    rw [eq, ← Sum.comp_elim]
    exact (e.map_formula _ _).mpr (ha n hn)
  obtain ⟨X⟩ := (finiteRealizations P g).mpr fin
  let := (L[[A]].lhomWithConstants (Fin m)).reduct X
  have : X ⊨ namedTheory L A := (LHom.onTheory_model _ _).mp
    ((Theory.model_iff _).mpr fun _ h => (Theory.model_iff _).mp X.is_model _ (Or.inl h))
  refine ⟨(namedTheory L A).typeOf (fun i : Fin m => (L[[A]].con i : X)),?_⟩
  intro n
  change Formula.equivSentence (g n) ∈ _
  rw [Theory.CompleteType.formula_mem_typeOf]
  exact (Formula.realize_equivSentence X (g n)).mp
    ((Theory.model_iff _).mp X.is_model _ (Or.inr ⟨n,rfl⟩))

def Tree.child (t : Tree C J A) (l : List J) (j : J) (i : Fin (C.d l.length)) : A :=
  ⟨t.copy (j :: l) (C.b l.length i), t.covers _ _ (C.mem _ _)⟩

def Tree.choices (t : Tree C J A) (p : TypesOver L A m) (l : List J) : Set J :=
  {j | Formula.equivSentence (instF (C.φ l.length) (t.child l j)) ∈ p}

lemma Tree.few (t : Tree C J A) (p : TypesOver L A m) (l : List J) :
    (t.choices p l).Finite := by
  classical
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  let j := fun i : Fin (C.k l.length) => (e i.val).val
  have : NeZero (C.k l.length) := ⟨(C.pos _).ne'⟩
  let g := fun i => instF (C.φ l.length) (t.child l (j i))
  have fin := (finiteRealizations P g).mp (p.isMaximal.1.mono (union_subset p.subset
    (by rintro _ ⟨i,rfl⟩; exact (e i.val).property)))
  obtain ⟨a,ha⟩ := fin Finset.univ
  exact t.sibling l j (Subtype.val_injective.comp (e.injective.comp Fin.val_injective))
    ⟨a,fun i => (realizeInst _ _ _).mp (ha i (Finset.mem_univ i))⟩


omit [Nonempty P] in
lemma Tree.selected (t : Tree C J A) {p : TypesOver L A m} {f : ℕ → J}
    (h : t.Fits p f) (n : ℕ) : f n ∈ t.choices p (node f n) := by
  have aux (l : List J) (j : J) (i : ℕ) (hi : l.length = i)
      (b : Fin (C.d i) → A) (hb : ∀ a, (b a).val = t.copy (j :: l) (C.b i a))
      (hp : Formula.equivSentence (instF (C.φ i) b) ∈ p) : j ∈ t.choices p l := by
    subst i
    rw [show b = t.child l j from funext fun a => Subtype.ext (hb a)] at hp
    exact hp
  exact aux _ _ n (node_length f n) (t.edge f n) (fun _ => rfl) (h n)

/-- Record the index of the chosen child among those allowed by the type.
The code determines the prefix by induction, even when the bound varies. -/
lemma Tree.bound (t : Tree C J A) (p : TypesOver L A m) :
    #{f | t.Fits p f} ≤ 𝔠 := by
  classical
  have hs (l : List J) : Nonempty (t.choices p l ↪ ℕ) := by
    have := (t.few p l).fintype
    exact ⟨(Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding⟩
  let code := fun l => Classical.choice (hs l)
  let X := {f | t.Fits p f}
  let c (f : X) (n : ℕ) := code (node f.val n) ⟨f.val n, t.selected f.property n⟩
  have inj : Function.Injective c := by
    intro f g eq
    have step (n : ℕ) (hn : node f.val n = node g.val n) : f.val n = g.val n := by
      have aux (l l' : List J) (e : l = l') (a : t.choices p l) (b : t.choices p l')
          (h : code l a = code l' b) : a.val = b.val := by
        subst l'
        exact congrArg Subtype.val ((code l).injective h)
      exact aux _ _ hn ⟨_,t.selected f.property n⟩ ⟨_,t.selected g.property n⟩ (congrFun eq n)
    have he (n : ℕ) : node f.val n = node g.val n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [node,node,step n ih,ih]
    exact Subtype.ext (funext fun n => step n (he n))
  simpa [mk_arrow,aleph0_power_aleph0] using lift_mk_le_lift_mk_of_injective inj

lemma Tree.many (t : Tree C J A) (hc : 𝔠 ≤ #J) (hp : #J < #J ^ ℵ₀)
    {Y : Type (max u v w)} (q : TypesOver L A m → Y)
    (he : ∀ p p', q p = q p' → ∀ f, t.Fits p f → t.Fits p' f) : #J < #Y := by
  classical
  have hj := aleph0_lt_continuum.le.trans hc
  have : Infinite J := infinite_iff.mpr hj
  let p₀ := (t.path (fun _ => Classical.arbitrary J)).choose
  have ex (y : Y) : ∃ p, ∀ a, q a = y → q a = q p := by
    by_cases h : ∃ a, q a = y
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ e => e.trans ha.symm⟩
    · exact ⟨p₀,fun a e => (h ⟨a,e⟩).elim⟩
  choose r hr using ex
  let B (y : Y) := {f | t.Fits (r y) f}
  have hu : (⋃ y, B y) = Set.univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨a,ha⟩ := t.path f
    exact mem_iUnion.mpr ⟨q a,he _ _ (hr _ a rfl) f ha⟩
  by_contra! h
  have hh := (mk_iUnion_le B).trans ((mul_le_mul' h
    (ciSup_le' (fun y => (t.bound (r y)).trans hc))).trans (mul_eq_self hj).le)
  rw [hu,mk_univ,mk_arrow] at hh
  exact hp.not_ge (by simpa using hh)

end DivTree
open DivTree

theorem dividingTree {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {m : ℕ}
    (C : Chain L M m) (J : Type (max u v w)) [LinearOrder J] (hc : 𝔠 ≤ #J)
    (hp : #J < #J ^ ℵ₀) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (A : Set N) (t : Tree C J A), #A ≤ #J ∧
      (∀ f, ∃ p, t.Fits p f) ∧
      (∀ p, #{f | t.Fits p f} ≤ 𝔠) ∧ #J < #(TypesOver L A m) ∧
      ∀ (d : ℕ) (ψ : L.Formula (Fin m ⊕ Fin d)),
        (∀ n, (⟨C.d n,C.φ n⟩ : Σ r, L.Formula (Fin m ⊕ Fin r)) = ⟨d,ψ⟩) →
        #J < #(localTypes ψ A) := by
  have : Infinite J := infinite_iff.mpr (aleph0_lt_continuum.le.trans hc)
  obtain ⟨N,S,ne,A,⟨t⟩,h⟩ := build C J
  refine ⟨N,S,ne,A,t,h,t.path,t.bound,t.many hc hp id ?_,?_⟩
  · rintro p p' (e : p = p')
    subst p'
    exact fun _ => id
  intro d ψ hs
  let q (p : TypesOver L A m) : localTypes ψ A :=
    ⟨{b | Formula.equivSentence (localInstance ψ b) ∈ p},p,rfl⟩
  apply t.many hc hp q
  intro p p' eq f hf n
  let W (a : Σ r, L.Formula (Fin m ⊕ Fin r)) :=
    ∀ b : Fin a.1 → A, Formula.equivSentence (localInstance a.2 b) ∈ p →
      Formula.equivSentence (localInstance a.2 b) ∈ p'
  have hw : W ⟨d,ψ⟩ := fun b hb => (show b ∈ (q p').val from eq ▸
    (show b ∈ (q p).val from hb))
  have g : W ⟨C.d n,C.φ n⟩ := (hs n).symm ▸ hw
  exact g (t.edge f n) (hf n)

/-- König's diagonal inequality applied to consecutive levels. -/
theorem DivTree.power_sup (f : ℕ → Cardinal.{w}) (h : ∀ n, f n < f (n+1)) :
    (⨆ n, f n) < (⨆ n, f n) ^ ℵ₀ := by
  have le (n) : f n ≤ ⨆ i, f i := le_ciSup (f := f) bddAbove_of_small n
  have e := (sum_lt_prod f (fun n => f (n+1)) h).trans_le
    (prod_le_prod _ (fun _ => ⨆ i, f i) (fun n => le (n+1)))
  have hs : (⨆ n, f n) ≤ sum f := ciSup_le' (le_sum f)
  simpa [prod_const] using hs.trans_lt e

private lemma first_le_sup (f : ℕ → Cardinal.{w}) : f 0 ≤ ⨆ i, f i :=
  le_ciSup (f := f) bddAbove_of_small (0 : ℕ)

theorem largeBranching (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ 𝔠 ≤ κ ∧ κ < κ ^ ℵ₀ := by
  let f : ℕ → Cardinal.{w} := Nat.rec (Order.succ (max μ 𝔠)) (fun _ x => Order.succ x)
  have h (n : ℕ) : f n < f (n+1) := Order.lt_succ _
  have h0 : max μ 𝔠 < ⨆ n, f n :=
    (show max μ 𝔠 < f 0 from Order.lt_succ _).trans_le (first_le_sup f)
  exact ⟨_,(le_max_left _ _).trans_lt h0,(le_max_right _ _).trans h0.le,power_sup f h⟩

end JointFoundations.FND03
