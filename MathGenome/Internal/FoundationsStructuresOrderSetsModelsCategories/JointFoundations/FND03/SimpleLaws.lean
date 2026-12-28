import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Kim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ExtensionBase
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LongExtract

open FirstOrder FirstOrder.Language Cardinal Order Set
universe u t z
namespace JointFoundations.FND03
open BF Witness Relative Kim
variable {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
  {κ μ : Cardinal.{u}} {A B C : Set M} {α : Type t} {β : Type z}

namespace Simple
set_option linter.unusedSectionVars false

lemma dividing_implies_forking {n : ℕ} {φ : L.Formula (α ⊕ Fin n)} {b : Fin n → M}
    (h : DividesOver L κ A φ b) : ForksOver L κ A φ b :=
  ⟨1,fun _ => n,fun _ => φ,fun _ => b,fun _ => h,fun _ r => ⟨0,r⟩⟩

lemma nondividing_of_independent {a : α → M} (h : IndependentOver L κ A a B) :
    ¬ TypeDividesOver L κ A ((namedTheory L (A ∪ B)).typeOf a) := by
  rintro ⟨n,φ,p,hp,d⟩
  exact independent_iff_nonforking.mp h ⟨n,φ,p,hp,dividing_implies_forking d⟩

lemma indiscernible_reindex {s : ℕ → α → M} (hs : IsIndiscernibleOver L A s)
    (j : β → α) : IsIndiscernibleOver L A (fun i => s i ∘ j) := by
  intro n x y hx hy
  apply SetLike.ext
  intro σ
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  let ψ := φ.relabel (Prod.map (id : Fin n → Fin n) j)
  have h := congrArg (fun p : (namedTheory L A).CompleteType (Fin n × α) =>
    Formula.equivSentence ψ ∈ p) (hs n x y hx hy)
  simp only [ψ,Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel] at h
  rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf]
  exact Iff.of_eq h

def Strong (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{u}) (A : Set M) (s : ℕ → α → M) :=
  IsIndiscernibleOver L A s ∧ ∀ i, IndependentOver L κ A (s i) (⋃ j < i, range (s j))

lemma Strong.project {s : ℕ → α → M} (hs : Strong L κ A s) (j : β → α) :
    Strong L κ A (fun i => s i ∘ j) := by
  refine ⟨indiscernible_reindex hs.1 j,fun i => independent_mono (hs.2 i) ?_ j⟩
  exact iUnion₂_mono fun k _ => range_comp_subset_range _ _

lemma Strong.morley {s : ℕ → α → M} (hs : Strong L κ A s) : IsMorleySequence L κ A s :=
  ⟨hs.1,fun i => nondividing_of_independent (hs.2 i)⟩

lemma fixImage (e : M ≃[L] M) (h : ∀ x ∈ A, e x = x) : e '' A = A := by
  exact image_congr h |>.trans (image_id A)

lemma indiscernible_subset {I : Type*} [LinearOrder I] {s : I → α → M} (hs : IsIndiscernibleOver L B s) (h : A ⊆ B) :
    IsIndiscernibleOver L A s := by
  intro n x y hx hy
  have eq (z : Fin n → I) := restrict_typeOf (L := L) h (subtuple s z)
  exact (eq x).symm.trans ((congrArg (restrictParameters h) (hs n x y hx hy)).trans (eq y))

lemma successiveExtensions (hm : IsAmbient T M κ) (ha : #A < κ) (hc : #C < κ)
    {δ : Type u} (hd : #δ < κ) (b : δ → M) (h : IndependentOver L κ A b C) :
    ∃ s : κ.ord.ToType → δ → M, ∀ i,
      (namedTheory L (A ∪ C)).typeOf (s i) = (namedTheory L (A ∪ C)).typeOf b ∧
      IndependentOver L κ A (s i) (C ∪ ⋃ j < i, range (s j)) := by
  let I := κ.ord.ToType
  have step (i : I) (g : ∀ j : I, j < i → δ → M) :
      ∃ x : δ → M, (namedTheory L (A ∪ C)).typeOf x = (namedTheory L (A ∪ C)).typeOf b ∧
        IndependentOver L κ A x (C ∪ ⋃ j, ⋃ hj : j < i, range (g j hj)) := by
    apply independent_extension hm.2.2.2.1 _ (lift_lt.mpr hd) h
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt hm.2.2.1.le ha
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt hm.2.2.1.le hc
    let f : ↥(Iio i) × δ → M := fun p => g p.1.val p.1.property p.2
    refine (mk_le_mk_of_subset (t := range f) ?_).trans_lt (mk_range_le.trans_lt ?_)
    · intro x hx
      obtain ⟨j,hj,k,rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨(⟨j,hj⟩,k),rfl⟩
    · simp only [mk_prod,lift_id]
      exact mul_lt_of_lt hm.2.2.1.le (by simpa [I] using mk_Iio_lt i (by simp [I])) hd
  choose f hf using step
  let s := (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix f
  refine ⟨s,fun i => ?_⟩
  have eq : s i = f i (fun j _ => s j) := WellFounded.fix_eq _ _ _
  rw [eq]
  exact hf i (fun j _ => s j)

/-- Extract over the larger parameter set, then transport independence of each
finite initial segment by an automorphism fixing that set. -/
lemma extractStrong (hm : IsAmbient T M κ) (ht : tau L ≤ μ) (hk : μ < κ)
    (hl : extractionLength (2 ^ μ) ≤ κ) (ha : #A ≤ μ) (hc : #C ≤ μ)
    {δ : Type u} (hd : #δ ≤ μ) (b : δ → M) (h : IndependentOver L κ A b C) :
    ∃ s : ℕ → δ → M, s 0 = b ∧ IsIndiscernibleOver L (A ∪ C) s ∧ Strong L κ A s := by
  let D := A ∪ C
  have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
  have hD : #D ≤ μ := (mk_union_le _ _).trans (add_le_of_le inf ha hc)
  have sm : #D < κ := hD.trans_lt hk
  have sd : Below κ δ := lift_lt.mpr (hd.trans_lt hk)
  obtain ⟨t,hts⟩ := successiveExtensions hm (ha.trans_lt hk) (hc.trans_lt hk) (hd.trans_lt hk) b h
  have bd := listBound L D t μ hd
  have eq : max L.card ℵ₀ + #D + μ = μ :=
    le_antisymm (add_le_of_le inf (add_le_of_le inf ht hD) le_rfl) (le_add_left le_rfl)
  dsimp only at bd
  rw [eq] at bd
  have sn (n : ℕ) : Below κ (Fin n × δ) := by
    unfold Below
    simp only [lift_id,mk_prod,mk_fin,lift_natCast,lift_uzero]
    exact mul_lt_of_lt hm.2.2.1.le (natCast_lt_aleph0.trans hm.2.2.1) (hd.trans_lt hk)
  have sw : Below κ (ℕ × δ) := by
    unfold Below
    simp only [lift_id,mk_prod,mk_nat,lift_aleph0,lift_uzero]
    exact mul_lt_of_lt hm.2.2.1.le hm.2.2.1 (hd.trans_lt hk)
  obtain ⟨r,ir,hr⟩ := longExtractInModel L D t _ bd.1 (by simpa using hl) bd.2
    (hm.2.2.2.1.realizeSmallTuple sm sw)
  obtain ⟨x,_,hx⟩ := hr 1
  obtain ⟨e,fix,he⟩ := move hm sm (sn 1) (hx _ (one 0))
  have h0 : (namedTheory L D).typeOf (r 0) = (namedTheory L D).typeOf b :=
    (byAuto e fix (show ⇑e ∘ r 0 = t (x 0) from funext fun j => congrFun he (0,j))).trans
      (hts (x 0)).1
  obtain ⟨f,hf,ef⟩ := move hm sm sd h0
  let s := fun i => ⇑f ∘ r i
  have si : IsIndiscernibleOver L D s := by
    intro n y z hy hz
    exact (byAuto f hf (x := subtuple r y) rfl).symm.trans
      ((ir n y z hy hz).trans (byAuto f hf (x := subtuple r z) rfl))
  refine ⟨s,ef,si,indiscernible_subset si subset_union_left,?_⟩
  intro i
  obtain ⟨x,hx,hx'⟩ := hr (i+1)
  let y : Fin (i+1) → ℕ := Fin.val
  have eqs : (namedTheory L D).typeOf (subtuple t x) = (namedTheory L D).typeOf (subtuple s y) :=
    (hx' y Fin.val_strictMono).symm.trans (byAuto f hf rfl)
  obtain ⟨g,hg,eg⟩ := move hm sm (sn _) eqs
  have ge (j : Fin (i+1)) : ⇑g ∘ t (x j) = s j.val := funext fun k => congrFun eg (j,k)
  have ih := (independent_map g).mp (hts (x (Fin.last i))).2
  rw [fixImage g (A := A) (fun m hm => hg m (Or.inl hm)),ge] at ih
  refine independent_mono ih ?_ id
  intro m hm'
  obtain ⟨j,hj,k,rfl⟩ := mem_iUnion₂.mp hm'
  let q : Fin (i+1) := ⟨j,by omega⟩
  exact ⟨_,Or.inr (mem_iUnion₂.mpr ⟨x q,hx (show q < Fin.last i from hj),mem_range_self k⟩),
    congrFun (ge q) k⟩

lemma rangeCard_le (a : α → M) (h : lift.{u} (#α) ≤ lift.{t} μ) : #(range a) ≤ μ := by
  exact lift_le.mp ((lift_mk_le_lift_mk_of_surjective (rangeFactorization_surjective (f := a))).trans h)

lemma strongMorleyOver (hm : IsAmbient T M κ) (ht : tau L ≤ μ) (hk : μ < κ)
    (hl : extractionLength (2 ^ μ) ≤ κ) (ha : #A ≤ μ) (hc : #C ≤ μ)
    (hd : lift.{u} (#α) ≤ lift.{t} μ) (b : α → M) (h : IndependentOver L κ A b C) :
    ∃ s : ℕ → α → M, s 0 = b ∧ IsIndiscernibleOver L (A ∪ C) s ∧ Strong L κ A s := by
  choose j hj using fun m : range b => m.property
  have hb := independent_mono h (Subset.refl _) j
  rw [show b ∘ j = Subtype.val from funext hj] at hb
  obtain ⟨s,hs,hi,hst⟩ := extractStrong hm ht hk hl ha hc (rangeCard_le b hd) _ hb
  let p := rangeFactorization b
  exact ⟨_,by rw [hs]; rfl,indiscernible_reindex hi p,hst.project p⟩

end Simple
open Simple

variable (hm : IsAmbient T M κ) (simple : SimpleTheory T) (ht : tau L ≤ μ) (hk : μ < κ)
    (hs : succ (tau L) < κ) (hl : extractionLength (2 ^ μ) ≤ κ)
include hm simple ht hk hs hl

set_option linter.unusedSectionVars false

theorem morleyOver {A C : Set M} (ha : #A ≤ μ) (hc : #C ≤ μ) {α : Type t} (hd : lift.{u} (#α) ≤ lift.{t} μ)
    (b : α → M) (h : IndependentOver L κ A b C) :
    ∃ s : ℕ → α → M, s 0 = b ∧ IsIndiscernibleOver L (A ∪ C) s ∧ IsMorleySequence L κ A s := by
  obtain ⟨s,h0,hi,hst⟩ := strongMorleyOver hm ht hk hl ha hc hd b h
  exact ⟨s,h0,hi,hst.morley⟩

theorem morleyType {A : Set M} (ha : #A ≤ μ) {α : Type t} (hd : lift.{u} (#α) ≤ lift.{t} μ)
    (p : (namedTheory L A).CompleteType α) :
    ∃ s : ℕ → α → M, IsMorleySequence L κ A s ∧ ∀ i, (namedTheory L A).typeOf (s i) = p := by
  obtain ⟨b,rfl⟩ := hm.2.2.2.1.realizeSmallTuple (ha.trans_lt hk) (hd.trans_lt (lift_lt.mpr hk)) p
  have h : IndependentOver L κ A b ∅ := by
    apply independent_iff_nonforking.mpr
    rw [union_empty]
    exact extensionBase hm simple _
  obtain ⟨s,h0,_,hi⟩ := morleyOver hm simple ht hk hs hl ha (by simp) hd b h
  exact ⟨s,hi,fun i => (single hi.1 i 0).trans (by rw [h0])⟩

namespace Simple

omit hm simple ht hk hs hl in
lemma finitePigeonhole {d : ℕ} (k : Fin d → ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin d,
      ∃ i, ∃ j : Fin (k i) → Fin N, Function.Injective j ∧ ∀ r, f (j r) = i := by
  classical
  let N := Fintype.card (Σ i, Fin (k i)) + 1
  refine ⟨N,by omega,fun f => ?_⟩
  by_contra! h
  have g (i : Fin d) : Nonempty ({x // f x = i} ↪ Fin (k i)) := by
    rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_fin]
    by_contra! a
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (k i)) ≤ Fintype.card {x // f x = i} by simpa using a.le)
    obtain ⟨r,hr⟩ := h i (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
    exact hr (e r).property
  let e := fun i => (g i).some
  let p : Fin N → Σ i, Fin (k i) := fun x => ⟨f x,e _ ⟨x,rfl⟩⟩
  have inj : Function.Injective p := by
    intro x y he
    have aux (i j : Fin d) (a : {x // f x = i}) (b : {x // f x = j})
        (eq : (⟨i,e i a⟩ : Σ i, Fin (k i)) = ⟨j,e j b⟩) : a.val = b.val := by
      obtain ⟨rfl,h'⟩ := Sigma.mk.inj eq
      exact congrArg Subtype.val ((e i).injective (eq_of_heq h'))
    exact aux _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ he
  have q := Fintype.card_le_of_injective p inj
  rw [Fintype.card_fin] at q
  exact Nat.not_succ_le_self _ q

/-- Bundle all parameters into one sequence. Each disjunct has a uniform
Kim bound on its projection, so the sum of the bounds plus one suffices. -/
lemma finiteFork (ha : #A ≤ μ) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → M)
    (h : ForksOver L κ A φ b) : DividesOver L κ A φ b := by
  classical
  obtain ⟨d,l,ψ,c,div,cov⟩ := h
  let γ := Fin n ⊕ (Σ i, Fin (l i))
  let a : γ → M := Sum.elim b (fun p => c p.1 p.2)
  have ind : IndependentOver L κ A a ∅ := by
    apply independent_iff_nonforking.mpr
    rw [union_empty]
    exact extensionBase hm simple _
  have hg : lift.{u} (#γ) ≤ lift.{0} μ := by
    have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
    exact (by simp : lift.{u} (#γ) < ℵ₀).le.trans (by simpa using inf)
  obtain ⟨s,h0,_,st⟩ := strongMorleyOver hm ht hk hl ha (by simp) hg a ind
  let p (i : Fin d) (j : Fin (l i)) : γ := .inr ⟨i,j⟩
  have bad (i : Fin d) := kimLemma hm hs simple A (ha.trans_lt hk) (ψ i)
    (fun j => s j ∘ p i) (st.project (p i)).morley (by rw [h0]; exact div i)
  choose k hk' fail using bad
  obtain ⟨N,pos,pig⟩ := finitePigeonhole k
  let r := fun j : ULift.{u} ℕ => s j.down ∘ (Sum.inl : Fin n → γ)
  have ir : IsIndiscernibleOver L A r := by
    intro q x y hx hy
    exact (st.project (Sum.inl : Fin n → γ)).1 q (ULift.down ∘ x) (ULift.down ∘ y)
      (fun _ _ h => hx h) (fun _ _ h => hy h)
  refine ⟨ULift.{u} ℕ,inferInstance,inferInstance,by simpa using hm.2.2.1,r,⟨0⟩,
    fun i => Nat.zero_le i.down,by simp only [r,h0]; rfl,ir,N,pos,?_⟩
  rintro j hj ⟨x,hx⟩
  let y := ULift.down ∘ j
  have step (q : Fin N) : ∃ i, (ψ i).Realize (Sum.elim x (s (y q) ∘ p i)) := by
    obtain ⟨e,_,he⟩ := move hm (ha.trans_lt hk) (small hm γ)
      ((single st.1 (y q) 0).trans (by rw [h0]))
    obtain ⟨i,hi⟩ := cov (⇑e ∘ x) (mapInstance e (fun _ => rfl)
      (fun z => congrFun he (.inl z)) φ (hx q))
    refine ⟨i,mapInstance e.symm (fun z => e.symm_apply_apply _) (fun z => ?_) _ hi⟩
    exact e.injective ((e.apply_symm_apply _).trans (congrFun he (p i z)).symm)
  choose f hf using step
  obtain ⟨i,g,inj,eq⟩ := pig f
  refine fail i (y ∘ g) ((ULift.down_injective.comp hj).comp inj) ⟨x,fun z => ?_⟩
  have hz := hf (g z)
  rw [eq z] at hz
  exact hz

end Simple
open private retractFinite from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork

theorem forks_iff_divides {A : Set M} (ha : #A ≤ μ) {α : Type t} {n : ℕ}
    (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M) :
    ForksOver L κ A φ b ↔ DividesOver L κ A φ b := by
  classical
  refine ⟨fun h => ?_,dividing_implies_forking⟩
  obtain ⟨m,j,r,hj⟩ := retractFinite φ.freeVarFinset.toLeft
  obtain ⟨I,o,inf,hi,s,i,ho,eq,ir,k,pos,bad⟩ :=
    finiteFork hm simple ht hk hs hl ha _ _ (h.reindex r)
  refine ⟨I,o,inf,hi,s,i,ho,eq,ir,k,pos,?_⟩
  rintro g hg ⟨a,hg'⟩
  apply bad g hg
  refine ⟨a ∘ j,fun z => (relabelSumRealize r φ _ _).mpr ?_⟩
  let v : φ.freeVarFinset → M := fun i => Sum.elim a (s (g z)) i.val
  have test (x : α → M) (hx : ∀ i ∈ φ.freeVarFinset.toLeft, x i = a i) :
      Formula.Realize (φ.restrictFreeVar id) v ↔ φ.Realize (Sum.elim x (s (g z))) := by
    apply BoundedFormula.realize_restrictFreeVar
    rintro ⟨i|i,hi⟩
    · exact (hx i (Finset.mem_toLeft.mpr hi)).symm
    · rfl
  exact (test _ (fun i hi => congrArg a (hj i hi))).mp ((test a (fun _ _ => rfl)).mpr (hg' z))

theorem typeForks_iff_divides {A : Set M} (ha : #A ≤ μ) {B : Set M} {α : Type t}
    (p : (namedTheory L B).CompleteType α) :
    TypeForksOver L κ A p ↔ TypeDividesOver L κ A p := by
  constructor
  · rintro ⟨n,φ,b,h,f⟩
    exact ⟨n,φ,b,h,(forks_iff_divides hm simple ht hk hs hl ha _ _).mp f⟩
  · rintro ⟨n,φ,b,h,f⟩
    exact ⟨n,φ,b,h,dividing_implies_forking f⟩

/-- A parameter tuple may also use elements of the base. Relative
indiscernibility absorbs those coordinates without changing the base. -/
lemma Simple.parameters (ha : #A ≤ μ) (hb : #B ≤ μ) (hc : #C ≤ μ)
    (h : SetsIndependentOver L κ A B C) {n : ℕ} (p : Fin n → M)
    (hp : ∀ i, p i ∈ A ∪ B) : IndependentOver L κ A p C := by
  have smallA := ha.trans_lt hk
  have smallC : Below κ C := lift_lt.mpr (hc.trans_lt hk)
  have e := relativeIndisc hm A smallA (lift_lt.mpr (hb.trans_lt hk)) smallC
    (Subtype.val : B → M) (Subtype.val : C → M)
  have f := relativeIndisc hm A smallA (small hm _) smallC p (Subtype.val : C → M)
  rw [show range (Subtype.val : C → M) = C by simp] at e f
  rw [show range (Subtype.val : B → M) = B by simp] at e
  apply independent_iff_nonforking.mpr
  rw [typeForks_iff_divides hm simple ht hk hs hl ha]
  apply f.mpr
  intro I o inf hi s i ho h0 ir
  obtain ⟨r,hr,eq,isr⟩ := e.mp (nondividing_of_independent h) hi s i ho h0 ir
  refine ⟨r,hr,eq,indiscernible_subset isr (union_subset subset_union_left ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact hp j

theorem independent_symm {A B C : Set M} (ha : #A ≤ μ) (hb : #B ≤ μ) (hc : #C ≤ μ)
    (h : SetsIndependentOver L κ A B C) : SetsIndependentOver L κ A C B := by
  intro m j hf
  obtain ⟨n,φ,b,hb',hr,f⟩ := forks_typeOf_iff.mp hf
  have div := (forks_iff_divides hm simple ht hk hs hl ha _ _).mp f
  have ib := parameters hm simple ht hk hs hl ha hb hc h b hb'
  have inf : ℵ₀ ≤ μ := (le_max_right _ _).trans ht
  have fin : lift.{u} (#(Fin n)) ≤ lift.{0} μ := by
    simpa using (natCast_lt_aleph0 (n := n)).le.trans inf
  obtain ⟨s,h0,ir,st⟩ := morleyOver hm simple ht hk hs hl ha hc fin b ib
  obtain ⟨k,_,bad⟩ := kimLemma hm hs simple A (ha.trans_lt hk) φ s st (by rwa [h0])
  apply bad Fin.val Fin.val_injective
  refine ⟨Subtype.val ∘ j,fun q => ?_⟩
  have sm := ((mk_union_le A C).trans (add_le_of_le inf ha hc)).trans_lt hk
  obtain ⟨e,fix,he⟩ := move hm sm (small hm _) (single ir 0 q.val)
  rw [h0] at he
  exact mapInstance e (fun z => fix _ (Or.inr (j z).property)) (congrFun he) _ hr

omit hm simple ht hk hs hl in
lemma independent_range {a : α → M} :
    IndependentOver L κ A a B ↔ SetsIndependentOver L κ A (range a) B := by
  constructor
  · intro h
    choose j hj using fun x : range a => x.property
    have ih := independent_mono h (Subset.refl _) j
    rwa [show a ∘ j = Subtype.val from funext hj] at ih
  · intro h
    exact independent_mono h (Subset.refl _) (rangeFactorization a)

theorem independent_trans {A B C : Set M} (ab : A ⊆ B) (_bc : B ⊆ C)
    (hb : #B ≤ μ) (hc : #C ≤ μ) {α : Type t} (hx : lift.{u} (#α) ≤ lift.{t} μ)
    (a : α → M) (h : IndependentOver L κ A a B) (g : IndependentOver L κ B a C) :
    IndependentOver L κ A a C := by
  have ha := (mk_le_mk_of_subset ab).trans hb
  have hr := rangeCard_le a hx
  have bh := independent_symm hm simple ht hk hs hl ha hr hb (independent_range.mp h)
  have ch := independent_symm hm simple ht hk hs hl hb hr hc (independent_range.mp g)
  apply independent_range.mpr
  apply independent_symm hm simple ht hk hs hl ha hc hr
  have sm := ((mk_union_le A (range a)).trans
    (add_le_of_le ((le_max_right _ _).trans ht) ha hr)).trans_lt hk
  have d := concatNondividing hm A (A ∪ range a) subset_union_left sm
    (lift_lt.mpr (hb.trans_lt hk)) (lift_lt.mpr (hc.trans_lt hk))
    (Subtype.val : B → M) (Subtype.val : C → M) (nondividing_of_independent bh) (by
      rw [Subtype.range_coe,union_right_comm,union_eq_self_of_subset_left ab]
      exact nondividing_of_independent ch)
  have ih := (independent_iff_nonforking (B := range a)).mpr
    (mt (typeForks_iff_divides hm simple ht hk hs hl ha _).mp d)
  exact independent_mono ih (Subset.refl _) Sum.inr

theorem localCharacter {B : Set M} (hb : #B < κ) {n : ℕ} (p : TypesOver L B n) :
    ∃ A : Set M, A ⊆ B ∧ #A ≤ tau L ∧ ¬ TypeForksOver L κ A p := by
  obtain ⟨A,sub,ha,h⟩ := simple M κ hm B hb n p
  exact ⟨A,sub,ha,mt (typeForks_iff_divides hm simple ht hk hs hl (ha.trans ht) p).mp h⟩

end JointFoundations.FND03
