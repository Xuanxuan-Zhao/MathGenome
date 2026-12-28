import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DirectLimit
import Mathlib.SetTheory.Cardinal.Regular

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t
namespace JointFoundations.FND03
namespace Saturation
noncomputable section

variable {L : Language.{u,v}}

/-- Every tuple of length one in a further elementary extension has a
representative in the target satisfying its formulas over the source. -/
def Rich {M N : Type w} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) : Prop :=
  ∀ {P : Type w} [L.Structure P] [Nonempty P] (f : N ↪ₑ[L] P) (a : Fin 1 → P),
    ∃ b : Fin 1 → N, ∀ (α : Type w) (x : α → M) (φ : L.Formula (α ⊕ Fin 1)),
      φ.Realize (Sum.elim (f ∘ e ∘ x) a) → φ.Realize (Sum.elim (e ∘ x) b)

theorem richExtension (L : Language.{u,v}) (M : Type (max u v w)) [L.Structure M]
    [Nonempty M] : ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N), Rich e := by
  let U : Set M := Set.univ
  let s := fun p : TypesOver L U 1 => Formula.equivSentence ⁻¹' p.toTheory
  have hs (p : TypesOver L U 1) : IsPartialTypeOver L U (s p) :=
    p.isMaximal.1.mono (Set.union_subset p.subset (Set.image_preimage_subset _ _))
  obtain ⟨N,S,ne,e,b,hb⟩ := realizeFamily L (fun _ => U) (fun _ => Fin 1) s hs
  refine ⟨N,S,ne,e,?_⟩
  intro P SP np f a
  obtain ⟨p,hp⟩ := extensionTupleType (f.comp e) U a
  let := constantsOn.structure (fun c : U => e c.val)
  let := constantsOn.structure (fun c : U => f (e c.val))
  refine ⟨b p, ?_⟩
  intro α x φ hφ
  let r : α ⊕ Fin 1 → U ⊕ Fin 1 := Sum.map (fun i => ⟨x i, trivial⟩) id
  let ψ : L[[U]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (φ.relabel r)
  have hψ : ψ.Realize a := by
    apply BoundedFormula.realize_constantsVarsEquiv.mp
    simp only [ψ, Equiv.apply_symm_apply]
    apply Formula.realize_relabel.mpr
    convert hφ using 1
    funext i
    cases i <;> rfl
  have h := BoundedFormula.realize_constantsVarsEquiv.mpr (hb p ψ ((hp ψ).mpr hψ))
  simp only [ψ, Equiv.apply_symm_apply] at h
  convert Formula.realize_relabel.mp h using 1
  funext i
  cases i <;> rfl

abbrev Obj (L : Language.{u,v}) := Theory.ModelType.{u,v,w} (∅ : L.Theory)

/-- Recording the incoming maps by index and domain makes the codomain
of the well-founded recursion independent of its earlier values. -/
structure Node (L : Language.{u,v}) (I : Type z) where
  obj : Obj.{u,v,w} L
  incoming : I → (X : Obj.{u,v,w} L) → Option (X ↪ₑ[L] obj)

variable {I : Type z} [LinearOrder I] {M : Type t} [L.Structure M]

def Good (L : Language.{u,v}) (M : Type t) [L.Structure M] (j : I)
    (D : ∀ i, i < j → Node.{u,v,w,z} L I) (Y : Node.{u,v,w,z} L I) : Prop :=
  Nonempty (M ↪ₑ[L] Y.obj) ∧
  ∃ g : ∀ i (h : i < j), (D i h).obj ↪ₑ[L] Y.obj,
    (∀ i h, Y.incoming i (D i h).obj = some (g i h)) ∧
    (∀ i h, Rich (g i h)) ∧
    ∀ i k (hik : i < k) (hk : k < j)
      (e : (D i (hik.trans hk)).obj ↪ₑ[L] (D k hk).obj),
      (D k hk).incoming i (D i (hik.trans hk)).obj = some e →
      ∀ x, g k hk (e x) = g i (hik.trans hk) x

/-- Form the elementary union given the transition maps for strict inequalities. -/
theorem unionCone [Nonempty I] (X : I → Obj.{u,v,w} L)
    (g : ∀ i j, i < j → X i ↪ₑ[L] X j)
    (tr : ∀ i j k (h : i < j) (h' : j < k) x,
      g j k h' (g i j h x) = g i k (h.trans h') x) :
    ∃ (Y : Obj.{u,v,max w z} L) (e : ∀ i, X i ↪ₑ[L] Y),
      (∀ i j (h : i < j) x, e j (g i j h x) = e i x) ∧
      ∀ y : Y, ∃ i x, e i x = y := by
  let f (i j : I) (h : i ≤ j) : X i ↪ₑ[L] X j :=
    if hij : i < j then g i j hij else
      (le_antisymm h (le_of_not_gt hij)) ▸ (ElementaryEmbedding.refl L (X i))
  have fs (i : I) : f i i le_rfl = ElementaryEmbedding.refl L (X i) := by
    simp [f]
  have fg (i j : I) (h : i < j) : f i j h.le = g i j h := by simp [f,h]
  let G := fun i => (X i : Type w)
  let F := fun i j h => (f i j h).toEmbedding
  let : DirectedSystem G (fun i j h => F i j h) := by
    constructor
    · intro i x
      change f i i le_rfl x = x
      rw [fs]
      rfl
    · intro k j i hij hjk x
      change f j k hjk (f i j hij x) = f i k (hij.trans hjk) x
      rcases hij.eq_or_lt with rfl | h
      · rw [fs]; rfl
      rcases hjk.eq_or_lt with rfl | h'
      · rw [fs]; rfl
      rw [fg i j h, fg j k h', fg i k (h.trans h')]
      exact tr i j k h h' x
  obtain ⟨ne,he⟩ := directLimitElementary G f
  choose e he using he
  refine ⟨Theory.ModelType.of _ (Language.DirectLimit G F),e,?_,?_⟩
  · intro i j h x
    refine (he j (g i j h x)).trans (Eq.trans ?_ (he i x).symm)
    rw [← fg i j h]
    exact Language.DirectLimit.of_f (f := F) (hij := h.le)
  · intro y
    obtain ⟨i,x,hx⟩ := Language.DirectLimit.exists_of (f := F) y
    exact ⟨i,x,(he i x).trans hx⟩

/-- The chosen arrows are unique because the target records them. -/
theorem arrows (D : I → Node.{u,v,w,z} L I)
    (h : ∀ j, Good L M j (fun i _ => D i) (D j)) :
    ∃ g : ∀ i j, i < j → (D i).obj ↪ₑ[L] (D j).obj,
      (∀ i j hij, (D j).incoming i (D i).obj = some (g i j hij)) ∧
      (∀ i j hij, Rich (g i j hij)) ∧
      ∀ i j k (h : i < j) (h' : j < k) x,
        g j k h' (g i j h x) = g i k (h.trans h') x := by
  choose g hg hr ht using fun j => (h j).2
  exact ⟨fun i j h => g j i h, fun i j => hg j i, fun i j => hr j i,
    fun i j k h h' => ht k i j h h' _ (hg j i h)⟩

/-- At every noninitial index, first take the elementary union of all
predecessors, then realize all one-types over this union. -/
theorem nextNode (base : Obj.{u,v,max u v w z} L) (emb : M ↪ₑ[L] base)
    (j : I) (D : ∀ i, i < j → Node.{u,v,max u v w z,z} L I)
    (ih : ∀ i (h : i < j), Good L M i (fun k hk => D k (hk.trans h)) (D i h)) :
    ∃ Y, Good L M j D Y := by
  classical
  by_cases hn : Nonempty (Set.Iio j)
  · let X := fun i : Set.Iio j => (D i.val i.property).obj
    choose g hg hr ht using fun i h => (ih i h).2
    let f : ∀ i k : Set.Iio j, i < k → X i ↪ₑ[L] X k :=
      fun i k h => g k.val k.property i.val h
    have tr : ∀ i k l (h : i < k) (h' : k < l) x,
        f k l h' (f i k h x) = f i l (h.trans h') x :=
      fun i k l h h' => ht l.val l.property i.val k.val h h' _ (hg k.val k.property i.val h)
    obtain ⟨U,e,he,_⟩ := unionCone X f tr
    obtain ⟨N,S,ne,r,hrich⟩ := richExtension.{u,v,max w z} L U
    let B := Theory.ModelType.of (∅ : L.Theory) N
    let a (i : I) (h : i < j) : (D i h).obj ↪ₑ[L] B := r.comp (e ⟨i,h⟩)
    let Y : Node L I := ⟨B, fun i T =>
      if h : i < j then
        if q : (D i h).obj = T then some (q ▸ a i h) else none
      else none⟩
    obtain ⟨i,hi⟩ := Classical.choice hn
    obtain ⟨m⟩ := (ih i hi).1
    refine ⟨Y, ⟨(a i hi).comp m⟩, a, ?_, ?_, ?_⟩
    · intro k hk
      simp [Y,hk]
    · intro k hk P SP np d c
      obtain ⟨b,hb⟩ := hrich d c
      exact ⟨b, fun α x φ => hb α (e ⟨k,hk⟩ ∘ x) φ⟩
    · intro i k h hk d hd x
      have eq := Option.some.inj ((hg k hk i h).symm.trans hd)
      subst d
      exact congrArg r (he ⟨i,h.trans hk⟩ ⟨k,hk⟩ h x)
  · have no (i : I) (h : i < j) : False := hn ⟨⟨i,h⟩⟩
    exact ⟨⟨base,fun _ _ => none⟩, ⟨emb⟩, fun i h => (no i h).elim,
      fun i h => (no i h).elim, fun i h => (no i h).elim, fun i _ h hk => (no i (h.trans hk)).elim⟩

theorem tower [WellFoundedLT I] (base : Obj.{u,v,max u v w z} L) (emb : M ↪ₑ[L] base) :
    ∃ D : I → Node.{u,v,max u v w z,z} L I,
      ∀ j, Good L M j (fun i _ => D i) (D j) := by
  classical
  let A := Node.{u,v,max u v w z,z} L I
  let step (j : I) (d : ∀ i, i < j → A) : A :=
    if h : ∃ Y, Good L M j d Y then h.choose else ⟨base,fun _ _ => none⟩
  let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  let D : I → A := wf.fix (C := fun _ => A) step
  refine ⟨D, ?_⟩
  intro j
  induction j using wf.induction with
  | h j ih =>
    have h := nextNode.{u,v,w,z,t} base emb j (fun i _ => D i) ih
    have eq : D j = step j (fun i _ => D i) := wf.fix_eq step j
    rw [eq]
    unfold step
    rw [dite_eq_left h]
    exact h.choose_spec

theorem realizeAt {X Y N : Type (max u v w)} [L.Structure X] [L.Structure Y]
    [L.Structure N] [Nonempty N] (e : X ↪ₑ[L] Y) (hr : Rich e) (f : Y ↪ₑ[L] N)
    (A : Set N) (x : A → X) (hx : ∀ i, f (e (x i)) = i.val) (p : TypesOver L A 1) :
    ∃ b : Fin 1 → N, (namedTheory L A).typeOf b = p := by
  let s := Formula.equivSentence ⁻¹' p.toTheory
  have hs : IsPartialTypeOver L A s :=
    p.isMaximal.1.mono (Set.union_subset p.subset (Set.image_preimage_subset _ _))
  obtain ⟨P,S,np,d,a,ha⟩ := realizeFamily L (fun _ : Unit => A)
    (fun _ => Fin 1) (fun _ => s) (fun _ => hs)
  let := constantsOn.structure (fun i : A => d i.val)
  obtain ⟨b,hb⟩ := hr (d.comp f) (a ())
  let q := (namedTheory L A).typeOf (f ∘ b)
  have sub (σ) (hσ : σ ∈ p) : σ ∈ q := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    apply Theory.CompleteType.formula_mem_typeOf.mpr
    apply BoundedFormula.realize_constantsVarsEquiv.mp
    let ψ : L.Formula (A ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv φ
    have hp := BoundedFormula.realize_constantsVarsEquiv.mpr (ha () φ hσ)
    have h : ψ.Realize (Sum.elim (e ∘ x) b) := by
      apply hb A x ψ
      have eq : (d.comp f) ∘ e ∘ x = fun i : A => d i.val :=
        funext fun i => congrArg d (hx i)
      rw [eq]
      exact hp
    have eq : Sum.elim (fun i : A => (L.con i : N)) (f ∘ b) =
        f ∘ Sum.elim (e ∘ x) b := by
      funext i
      cases i with
      | inl i => exact (hx i).symm
      | inr i => rfl
    rw [eq]
    exact (f.map_formula ψ _).mpr h
  refine ⟨f ∘ b, SetLike.ext fun σ => ⟨?_, sub σ⟩⟩
  intro ht
  exact (p.mem_or_not_mem σ).resolve_right fun hn => (q.not_mem_iff σ).mp (sub _ hn) ht

theorem strictBound {κ : Cardinal.{z}} (hc : κ ≤ Order.cof I)
    {A : Type w} (ha : lift.{z} (#A) < lift.{w} κ) (f : A → I) :
    ∃ i, ∀ a, f a < i := by
  have hn : ¬ IsCofinal (Set.range f) := by
    intro h
    exact (lift_lt.mp (mk_range_le_lift.trans_lt ha)).not_ge (hc.trans (Order.cof_le h))
  obtain ⟨i,hi⟩ := not_isCofinal_iff.mp hn
  exact ⟨i, fun a => hi _ ⟨a,rfl⟩⟩

end
end Saturation

open Saturation

/-- FND03-C03-04, unrestricted existence. Using the successor cardinal
for the length gives a strict bound on the stages of the parameters
even when κ is singular. -/
theorem saturatedExtension (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{z}) (hk : ℵ₀ ≤ κ) :
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ IsSaturated L N κ := by
  let I := (Order.succ κ).ord.ToType
  have hc : κ ≤ Order.cof I := by
    unfold I
    rw [Ordinal.cof_toType, (isRegular_succ hk).cof_ord]
    exact (Order.lt_succ κ).le
  have bound (i : I) : ∃ j : I, i < j := by
    obtain ⟨j,hj⟩ := strictBound hc (A := Unit)
      (by simpa using one_lt_aleph0.trans_le hk) (fun _ => i)
    exact ⟨j,hj ()⟩
  obtain ⟨i₀,_⟩ := strictBound hc (A := Empty)
    (by simpa using aleph0_pos.trans_le hk) (fun a => a.elim)
  have : Nonempty I := ⟨i₀⟩
  let l : M ≃ ULift.{max u v z} M := Equiv.ulift.symm
  let := l.inducedStructure (L := L)
  let base := Theory.ModelType.of (∅ : L.Theory) (ULift.{max u v z} M)
  let emb : M ↪ₑ[L] base := (l.inducedStructureEquiv (L := L)).toElementaryEmbedding
  obtain ⟨D,hD⟩ := tower.{u,v,w,z,w} (I := I) base emb
  obtain ⟨g,_,hr,tr⟩ := arrows D hD
  obtain ⟨N,f,hf,cover⟩ := unionCone (fun i => (D i).obj) g tr
  obtain ⟨m⟩ := (hD i₀).1
  refine ⟨N, inferInstance, inferInstance, ⟨(f i₀).comp m⟩, hk, ?_⟩
  intro A ha p
  choose s a ha' using fun b : A => cover b.val
  obtain ⟨i,hi⟩ := strictBound hc ha s
  obtain ⟨j,hij⟩ := bound i
  apply realizeAt.{u,v,max w z} (g i j hij) (hr i j hij) (f j) A
    (fun b => g (s b) i (hi b) (a b)) _ p
  intro b
  exact (hf i j hij _).trans ((hf (s b) i (hi b) _).trans (ha' b))

end JointFoundations.FND03
