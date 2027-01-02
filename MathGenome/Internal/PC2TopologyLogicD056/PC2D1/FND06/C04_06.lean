import Mathlib.Algebra.Group.Subgroup.Pointwise
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_02

namespace PC2D1.FND06.C04_06
open Set
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem totalize (E : X → X → Prop) (he : Equivalence E)
    (hb : MeasurableSet {p : X × X | E p.1 p.2})
    (hc : ∀ x, Set.Countable {y | E x y}) :
    ∃ f : ℕ → X → X, (∀ i, Measurable (f i)) ∧
      ∀ x y, E x y ↔ ∃ i, f i x = y := by
  classical
  obtain ⟨D,F,hD,hF,h⟩ := C05_03.enumeration _ hb hc
  let f (i : ℕ) (x : X) := if hx : x ∈ D i then F i ⟨x,hx⟩ else x
  refine ⟨f, fun i => (hF i).dite measurable_subtype_coe (hD i), fun x y => ?_⟩
  constructor
  · intro hxy
    obtain ⟨i,hi,hi'⟩ := (h x y).mp hxy
    exact ⟨i, by simp [f,hi,hi']⟩
  · rintro ⟨i,rfl⟩
    by_cases hi : x ∈ D i
    · exact (h x (f i x)).mpr ⟨i,hi,by simp [f,hi]⟩
    · simpa [f,hi] using he.refl x

private theorem swapPiece (E : X → X → Prop) (he : Equivalence E)
    (f g : X → X) (hf : Measurable f) (hg : Measurable g)
    (ef : ∀ x, E x (f x)) (eg : ∀ x, E x (g x))
    (A : Set X) (ha : MeasurableSet A) :
    ∃ p : Equiv.Perm X, Function.Involutive p ∧ Measurable p ∧
      (∀ x, E x (p x)) ∧ ∀ x, x ∈ A → f x ∉ A → g (f x) = x → p x = f x := by
  classical
  let L := {x | x ∈ A ∧ f x ∉ A ∧ g (f x) = x}
  let R := {x | x ∉ A ∧ g x ∈ A ∧ f (g x) = x}
  have hl : MeasurableSet L :=
    ha.inter ((ha.compl.preimage hf).inter (measurableSet_eq_fun (hg.comp hf) measurable_id))
  have hr : MeasurableSet R :=
    ha.compl.inter ((ha.preimage hg).inter (measurableSet_eq_fun (hf.comp hg) measurable_id))
  let s (x : X) := if x ∈ L then f x else if x ∈ R then g x else x
  have left (x) (h : x ∈ L) : s x = f x := ite_eq_left h
  have right (x) (h : x ∈ R) : s x = g x :=
    (ite_eq_right (show x ∉ L from fun hx => h.1 hx.1)).trans (ite_eq_left h)
  have inv : Function.Involutive s := by
    intro x
    by_cases l : x ∈ L
    · have e := l.2.2
      rw [left x l, right (f x) ⟨l.2.1, e.symm ▸ l.1, congrArg f e⟩, e]
    by_cases r : x ∈ R
    · have e := r.2.2
      rw [right x r, left (g x) ⟨r.2.1, e.symm ▸ r.1, congrArg g e⟩, e]
    simp [s,l,r]
  refine ⟨inv.toPerm s, inv, Measurable.ite hl hf (Measurable.ite hr hg measurable_id),
    ?_, fun x a b c => left x ⟨a,b,c⟩⟩
  intro x
  change E x (s x)
  unfold s
  split
  · exact ef x
  split
  · exact eg x
  · exact he.refl x

private theorem words (E : X → X → Prop) (he : Equivalence E)
    (S : Set (Equiv.Perm X)) (hs : S.Countable)
    (h : ∀ p ∈ S, Function.Involutive p ∧ Measurable p ∧ ∀ x, E x (p x)) :
    Countable (Subgroup.closure S) ∧
      ∀ p ∈ Subgroup.closure S, Measurable p ∧ ∀ x, E x (p x) := by
  let eval (w : List S) := (w.map Subtype.val).prod
  let P (p : Equiv.Perm X) := p ∈ range eval ∧ Measurable p ∧ ∀ x, E x (p x)
  have step (p) (hp : p ∈ S) (q) (hq : P q) : P (p * q) := by
    obtain ⟨⟨w,hw⟩,mq,eq⟩ := hq
    refine ⟨⟨⟨p,hp⟩ :: w, ?_⟩, (h p hp).2.1.comp mq,
      fun x => he.trans (eq x) ((h p hp).2.2 (q x))⟩
    change p * eval w = p * q
    rw [hw]
  have all (p) (hp : p ∈ Subgroup.closure S) : P p := by
    refine Subgroup.closure_induction_left (p := fun g _ => P g)
      ⟨⟨[],rfl⟩,measurable_id,he.refl⟩ (fun g hg q _ => step g hg q) ?_ hp
    intro g hg q _ hq
    have e : g⁻¹ = g := by
      apply inv_eq_of_mul_eq_one_right
      exact Equiv.ext (h g hg).1
    rw [e]
    exact step g hg q hq
  let : Countable S := hs.to_subtype
  exact ⟨countable_coe_iff.mpr ((countable_range eval).mono fun p hp => (all p hp).1),
    fun p hp => (all p hp).2⟩
theorem generation :
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) →
    ∃ (G : Subgroup (Equiv.Perm X)) (S : Set (Equiv.Perm X)),
      Countable G ∧ Subgroup.closure S = G ∧
      (∀ g ∈ S, g ≠ 1 ∧ Function.Involutive g) ∧
      (∀ g ∈ G, Measurable g ∧ Measurable (g⁻¹ : Equiv.Perm X)) ∧
      ∀ x y, E x y ↔ ∃ g ∈ G, g x = y := by
  classical
  intro X m std E he hb hc
  obtain ⟨f,hf,cov⟩ := totalize E he hb hc
  have ef (i) (x) := (cov x (f i x)).mpr ⟨i,rfl⟩
  obtain ⟨c,mc,_⟩ := C01_02.cantor_embedding X
  let A (k : ℕ) (b : Bool) := {x | c x k = b}
  have ha (k b) : MeasurableSet (A k b) :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp mc.measurable) measurable_const
  let I := ℕ × ℕ × ℕ × Bool
  choose p hp using fun t : I =>
    swapPiece E he (f t.1) (f t.2.1) (hf _) (hf _) (ef _) (ef _)
      (A t.2.2.1 t.2.2.2) (ha _ _)
  let S := range p \ {1}
  have good (g) (hg : g ∈ S) : Function.Involutive g ∧ Measurable g ∧ ∀ x, E x (g x) := by
    obtain ⟨t,rfl⟩ := hg.1
    exact ⟨(hp t).1,(hp t).2.1,(hp t).2.2.1⟩
  obtain ⟨cnt,act⟩ := words E he S ((countable_range p).mono diff_subset) good
  refine ⟨Subgroup.closure S,S,cnt,rfl,fun g hg => ⟨hg.2,(good g hg).1⟩,
    fun g hg => ⟨(act g hg).1,(act _ (Subgroup.inv_mem _ hg)).1⟩, fun x y => ?_⟩
  constructor
  · intro h
    by_cases e : x = y
    · exact ⟨1,one_mem _,e⟩
    obtain ⟨i,hi⟩ := (cov x y).mp h
    obtain ⟨j,hj⟩ := (cov y x).mp (he.symm h)
    obtain ⟨k,hk⟩ : ∃ k, c x k ≠ c y k := by
      by_contra! hn
      exact e (mc.injective (funext hn))
    let t : I := (i,j,k,c x k)
    have hit : p t x = y := by
      refine ((hp t).2.2.2 x rfl ?_ ?_).trans hi
      · change c (f i x) k ≠ c x k
        rw [hi]
        exact Ne.symm hk
      · change f j (f i x) = x
        rw [hi,hj]
    refine ⟨p t, Subgroup.subset_closure (k := S) ⟨⟨t,rfl⟩,?_⟩,hit⟩
    intro hid
    change p t = 1 at hid
    rw [hid] at hit
    exact e hit
  · rintro ⟨g,hg,rfl⟩
    exact (act g hg).2 x

end PC2D1.FND06.C04_06
