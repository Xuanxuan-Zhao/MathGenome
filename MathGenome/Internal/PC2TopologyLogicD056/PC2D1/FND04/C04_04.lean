import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetOperations

universe u
namespace PC2D1.FND04.C04_04
open SetFamilies SetOperations

theorem stable : Expected.stable.{u} := by
  intro G H ρ
  repeat' apply And.intro
  all_goals intros; rfl

theorem contexts : Expected.contexts.{u} := by
  refine ⟨correspondence, ?_⟩
  intro G H A
  refine ⟨?_, ?_, ?_⟩
  · intro B
    refine ⟨?_, rfl, ?_, ?_⟩
    · funext z
      exact congrArg B (tag_components A z)
    · intro t s h
      funext z
      obtain ⟨⟨g,x⟩,rfl⟩ := exists_tag A z
      exact congrFun (congrFun h g) x
    · intro f
      have hx (z : extend A) : ∃ y : B z,
          ∀ (g : G) (x : A g), tag A g x = z → y.val = (f g x).val := by
        obtain ⟨⟨g,x⟩,rfl⟩ := exists_tag A z
        refine ⟨f g x, ?_⟩
        intro i a e
        have he := congrArg (components A) e
        simp only [components_tag] at he
        cases he
        rfl
      choose t ht using hx
      exact ⟨t, by funext g x; exact Subtype.ext (ht _ g x rfl)⟩
  · intro B
    funext g x
    unfold atPair onPairs
    rw [components_tag]
  · intro ρ h x
    refine ⟨lift_tag A ρ h x, fun B => congrArg B (lift_tag A ρ h x), ?_⟩
    intro B t
    exact congrArg (fun z => (t z).val) (lift_tag A ρ h x)

variable (X Y : ZFSet.{u})

theorem encode_eval (B : Family X) (f : piSet X B) :
    encode X B (eval X B f) = f :=
  Subtype.ext (Classical.choose_spec (ZFSet.mem_range.mp f.property :
    ∃ b : Term B, termGraph (A := B) b = f.val))

theorem eval_encode (B : Family X) (t : Term B) :
    eval X B (encode X B t) = t := by
  have h := congrArg Subtype.val (encode_eval X B (encode X B t))
  funext x
  exact Subtype.ext (graph_inj (G := X)
    (A := fun i => (eval X B (encode X B t) i).val) (B := fun i => (t i).val) h x)

theorem products : Expected.products.{u} := by
  intro G A B
  refine ⟨?_, ?_, fun g => eval_encode _ (B g)⟩
  · intro t a
    funext g
    exact congrFun (eval_encode _ (B g) (t g)) (a g)
  · intro f
    funext g
    exact encode_eval _ (B g) (f g)

private theorem transport_val {I : Type*} (D : I → ZFSet.{u}) {i j : I}
    (e : i = j) (a : D i) :
    (Eq.rec (motive := fun k _ => ↥(D k)) a e).val = a.val := by
  cases e
  rfl

theorem unpack_tag (B : Family X) (D : Family (extend B))
    (d : ∀ x : X, ∀ y : B x, ↥(D (tag B x y))) (x : X) (y : B x) :
    unpack X B D d (tag B x y) = d x y := by
  have aux (v : extend B) : (unpack X B D d v).val =
      (d (components B v).1 (components B v).2).val := by
    exact transport_val D (tag_components B v) (d (components B v).1 (components B v).2)
  apply Subtype.ext
  rw [aux, components_tag]

theorem sums : Expected.sums.{u} := by
  intro G A B
  constructor
  · intro a b
    refine ⟨?_, ?_, ?_⟩
    · funext g
      exact congrArg Sigma.fst (components_tag (B g) (a g) (b g))
    · intro g
      exact congrArg (fun p : Σ x : A g, ↥(B g x) => p.2.val)
        (components_tag (B g) (a g) (b g))
    · intro D d
      funext g
      exact unpack_tag _ (B g) (D g) (d g) (a g) (b g)
  · intro v
    funext g
    exact tag_components (B g) (v g)

theorem identity : Expected.identity.{u} := by
  intro G A a D d
  rfl

theorem code_injective : Function.Injective (code X Y) := by
  have ne : (∅ : ZFSet.{u}) ≠ oneSet := by
    intro e
    apply ZFSet.notMem_empty (∅ : ZFSet.{u})
    exact (congrArg (fun S : ZFSet.{u} => (∅ : ZFSet.{u}) ∈ S) e).mpr (ZFSet.mem_singleton.mpr rfl)
  intro i j h
  cases i <;> cases j <;> simp only [code,ZFSet.pair_inj] at h
  · exact congrArg Sum.inl (Subtype.ext h.2)
  · exact (ne h.1).elim
  · exact (ne h.1.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h.2)

theorem copair_inject (D : Family (plusSet X Y))
    (l : ∀ x : X, ↥(D (inject X Y (.inl x))))
    (r : ∀ y : Y, ↥(D (inject X Y (.inr y))))
    (i : ↥X ⊕ ↥Y) :
    copair X Y D l r (inject X Y i) = branch X Y D l r i := by
  have h : ∃ j, code X Y j = (inject X Y i).val :=
    ZFSet.mem_range.mp (inject X Y i).property
  have e : h.choose = i := code_injective X Y h.choose_spec
  apply Subtype.ext
  exact (transport_val D (show inject X Y h.choose = inject X Y i from Subtype.ext h.choose_spec)
    (branch X Y D l r h.choose)).trans (congrArg (fun j => (branch X Y D l r j).val) e)

theorem finiteData : Expected.finiteData.{u} := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact ZFSet.notMem_empty _ (components (emptyF (G := G)) z).2.property
  · intro D d
    rfl
  · intro A B D l r
    constructor
    · intro a
      funext g
      exact copair_inject (A g) (B g) (D g) (l g) (r g) (.inl (a g))
    · intro b
      funext g
      exact copair_inject (A g) (B g) (D g) (l g) (r g) (.inr (b g))

end PC2D1.FND04.C04_04
