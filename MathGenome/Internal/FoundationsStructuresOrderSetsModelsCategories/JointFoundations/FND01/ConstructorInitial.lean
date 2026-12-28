import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.Constructor

universe u v w z

private theorem roundTrip {U : Type u} {V : Type v} {X : Type w} {Y : Type z}
    {a : X → U} {b : Y → V}
    {uu : (U → U) → X → X} {uv : (U → V) → X → Y} {vu : (V → U) → Y → X}
    (hi : uu id = id) (hc : ∀ f g, uu (g ∘ f) = vu g ∘ uv f)
    (ha : ∃! h, Intertwines uu a a h)
    {f : U → V} {g : V → U} (hf : Intertwines uv a b f)
    (hg : Intertwines vu b a g) : g ∘ f = id := by
  apply ha.unique
  · unfold Intertwines at *
    rw [Function.comp_assoc, hf, ← Function.comp_assoc, hg, Function.comp_assoc, hc]
  · unfold Intertwines
    rw [hi]
    rfl

theorem comparison :  ∀ {U : Type u} {V : Type v} {X : Type w} {Y : Type z}
    (a : X → U) (b : Y → V)
    (uu : (U → U) → X → X) (uv : (U → V) → X → Y)
    (vu : (V → U) → Y → X) (vv : (V → V) → Y → Y),
    uu id = id → vv id = id →
    (∀ f g, uu (g ∘ f) = vu g ∘ uv f) →
    (∀ g f, vv (f ∘ g) = uv f ∘ vu g) →
    (∃! f, Intertwines uu a a f) → (∃! f, Intertwines uv a b f) →
    (∃! g, Intertwines vu b a g) → (∃! g, Intertwines vv b b g) →
    ∃! e : U ≃ V, Intertwines uv a b e ∧ Intertwines vu b a e.symm := by
  intro U V X Y a b uu uv vu vv hi hj hc hd ha hab hba hb
  obtain ⟨f, hf, hf_unique⟩ := hab
  obtain ⟨g, hg, _⟩ := hba
  have left := roundTrip hi hc ha hf hg
  have right := roundTrip hj hd hb hg hf
  let e : U ≃ V := ⟨f, g, fun x => congrFun left x, fun y => congrFun right y⟩
  refine ⟨e, ⟨hf, hg⟩, ?_⟩
  intro d h
  exact Equiv.ext fun x => congrFun (hf_unique d h.1) x

theorem initialEquiv :  ∀ (F : Action.{u,w}) {U V : Type u} (a : F.Algebra U) (b : F.Algebra V),
    F.IsInitial a → F.IsInitial b →
    ∃! e : U ≃ V, Intertwines F.map a b e ∧ Intertwines F.map b a e.symm := by
  intro F U V a b ha hb
  exact comparison a b F.map F.map F.map F.map (F.map_id U) (F.map_id V)
    F.map_comp F.map_comp (ha U a) (ha V b) (hb U a) (hb V b)

end JointFoundations.FND01.Constructor
