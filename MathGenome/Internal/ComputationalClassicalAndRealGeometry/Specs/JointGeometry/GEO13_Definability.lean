import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Order.Interval.Set.OrdConnected

namespace Specs.JointGeometry.GEO13_Definability

open Set Filter Topology GEO13_OMin
universe u v w i j k l

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

def booleanStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {s t : Set (ι → F)},
    Definable E s → Definable E t →
      Definable E (s ∩ t) ∧ Definable E (s ∪ t) ∧ Definable E sᶜ ∧ Definable E (s \ t)

def finiteBooleanStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j} [Finite κ]
    (s : κ → Set (ι → F)), (∀ a, Definable E (s a)) →
      Definable E (⋂ a, s a) ∧ Definable E (⋃ a, s a)

def coordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j} (f : ι → κ)
    {s : Set (ι → F)}, Definable E s → Definable E {x : κ → F | x ∘ f ∈ s}

def productStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j}
    {s : Set (ι → F)} {t : Set (κ → F)}, Definable E s → Definable E t →
      Definable E {z : ι ⊕ κ → F | z ∘ Sum.inl ∈ s ∧ z ∘ Sum.inr ∈ t}

def projectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j} [Finite κ]
    {r : Set (ι ⊕ κ → F)}, Definable E r →
      Definable E {x | ∃ y : κ → F, Sum.elim x y ∈ r} ∧
      Definable E {x | ∀ y : κ → F, Sum.elim x y ∈ r}

def uniqueSelectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j}
    {s : Set (ι → F)} {r : Set (ι ⊕ κ → F)}, Definable E s → Definable E r →
    (∀ x ∈ s, ∃! y : κ → F, Sum.elim x y ∈ r) →
    ∃ f : s → κ → F, DefinableMap E f ∧ ∀ x, Sum.elim x.val (f x) ∈ r

def compositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {κ : Type j} {τ : Type k} [Finite κ]
    {s : Set (ι → F)} {t : Set (κ → F)} {f : s → κ → F} {g : t → τ → F},
    DefinableMap E f → DefinableMap E g → (h : ∀ x, f x ∈ t) →
    DefinableMap E (fun x : s => g ⟨f x, h x⟩)

def fiber (s : Set (ι ⊕ κ → F)) (p : ι → F) : Set (κ → F) :=
  {x | Sum.elim p x ∈ s}

def graph {s : Set (ι → F)} (f : s → κ → F) : Set (ι ⊕ κ → F) :=
  {z | ∃ x : (s : Set (ι → F)), z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x}

def closureFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {n : ℕ} {s : Set (ι ⊕ Fin n → F)},
    Definable E s →
      letI := GEO13_RCF.coordinateTopology F n
      Definable E {z | z ∘ Sum.inr ∈ closure (fiber s (z ∘ Sum.inl))}

/-- A neighborhood test for a graph fiber at a proposed input and output limit. -/
def graphLimit {n m : ℕ} (r : Set (Fin n ⊕ Fin m → F))
    (a : Fin n → F) (b : Fin m → F) : Prop :=
  letI := GEO13_RCF.coordinateTopology F n
  letI := GEO13_RCF.coordinateTopology F m
  ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y, Sum.elim x y ∈ r → y ∈ V

def graphLimitMapStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ {n m : ℕ} {s : Set (Fin n → F)} (f : s → Fin m → F) (a : Fin n → F) (b : Fin m → F),
    letI := GEO13_RCF.coordinateTopology F n
    letI := GEO13_RCF.coordinateTopology F m
    graphLimit (graph f) a b ↔ Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 b)

def graphLimitContinuousAtStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ {n m : ℕ} {s : Set (Fin n → F)} (f : s → Fin m → F) (x : s),
    letI := GEO13_RCF.coordinateTopology F n
    letI := GEO13_RCF.coordinateTopology F m
    graphLimit (graph f) x.val (f x) ↔ ContinuousAt f x

def limitFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {n m : ℕ} {r : Set (ι ⊕ (Fin n ⊕ Fin m) → F)},
    Definable E r →
    Definable E {z | graphLimit (fiber r (z ∘ Sum.inl))
      (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)}

def continuityFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {n m : ℕ} {r : Set (ι ⊕ (Fin n ⊕ Fin m) → F)},
    Definable E r →
    Definable E {z | z ∈ r ∧ graphLimit (fiber r (z ∘ Sum.inl))
      (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)}

def extremaFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F) {ι : Type i} {s : Set (ι ⊕ Fin 1 → F)},
    Definable E s →
    Definable E {z : ι ⊕ Fin 1 → F | IsLUB {x : F | Sum.elim (z ∘ Sum.inl) (fun _ => x) ∈ s} (z (Sum.inr 0))} ∧
    Definable E {z : ι ⊕ Fin 1 → F | IsGLB {x : F | Sum.elim (z ∘ Sum.inl) (fun _ => x) ∈ s} (z (Sum.inr 0))}

def supStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {s : Set F},
    Definable₁ E s → s.Nonempty → BddAbove s → ∃ a, IsLUB s a

def infStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {s : Set F},
    Definable₁ E s → s.Nonempty → BddBelow s → ∃ a, IsGLB s a

def intervalConnectedStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {s : Set F},
    s.Nonempty → OrdConnected s → DefinablyConnected E {x : Fin 1 → F | x 0 ∈ s}

def ivtStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {s : Set F}, OrdConnected s →
    ∀ f : s → F,
      DefinableMap E (fun x : {v : Fin 1 → F | v 0 ∈ s} => fun _ : Fin 1 => f ⟨x.val 0, x.property⟩) →
      (letI := Preorder.topology F; Continuous f) → OrdConnected (range f)

end Specs.JointGeometry.GEO13_Definability
