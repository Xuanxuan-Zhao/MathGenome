import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Projections

namespace Specs.JointGeometry.GEO13_FaceLimits

open Set GEO13_OMin GEO13_Complexes

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {n : ℕ}

local instance : TopologicalSpace F := Preorder.topology F

/-- Closed faces are the convex hulls of the vertex sets. -/
def simplexClosureStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (s : Finset (Fin n → F)),
      closure (openSimplex s) = convexHull F (s : Set (Fin n → F))

/-- Extension across the closure of a convex domain, with the graph closure as its graph. -/
def convexSectionExtensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} {D : Set (Fin n → F)} {H : Set ((Fin n → F) × F)}
      {f : (Fin n → F) → F},
      Convex F D →
      DefinableMap E (fun x : D => fun _ : Fin 1 => f x) →
      ContinuousOn f D →
      IsClosed H →
      (∀ x, {t | (x, t) ∈ H}.Finite) →
      (∃ B : F, ∀ p ∈ H, |p.2| ≤ B) →
      (∀ x ∈ D, (x, f x) ∈ H) →
      ∃ g : (Fin n → F) → F,
        ContinuousOn g (closure D) ∧ EqOn g f D ∧
        DefinableMap E (fun x : closure D => fun _ : Fin 1 => g x) ∧
        closure ((fun x => (x, f x)) '' D) = (fun x => (x, g x)) '' closure D

/-- A band between strictly ordered continuous sections closes to the weak band
between their continuous extensions, including at collapsed fibers. -/
def bandClosureStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ {n : ℕ} {D : Set (Fin n → F)} {f g : (Fin n → F) → F},
      ContinuousOn f (closure D) → ContinuousOn g (closure D) →
      (∀ x ∈ D, f x < g x) →
      closure {p : (Fin n → F) × F | p.1 ∈ D ∧ f p.1 < p.2 ∧ p.2 < g p.1} =
        {p : (Fin n → F) × F | p.1 ∈ closure D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1}

/-- The ordered sections on a complex extend to closed faces and specialize by
coherent monotone rank maps. Adjacent sections give the closed bands. -/
def faceLimitsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (K : FiniteSimplicialComplex F n)
      (H : Set ((Fin n → F) × F))
      (k : K.faces → ℕ) (f : ∀ s : K.faces, Fin (k s) → (Fin n → F) → F),
      Definable E {z : Fin n ⊕ Fin 1 → F | (z ∘ Sum.inl, z (Sum.inr 0)) ∈ H} →
      IsClosed H →
      (∀ x, {t | (x, t) ∈ H}.Finite) →
      (∃ B : F, ∀ p ∈ H, (∀ i, |p.1 i| ≤ B) ∧ |p.2| ≤ B) →
      (∀ s i, DefinableMap E (fun x : openSimplex s.val => fun _ : Fin 1 => f s i x)) →
      (∀ s i, ContinuousOn (f s i) (openSimplex s.val)) →
      (∀ s x, x ∈ openSimplex s.val → StrictMono (fun i => f s i x)) →
      (∀ s x, x ∈ openSimplex s.val → ∀ t, (x, t) ∈ H ↔ ∃ i, f s i x = t) →
      ∃ (g : ∀ s : K.faces, Fin (k s) → (Fin n → F) → F)
        (rank : ∀ s t : K.faces, t.val ⊆ s.val → Fin (k s) → Fin (k t)),
        (∀ s i, ContinuousOn (g s i) (convexHull F (s.val : Set (Fin n → F))) ∧
          EqOn (g s i) (f s i) (openSimplex s.val) ∧
          DefinableMap E (fun x : convexHull F (s.val : Set (Fin n → F)) =>
            fun _ : Fin 1 => g s i x) ∧
          closure ((fun x => (x, f s i x)) '' openSimplex s.val) =
            (fun x => (x, g s i x)) '' convexHull F (s.val : Set (Fin n → F))) ∧
        (∀ s t h i, EqOn (g s i) (g t (rank s t h i))
          (convexHull F (t.val : Set (Fin n → F)))) ∧
        (∀ s t h, Monotone (rank s t h)) ∧
        (∀ s h i, rank s s h i = i) ∧
        (∀ s t r hst htr i, rank t r htr (rank s t hst i) =
          rank s r (htr.trans hst) i) ∧
        (∀ s (i j : Fin (k s)), i < j →
          closure {p : (Fin n → F) × F |
            p.1 ∈ openSimplex s.val ∧ f s i p.1 < p.2 ∧ p.2 < f s j p.1} =
          {p : (Fin n → F) × F | p.1 ∈ convexHull F (s.val : Set (Fin n → F)) ∧
            g s i p.1 ≤ p.2 ∧ p.2 ≤ g s j p.1})

end Specs.JointGeometry.GEO13_FaceLimits
