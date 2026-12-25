import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Compactness
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_02

namespace Specs.JointGeometry.GEO13_ElementaryExpansion

open FirstOrder Set GEO13_OMin
open Specs.GEO13_Compactness

universe u v w z a

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- Boundary in the order topology, expressed using open interval neighborhoods. -/
def unaryBoundary {K : Type z} [LinearOrder K] (s : Set K) : Set K :=
  {x | ∀ l < x, ∀ r > x, (Ioo l r ∩ s).Nonempty ∧ (Ioo l r ∩ sᶜ).Nonempty}

/-- The boundary has at most `N` points and determines the cuts of the unary set.
A padded tuple of length `N` may be used to certify the cardinality bound. -/
def cutBound {K : Type z} [LinearOrder K] (N : ℕ) (s : Set K) : Prop :=
  (∃ c : Fin N → K, unaryBoundary s ⊆ range c) ∧
  ∀ x y, x ≤ y → (∀ b ∈ unaryBoundary s, b ∉ Icc x y) → (x ∈ s ↔ y ∈ s)

def unaryFiber (E : Expansion.{u,v,w} F) {m : ℕ}
    (φ : E.language.Formula (Fin m ⊕ Fin 1)) (b : Fin m → F) : Set F :=
  letI := E.interpretation
  {x | φ.Realize (Sum.elim b fun _ => x)}

def uniformBoundaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ (m : ℕ)
      (φ : E.language.Formula (Fin m ⊕ Fin 1)), ∃ N, ∀ b, cutBound N (unaryFiber E φ b)

/-- One sentence for each unary formula and each proposed bound, with all parameter
coordinates universally quantified. -/
def cutSentenceStatement : Prop :=
  ∀ {L : Language.{v,w}} (i : orderedRingLanguage →ᴸ L) (m N : ℕ)
    (φ : L.Formula (Fin m ⊕ Fin 1)), ∃ σ : L.Sentence,
    ∀ {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
      (E : Expansion.{z,v,w} K) (hL : E.language = L)
      (_ : hL ▸ E.inclusion = i),
      letI : L.Structure K := hL ▸ E.interpretation
      (K ⊨ σ) ↔ ∀ b, cutBound N (unaryFiber E (hL.symm ▸ φ) b)

/-- An elementary extension carries the real closed field structure of its ordered-ring
reduct and is o-minimal in its full expansion language. -/
def HasOMinimalReduct (E : Expansion.{u,v,w} F) {K : Type z}
    (s : E.language.Structure K) : Prop :=
  ∃ (f : Field K) (o : LinearOrder K),
    letI := f
    letI := o
    ∃ (h : IsStrictOrderedRing K) (r : IsRealClosed K),
      letI := h
      letI := r
      ∃ p : @Language.LHom.IsExpansionOn _ _ E.inclusion K (orderedRingStructure K) s,
        IsOMinimal (⟨E.language, s, E.inclusion, E.injectiveFunctions, E.injectiveRelations, p⟩ :
          Expansion.{z,v,w} K)

def elementaryExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {K : Type z} (s : E.language.Structure K),
      @Language.ElementaryEmbedding E.language F K E.interpretation s → HasOMinimalReduct E s

/-- Each fiber is closed in the product order topology and contained in the unit cube. -/
def HasClosedCubeFibers (E : Expansion.{u,v,w} F) {m n : ℕ}
    (φ : E.language.Formula (Fin m ⊕ Fin n)) : Prop :=
  letI := E.interpretation
  letI := GEO13_RCF.coordinateTopology F n
  ∀ b : Fin m → F, let S : Set (Fin n → F) := {x | φ.Realize (Sum.elim b x)}
    IsClosed S ∧ ∀ x ∈ S, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1

/-- Fiberwise closedness and the unit cube bound transfer for the same formula. -/
def closedCubeTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (E : Expansion.{u,v,w} F) (G : Expansion.{z,v,w} K)
    (hL : G.language = E.language) (_ : hL ▸ G.inclusion = E.inclusion)
    (_ : @Language.ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation))
    {m n : ℕ} (φ : E.language.Formula (Fin m ⊕ Fin n)),
    HasClosedCubeFibers E φ → HasClosedCubeFibers G (hL.symm ▸ φ)

/-- Compactness in the full language, naming ground elements and new parameters.
The resulting model contains an elementary copy of the ground expansion. -/
def expansionCompactnessStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {A : Type a}
    (T : E.language[[F]][[A]].Theory),
    letI := E.interpretation
    let i := (E.language[[F]]).lhomWithConstants A
    let D := i.onTheory (E.language.elementaryDiagram F)
    (∀ B : Finset E.language[[F]][[A]].Sentence,
      (B : E.language[[F]][[A]].Theory) ⊆ T →
      (D ∪ (B : E.language[[F]][[A]].Theory)).IsSatisfiable) →
    ∃ M : Language.Theory.ModelType.{max v u a, w, max v u a w} (D ∪ T),
      letI := i.reduct M
      let s := (E.language.lhomWithConstants F).reduct M
      Nonempty (@Language.ElementaryEmbedding E.language F M E.interpretation s) ∧ HasOMinimalReduct E s

end Specs.JointGeometry.GEO13_ElementaryExpansion
