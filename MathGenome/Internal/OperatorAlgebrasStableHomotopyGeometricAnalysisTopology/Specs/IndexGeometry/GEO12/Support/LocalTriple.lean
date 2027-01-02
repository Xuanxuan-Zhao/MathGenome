import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped OnePoint unitInterval
namespace IndexGeometry.GEO12.LocalTripleSpec
open SymbolSpec
variable {M : Manifold} (D : SymbolSpec.Model M) (U : Set M)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

abbrev edge (K : Set M) := A D ∪ (πd D ⁻¹' Kᶜ)
abbrev foot (K : Set M) := (πd D).comp (inc (edge D K))
abbrev trivial (X : Type) [TopologicalSpace X] (n : ℕ) := PlaneBundle.trivial ℂ X n

/-- Y parametrizes the open disk over U. The homotopy from the collapse
stays in the trivializing neighborhood on the whole relative boundary. -/
structure Arrangement (j : Y → Ball D) (z : compactSupport 0 Y) where
  K : Set M
  compact : IsCompact K
  sub : K ⊆ U
  G : PlaneBundle ℂ (OnePoint Y)
  n : ℕ
  class_eq : z.val = ofBundle G - ofBundle (trivial (OnePoint Y) n)
  W : Set (OnePoint Y)
  opened : IsOpen W
  infinity : ∞ ∈ W
  frame : Identification (single G) (single (trivial (OnePoint Y) n)) (inc W) (inc W)
  H : C(Ball D × I, OnePoint Y)
  inside : ∀ y, H (j y,0) = ↑y
  outside : ∀ p, p ∉ Set.range j → H (p,0) = ∞
  fixed : ∀ p, πd D p ∉ U → ∀ t, H (p,t) = ∞
  collar : ∀ p ∈ edge D K, ∀ t, H (p,t) ∈ W
  E : B M
  transport : Identification (single E) (single G) (πd D) (H.comp (endpoint _ 1))
  seam : Identification (single E) (single (trivial M n)) (foot D K) (foot D K)
  represents : ∀ p v, seam.e p v =
    frame.e ⟨H (p.val,1),collar _ p.property 1⟩ (transport.e p.val v)
  exterior : Identification (single E) (single (trivial M n)) (inc Kᶜ) (inc Kᶜ)
  identity : ∀ p (h : πd D p ∈ Kᶜ), seam.e ⟨p,Or.inr h⟩ = exterior.e ⟨πd D p,h⟩

def arrange : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : SymbolSpec.Model M) (U : Set M), IsOpen U →
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (j : Y → Ball D), Topology.IsOpenEmbedding j →
    Set.range j = (A D)ᶜ ∩ πd D ⁻¹' U → ∀ z, Nonempty (Arrangement D U j z)

/-- The canonical specialization to the restriction of the cotangent bundle. -/
def openDomain : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : SymbolSpec.Model M) (U : Set M),
  IsOpen U → ∃ (_ : T2Space D.V.Total) (_ : LocallyCompactSpace D.V.Total)
    (_ : LocallyCompactSpace (↥(D.V.proj ⁻¹' U))) (j : ↥(D.V.proj ⁻¹' U) → Ball D),
    Topology.IsOpenEmbedding j ∧ Set.range j = (A D)ᶜ ∩ πd D ⁻¹' U ∧
    ∀ y, (j y).val = D.V.point (D.V.proj y.val)
      ((1 + Real.sqrt (Thom.normSq D.V D.g y.val))⁻¹ • D.V.vector y.val)

open Psi Psi.Summand

/-- The ambient matrix of the difference is extended by the summand projections. -/
def cutoff : Prop := ∀ {M : Manifold}, Closed M → ∀ {U K : Set M}, IsOpen U →
  IsCompact K → K ⊆ U → ∀ {D T : Psi.Summand M} (sym : D.Symb T)
  (b : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) (P : D.Op T),
  (∀ s x, (P s).val.val x = (b x (D.project x (s.val.val x))).val) →
  Principal 0 P (fun x _ => b x) →
  HomogeneousSymbol 0 (extendSym (fun x ξ => b x - sym x ξ)) →
  (∀ x ∉ K, ∀ ξ, ξ ≠ 0 → sym x ξ = b x) →
  ∃ (L : Set M) (R Q : D.Op T), IsCompact L ∧ K ⊆ interior L ∧ L ⊆ U ∧
    Principal 0 Q sym ∧ (∀ s x, (Q s).val.val x = (P s).val.val x - (R s).val.val x) ∧
    ∀ s, sectionSupport (R s).val ⊆ L ∧ (Disjoint (sectionSupport s.val) L → R s = 0)

/-- A smooth realization in a trivial ambient bundle, allowing locally varying rank. -/
structure Coordinates (E : B M) (T : Psi.Summand M) where
  P : SymbolSpec.Summand E
  chart : ∀ x, T.B.fiber x ≃ₗ[ℂ] (Fin P.n → ℂ)
  regular : ∀ a v i, ScalarOn M (T.B.patch a) (fun x => chart x ((T.B.coord a x).symm v) i)
  inverse : ∀ a v i, ScalarOn M (T.B.patch a) (fun x => T.B.coord a x ((chart x).symm v) i)
  iso : ∀ x, E.Fiber x ≃ₗ[ℂ] T.fiber x
  incl : ∀ x v, chart x (iso x v).val = P.i x v
  proj : ∀ x v, iso x (P.r x (chart x v)) = T.project x v

/-- Smooth the relative seam through invertible maps, normalize on rays,
and realize the cutoff of the exterior identification by multiplication. -/
def realize : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : SymbolSpec.Model M) (U : Set M), IsOpen U →
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (j : Y → Ball D), Topology.IsOpenEmbedding j →
    Set.range j = (A D)ᶜ ∩ πd D ⁻¹' U → ∀ z, ∃ (a : Arrangement D U j z)
    (S T : Psi.Summand M) (l : Coordinates a.E S) (r : Coordinates (trivial M a.n) T)
    (sym : S.Symb T) (b : ∀ x, S.fiber x →ₗ[ℂ] T.fiber x) (P : S.Op T)
    (H : Identification (single a.E) (single (trivial M a.n))
      ((foot D a.K).comp (ContinuousMap.fst : C(edge D a.K × I,edge D a.K)))
      ((foot D a.K).comp (ContinuousMap.fst : C(edge D a.K × I,edge D a.K)))),
    (∀ p, H.e (p,0) = a.seam.e p) ∧
    (∀ p : SymbolSpec.S D, ∀ v, sym (πs D p) (D.dual _ (D.V.vector p.val.val)) (l.iso _ v) =
      r.iso _ (H.e (⟨p.val,Or.inl p.property⟩,1) v)) ∧
    (∀ p (h : πd D p ∈ a.Kᶜ) v, b _ (l.iso _ v) =
      r.iso _ (H.e (⟨p,Or.inr h⟩,1) v)) ∧
    (∀ x ξ, ξ ≠ 0 → Function.Bijective (sym x ξ)) ∧
    HomogeneousSymbol 0 (extendSym sym) ∧
    (∀ s x, (P s).val.val x = (b x (S.project x (s.val.val x))).val) ∧
    Principal 0 P (fun x _ => b x) ∧
    HomogeneousSymbol 0 (extendSym (fun x ξ => b x - sym x ξ)) ∧
    (∀ x ∉ a.K, ∀ ξ, ξ ≠ 0 → sym x ξ = b x) ∧
    (∀ (v : Fin a.n → ℂ) i, ScalarOn M Set.univ (fun x => r.P.i x v i)) ∧
    (∀ v (i : Fin a.n), ScalarOn M Set.univ (fun x => r.P.r x v i)) ∧
    ∃ (L : Set M) (R Q : S.Op T), IsCompact L ∧ a.K ⊆ interior L ∧ L ⊆ U ∧
      Principal 0 Q sym ∧ (∀ s x, (Q s).val.val x = (P s).val.val x - (R s).val.val x) ∧
      ∀ s, sectionSupport (R s).val ⊆ L ∧ (Disjoint (sectionSupport s.val) L → R s = 0)
end IndexGeometry.GEO12.LocalTripleSpec
