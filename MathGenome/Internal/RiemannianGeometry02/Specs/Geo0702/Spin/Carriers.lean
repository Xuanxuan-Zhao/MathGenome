import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Subdivision

open Set Topology P202.Cellular

namespace Geo0702.Spin.Carriers

open Nerve (OpenCover nerve)
universe u v w

/-- A face-monotone assignment of contractible subspaces to closed simplices. -/
structure Carrier {V : Type v} (K : AbstractSimplicialComplex V)
    (Z : Type w) [TopologicalSpace Z] where
  sets : K.Simplex → Set Z
  contractible : ∀ s, ContractibleSpace (sets s)
  mono : ∀ {s t}, s.1 ⊆ t.1 → sets s ⊆ sets t

/-- A map respects the carrier on every closed simplex, including its faces. -/
def Carried {V : Type v} {K : AbstractSimplicialComplex V} {Z : Type w}
    [TopologicalSpace Z] (C : Carrier K Z) (f : K.Realization → Z) : Prop :=
  ∀ s, MapsTo f (range (K.simplexChart s)) (C.sets s)

/-- A prescribed value at each zero-dimensional simplex. -/
abbrev VertexChoices {V : Type v} {K : AbstractSimplicialComplex V} {Z : Type w}
    [TopologicalSpace Z] (C : Carrier K Z) :=
  ∀ s : K.Simplex, s.1.card = 1 → C.sets s

namespace Expected

def carriedMap : Prop :=
  ∀ {M : Type u} {ι : Type v} {Z : Type w} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [TopologicalSpace Z] (U : OpenCover M ι),
    let K := (nerve U.sets).barycentricSubdivision
    ∀ (C : Carrier K Z) (a : VertexChoices C),
      ∃ f : C(K.Realization, Z), Carried C f ∧
        ∀ (s : K.Simplex) (hs : s.1.card = 1) (p : K.GeometricSimplex s),
          f (K.simplexChart s p) = (a s hs : Z)

def carriedHomotopy : Prop :=
  ∀ {M : Type u} {ι : Type v} {Z : Type w} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [TopologicalSpace Z] (U : OpenCover M ι),
    let K := (nerve U.sets).barycentricSubdivision
    ∀ (C : Carrier K Z) (f g : C(K.Realization, Z)), Carried C f → Carried C g →
      ∃ H : f.Homotopy g, ∀ t : unitInterval, Carried C (fun x => H (t, x))

end Expected
end Geo0702.Spin.Carriers
