import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmallCochains
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.WindingThom

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.SmallChainHomology P202Specs.SpheresDisks
open P202Specs.Topology P202Specs.Topology.BasicFundamentalGroups
open Geo0702.CoverComplex.Spec Geo0702.Cohomology.Spec
open Specs.Geo0702.Spin.Lines
open Geo0702.FibreGenerator.Spec (InteriorWeights enclosingSimplex)

namespace Geo0702.TriangleThom.Spec

universe u v
variable {M : Type u} [TopologicalSpace M] {ι : Type v}

abbrev BaseSimplex (M : Type u) [TopologicalSpace M] (n : ℕ) :=
  C(P202.Cellular.StandardSimplex n, M)

abbrev Total (L : HermitianLine M ι) := (lineCore L).TotalSpace

def linePair (L : HermitianLine M ι) : Pair.{u} :=
  pair (Total L) {x | (show ℂ from x.snd) ≠ 0}

def frame (L : HermitianLine M ι) (i : ι) :
    ((lineCore L).proj ⁻¹' L.baseSet i : Set (Total L)) ≃ₜ L.baseSet i × ℂ :=
  ((lineCore L).localTriv i).preimageHomeomorph (fun _ hx => hx)

def unframe (L : HermitianLine M ι) (i : ι) :
    C(L.baseSet i × ℂ, Total L) :=
  ⟨fun p => ((frame L i).symm p).val, continuous_subtype_val.comp (frame L i).symm.continuous⟩

def lineCover (L : HermitianLine M ι) : OpenCover (TopCat.of M) ι where
  sets := L.baseSet
  isOpen := L.isOpen_baseSet
  covers := L.covers

abbrev SmallSimplexOf (L : HermitianLine M ι) (n : ℕ) :=
  SmallSimplex (AbsolutePair (TopCat.of M)) (lineCover L) n

def param {L : HermitianLine M ι} {n : ℕ} (s : SmallSimplexOf L n) :
    BaseSimplex M n := simplexEquiv _ _ s.val

def smallFaceOf {L : HermitianLine M ι} {n : ℕ} (s : SmallSimplexOf L (n+1))
    (j : Fin (n+2)) : SmallSimplexOf L n :=
  ⟨face j s.val, by
    obtain ⟨i, hi⟩ := s.property
    exact ⟨i, face_supported hi j⟩⟩

local instance (L : HermitianLine M ι) : TopologicalSpace (UnitVectorSpace L) :=
  unitVectorSpaceTopology (K := ℂ) L

structure BoundarySections (L : HermitianLine M ι) where
  vertex : M → UnitVectorSpace L
  vertex_proj : ∀ x, (vertex x).val.proj = x
  edge : SmallSimplexOf L 1 → C(P202.Cellular.StandardSimplex 1, UnitVectorSpace L)
  edge_proj : ∀ s x, (edge s x).val.proj = param s x
  edge_vertex : ∀ s (j : Fin 2),
    edge s (Convexity.StdSimplex.single j) = vertex (param s (Convexity.StdSimplex.single j))

def Fills {L : HermitianLine M ι} (S : BoundarySections L)
    (s : SmallSimplexOf L 2) (f : BaseSimplex (Total L) 2) : Prop :=
  (∀ x, (f x).proj = param s x) ∧
  ∀ (j : Fin 3) x, f (faceInclusion j x) = (S.edge (smallFaceOf s j) x).val

def extendsBoundary_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v}
    (L : HermitianLine M ι) (S : BoundarySections L) (s : SmallSimplexOf L 2),
    ∃ f, Fills S s f

abbrev Cochain (L : HermitianLine M ι) :=
  (relativeCochains ℤ ℤ (linePair L)).X 2

def value {L : HermitianLine M ι} (T : Cochain L) (s : BaseSimplex (Total L) 2) : ℤ :=
  relativeSimplexValue (linePair L) 2 T ((simplexEquiv _ 2).symm s)

/-- Unit evaluation on the ordered enclosing simplex in each unitary frame. -/
def Normalized {L : HermitianLine M ι} (T : Cochain L) : Prop :=
  ∀ (i : ι) (p : L.baseSet i) (a : InteriorWeights 2),
    value T ((unframe L i).comp ⟨fun x => (p, (enclosingSimplex Complex.basisOneI a).map x),
      continuous_const.prodMk (enclosingSimplex Complex.basisOneI a).map.hom.continuous⟩) = 1

def zeroSimplex {L : HermitianLine M ι} {n : ℕ} (s : SmallSimplexOf L n) :
    BaseSimplex (Total L) n :=
  ⟨fun x => ⟨param s x, (0 : ℂ)⟩, by
    let Z := lineVectorCore L
    exact (Bundle.Trivialization.continuous_zeroSection (F := ℂ) (E := Z.Fiber) ℂ).comp (param s).continuous⟩

def IsWindingIso (e : Pi1 Circle 1 ≃* Multiplicative ℤ) : Prop :=
  ∀ (a : SourcePath (1 : Circle) 1) (A : C(unitInterval, ℝ)),
    (∀ t, circleCover (A t) = a t) → A 0 = 0 → ((e (loopClass a)).toAdd : ℝ) = A 1

def triangleWinding_type : Prop :=
  ∃ e : Pi1 Circle 1 ≃* Multiplicative ℤ, IsWindingIso e ∧
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v}
    (L : HermitianLine M ι) (S : BoundarySections L) (T : Cochain L),
    (relativeCochains ℤ ℤ (linePair L)).d 2 3 T = 0 → Normalized T →
    ∃ (f : ∀ s : SmallSimplexOf L 2, BaseSimplex (Total L) 2)
      (b : Small ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 1),
      (∀ s, Fills S s (f s)) ∧
      ∀ (s : SmallSimplexOf L 2) (i : ι), supported (L.baseSet i) s.val →
        ∃ t : Geo0702.WindingThom.Spec.Triangle,
          (∀ x, ∃ hx : (f s x).proj ∈ L.baseSet i,
            t.map x = ((frame L i) ⟨f s x, hx⟩).2) ∧
          let winding := (e (loopClass (Geo0702.WindingThom.Spec.normalizedLoop t))).toAdd
          winding = value T (f s) ∧
          winding = value T (zeroSimplex s) +
            (smallD ℤ (P := AbsolutePair (TopCat.of M)) (lineCover L) 1 b).val s

end Geo0702.TriangleThom.Spec
