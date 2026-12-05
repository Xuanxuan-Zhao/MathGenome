import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularLevelSubmanifolds
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.TransversePreimage

/-! The transverse inverse image assertion of GEO-06 C06.06. -/
namespace Specs.Geo06.TransverseInverseImage

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddedInclusionValue)
open Set
open scoped ContDiff
universe u v

/-- The two ranges are those of the map and of the given subset inclusion,
in the same full tangent fiber of the target. -/
def TransverseAt {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {s : Set N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)}
    (hA : IsAtlas A) (hB : IsAtlas B) (hC : IsAtlas C)
    (f : M → N) (p : M) (hp : f p ∈ s) : Prop :=
  ∀ (F : FiberModel A p) (G : FiberModel B (f p)) (H : FiberModel C ⟨f p, hp⟩),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    LinearMap.range (coordinateDifferential hA hB f p F G) ⊔
      LinearMap.range (coordinateDifferential hC hB Subtype.val ⟨f p, hp⟩ H G) = ⊤

/-- The full tangent formula, including at a source face. -/
def PreimageTangent {m n k l : ℕ} {a b c d : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {s : Set N} {f : M → N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)} {P : Set (ModelChart l d (f ⁻¹' s))}
    (hA : IsAtlas A) (hB : IsAtlas B) (hC : IsAtlas C) (hP : IsAtlas P) : Prop :=
  ∀ (p : f ⁻¹' s) (F : FiberModel A p.val) (G : FiberModel B (f p.val))
    (H : FiberModel C ⟨f p.val, p.property⟩) (K : FiberModel P p),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module; letI := K.group; letI := K.module
    let L := coordinateDifferential hA hB f p.val F G
    let I := coordinateDifferential hC hB Subtype.val ⟨f p.val, p.property⟩ H G
    let J := coordinateDifferential hP hA Subtype.val p K F
    Function.Injective J ∧ LinearMap.range J = (LinearMap.range I).comap L

/-- The face tangent is mapped into the full ambient tangent by the
composite of the two inclusions. -/
def BoundaryPreimageTangent {m n k l : ℕ} {a b c d : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {s : Set N} {f : M → N}
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {C : Set (ModelChart k c s)} {P : Set (ModelChart l d (f ⁻¹' s))}
    (hA : IsAtlas A) (hB : IsAtlas B) (hC : IsAtlas C)
    (hAb : IsAtlas (boundaryAtlas A)) (hPb : IsAtlas (boundaryAtlas P))
    (hface : atlasBoundary P = Subtype.val ⁻¹' atlasBoundary A) : Prop :=
  ∀ (p : atlasBoundary P),
    let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
    ∀ (F : FiberModel A q.val) (G : FiberModel B (f q.val))
      (H : FiberModel C ⟨f q.val, p.val.property⟩)
      (D : FiberModel (boundaryAtlas A) q) (K : FiberModel (boundaryAtlas P) p),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module; letI := D.group; letI := D.module
      letI := K.group; letI := K.module
      let L := coordinateDifferential hA hB f q.val F G
      let I := coordinateDifferential hC hB Subtype.val ⟨f q.val, p.val.property⟩ H G
      let E := coordinateDifferential hAb hA Subtype.val q D F
      let J := coordinateDifferential hPb hA (fun z => z.val.val) p K F
      Function.Injective J ∧
        LinearMap.range J = (LinearMap.range I).comap L ⊓ LinearMap.range E

/-- Same-order transverse preimage, also applicable to a smooth map at every
order r. Both the preimage and its face have their actual subspace topologies. -/
def transverse_preimageType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    (r : ℕ∞), 1 ≤ r →
    ∀ (s : Set N) (f : M → N)
      (A : Set (ModelChart m a M)) (B : Set (ModelChart n b N))
      (C : Set (ModelChart k c s)),
    ∀ (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B) (hC : IsContDiffAtlas r C),
    atlasBoundary B = ∅ → atlasBoundary C = ∅ →
    IsContDiffEmbeddedInclusionValue C B r → ManifoldContDiff r A B f →
    ∀ (hAb : IsContDiffAtlas r (boundaryAtlas A)),
    (∀ p (hp : f p ∈ s), TransverseAt hA.1 hB.1 hC.1 f p hp) →
    (∀ (q : atlasBoundary A) (hq : f q.val ∈ s),
      TransverseAt hAb.1 hB.1 hC.1 (fun z => f z.val) q hq) →
    ∃ (P : Set (ModelChart (m - (n - k)) a (f ⁻¹' s))) (hP : IsContDiffAtlas r P),
      IsContDiffEmbeddedInclusionValue P A r ∧
      ((f ⁻¹' s).Nonempty → (m - (n - k)) + (n - k) = m) ∧
      ((f ⁻¹' s ∩ atlasBoundary A).Nonempty → 0 < m ∧ n - k ≤ m - 1) ∧
      ∃ (hface : atlasBoundary P = Subtype.val ⁻¹' atlasBoundary A)
        (hPb : IsContDiffAtlas r (boundaryAtlas P)),
        ManifoldContDiff r (boundaryAtlas P) P Subtype.val ∧
        PreimageTangent hA.1 hB.1 hC.1 hP.1 ∧
        BoundaryPreimageTangent hA.1 hB.1 hC.1 hAb.1 hPb.1 hface

/-- The two formulation choices at a smooth point agree under the canonical
comparison between quotient tangents and germ tangents. -/
def smooth_transverseAt_iffType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (s : Set N) (R : SmoothManifold k c s) (f : M → N),
    IsSmoothMap S T f → IsSmoothMap R T Subtype.val →
    ∀ (p : M) (hp : f p ∈ s),
      TransverseAt S.smoothStructure.property.1.1 T.smoothStructure.property.1.1
        R.smoothStructure.property.1.1 f p hp ↔
      SmoothManifolds.TransversePreimageData.IsTransverseAt S T R f p hp


open _root_.SmoothManifolds.BoundaryData (intrinsicBoundary)
open _root_.SmoothManifolds.TransversePreimageData (IsTransverse)
open Specs.Geo06.TangentDifferential (differentialValue)

/-- At infinite order the same construction gives the smooth result with
canonical germ differentials. The boundary atlas is the maximal smooth
extension of the ordinary face charts of the resulting cover. -/
def smooth_transverse_preimageType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (s : Set N) (R : SmoothManifold k c s) (f : M → N)
    (hf : IsSmoothMap S T f)
    (hi : SmoothManifolds.MapClassData.IsSmoothEmbedding R T Subtype.val),
    intrinsicBoundary T = ∅ → intrinsicBoundary R = ∅ →
    let A := S.smoothStructure.val
    ∃ U : SmoothManifold (m - 1) .euclidean (atlasBoundary A),
      U.smoothStructure.val = maximalExtension ⊤ (boundaryAtlas A) ∧
      ∃ hu : IsSmoothMap U S Subtype.val,
      IsTransverse S T R f → IsTransverse U T R (fun q => f q.val) →
      ∃ (P : SmoothManifold (m - (n - k)) a (f ⁻¹' s))
        (P₀ : Set (ModelChart (m - (n - k)) a (f ⁻¹' s))),
        IsContDiffAtlas ⊤ P₀ ∧ P.smoothStructure.val = maximalExtension ⊤ P₀ ∧
        intrinsicBoundary P = atlasBoundary P₀ ∧
        ((f ⁻¹' s).Nonempty → (m - (n - k)) + (n - k) = m) ∧
        ∃ hface : atlasBoundary P₀ = Subtype.val ⁻¹' atlasBoundary A,
        ∃ V : SmoothManifold (m - (n - k) - 1) .euclidean (atlasBoundary P₀),
          V.smoothStructure.val = maximalExtension ⊤ (boundaryAtlas P₀) ∧
          IsSmoothMap V P Subtype.val ∧
          ∃ (hP : SmoothManifolds.MapClassData.IsSmoothEmbedding P S Subtype.val)
            (hV : IsSmoothMap V S (fun q => q.val.val)),
            (∀ p : f ⁻¹' s,
              let L := differentialValue S T f hf p.val
              let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
              let K := differentialValue P S Subtype.val hP.1 p
              Function.Injective K ∧ LinearMap.range K = (LinearMap.range J).comap L) ∧
            (∀ p : atlasBoundary P₀,
              let q : atlasBoundary A := ⟨p.val.val, (Set.ext_iff.mp hface p.val).mp p.property⟩
              let L := differentialValue S T f hf q.val
              let J := differentialValue R T Subtype.val hi.1 ⟨f q.val, p.val.property⟩
              let E := differentialValue U S Subtype.val hu q
              let K := differentialValue V S (fun z => z.val.val) hV p
              Function.Injective K ∧
                LinearMap.range K = (LinearMap.range J).comap L ⊓ LinearMap.range E)

end Specs.Geo06.TransverseInverseImage
