import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CollarDouble
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProperEmbedding

/-! The equivariant Euclidean retraction used in GEO-06 D02.07. -/

namespace Specs.Geo06.EquivariantTubularRetraction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.EmbeddedData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.SliceData
open Specs.Geo06.CollarDouble Specs.Geo06.EmbeddedSubmanifoldSlices
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue IsContDiffEmbeddingValue IsProperValue)
open Set

universe u

/-- Swap the two equally sized coordinate blocks. -/
def swapBlocks (a : ℕ) (z : Euclidean (a + a)) : Euclidean (a + a) :=
  Fin.append (fun i => z (Fin.natAdd a i)) (fun i => z (Fin.castAdd a i))

/-- The open domain, smooth retraction, and its ambient derivative along the
embedded tangent space. The ambient representative only matters on the domain. -/
def HasEquivariantRetraction {n d : ℕ} {Q : Set (Euclidean d)}
    (S : SmoothManifold n .euclidean Q)
    (E : SmoothManifold d .euclidean (Euclidean d)) (A : Euclidean d → Euclidean d) : Prop :=
  ∃ (U : Set (Euclidean d)) (hU : IsOpen U) (r : U → Q),
    Q ⊆ U ∧ MapsTo A U U ∧
    ManifoldSmooth (openSubsetAtlas E.smoothStructure.val U hU) S.smoothStructure.val r ∧
    (∀ (q : Q) (hq : q.val ∈ U), r ⟨q.val, hq⟩ = q) ∧
    (∀ (z : U) (hz : A z.val ∈ U), (r ⟨A z.val, hz⟩).val = A (r z).val) ∧
    ∃ R : Euclidean d → Euclidean d,
      ContDiffOn ℝ (⊤ : ℕ∞) R U ∧
      (∀ z : U, R z.val = (r z).val) ∧
      ∀ (q : Q) (c : ModelChart n .euclidean Q), c ∈ S.smoothStructure.val →
        q ∈ c.source → ∀ v : Euclidean n,
        let w := chartDerivative c (euclideanChart d) (Subtype.val : Q → Euclidean d) q v
        fderiv ℝ R q.val w = w

/-- An invariant boundaryless embedded submanifold admits an equivariant
retraction for any orthogonal linear involution of the ambient space. -/
def exists_equivariant_retractionType : Prop :=
  ∀ {n d : ℕ} {Q : Set (Euclidean d)}
    (S : SmoothManifold n .euclidean Q)
    (E : SmoothManifold d .euclidean (Euclidean d)),
    euclideanChart d ∈ E.smoothStructure.val →
    IsSmoothEmbeddingValue S E Subtype.val →
    ∀ A : Euclidean d ≃L[ℝ] Euclidean d,
      Function.Involutive A → (∀ v w, dotProduct (A v) (A w) = dotProduct v w) →
      MapsTo A Q Q → HasEquivariantRetraction S E A

/-- For the original double and its reflection, use the paired Euclidean
embedding and transport the smooth structure to its actual range. -/
def double_equivariant_retractionType : Prop :=
  ∀ {n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n b M) {c : _root_.SmoothManifolds.CollarData.SmoothCollar S}
    {j : SignedCollar c} (D : SmoothManifold n .euclidean (Double S)),
    IsDoubleAtlas j D →
    let a := 2 * n + 1
    ∃ e : Double S → Euclidean a,
      IsContDiffEmbeddingValue D.smoothStructure.val {euclideanChart a} e ⊤ ∧
      IsProperValue e ∧
      let J : Double S → Euclidean (a + a) := fun x => Fin.append (e x) (e (reflect S x))
      ∃ (E : SmoothManifold (a + a) .euclidean (Euclidean (a + a)))
        (Q : SmoothManifold n .euclidean (range J)) (H : Double S ≃ₜ range J),
        euclideanChart (a + a) ∈ E.smoothStructure.val ∧
        IsSmoothEmbeddingValue D E J ∧
        (∀ x, (H x).val = J x) ∧
        Q.smoothStructure.val = transportAtlas H D.smoothStructure.val ∧
        IsSmoothMap D Q H ∧ IsSmoothMap Q D H.symm ∧
        IsSmoothEmbeddingValue Q E Subtype.val ∧
        HasSliceChartsValue (k := n) (a := .euclidean) ⊤ E.smoothStructure.val (range J) ∧
        (∀ d : ModelChart (a + a) .euclidean (Euclidean (a + a)),
          CompatibleChartValue ⊤ E.smoothStructure.val d →
          IsSliceChart (range J) n .euclidean d →
          Nonempty {p : range J // p.val ∈ d.source} →
          ∃ (hkn : n ≤ a + a) (c : ModelChart n .euclidean (range J)),
            IsSliceRestriction hkn d c ∧ CompatibleChartValue ⊤ Q.smoothStructure.val c) ∧
        (∀ x, J (reflect S x) = swapBlocks a (J x)) ∧
        HasEquivariantRetraction Q E (swapBlocks a)

end Specs.Geo06.EquivariantTubularRetraction
