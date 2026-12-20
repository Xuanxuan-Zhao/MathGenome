import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CircleBundles

noncomputable section

namespace Geo0702.SmoothLines.Spec

open Set CategoryTheory P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec Geo0702.LogClass.Spec
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.PartitionData
open P202.MetricData
open Specs.Geo0702.Spin.LineBundles (Classes SmoothRegularity ContinuousRegularity reindex)

universe u v
variable {M : Type u} [TopologicalSpace M] {n : ℕ}

abbrev SmoothClasses (S : SmoothManifold n .euclidean M) :=
  Classes (SmoothRegularity (K := ℂ) S)

abbrev SmoothRepresentative (S : SmoothManifold n .euclidean M) :=
  Specs.Geo0702.Spin.LineBundles.Presentation (SmoothRegularity (K := ℂ) S)

abbrev IsSmoothPresentation (S : SmoothManifold n .euclidean M)
    {ι : Type v} [LinearOrder ι] {U : OpenCover (TopCat.of M) ι}
    (T : Geo0702.LogClass.Spec.Presentation U) :=
  ∀ i j, SmoothRegularity S (T.val.g i j) (U.sets i ∩ U.sets j)

def goodRefinementType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {n : ℕ}
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    {κ : Type v} (W : OpenCover (TopCat.of M) κ),
    ∃ (ι : Type u) (_ : LinearOrder ι) (U : OpenCover (TopCat.of M) ι)
      (e : ι → κ) (ρ : ι → M → ℝ),
      GoodCover U ∧ LocallyFinite U.sets ∧ (∀ i, U.sets i ⊆ W.sets (e i)) ∧
        IsSmoothPartition S.smoothStructure.val ρ ∧ IsSubordinate U.sets ρ

def realizeType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {n : ℕ}
    (S : SmoothManifold n .euclidean M)
    {ι : Type v} [LinearOrder ι] (U : OpenCover (TopCat.of M) ι)
    (ρ : PartitionOfUnity ι M univ),
    ρ.IsSubordinate U.sets → IsSmoothPartition S.smoothStructure.val (fun i => ρ i) →
    ∀ a : NerveCochain U 2, nerveD (P := AbsolutePair (TopCat.of M)) ℤ U 2 a = 0 →
    ∃ (T : Geo0702.LogClass.Spec.Presentation U) (t : Logarithms T),
      IsSmoothPresentation S T ∧ t.value = Geo0702.CircleBundles.Spec.partitionLog ρ a ∧
      (∀ i j, SmoothOnBase S (t.value i j) univ) ∧ IsDefect t a

def trivializeType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {n : ℕ}
    (S : SmoothManifold n .euclidean M)
    {ι : Type v} [LinearOrder ι] (U : OpenCover (TopCat.of M) ι)
    (ρ : PartitionOfUnity ι M univ),
    ρ.IsSubordinate U.sets → IsSmoothPartition S.smoothStructure.val (fun i => ρ i) →
    ∀ {T : Geo0702.LogClass.Spec.Presentation U} (t : Logarithms T),
    (∀ i j, SmoothOnBase S (t.value i j) (U.sets i ∩ U.sets j)) →
    ∀ b : NerveCochain U 1,
      IsDefect t (nerveD (P := AbsolutePair (TopCat.of M)) ℤ U 1 b) →
      ∃ s : ι → M → ℝ, (∀ i, SmoothOnBase S (s i) (U.sets i)) ∧
        ∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
          T.val.g i j x = Specs.Geo0702.Spin.UnitCircle.unitExpValue (s j x - s i x)

def classificationType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {n : ℕ}
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    ∃ (forget : SmoothClasses S → Geo0702.CircleBundles.Spec.LineClasses M)
      (c : Geo0702.CircleBundles.Spec.LineClasses M → Class (TopCat.of M)),
      Function.Bijective forget ∧
      (∀ T : SmoothRepresentative S,
        forget (Quot.mk _ T) = Quot.mk _ ⟨T.val, T.val.continuousOn_g⟩) ∧
      Geo0702.CircleBundles.Spec.IsClassification.{u,u} (X := TopCat.of M) c ∧
      ∃ G : CommGroup (SmoothClasses S),
        (∃ h, G.one = Quot.mk _ (⟨Specs.Geo0702.Spin.LineBundles.trivial, h⟩ :
          SmoothRepresentative S)) ∧
        (∀ T U : SmoothRepresentative S, ∃ h,
          G.mul (Quot.mk _ T) (Quot.mk _ U) =
            Quot.mk _ (⟨reindex (Specs.Geo0702.Spin.Lines.tensor T.val U.val), h⟩ :
              SmoothRepresentative S)) ∧
        (∀ T : SmoothRepresentative S, ∃ h,
          G.inv (Quot.mk _ T) = Quot.mk _ (⟨Specs.Geo0702.Spin.Lines.dual T.val, h⟩ :
            SmoothRepresentative S)) ∧
        letI := G
        ∃ e : Additive (SmoothClasses S) ≃+ Class (TopCat.of M),
          (∀ x, e x = c (forget x.toMul))

end Geo0702.SmoothLines.Spec
