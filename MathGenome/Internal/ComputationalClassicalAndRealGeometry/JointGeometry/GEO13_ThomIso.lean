import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomPositiveCup

noncomputable section

open CategoryTheory Opposite
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Cohomology.Spec (Absolute Relative)

namespace JointGeometry.ThomIso

open JointGeometry.ThomIso.Specs

universe u v w

/-- A mod-two Thom class exists uniquely for every rank. -/
theorem thomClass_existsUnique : Specs.existsUnique_type.{u,v} :=
  JointGeometry.ThomIso.existsUnique

/-- A fibrewise linear pullback preserves normalization of the Thom class. -/
theorem thomClass_pullback : Specs.naturality_type.{u,v,w} :=
  JointGeometry.ThomIso.naturality

/-- Restriction along the disk inclusion induces an isomorphism. -/
theorem diskInclusion_isIso : Specs.diskComparison_type.{u,v} :=
  JointGeometry.ThomIso.diskComparison

/-- Pullback from the based Thom quotient to the disk pair induces an isomorphism. -/
theorem thomCollapse_isIso : Specs.quotientComparison_type.{u,v} :=
  JointGeometry.ThomIso.quotientComparison

/-- Cohomology relative to the distinguished point compares with augmented reduced cohomology. -/
theorem thomPairToReduced_isIso : Specs.reducedComparison_type.{u,v} :=
  JointGeometry.ThomIso.reducedComparison

/-- The relative Thom cup map is an isomorphism in the shifted degrees, and
the relative cohomology vanishes below the fibre rank. -/
theorem cupIsomorphism : Specs.cupIsomorphism_type.{u,v} := by
  intro M _ d ι E _ _ _ B t ht
  refine ⟨?_, fun k hk => cohomology_below_rank B k hk⟩
  cases d with
  | zero => exact fun q => cupIsomorphism_rankZero B t ht q
  | succ d => exact positiveCupIsomorphism B t ht

variable {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]

/-- Pullback and cup with the normalized Thom class, followed by restriction
to the disk pair and transfer to the based quotient. -/
def thomIsomorphism (B : RealBundleAtlas d ι E) (m : FiberNorm B)
    (t : Relative F₂ (bundlePair B) d) (ht : Normalized B t) (q : ℕ) :
    Absolute F₂ (TopCat.of M) q ≃ₗ[F₂]
      Homology.Specs.reducedHC F₂ (thomPair B m).space ((q + d : ℕ) : ℤ) :=
  let k := ((q + d : ℕ) : ℤ)
  letI := diskInclusion_isIso B m k
  let cup := LinearEquiv.ofBijective (multiplyLinear B q t) ((cupIsomorphism B t ht).1 q)
  let restrict := (asIso ((Homology.Specs.relativeCohomologyFunctor F₂ k).map
    (diskInclusion B m).op)).toLinearEquiv
  (cup.trans restrict).trans (thomReducedIso B m k).toLinearEquiv.symm

/-- The reduced cohomology of the based Thom quotient vanishes in all
degrees below the fibre rank. -/
theorem reducedCohomology_below_rank (B : RealBundleAtlas d ι E) (m : FiberNorm B)
    (k : ℤ) (hk : k < d) :
    Limits.IsZero (Homology.Specs.reducedHC F₂ (thomPair B m).space k) := by
  let _ := diskInclusion_isIso B m k
  exact (cohomology_below_rank B k hk).of_iso
    (thomReducedIso B m k ≪≫
      (asIso ((Homology.Specs.relativeCohomologyFunctor F₂ k).map (diskInclusion B m).op)).symm)

end JointGeometry.ThomIso
