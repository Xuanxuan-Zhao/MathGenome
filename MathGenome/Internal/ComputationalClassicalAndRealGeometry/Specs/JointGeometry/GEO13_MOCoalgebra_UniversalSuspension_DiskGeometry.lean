import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses

noncomputable section

open CategoryTheory
open scoped unitInterval Topology
open JointGeometry.UniversalBundle JointGeometry.MO.Specs
open JointGeometry.Homology.Specs (Pair)
open JointGeometry.MOClasses.Specs (pointPair stageZeroDisk)
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas)

namespace JointGeometry.MOCoalgebra.DiskGeometry.Specs

/-- Projection of the universal disk obtained by descending the finite projections. -/
def diskProjection (n : ℕ) : C(UniversalDisk n, BO n) :=
  ⟨fun p => universalProjection n (colimitDesc (f := includeDisk n)
      (fun N x => ofStage (includeTotal n) N x.val)
      (fun N x => (Quot.sound (Next.step (f := includeTotal n) N x.val)).symm) p), by
    rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
    intro N
    exact (continuous_quot_mk.comp continuous_sigmaMk).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))⟩

def universalDiskPair (n : ℕ) : Pair :=
  ⟨TopCat.of (UniversalDisk n), {p | universalOnSphere n p}⟩

def diskCylinderPair (n : ℕ) : Pair :=
  ⟨TopCat.of (I × UniversalDisk n), {p | p.1 = 0 ∨ p.1 = 1 ∨ universalOnSphere n p.2}⟩

def universalDiskCollapse (n : ℕ) : universalDiskPair n ⟶ pointPair (thomStage n) :=
  ⟨TopCat.ofHom ⟨diskClass (universalOnSphere n), continuous_quot_mk.comp continuous_inr⟩,
    fun _ hp => Set.mem_singleton_iff.mpr (Quot.sound ⟨hp, trivial⟩)⟩

/-- The continuous cylinder map is fixed by its values on the finite disks. -/
def StabilizationFormula
    (lift : ∀ n, C(I × UniversalDisk n, UniversalDisk (n + 1))) : Prop :=
  ∀ n N (t : I) (p : Disk n (Fin N)),
    lift n (t, ofStage (includeDisk n) N p) =
      ofStage (includeDisk (n + 1)) (1 + N) (stabilizeDisk n N (lineParameter t) p)

/-- The morphism of disk/sphere pairs has the cylinder map as underlying map. -/
def PairMapFormula
    (lift : ∀ n, C(I × UniversalDisk n, UniversalDisk (n + 1)))
    (pairMap : ∀ n, diskCylinderPair n ⟶ universalDiskPair (n + 1)) : Prop :=
  ∀ n p, (pairMap n).map p = lift n p

abbrev DiskPullback {n : ℕ} (f : C(BO n, BO (n + 1))) :=
  {q : BO n × UniversalDisk (n + 1) // f q.1 = diskProjection (n + 1) q.2}

def IsDiskZero (n : ℕ) (p : UniversalDisk n) : Prop :=
  ∃ (N : ℕ) (P : Grassmannian n N), p = ofStage (includeDisk n) N (stageZeroDisk P)

/-- The cylinder, including its full boundary and its zero section at the midpoint,
is identified with the pullback along the given stabilization. -/
def DiskStabilizationPullback
    (lift : ∀ n, C(I × UniversalDisk n, UniversalDisk (n + 1))) : Prop :=
  ∀ n (f : C(BO n, BO (n + 1))), JointGeometry.BO.Specs.IsStabilization f →
    ∃ e : I × UniversalDisk n ≃ₜ DiskPullback f,
      (∀ p, (e p).val = (diskProjection n p.2, lift n p)) ∧
      (∀ p, p ∈ (diskCylinderPair n).subspace ↔ universalOnSphere (n + 1) (e p).val.2) ∧
      ∀ p, (lineParameter p.1).val = 0 ∧ IsDiskZero n p.2 ↔
        IsDiskZero (n + 1) (e p).val.2

/-- The projection, length and zero-section clauses of the Thom comparison. -/
def AtlasDiskCoordinates {n : ℕ} {ι : Type} {V : BO n → Type}
    [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]
    (B : RealBundleAtlas n ι V) (m : ThomIso.Specs.FiberNorm B)
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n) : Prop :=
  (∀ x, diskProjection n (g x) = x.val.proj) ∧
  (∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2) ∧
  ∀ N (P : Grassmannian n N),
    g ⟨⟨ofStage (coordinateInclusion n) N P, 0⟩,
      ((m.zero_iff _).2 rfl).trans_le zero_le_one⟩ =
        ofStage (includeDisk n) N (stageZeroDisk P)

section Atlas

variable {n r : ℕ} {ι : Type} {V : BO n → Type}
  [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) V)]

abbrev AtlasTotalPullback {k : ℕ} (f : C(BO k, BO n)) (_B : RealBundleAtlas r ι V) :=
  {q : BO k × Bundle.TotalSpace (Euclidean r) V // f q.1 = q.2.proj}

abbrev AtlasDiskPullback {k : ℕ} (f : C(BO k, BO n)) (B : RealBundleAtlas r ι V)
    (m : ThomIso.Specs.FiberNorm B) :=
  {q : BO k × ThomIso.Specs.Disk B m // f q.1 = q.2.val.proj}

end Atlas

/-- Conjugation by the two atlas disk comparisons extends over the total spaces,
preserving the base and the complements of the zero sections. -/
def DiskStabilizationAtlasPullback
    (lift : ∀ n, C(I × UniversalDisk n, UniversalDisk (n + 1))) : Prop :=
  ∀ n (f : C(BO n, BO (n + 1))), JointGeometry.BO.Specs.IsStabilization f →
  ∀ (ι κ : Type) (V : BO n → Type) (W : BO (n + 1) → Type)
    (a : ∀ P, AddCommGroup (V P)) (a' : ∀ P, AddCommGroup (W P))
    (mV : letI := a; ∀ P, Module ℝ (V P))
    (mW : letI := a'; ∀ P, Module ℝ (W P))
    (topV : TopologicalSpace (Bundle.TotalSpace (Euclidean n) V))
    (topW : TopologicalSpace (Bundle.TotalSpace (Euclidean (n + 1)) W)),
    letI := a
    letI := a'
    letI := mV
    letI := mW
    letI := topV
    letI := topW
    ∀ (B : RealBundleAtlas n ι V) (D : RealBundleAtlas (n + 1) κ W)
      (m : ThomIso.Specs.FiberNorm B) (l : ThomIso.Specs.FiberNorm D)
      (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
      (h : ThomIso.Specs.Disk D l ≃ₜ UniversalDisk (n + 1)),
      AtlasDiskCoordinates B m g → AtlasDiskCoordinates D l h →
      ∃ (e : I × ThomIso.Specs.Disk B m ≃ₜ AtlasDiskPullback f D l)
        (E : ℝ × Bundle.TotalSpace (Euclidean n) V ≃ₜ AtlasTotalPullback f D),
        (∀ p, (e p).val = (p.2.val.proj, h.symm (lift n (p.1, g p.2)))) ∧
        (∀ p, (E p).val.1 = p.2.proj) ∧
        (∀ p, (p.1 ≠ 0 ∨ p.2.snd ≠ 0) ↔ (E p).val.2.snd ≠ 0) ∧
        ∀ p, (E ((lineParameter p.1).val, p.2.val)).val = ((e p).val.1, (e p).val.2.val)

namespace Expected

def diskProjection_type := ∀ n, C(UniversalDisk n, BO n)
def universalDiskPair_type := ℕ → Pair.{0}
def diskCylinderPair_type := ℕ → Pair.{0}
def universalDiskCollapse_type := ∀ n, universalDiskPair n ⟶ pointPair (thomStage n)

def diskStabilizationMaps : Prop :=
  ∃ lift, StabilizationFormula lift ∧ ∃ pairMap, PairMapFormula lift pairMap

def diskStabilizationPullback : Prop :=
  ∀ {lift}, StabilizationFormula lift → DiskStabilizationPullback lift

def diskStabilizationAtlasPullback : Prop :=
  ∀ {lift}, StabilizationFormula lift → DiskStabilizationAtlasPullback lift

end Expected

end JointGeometry.MOCoalgebra.DiskGeometry.Specs
