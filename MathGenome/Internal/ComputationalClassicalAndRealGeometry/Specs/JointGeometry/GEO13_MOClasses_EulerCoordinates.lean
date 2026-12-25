import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses

noncomputable section

namespace JointGeometry.MOClasses.EulerCoordinates.Specs

open CategoryTheory Opposite
open JointGeometry.MOClasses.Specs
open JointGeometry.BO.Specs
open JointGeometry.UniversalBundle
open JointGeometry.UniversalClassifying (OrderedFlags)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (relativeCohomologyFunctor reducedCohomologyFunctor reducedHC)
open JointGeometry.MO.Specs (thomStage)
open JointGeometry.RPInfinite.Specs (Projective space)
open _root_.Specs.JointGeometry.GEO13_UniversalClassifying_Projective (IsRankOneComparison)
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Cohomology.Spec (Relative forgetRelative)
open JointGeometry.ThomIso.Specs hiding F₂ Disk
open P202Specs.CupProduct (H hPullback)

/-- The inclusion of the universal disk colimit in the total-space colimit. -/
abbrev diskIntoTotal (n : ℕ) : UniversalDisk n → UniversalTotal n :=
  colimitDesc (f := includeDisk n) (fun N p => ofStage (includeTotal n) N p.val)
    (fun N p => (Quot.sound (Next.step (f := includeTotal n) N p.val)).symm)

/-- The same normalized Thom class and quotient comparisons used to define
the degreewise isomorphisms at an actual stage of MO. -/
structure StageData (n : ℕ) (ι : Type) (V : BO n → Type)
    [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)] where
  atlas : RealBundleAtlas n ι V
  norm : FiberNorm atlas
  U : Relative F₂ (bundlePair atlas) n
  normalized : Normalized atlas U
  disk : ThomIso.Specs.Disk atlas norm ≃ₜ UniversalDisk n
  quotient : ThomIso.Specs.ThomSpace atlas norm ≃ₜ UniversalThom n
  disk_over : ∀ x, universalProjection n (diskIntoTotal n (disk x)) = x.val.proj
  disk_length : ∀ x, universalSquaredLength n (disk x) = norm.length x.val ^ 2
  disk_zero : ∀ N (P : Grassmannian n N),
    disk ⟨⟨ofStage (coordinateInclusion n) N P, 0⟩,
      ((norm.zero_iff _).2 rfl).trans_le zero_le_one⟩ =
      ofStage (includeDisk n) N (stageZeroDisk P)
  quotient_point : quotient (Quot.mk _ (Sum.inl ())) = basepoint _
  quotient_disk : ∀ x, quotient (Quot.mk _ (Sum.inr x)) = diskClass _ (disk x)
  comparison : ∀ d : ℕ, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d
  cupComparison : ∀ (d : ℕ) (x : H F₂ (base n) d),
    ∃ y : Relative F₂ (thomPair atlas norm) ((n : ℤ) + d),
      ((relativeCohomologyFunctor F₂ ((n : ℤ) + d)).map (collapse atlas norm).op) y =
        ((relativeCohomologyFunctor F₂ ((n : ℤ) + d)).map (diskInclusion atlas norm).op)
          (cast (congrArg (fun k : ℤ => ↥(Relative F₂ (bundlePair atlas) k))
            (by omega : ((d + n : ℕ) : ℤ) = n + d)) (multiply atlas d U x)) ∧
      ((reducedCohomologyFunctor F₂ ((n : ℤ) + d)).map
        (TopCat.ofHom ⟨quotient, quotient.continuous⟩).op) (comparison d x) =
        thomPairToReduced atlas norm ((n : ℤ) + d) y

abbrev rankZeroFiber := Bundle.Trivial (BO 0) (Euclidean 0)

/-- Positive stages use precisely the chosen universal metric bundles. -/
structure Stages (B : ∀ m, UniversalModel m) where
  zero : StageData 0 Unit rankZeroFiber
  zero_length : ∀ x, zero.norm.length x = 0
  succ : ∀ m, StageData (m + 1) (B m).Index (B m).Fiber
  succ_chart : ∀ m i, (succ m).atlas.trivialization i = (B m).bundle.chart i
  succ_length : ∀ m x, (succ m).norm.length x ^ 2 =
    (B m).bundle.metric x.proj x.2 x.2
  succ_disk_total : ∀ m x, diskIntoTotal (m + 1) ((succ m).disk x) = ((B m).total x.val).val.2

def Stages.comparison {B : ∀ m, UniversalModel m} (S : Stages B) :
    ∀ n d : ℕ, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d
  | 0 => S.zero.comparison
  | m + 1 => (S.succ m).comparison

/-- The hypotheses on a fixed tuple from the universal ring theorem. -/
def AreUniversalWitnesses (B : ∀ m, UniversalModel m)
    (w : ∀ n i : ℕ, H F₂ (base n) i)
    (e : Projective ≃ₜ BO 1) (v : H F₂ space 1)
    (p : ∀ n, C(OrderedFlags n, BO n)) : Prop :=
  IsUniversalWhitneyFamily w B ∧ IsRankOneComparison e ∧ IsProjectiveGenerator v ∧
  HasLineNormalization (B 0) e v ∧
  (∀ n, IsFlagProjection (p n) ∧ HasFlagRing v e n (p n) (w n) ∧
    IsUniversalPresentation n (w n)) ∧
  (∀ m, HasOrderedSplitting (B m) (B 0) (p (m + 1))
    (fun i => hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1 (w 1 1))) ∧
  (∀ n i, hPullback F₂ (TopCat.ofHom (lineCoordinate n i)) 1 (w 1 1) =
    hPullback F₂ (TopCat.ofHom ⟨fun L : OrderedFlags n => e.symm (L.val i),
      e.symm.continuous.comp (lineCoordinate n i).continuous⟩) 1 v) ∧
  ∀ n, ∃ s : C(BO n, BO (n + 1)), IsStabilization s ∧
    (∀ i ≤ n, hPullback F₂ (TopCat.ofHom s) i (w (n + 1) i) = w n i) ∧
    hPullback F₂ (TopCat.ofHom s) (n + 1) (w (n + 1) (n + 1)) = 0

def EulerCoordinates : Prop :=
  ∀ (B : ∀ m, UniversalModel m) (w : ∀ n i : ℕ, H F₂ (base n) i)
    (e : Projective ≃ₜ BO 1) (v : H F₂ space 1) (p : ∀ n, C(OrderedFlags n, BO n)),
    AreUniversalWitnesses B w e v p →
    ∃ S : Stages B,
      (∀ n, IsThomComparison n (S.comparison n)) ∧
      (∀ n (q : ℤ), q < 0 → Subsingleton (stageCohomology n q)) ∧
      w 0 0 = Flags.Specs.cohomologyUnit (base 0) ∧
      ∀ n (z : base n ⟶ (thomStage n).space), IsZeroSection n z →
        ∃ y : Relative F₂ (pointPair (thomStage n)) n,
          pointPairToReduced (thomStage n) n y =
            (show reducedHC F₂ (thomStage n).space n from
              (by simpa [stageCohomology] using
                S.comparison n 0 (Flags.Specs.cohomologyUnit (base n)))) ∧
          hPullback F₂ z n (forgetRelative F₂ (pointPair (thomStage n)) n y) = w n n

end JointGeometry.MOClasses.EulerCoordinates.Specs
