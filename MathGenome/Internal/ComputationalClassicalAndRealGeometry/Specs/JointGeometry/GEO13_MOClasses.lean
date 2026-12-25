import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Partitions
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Telescope
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

namespace JointGeometry.MOClasses.Specs

open CategoryTheory Opposite
open JointGeometry.UniversalBundle JointGeometry.UniversalClassifying
open JointGeometry.BO.Specs
open scoped JointGeometry.BO.Specs
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.Homology.Specs (reducedHC reducedCohomologyFunctor)
open JointGeometry.Spectra.Specs
open JointGeometry.MO.Specs
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.Telescope.Specs (approximation approximationMap localized step tailInclusion)
open P202Specs.CupProduct (H hPullback)
open _root_.Specs.JointGeometry.GEO13 (Partition hilbertProduct)
open scoped DirectSum

abbrev base (n : ℕ) := TopCat.of (BO n)

abbrev weight (n : ℕ) (i : Fin n) : ℕ := i.val + 1

abbrev homogeneousPolynomials (n d : ℕ) :=
  MvPolynomial.weightedHomogeneousSubmodule F₂ (weight n) d

abbrev stageCohomology (n : ℕ) (q : ℤ) :=
  reducedHC F₂ (thomStage n).space ((n : ℤ) + q)

def stageZeroDisk {n N : ℕ} (P : Grassmannian n N) : Disk n (Fin N) :=
  ⟨zeroVector P, by simp [zeroVector, squaredLength]⟩

/-- The actual zero section of the universal quotient, specified on its finite planes. -/
def IsZeroSection (n : ℕ) (z : base n ⟶ (thomStage n).space) : Prop :=
  ∀ N (P : Grassmannian n N),
    z (ofStage (coordinateInclusion n) N P) =
      finiteToUniversalThom n N (diskClass onSphere (stageZeroDisk P))

abbrev stableThomSpectrum (maps : StructureMaps) (hc : convenientStages (thomSpectrum maps)) :
    ConvenientSpectrum.{0} := ⟨thomSpectrum maps, hc⟩

def evaluate (E H : ConvenientSpectrum.{0}) (n : ℕ) (q : ℤ) :
    Cohomology E H q → Cohomology (approximation E n) H q :=
  fun a => stableLocalization.map (approximationMap E n) ≫ a

/-- Reduced ordinary comparison at the free-in-level stage, with the source and
target shifts normalized by the coherent shift model. -/
def IsStageComparison (E : ConvenientSpectrum.{0}) 
    (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0}) (c : EM.Specs.Comparison D)
    (b : ∀ n q, Cohomology (approximation E n) (EM.Specs.spectrum D) q ≃ stageCohomology n q) :
    Prop :=
  letI := S.shift
  ∃ (X : ∀ n, BasedCW.{0})
    (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (ha : ∀ n, approximation E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n))),
    ∀ n q a,
      b n q a =
        cast (congrArg (fun T : BasedSpace.{0} =>
          ↥(reducedHC F₂ T.space ((n : ℤ) + q))) (hx n))
          (c (X n) ((n : ℤ) + q) ((EM.Specs.shiftedClassEquiv S D
            (convenientSuspensionSpectrum (X n)) ((n : ℤ) + q)).symm
            ((shiftFunctorZero' (stableCategory.{0}) (-(n : ℤ) + (n : ℤ)) (by omega)).inv.app _ ≫
              (shiftFunctorAdd (stableCategory.{0}) (-(n : ℤ)) (n : ℤ)).hom.app _ ≫
              (shiftFunctor (stableCategory.{0}) (n : ℤ)).map
                ((S.comparison (-(n : ℤ)) (convenientSuspensionSpectrum (X n))).inv ≫
                  eqToHom (congrArg stableLocalization.obj (ha n).symm) ≫ a ≫
                  (S.comparison q (EM.Specs.spectrum D)).hom) ≫
              (shiftFunctorAdd' (stableCategory.{0}) q (n : ℤ) ((n : ℤ) + q)
                (by omega)).inv.app _)))

/-- A Thom identification with the atlas cup map on the disk/sphere quotient. -/
def IsThomComparison (n : ℕ)
    (T : ∀ d : ℕ, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d) : Prop :=
  ∃ (ι : Type) (V : BO n → Type)
    (a : ∀ P, AddCommGroup (V P)) (m : letI := a; ∀ P, Module ℝ (V P))
    (top : TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean n) V)),
    letI := a
    letI := m
    letI := top
    ∃ (B : Geo0702.ThomData.Spec.RealBundleAtlas n ι V)
      (norm : ThomIso.Specs.FiberNorm B)
      (U : Geo0702.Cohomology.Spec.Relative F₂ (Geo0702.ThomData.Spec.bundlePair B) n)
      (g : ThomIso.Specs.Disk B norm ≃ₜ UniversalDisk n)
      (e : ThomIso.Specs.ThomSpace B norm ≃ₜ UniversalThom n),
      ThomIso.Specs.Normalized B U ∧
      (∀ x, universalProjection n
        (colimitDesc (f := includeDisk n) (fun N p => ofStage (includeTotal n) N p.val)
          (fun N p => (Quot.sound (Next.step (f := includeTotal n) N p.val)).symm) (g x)) =
        x.val.proj) ∧
      (∀ x, universalSquaredLength n (g x) = norm.length x.val ^ 2) ∧
      (∀ N (P : Grassmannian n N),
        g ⟨⟨ofStage (coordinateInclusion n) N P, 0⟩, by
          exact ((norm.zero_iff _).2 rfl).trans_le zero_le_one⟩ =
          ofStage (includeDisk n) N (stageZeroDisk P)) ∧
      e (Quot.mk _ (Sum.inl ())) = basepoint _ ∧
      (∀ x, e (Quot.mk _ (Sum.inr x)) = diskClass _ (g x)) ∧
      ∀ (d : ℕ) (x : H F₂ (base n) d),
        ∃ y : Geo0702.Cohomology.Spec.Relative F₂ (ThomIso.Specs.thomPair B norm)
            ((n : ℤ) + d),
          ((JointGeometry.Homology.Specs.relativeCohomologyFunctor F₂ ((n : ℤ) + d)).map
            (ThomIso.Specs.collapse B norm).op) y =
            ((JointGeometry.Homology.Specs.relativeCohomologyFunctor F₂ ((n : ℤ) + d)).map
              (ThomIso.Specs.diskInclusion B norm).op)
              (cast (congrArg (fun k : ℤ => ↥(Geo0702.Cohomology.Spec.Relative F₂
                (Geo0702.ThomData.Spec.bundlePair B) k)) (by omega : ((d + n : ℕ) : ℤ) = n + d))
                (ThomIso.Specs.multiply B d U x)) ∧
          ((reducedCohomologyFunctor F₂ ((n : ℤ) + d)).map
             (TopCat.ofHom ⟨e, e.continuous⟩).op) (T d x) =
            ThomIso.Specs.thomPairToReduced B norm ((n : ℤ) + d) y

/-- Degreewise polynomial coordinates of the universal cohomology, with the actual
stabilization as the transition. -/
def BaseCohomology : Prop :=
  ∃ (w : ∀ n d, H F₂ (base n) d)
    (P : ∀ n, MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (s : ∀ n, C(BO n, BO (n + 1)))
    (p : ∀ n d, homogeneousPolynomials n d ≃ₗ[F₂] H F₂ (base n) d),
    (∀ n, IsUniversalPresentation n (w n)) ∧
    (∀ n i, P n (MvPolynomial.X i) = homogeneous (i.val + 1) (w n (i.val + 1))) ∧
    (∀ n d x, P n x.val = homogeneous d (p n d x)) ∧
    (∀ n, IsStabilization (s n)) ∧
    ∀ n d, d ≤ n → Function.Bijective (hPullback F₂ (TopCat.ofHom (s n)) d)

def pointPair (T : BasedSpace.{0}) : JointGeometry.Homology.Specs.Pair :=
  ⟨T.space, {T.point}⟩

/-- Comparison with cohomology relative to the chosen basepoint, including in
degree zero. -/
def pointPairToReduced (T : BasedSpace.{0}) (k : ℤ) :
    Geo0702.Cohomology.Spec.Relative F₂ (pointPair T) k ⟶ reducedHC F₂ T.space k :=
  let P := pointPair T
  let f := P202Specs.RelativeSingularChains.projection
    (P202Specs.SingularChains.reducedFunctor F₂ F₂) P ≫
      (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  HomologicalComplex.homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map f.op) k

/-- The stable value, including the transition compatibility on the actual
Thom stages and the Thom class pulled back along the sum of the universal lines. -/
def StableClasses : Prop :=
  ∃ (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0}) (c : EM.Specs.Comparison D)
    (maps : StructureMaps) (hc : convenientStages (thomSpectrum maps)),
    let E := stableThomSpectrum maps hc
    let H₂ := EM.Specs.spectrum D
    ∃ (P : Preadditive (stableCategory.{0})),
      letI := P
      ∃ (V : ∀ q : ℤ, Module F₂ (Cohomology E H₂ q))
        (b : ∀ n q, Cohomology (approximation E n) H₂ q ≃ stageCohomology n q)
        (T : ∀ n d, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d)
        (z : ∀ n, base n ⟶ (thomStage n).space)
        (s : ∀ n, C(BO n, BO (n + 1)))
        (h : ∀ n, convenientStableEquivalence (tailInclusion E n))
        (u : Cohomology E H₂ 0)
        (v : H F₂ RPInfinite.Specs.space 1),
        UsesLineStabilization maps ∧
        EM.Specs.IsOrdinaryComparison D c ∧ EM.Specs.IsAdditiveComparison D c ∧
        IsStageComparison E D S c b ∧
        (∀ n, IsThomComparison n (T n) ∧ IsZeroSection n (z n) ∧ IsStabilization (s n)) ∧
        (∀ n q x y, b n q (x + y) = b n q x + b n q y) ∧
        (∀ n q, q < 0 → Subsingleton (stageCohomology n q)) ∧
        (∀ n (d : ℕ) x,
          b n d (step E n h ≫ (b (n + 1) d).symm (T (n + 1) d x)) =
            T n d (hPullback F₂ (TopCat.ofHom (s n)) d x)) ∧
        (∀ q : ℤ, ∀ n : ℕ, q ≤ n →
          Function.Bijective (fun x : Cohomology (approximation E (n + 1)) H₂ q =>
            step E n h ≫ x) ∧
          Function.Bijective (fun x : Cohomology (approximation E (n + 1)) H₂ (q - 1) =>
            step E n h ≫ x) ∧
          Function.Bijective (evaluate E H₂ n q)) ∧
        (∀ q : ℤ, q < 0 → Subsingleton (Cohomology E H₂ q)) ∧
        (∀ d : ℕ, letI := V d
          ∃ B : Module.Basis (Partition d) F₂ (Cohomology E H₂ d),
            PowerSeries.coeff d (hilbertProduct Set.univ) =
              (Module.finrank F₂ (Cohomology E H₂ d) : ℤ)) ∧
        (∀ n, b n 0 (evaluate E H₂ n 0 u) =
          T n 0 (Flags.Specs.cohomologyUnit (base n))) ∧
        IsProjectiveGenerator v ∧
        (∀ n, ∃ (f : projectiveProduct n ⟶ base n)
          (p : C(OrderedFlags n, BO n))
          (e : RPInfinite.Specs.Projective ≃ₜ BO 1)
          (l : ContinuousMap.HomotopyEquiv (OrderedFlags n)
            (Fin n → RPInfinite.Specs.Projective)),
          IsFlagProjection p ∧
          (∀ L i, l.toFun L i = e.symm (L.val i)) ∧
          f = TopCat.ofHom (p.comp l.invFun) ∧
          ∃ y : Geo0702.Cohomology.Spec.Relative F₂ (pointPair (thomStage n)) n,
            pointPairToReduced (thomStage n) n y =
              (show reducedHC F₂ (thomStage n).space n from
                (by simpa [stageCohomology] using (b n 0 (evaluate E H₂ n 0 u)))) ∧
            homogeneous n (hPullback F₂ f n (hPullback F₂ (z n) n
              (Geo0702.Cohomology.Spec.forgetRelative F₂ (pointPair (thomStage n)) n y))) =
              (List.ofFn fun i : Fin n => homogeneous 1 (productGenerator v i)).prod)

end JointGeometry.MOClasses.Specs
