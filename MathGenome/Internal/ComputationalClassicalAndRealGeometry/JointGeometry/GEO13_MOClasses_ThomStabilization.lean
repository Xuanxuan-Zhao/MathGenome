import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_Stabilization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization_ConePrism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization_PrismProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_ThomStabilization_ConePrism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_ThomStabilization_PrismProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace JointGeometry.MOClasses.ThomStabilization

open CategoryTheory
open JointGeometry.BO.Specs (IsStabilization)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.MO.Specs
open JointGeometry.MOClasses.Specs (stageCohomology pointPair)
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.UniversalClassifying (universalVector UniversalPullback)
open JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle
open scoped unitInterval

/-- The stabilization on the base is determined by its finite Grassmannian
representatives. -/
private theorem baseStabilization_eq {n : ℕ} {s : C(BO n, BO (n + 1))}
    (hs : IsStabilization s) : s = JointGeometry.BO.Stabilization.stabilizationMap n := by
  ext P
  induction P using Quot.inductionOn with
  | _ P =>
    obtain ⟨N, P⟩ := P
    exact hs N P

/-- A chosen stabilization satisfying the finite formula has the actual
trivial-line pullback model in the universal total-space coordinates. -/
private theorem pullbackModel {n : ℕ} {s : C(BO n, BO (n + 1))}
    (hs : IsStabilization s) :
    ∃ e : (ℝ × UniversalTotal n) ≃ₜ UniversalPullback s,
      (∀ p, (e p).val.1 = universalProjection n p.2) ∧
      ∀ p, universalVector (n + 1) (e p).val.2 =
        JointGeometry.BO.Stabilization.prependCoordinate p.1 (universalVector n p.2) := by
  rw [baseStabilization_eq hs]
  let hu := @JointGeometry.BO.BundleGeometry.universalVector_eq_of_same_plane
  let hc := @JointGeometry.BO.BundleGeometry.continuous_universalTotal_of_coordinates
  let hv := JointGeometry.BO.BundleGeometry.continuous_universalVector
  exact ⟨JointGeometry.BO.Stabilization.stabilizePullbackHomeomorph hu hc hv n,
    JointGeometry.BO.Stabilization.stabilizePullbackHomeomorph_base hu hc hv n,
    JointGeometry.BO.Stabilization.stabilizePullbackHomeomorph_vector hu hc hv n⟩

open private stabilizeFiniteTotal stabilizeFiniteTotal_coordinates
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_Stabilization
open JointGeometry.BO.Stabilization (prependCoordinate)

/-- The rounded finite disk lands in the specified universal pullback. The
two factors in the argument of the pullback homeomorphism are the two scaled
vectors used by the actual rounding formula. -/
private theorem roundedDisk_pullback {n : ℕ} {s : C(BO n, BO (n + 1))}
    (hs : IsStabilization s)
    (e : (ℝ × UniversalTotal n) ≃ₜ UniversalPullback s)
    (he₀ : ∀ p, (e p).val.1 = universalProjection n p.2)
    (he₁ : ∀ p, universalVector (n + 1) (e p).val.2 =
      prependCoordinate p.1 (universalVector n p.2))
    (N : ℕ) (t : LineDisk) (p : Disk n (Fin N)) :
    let a := Real.sqrt (1 - squaredLength p.val.val.2 / 2) * t.val
    let q := scaleTotal (Real.sqrt (1 - t.val ^ 2 / 2)) p.val
    (e (a, ofStage (includeTotal n) N q)).val.2 =
      ofStage (includeTotal (n + 1)) (1 + N) (stabilizeDisk n N t p).val := by
  dsimp only
  apply JointGeometry.BO.BundleGeometry.universalVector_eq_of_same_plane
  · rw [(e _).property, he₀]
    exact hs N p.val.val.1
  · rw [he₁, ← stabilizeFiniteTotal_coordinates]
    congr 1
    apply congrArg (ofStage (includeTotal (n + 1)) (1 + N))
    apply Subtype.ext
    simp only [stabilizeDisk, reindexDisk, blockDisk, roundBlock, stabilizeFiniteTotal,
      reindexTotal, changeTotalRank, blockTotal, scaleTotal, lineDisk]
    rw [show squaredLength (fun _ : Fin 1 => t.val) = t.val ^ 2 by simp [squaredLength]]
    rfl

/-- On each finite suspension, the structure map factors through the ordered
product-disk quotient. The comparison holds also on the collapsed point. -/
private theorem finite_factorization {maps : StructureMaps}
    (h : UsesLineStabilization maps) (n N : ℕ) :
    ∃ e : suspension (finiteThomStage n N) ≃ₜ ThomSuspension n N,
      (∀ (t : I) (p : Disk n (Fin N)), e (suspMk _ t (diskClass onSphere p)) =
        diskClass _ (lineParameter t, p)) ∧
      ∀ z : suspension (finiteThomStage n N),
        maps n (suspMap
          (⟨⟨finiteToUniversalThom n N, (continuousThomInclusion n N).2⟩,
              rfl⟩ : BasedMap (finiteThomStage n N) (thomStage n)) z) =
          finiteToUniversalThom (n + 1) (1 + N) (stabilizeThom n N (e z)) := by
  obtain ⟨e, he₀, he⟩ := JointGeometry.MO.finiteSuspensionModel n N
  refine ⟨e, he, ?_⟩
  intro z
  induction z using Quot.inductionOn with
  | _ z =>
    obtain ⟨t, z⟩ := z
    induction z using Quot.inductionOn with
    | _ z =>
      cases z with
      | inl z =>
        cases z
        change maps n (suspMk _ t (thomStage n).point) =
          finiteToUniversalThom (n + 1) (1 + N)
            (stabilizeThom n N (e (suspMk _ t (finiteThomStage n N).point)))
        rw [suspMk_eq_point (Or.inr (Or.inr rfl)), (maps n).point_eq,
          suspMk_eq_point (Or.inr (Or.inr rfl)), he₀]
        rfl
      | inr p =>
        change maps n (suspMk _ t (finiteToUniversalThom n N (diskClass onSphere p))) =
          finiteToUniversalThom (n + 1) (1 + N)
            (stabilizeThom n N (e (suspMk _ t (diskClass onSphere p))))
        rw [he t p]
        exact h n N t p

/-- Move desuspension to the other side of the transition identity. -/
private theorem transition_eq_iff (maps : StructureMaps) (D : JointGeometry.EM.Specs.Family.{0})
    {n : ℕ} (X : BasedCW.{0}) (hx : X.toBasedSpace = thomStage n)
    (d : ℕ) (a : stageCohomology (n + 1) d) (b : stageCohomology n d) :
    Specs.transition maps D X hx d a = b ↔
      cast (congrArg (fun T : BasedSpace.{0} =>
        ↥(reducedHC F₂ (suspension T).space ((n : ℤ) + d + 1))) hx.symm)
        (pullback F₂ ((n : ℤ) + d + 1) (maps n)
          (cast (congrArg (fun k : ℤ =>
            ↥(reducedHC F₂ (thomStage (n + 1)).space k))
            (by omega : ((n + 1 : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) + d + 1)) a)) =
      (D.suspensionIso X ((n : ℤ) + d)).hom
        (cast (congrArg (fun T : BasedSpace.{0} =>
          ↥(reducedHC F₂ T.space ((n : ℤ) + d))) hx.symm) b) := by
  let e := D.suspensionIso X ((n : ℤ) + d)
  let transported := cast (congrArg (fun T : BasedSpace.{0} =>
          ↥(reducedHC F₂ (suspension T).space ((n : ℤ) + d + 1))) hx.symm)
        (pullback F₂ ((n : ℤ) + d + 1) (maps n)
          (cast (congrArg (fun k : ℤ =>
            ↥(reducedHC F₂ (thomStage (n + 1)).space k))
            (by omega : ((n + 1 : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) + d + 1)) a))
  let hb := congrArg (fun T : BasedSpace.{0} =>
    ↥(reducedHC F₂ T.space ((n : ℤ) + d))) hx
  change cast hb (e.inv transported) = b ↔ transported = e.hom (cast _ b)
  constructor
  · intro h
    have h' := congrArg (fun x => e.hom (cast hb.symm x)) h
    simpa only [cast_cast, eq_self, cast_eq, ModuleCat.hom_inv_apply] using h'
  · intro h
    rw [h, ModuleCat.inv_hom_apply]
    simp

open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Cohomology.Spec (Absolute Relative)
open JointGeometry.ThomIso.Specs (Normalized multiply)
open JointGeometry.EulerBundle.Specs (IsStabilizationTopology IsLineGenerator realPair suspendClass)

/-- A normalized product-bundle cup class is the line suspension of the old
cup class. Uniqueness makes this independent of the construction of either
normalized representative. -/
private theorem normalizedProductCup {X : Type} [TopologicalSpace X] {n : ℕ}
    {ι κ : Type} {V : X → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (n + 1)) fun p => V p × ULift ℝ)]
    (A : RealBundleAtlas n ι V) (B : RealBundleAtlas (n + 1) κ fun p => V p × ULift ℝ)
    (h : IsStabilizationTopology A B)
    (u : Relative F₂ (bundlePair A) n) (hu : Normalized A u)
    (v : Relative F₂ (bundlePair B) (n + 1 : ℕ)) (hv : Normalized B v)
    (line : Relative F₂ realPair 1) (hl : IsLineGenerator line)
    (d : ℕ) (a : Absolute F₂ (TopCat.of X) d) :
    suspendClass A B h (d + n) (multiply A d u a) line =
      cast (congrArg (fun k : ℤ => ↥(Relative F₂ (bundlePair B) k))
        (by omega : ((d + (n + 1) : ℕ) : ℤ) = ((d + n + 1 : ℕ) : ℤ))) (multiply B d v a) := by
  obtain ⟨w, _, hw⟩ := ThomIso.thomClass_existsUnique B
  have hs := EulerBundle.thomStabilization A B h u line hu hl
  have he : suspendClass A B h n u line = v := (hw _ hs).trans (hw _ hv).symm
  have hc := EulerBundle.thomCupStabilization A B h u line hu hl d a
  simpa only [he, Nat.add_assoc, eq_mpr_eq_cast] using hc

open Geo0702.ThomData.Spec (simplexClass)
open P202Specs.ThomClass (modelPair)
open Geo0702.Cohomology.Spec (relativeEval relativePullback)
open JointGeometry.EulerBundle.Specs (unitIntervalGeneratorMap)
open private modelEvaluation_bijective
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
open private modelBasisSimplex relativeEvaluation_pullback from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

/-- A generator for the punctured line with the evaluation convention used
by the product Thom theorem. -/
private theorem exists_lineGenerator :
    ∃ l : Relative F₂ realPair.{0} 1, IsLineGenerator l := by
  let P := modelPair.{0} 1
  let Q := realPair.{0}
  let f : Q ⟶ P :=
    ⟨TopCat.ofHom ⟨fun z => ULift.up (fun _ => z.down),
      continuous_uliftUp.comp (continuous_pi fun _ => continuous_uliftDown)⟩,
      fun z hz h => by
        apply hz
        apply ULift.ext
        change z.down = 0
        exact congrFun h 0⟩
  let b := Pi.basisFun ℝ (Fin 1)
  have hf : unitIntervalGeneratorMap ≫ f = modelBasisSimplex b := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    intro z
    apply ULift.ext
    funext i
    fin_cases i
    rfl
  obtain ⟨c, hc⟩ := (modelEvaluation_bijective.{0} b).surjective 1
  let F := P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (1 : ℤ)
  let e : F.obj (Geo0702.ThomData.Spec.liftedSimplex 1) := simplexClass F₂ 1
  refine ⟨relativePullback F₂ f 1 c, ?_⟩
  change relativeEval F₂ Q (1 : ℤ) (relativePullback F₂ f (1 : ℤ) c)
    (F.map unitIntervalGeneratorMap e) = 1
  have heval := relativeEvaluation_pullback F₂ f 1 c (F.map unitIntervalGeneratorMap e)
  have hcomp := congrArg (fun g => g e) (F.map_comp unitIntervalGeneratorMap f)
  change F.map (unitIntervalGeneratorMap ≫ f) e =
    F.map f (F.map unitIntervalGeneratorMap e) at hcomp
  rw [hf] at hcomp
  exact heval.trans ((congrArg (relativeEval F₂ P (1 : ℤ) c) hcomp.symm).trans hc)

open Bundle Topology
open JointGeometry.BO.Specs (UniversalModel)
open EulerCoordinates.Specs (StageData Stages diskIntoTotal rankZeroFiber)
open JointGeometry.BO.BundleGeometry (universalVector_eq_of_same_plane)
open private identityPullback from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_Stabilization
open private modelVectorInjective totalSpace_eq_of_cast from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_BundleGeometry
open private subsingleton_zeroBO productAtlas productTotalTopology quotientPairMap quotientPairInv
  quotientPairMap_inv relativeToReduced_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates
open private zero_projector_eq_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private def modelTotalHomeo {m : ℕ} (B : UniversalModel m) :
    TotalSpace (Euclidean (m + 1)) B.Fiber ≃ₜ UniversalTotal (m + 1) :=
  B.total.trans (identityPullback (m + 1))

private theorem modelTotalHomeo_over {m : ℕ} (B : UniversalModel m)
    (x : TotalSpace (Euclidean (m + 1)) B.Fiber) :
    universalProjection (m + 1) (modelTotalHomeo B x) = x.proj :=
  (B.total x).property.trans (B.over x)

private theorem rankZeroVector (x : UniversalTotal 0) : universalVector 0 x = 0 := by
  induction x using Quot.inductionOn with
  | _ x =>
    obtain ⟨N, p⟩ := x
    have hp := p.property
    rw [zero_projector_eq_zero p.val.1, Matrix.zero_mulVec] at hp
    funext j
    change (if h : j < N then p.val.2 ⟨j, h⟩ else 0) = 0
    simp [← hp]

local instance : Subsingleton (UniversalTotal 0) := by
  let := subsingleton_zeroBO
  exact ⟨fun x y => universalVector_eq_of_same_plane (Subsingleton.elim _ _)
    ((rankZeroVector x).trans (rankZeroVector y).symm)⟩

private def zeroModelTotalHomeo :
    TotalSpace (Euclidean 0) rankZeroFiber ≃ₜ UniversalTotal 0 := by
  let p := ofStage (coordinateInclusion 0) 0 (zeroPlane (Fin 0))
  let x : TotalSpace (Euclidean 0) rankZeroFiber := ⟨p, 0⟩
  let y := ofStage (includeTotal 0) 0 (zeroVector (zeroPlane (Fin 0)))
  let := subsingleton_zeroBO
  exact
    { toFun := fun _ => y
      invFun := fun _ => x
      left_inv := by
        rintro ⟨q, v⟩
        have h : q = p := Subsingleton.elim _ _
        subst q
        exact congrArg (fun a => (⟨p, a⟩ : TotalSpace (Euclidean 0) rankZeroFiber))
          (Subsingleton.elim _ _)
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

open JointGeometry.ThomIso.Specs (diskPair diskInclusion collapse mem_punctured punctured_open)
open JointGeometry.EulerBundle.Specs (stabilizationPairMap)
open Geo0702.Cohomology.Spec (productSubspaces relativeExterior)
open P202Specs.RelativeSingularChains (PairMap)

section Atlas

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [TopologicalSpace (TotalSpace (Euclidean n) V)]

/-- Ambient coordinates of the atlas, compatible with its specified disk map. -/
private structure AtlasCoordinates (A : StageData n ι V) where
  total : TotalSpace (Euclidean n) V ≃ₜ UniversalTotal n
  projects : ∀ x, universalProjection n (total x) = x.proj
  linear : ∀ p, IsLinearMap ℝ
    (fun v : V p => universalVector n (total ⟨p, v⟩))
  disk_total : ∀ x, diskIntoTotal n (A.disk x) = total x.val

private def zeroCoordinates {B : ∀ m, UniversalModel m} (S : Stages B) :
    AtlasCoordinates S.zero where
  total := zeroModelTotalHomeo
  projects _ := by
    let := subsingleton_zeroBO
    exact Subsingleton.elim _ _
  linear p := by
    constructor
    · intro a b
      simp only [rankZeroVector, add_zero]
    · intro a b
      simp only [rankZeroVector, smul_zero]
  disk_total _ := Subsingleton.elim _ _

private def succCoordinates {B : ∀ m, UniversalModel m} (S : Stages B) (m : ℕ) :
    AtlasCoordinates (S.succ m) where
  total := modelTotalHomeo (B m)
  projects := modelTotalHomeo_over (B m)
  linear := (B m).linear
  disk_total := S.succ_disk_total m

private def lineCoordinates : ULift ℝ ≃ₜ Euclidean 1 :=
  Homeomorph.ulift.trans (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm

private abbrev LiftedLineTotal (X : Type) :=
  TotalSpace (Euclidean 1) (Bundle.Trivial X (ULift ℝ))

local instance {X : Type} [TopologicalSpace X] : TopologicalSpace (LiftedLineTotal X) :=
  TopologicalSpace.induced
    (fun p : LiftedLineTotal X => (⟨p.proj, p.snd⟩ :
      TotalSpace (ULift ℝ) (Bundle.Trivial X (ULift ℝ)))) inferInstance

private def lineRetag (X : Type) [TopologicalSpace X] :
    LiftedLineTotal X ≃ₜ TotalSpace (ULift ℝ) (Bundle.Trivial X (ULift ℝ)) where
  toFun p := ⟨p.proj, p.snd⟩
  invFun p := ⟨p.proj, p.snd⟩
  left_inv := by rintro ⟨p, a⟩; rfl
  right_inv := by rintro ⟨p, a⟩; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    exact continuous_id.congr (fun x => (TotalSpace.eta x).symm))

private def trivialLineAtlas (X : Type) [TopologicalSpace X] :
    RealBundleAtlas 1 Unit (Bundle.Trivial X (ULift ℝ)) where
  trivialization _ :=
    ((Bundle.Trivial.trivialization X (ULift ℝ)).compHomeomorph (lineRetag X)).transFiberHomeomorph
      lineCoordinates
  covers _ := ⟨(), trivial⟩
  linear _ := ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  zero_continuous := (lineRetag X).continuous_symm.comp
    ((Bundle.Trivial.homeomorphProd X (ULift ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

private abbrev LineSum (V : BO n → Type) :=
  TotalSpace (Euclidean (n + 1)) (fun p => V p × ULift ℝ)

local instance lineSumSpace : TopologicalSpace (LineSum V) :=
  productTotalTopology n 1 V (Bundle.Trivial (BO n) (ULift ℝ))

private def lineSumAtlas (A : RealBundleAtlas n ι V) :
    RealBundleAtlas (n + 1) (ι × Unit) (fun p => V p × ULift ℝ) :=
  productAtlas A (trivialLineAtlas (BO n))

private def lineSumHomeo (A : RealBundleAtlas n ι V) :
    LineSum V ≃ₜ ((bundlePair A).space × ULift ℝ) := by
  let e := (lineRetag (BO n)).trans (Bundle.Trivial.homeomorphProd (BO n) (ULift ℝ))
  have ht : IsInducing (fun x : LineSum V =>
      ((⟨x.proj, x.snd.1⟩ : TotalSpace (Euclidean n) V),
        (⟨x.proj, x.snd.2⟩ : LiftedLineTotal (BO n)))) := ⟨rfl⟩
  refine
    { toFun := fun x => (⟨x.proj, x.snd.1⟩, x.snd.2)
      invFun := fun x => ⟨x.1.proj, (x.1.snd, x.2)⟩
      left_inv := by rintro ⟨p, a⟩; rfl
      right_inv := by rintro ⟨⟨p, a⟩, t⟩; rfl
      continuous_toFun := ht.continuous.fst.prodMk (e.continuous.comp ht.continuous.snd).snd
      continuous_invFun := ht.continuous_iff.mpr ?_ }
  exact continuous_fst.prodMk
    (e.continuous_symm.comp (((Geo0702.Thom.Spec.project_continuous A).comp
      continuous_fst).prodMk continuous_snd))

private theorem lineSumTopology (A : RealBundleAtlas n ι V) :
    IsStabilizationTopology A (lineSumAtlas A) := by
  exact (lineSumHomeo A).isInducing

/-- Read the next-stage fiber from the universal pullback homeomorphism.
Its first coordinate is the adjoined line and its tail is the old vector. -/
private theorem exists_stabilizedBundleMap (A : StageData n ι V) (C : AtlasCoordinates A)
    {s : C(BO n, BO (n + 1))}
    (e : (ℝ × UniversalTotal n) ≃ₜ UniversalPullback s)
    (he₀ : ∀ p, (e p).val.1 = universalProjection n p.2)
    (he₁ : ∀ p, universalVector (n + 1) (e p).val.2 =
      prependCoordinate p.1 (universalVector n p.2))
    {κ : Type} (B : UniversalModel n)
    (A' : RealBundleAtlas (n + 1) κ B.Fiber) :
    ∃ g : Geo0702.Thom.Spec.BundleMap (lineSumAtlas A.atlas) A' (TopCat.ofHom s),
      ∀ p : LineSum V, modelTotalHomeo B (g.pairMap.map p) =
        (e (p.snd.2.down, C.total ⟨p.proj, p.snd.1⟩)).val.2 := by
  let E := (lineSumHomeo A.atlas).trans
    (((C.total.prodCongr Homeomorph.ulift).trans (Homeomorph.prodComm _ _)).trans e)
  have hE (p : LineSum V) : (E p).val.1 = p.proj :=
    (he₀ (p.snd.2.down, C.total ⟨p.proj, p.snd.1⟩)).trans (C.projects ⟨p.proj, p.snd.1⟩)
  let F (p : LineSum V) := (modelTotalHomeo B).symm (E p).val.2
  have hF (p : LineSum V) : (F p).proj = s p.proj := by
    rw [← modelTotalHomeo_over B (F p)]
    exact (congrArg (universalProjection (n+1)) ((modelTotalHomeo B).apply_symm_apply _)).trans
      ((E p).property.trans (congrArg s (hE p)))
  let v (x : BO n) (a : V x × ULift ℝ) : B.Fiber (s x) :=
    hF ⟨x, a⟩ ▸ (F ⟨x, a⟩).snd
  have hv (x : BO n) (a : V x × ULift ℝ) :
      (⟨s x, v x a⟩ : TotalSpace (Euclidean (n + 1)) B.Fiber) = F ⟨x, a⟩ :=
    totalSpace_eq_of_cast _ (hF ⟨x, a⟩)
  have hw (x : BO n) (a : V x × ULift ℝ) :
      B.vector (s x) (v x a) =
        prependCoordinate a.2.down (universalVector n (C.total ⟨x, a.1⟩)) := by
    change universalVector (n + 1) (modelTotalHomeo B ⟨s x, v x a⟩) = _
    rw [hv, show modelTotalHomeo B (F ⟨x, a⟩) = (E ⟨x, a⟩).val.2 from
      (modelTotalHomeo B).apply_symm_apply _]
    exact he₁ (a.2.down, C.total ⟨x, a.1⟩)
  have hlinear (x : BO n) : IsLinearMap ℝ (v x) := by
    have hb : IsLinearMap ℝ (B.vector (s x)) := B.linear (s x)
    let hc := C.linear x
    constructor
    · intro a b
      apply modelVectorInjective B (s x)
      rw [hb.map_add, hw, hw, hw]
      funext j
      cases j with
      | zero => rfl
      | succ j => exact congrFun (hc.map_add a.1 b.1) j
    · intro r a
      apply modelVectorInjective B (s x)
      rw [hb.map_smul, hw, hw]
      funext j
      cases j with
      | zero => rfl
      | succ j => exact congrFun (hc.map_smul r a.1) j
  have hbij (x : BO n) : Function.Bijective (v x) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      have hf : F ⟨x, a⟩ = F ⟨x, b⟩ := by rw [← hv, ← hv, h]
      have he : E ⟨x, a⟩ = E ⟨x, b⟩ := by
        apply Subtype.ext
        exact Prod.ext ((hE ⟨x, a⟩).trans (hE ⟨x, b⟩).symm)
          ((modelTotalHomeo B).symm.injective hf)
      exact TotalSpace.mk_injective x (E.injective he)
    · intro b
      let z : TotalSpace (Euclidean (n + 1)) B.Fiber := ⟨s x, b⟩
      let q : UniversalPullback s := ⟨(x, modelTotalHomeo B z), modelTotalHomeo_over B z⟩
      let p := E.symm q
      have hp : p.proj = x := (hE p).symm.trans
        (congrArg (fun r : UniversalPullback s => r.val.1) (E.apply_symm_apply q))
      let a : V x × ULift ℝ := hp ▸ p.snd
      have ha : (⟨x, a⟩ : LineSum V) = p := totalSpace_eq_of_cast _ hp
      refine ⟨a, TotalSpace.mk_injective (F := Euclidean (n+1)) (s x) ?_⟩
      rw [hv, ha]
      exact (congrArg (fun r : UniversalPullback s => (modelTotalHomeo B).symm r.val.2)
        (E.apply_symm_apply q)).trans ((modelTotalHomeo B).symm_apply_apply z)
  refine ⟨⟨fun x => LinearEquiv.ofBijective ((hlinear x).mk' _) (hbij x), ?_⟩, ?_⟩
  · exact ((modelTotalHomeo B).continuous_symm.comp
      (continuous_snd.comp (continuous_subtype_val.comp E.continuous))).congr (fun p => by
        change F p = ⟨s p.proj, v p.proj p.snd⟩
        rw [hv, TotalSpace.eta])
  · rintro ⟨x, a⟩
    change modelTotalHomeo B ⟨s x, v x a⟩ =
      (e (a.2.down, C.total ⟨x, a.1⟩)).val.2
    rw [hv]
    exact (modelTotalHomeo B).apply_symm_apply _


open P202Specs.PrismHomotopy (PairHomotopy)
open private scale continuous_scale scale_one interpolate continuous_interpolate
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

private theorem scale_total (A : StageData n ι V) (C : AtlasCoordinates A)
    (x : (bundlePair A.atlas).space) {N : ℕ} (p : Tautological n (Fin N))
    (hp : C.total x = ofStage (includeTotal n) N p) (r : ℝ) :
    C.total (scale A.atlas r x) = ofStage (includeTotal n) N (scaleTotal r p) := by
  apply universalVector_eq_of_same_plane
  · calc
      universalProjection n (C.total (scale A.atlas r x)) = x.proj := C.projects _
      _ = universalProjection n (ofStage (includeTotal n) N p) :=
        (C.projects x).symm.trans (congrArg (universalProjection n) hp)
      _ = _ := rfl
  · have hv : universalVector n (C.total (scale A.atlas r x)) =
        r • universalVector n (C.total x) := (C.linear x.proj).map_smul r x.snd
    rw [hv, hp]
    funext j
    change r * (if h : j < N then p.val.2 ⟨j, h⟩ else 0) =
      if h : j < N then r * p.val.2 ⟨j, h⟩ else 0
    split <;> simp_all

private abbrev DiskPrism (A : StageData n ι V) :=
  ConePrism.Specs.prismPair (diskPair A.atlas A.norm)

private def reflectedLine (t : I) : ℝ := (lineParameter (unitInterval.symm t)).val

private def lineRounding (r : ℝ) : ℝ := Real.sqrt (1 - r ^ 2 / 2)

private theorem continuous_reflectedLine : Continuous reflectedLine :=
  ((continuous_const.mul (continuous_subtype_val.comp unitInterval.symmHomeomorph.continuous)).sub
    continuous_const)

private theorem continuous_lineRounding : Continuous lineRounding := by
  unfold lineRounding
  fun_prop

private theorem lineRounding_pos {a : ℝ} (ha : a ^ 2 ≤ 1) : 0 < lineRounding a :=
  Real.sqrt_pos.2 (by linarith)

private def prismDeformation (A : StageData n ι V) (u : I) (z : (DiskPrism A).space) :
    (bundlePair A.atlas).space × ULift.{0} ℝ :=
  (scale A.atlas (interpolate u (lineRounding (reflectedLine z.1))) z.2.val,
    ULift.up (interpolate u (lineRounding (A.norm.length z.2.val)) * reflectedLine z.1))

private theorem continuous_prismDeformation (A : StageData n ι V) :
    Continuous (fun p : I × (DiskPrism A).space => prismDeformation A p.1 p.2) := by
  have ht : Continuous (fun p : I × (DiskPrism A).space => reflectedLine p.2.1) :=
    continuous_reflectedLine.comp (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun p : I × (DiskPrism A).space => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have h₁ := continuous_interpolate.comp
    (continuous_fst.prodMk (continuous_lineRounding.comp ht))
  have h₂ := continuous_interpolate.comp
    (continuous_fst.prodMk (continuous_lineRounding.comp (A.norm.continuous_length.comp hx)))
  exact ((continuous_scale A.atlas).comp (h₁.prodMk hx)).prodMk
    (continuous_uliftUp.comp (h₂.mul ht))

private theorem interpolate_pos (u : I) {r : ℝ} (hr : 0 < r) : 0 < interpolate u r := by
  unfold interpolate
  have hu := u.property
  by_cases h : (u : ℝ) = 0
  · simpa [h] using hr
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hr.le)
      (lt_of_le_of_ne hu.1 (Ne.symm h))

private theorem prismDeformation_boundary (A : StageData n ι V) (u : I)
    {z : (DiskPrism A).space} (hz : z ∈ (DiskPrism A).subspace) :
    prismDeformation A u z ∈ (productSubspaces (bundlePair A.atlas) realPair).unionPair.subspace := by
  have hx : A.norm.length z.2.val ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (A.norm.nonnegative _) z.2.property 2
  have h₁ := interpolate_pos u (lineRounding_pos (lineParameter (unitInterval.symm z.1)).property)
  have h₂ := interpolate_pos u (lineRounding_pos hx)
  have hline (h : reflectedLine z.1 ≠ 0) :
      (ULift.up (interpolate u (lineRounding (A.norm.length z.2.val)) * reflectedLine z.1)
        : ULift ℝ) ≠ 0 :=
    fun hzero => mul_ne_zero h₂.ne' h (congrArg ULift.down hzero)
  change _ ∨ (ULift.up (_ * reflectedLine z.1) : ULift ℝ) ≠ 0
  rcases hz with h | h | h
  · right
    apply hline
    norm_num [reflectedLine, lineParameter, h, unitInterval.symm_zero]
  · right
    apply hline
    simp [reflectedLine, lineParameter, h, unitInterval.symm_one]
  · left
    apply (mem_punctured A.atlas _).2
    change interpolate u (lineRounding (reflectedLine z.1)) • z.2.val.snd ≠ 0
    apply smul_ne_zero h₁.ne'
    exact (mem_punctured A.atlas z.2.val).1 ((diskInclusion A.atlas A.norm).mapsTo h)

private def roundedPrism (A : StageData n ι V) : DiskPrism A ⟶ bundlePair (lineSumAtlas A.atlas) :=
  ⟨TopCat.ofHom ⟨fun z => (lineSumHomeo A.atlas).symm (prismDeformation A 0 z),
    (lineSumHomeo A.atlas).continuous_symm.comp
      ((continuous_prismDeformation A).comp (continuous_const.prodMk continuous_id))⟩,
    fun z hz => (mem_punctured _ _).2 (by
      have h := prismDeformation_boundary A 0 hz
      change ((prismDeformation A 0 z).1.snd, (prismDeformation A 0 z).2) ≠ (0, 0)
      rcases h with h | h
      · exact fun hzero => (mem_punctured A.atlas _).1 h (congrArg Prod.fst hzero)
      · exact fun hzero => h (congrArg Prod.snd hzero))⟩

/-- Both rounding factors interpolate through positive scalars. On every
face at least one vector stays nonzero throughout this homotopy of pairs. -/
private def roundingHomotopy (A : StageData n ι V) :
    PairHomotopy (roundedPrism A ≫ stabilizationPairMap A.atlas (lineSumAtlas A.atlas)
      (lineSumTopology A.atlas))
      (PrismProduct.Specs.reflectedPrismMap (diskInclusion A.atlas A.norm)) where
  homotopy :=
    { toFun := fun p => prismDeformation A p.1 p.2
      continuous_toFun := continuous_prismDeformation A
      map_zero_left z := by
        change prismDeformation A 0 z =
          (lineSumHomeo A.atlas) ((lineSumHomeo A.atlas).symm (prismDeformation A 0 z))
        exact ((lineSumHomeo A.atlas).apply_symm_apply _).symm
      map_one_left z := by
        change prismDeformation A 1 z = (z.2.val, ULift.up (reflectedLine z.1))
        simp [prismDeformation, interpolate, scale_one] }
  preserves u z := prismDeformation_boundary A u z.property

private theorem stabilizeDisk_length (N : ℕ) (t : LineDisk) (p : Disk n (Fin N)) :
    squaredLength (stabilizeDisk n N t p).val.val.2 =
      1 - (1 - t.val ^ 2) * (1 - squaredLength p.val.val.2) := by
  change squaredLength ((roundBlock (lineDisk t) p).val.2 ∘ finSumFinEquiv.symm) = _
  rw [squaredLength_reindex, roundBlock_length]
  simp [squaredLength, lineDisk]

/-- The reflected prism maps into the next disk pair by the finite rounding
formula, and its collapse is the given structure map on the universal quotient. -/
private theorem roundedPrism_disk {maps : StructureMaps} (hmaps : UsesLineStabilization maps)
    (A : StageData n ι V) (C : AtlasCoordinates A)
    {s : C(BO n, BO (n + 1))} (hs : IsStabilization s)
    (e : (ℝ × UniversalTotal n) ≃ₜ UniversalPullback s)
    (he₀ : ∀ p, (e p).val.1 = universalProjection n p.2)
    (he₁ : ∀ p, universalVector (n + 1) (e p).val.2 =
      prependCoordinate p.1 (universalVector n p.2))
    {B : ∀ m, UniversalModel m} (S : Stages B)
    (g : Geo0702.Thom.Spec.BundleMap (lineSumAtlas A.atlas) (S.succ n).atlas (TopCat.ofHom s))
    (hg : ∀ p : LineSum V, modelTotalHomeo (B n) (g.pairMap.map p) =
      (e (p.snd.2.down, C.total ⟨p.proj, p.snd.1⟩)).val.2) :
    let A' := S.succ n
    let f := collapse A.atlas A.norm ≫ quotientPairMap A
    ∃ r : DiskPrism A ⟶ diskPair A'.atlas A'.norm,
      r ≫ diskInclusion A'.atlas A'.norm = roundedPrism A ≫ g.pairMap ∧
      r ≫ collapse A'.atlas A'.norm ≫ quotientPairMap A' =
        ConePrism.Specs.prismPairMap f (maps n) := by
  dsimp only
  let A' := S.succ n
  let f := collapse A.atlas A.norm ≫ quotientPairMap A
  let w := roundedPrism A ≫ g.pairMap
  have hpoint (z : (DiskPrism A).space) :
      ∃ y : JointGeometry.ThomIso.Specs.Disk A'.atlas A'.norm,
        y.val = w.map z ∧
        (quotientPairMap A').map ((collapse A'.atlas A'.norm).map y) =
          (ConePrism.Specs.prismPairMap f (maps n)).map z ∧
        (z ∈ (DiskPrism A).subspace → y ∈ (diskPair A'.atlas A'.norm).subspace) := by
    obtain ⟨⟨N, p⟩, hp⟩ := Quot.mk_surjective (A.disk z.2)
    have hpd : A.disk z.2 = ofStage (includeDisk n) N p := hp.symm
    have hlen : A.norm.length z.2.val ^ 2 = squaredLength p.val.val.2 :=
      (A.disk_length z.2).symm.trans (congrArg (universalSquaredLength n) hpd)
    let t := unitInterval.symm z.1
    let p' := stabilizeDisk n N (lineParameter t) p
    let y := A'.disk.symm (ofStage (includeDisk (n+1)) (1+N) p')
    have hy : A'.disk y = ofStage (includeDisk (n+1)) (1+N) p' := A'.disk.apply_symm_apply _
    have hv : y.val = w.map z := by
      apply (modelTotalHomeo (B n)).injective
      have hyy : modelTotalHomeo (B n) y.val = ofStage (includeTotal (n+1)) (1+N) p'.val :=
        ((succCoordinates S n).disk_total y).symm.trans (congrArg (diskIntoTotal (n+1)) hy)
      rw [hyy]
      change ofStage (includeTotal (n+1)) (1+N) p'.val =
        modelTotalHomeo (B n) (g.pairMap.map ((roundedPrism A).map z))
      rw [hg]
      change _ = (e (interpolate 0 (lineRounding (A.norm.length z.2.val)) * reflectedLine z.1,
        C.total (scale A.atlas (interpolate 0 (lineRounding (reflectedLine z.1))) z.2.val))).val.2
      rw [show ∀ a : ℝ, interpolate 0 a = a by simp [interpolate],
        show ∀ a : ℝ, interpolate 0 a = a by simp [interpolate]]
      unfold lineRounding
      rw [hlen, scale_total A C _ p.val
        ((C.disk_total z.2).symm.trans (congrArg (diskIntoTotal n) hpd))]
      exact (roundedDisk_pullback hs e he₀ he₁ N (lineParameter t) p).symm
    refine ⟨y, hv, ?_, ?_⟩
    · change A'.quotient (Quot.mk _ (Sum.inr y)) =
        maps n (suspMk _ t (A.quotient (Quot.mk _ (Sum.inr z.2))))
      obtain ⟨ef, hef, hfactor⟩ := finite_factorization hmaps n N
      have he := hfactor (suspMk _ t (diskClass onSphere p))
      rw [hef t p] at he
      have hsrc : A.quotient (Quot.mk _ (Sum.inr z.2)) =
          finiteToUniversalThom n N (diskClass onSphere p) :=
        (A.quotient_disk z.2).trans (congrArg (diskClass (universalOnSphere n)) hpd)
      rw [A'.quotient_disk, hy]
      exact (by
        change diskClass (universalOnSphere (n+1)) (ofStage (includeDisk (n+1)) (1+N) p') =
          (maps n).hom (suspMk _ t (A.quotient (Quot.mk _ (Sum.inr z.2))))
        rw [hsrc]
        exact he.symm)
    · intro hz
      change A'.norm.length y.val = 1
      have hl : A'.norm.length y.val ^ 2 = squaredLength p'.val.val.2 :=
        (A'.disk_length y).symm.trans (congrArg (universalSquaredLength (n+1)) hy)
      change _ = squaredLength (stabilizeDisk n N (lineParameter t) p).val.val.2 at hl
      rw [stabilizeDisk_length] at hl
      have hl' : (lineParameter t).val ^ 2 = 1 ∨ squaredLength p.val.val.2 = 1 := by
        rcases hz with h | h | h
        · left
          norm_num [t, h, lineParameter, unitInterval.symm_zero]
        · left
          norm_num [t, h, lineParameter, unitInterval.symm_one]
        · right
          change A.norm.length z.2.val = 1 at h
          rw [← hlen, h, one_pow]
      have hm : A'.norm.length y.val ^ 2 = (1 : ℝ) ^ 2 := by
        rcases hl' with h | h <;> simpa [h] using hl
      simpa [abs_of_nonneg (A'.norm.nonnegative y.val)] using
        (sq_eq_sq_iff_abs_eq_abs _ _).mp hm
  have hnorm (z : (DiskPrism A).space) : A'.norm.length (w.map z) ≤ 1 := by
    obtain ⟨y, hy, _, _⟩ := hpoint z
    rw [← hy]
    exact y.property
  let r : DiskPrism A ⟶ diskPair A'.atlas A'.norm :=
    ⟨TopCat.ofHom ⟨fun z => ⟨w.map z, hnorm z⟩, w.map.hom.continuous.subtype_mk _⟩, by
      intro z hz
      obtain ⟨y, hy, _, hb⟩ := hpoint z
      change (⟨w.map z, hnorm z⟩ : JointGeometry.ThomIso.Specs.Disk A'.atlas A'.norm) ∈
        (diskPair A'.atlas A'.norm).subspace
      rw [← (Subtype.ext hy : y = ⟨w.map z, hnorm z⟩)]
      exact hb hz⟩
  refine ⟨r, ?_, ?_⟩
  · apply PairMap.ext
    rfl
  apply PairMap.ext
  apply TopCat.ext
  intro z
  obtain ⟨y, hy, hc, _⟩ := hpoint z
  have hr : r.map z = y := Subtype.ext hy.symm
  change (quotientPairMap A').map ((collapse A'.atlas A'.norm).map (r.map z)) = _
  rw [hr]
  exact hc


end Atlas

attribute [local instance] lineSumSpace

open Opposite
open JointGeometry.Homology.Specs
  (Pair relativeHomologyFunctor relativeCohomologyFunctor reducedCohomologyFunctor)
open JointGeometry.ThomIso.Specs (thomPair thomPairToReduced projection)
open JointGeometry.ThomIso (absoluteLift absoluteLift_bijective projectedCup)
open JointGeometry.MOClasses.Specs (base pointPairToReduced)
open Geo0702.Cohomology.Spec (forgetRelative)
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.CupProduct (H hPullback)
open private forget_natural_apply emptyLift_forget projectedCup_natural adjoin adjoinedPair
  adjoin_homology_isIso quotientPairIso adjoinedGoodPair from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open private rightCupMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation
open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private relativeToReduced from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates
open scoped TensorProduct

private theorem absoluteLift_pullback {X Y : TopCat} (f : X ⟶ Y) (d : ℕ) (x : H F₂ Y d) :
    relativePullback F₂ (⟨f, fun _ h => h⟩ : emptyPair X ⟶ emptyPair Y) d
      (absoluteLift Y d x) = absoluteLift X d (hPullback F₂ f d x) := by
  let e := absoluteLift_bijective X d
  obtain ⟨y, hy⟩ := e.surjective
    (relativePullback F₂ (⟨f, fun _ h => h⟩ : emptyPair X ⟶ emptyPair Y) d
      (absoluteLift Y d x))
  rw [← hy]
  apply congrArg (absoluteLift X d)
  have h := congrArg (forgetRelative F₂ (emptyPair X) (d : ℤ)) hy
  have hX : forgetRelative F₂ (emptyPair X) d (absoluteLift X d y) = y :=
    emptyLift_forget X d y
  have hY : forgetRelative F₂ (emptyPair Y) d (absoluteLift Y d x) = x :=
    emptyLift_forget Y d x
  rw [forget_natural_apply, hX, hY] at h
  exact h

private theorem multiply_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {ι κ : Type} {V : X → Type} {W : Y → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace (Euclidean n) V)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (TotalSpace (Euclidean n) W)]
    (A : RealBundleAtlas n ι V) (A' : RealBundleAtlas n κ W)
    {f : TopCat.of X ⟶ TopCat.of Y} (g : Geo0702.Thom.Spec.BundleMap A A' f)
    (d : ℕ) (u : Relative F₂ (bundlePair A') n) (x : H F₂ (TopCat.of Y) d) :
    relativePullback F₂ g.pairMap (d + n : ℕ) (multiply A' d u x) =
      multiply A d (relativePullback F₂ g.pairMap n u) (hPullback F₂ f d x) := by
  change relativePullback F₂ g.pairMap (d+n : ℕ)
    (projectedCup (bundlePair A') (punctured_open A') (projection A') d n
      (absoluteLift (TopCat.of Y) d x) u) =
    projectedCup (bundlePair A) (punctured_open A) (projection A) d n
      (absoluteLift (TopCat.of X) d (hPullback F₂ f d x)) (relativePullback F₂ g.pairMap n u)
  rw [projectedCup_natural (punctured_open A) (punctured_open A')]
  have hf : g.pairMap.map ≫ projection A' = projection A ≫ f := rfl
  rw [hf]
  let f' : emptyPair (TopCat.of X) ⟶ emptyPair (TopCat.of Y) := ⟨f, fun _ h => h⟩
  have he : rightCupMap (bundlePair A) (projection A ≫ f) =
      rightCupMap (bundlePair A) (projection A) ≫ f' := by
    apply PairMap.ext
    rfl
  unfold projectedCup JointGeometry.ThomIso.FoundationSpecs.projectedCup
  rw [he, ← relativePullback_comp, absoluteLift_pullback]

private theorem map_degree_cast {M N : ℤ → Type} (f : ∀ k, M k → N k)
    {i j : ℤ} (h : i = j) (x : M i) :
    f j (cast (congrArg M h) x) = cast (congrArg N h) (f i x) := by
  subst j
  rfl

section StageComparison

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [TopologicalSpace (TotalSpace (Euclidean n) V)]

private def stageQuotientIso (A : StageData n ι V) :
    thomPair A.atlas A.norm ≅ pointPair (thomStage n) where
  hom := quotientPairMap A
  inv := quotientPairInv A
  hom_inv_id := quotientPairMap_inv A
  inv_hom_id := by
    apply PairMap.ext
    apply TopCat.ext
    exact A.quotient.apply_symm_apply

private def stageCollapse (A : StageData n ι V) :
    diskPair A.atlas A.norm ⟶ pointPair (thomStage n) :=
  collapse A.atlas A.norm ≫ (stageQuotientIso A).hom

private theorem stageCollapse_homology (A : StageData n ι V) (k : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (stageCollapse A)) := by
  let P := adjoinedPair A.atlas A.norm
  let f := adjoin A.atlas A.norm
  let g := P202Specs.GoodPairQuotient.quotientPairMap P
  let e := quotientPairIso A.atlas A.norm
  have hc : stageCollapse A = f ≫ g ≫ e.hom ≫ (stageQuotientIso A).hom := by
    apply PairMap.ext
    rfl
  let : IsIso ((relativeHomologyFunctor F₂ k).map f) := adjoin_homology_isIso A.atlas A.norm k
  let : IsIso ((relativeHomologyFunctor F₂ k).map g) :=
    (P202.Homology.CoefficientExtension.ordinaryRelativeHomologyMap_isIso_iff F₂ F₂ g k).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional P202.Excision.isomorphism
        P202.Excision.naturality F₂ (adjoinedGoodPair A.atlas A.norm) k)
  rw [hc, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Represent the specified reduced coordinate by a point-pair class in
the degree of the relative Thom cup product. -/
private theorem stageRepresentative (A : StageData n ι V) (d : ℕ) (x : H F₂ (base n) d) :
    ∃ a : Relative F₂ (pointPair (thomStage n)) (d+n : ℕ),
      relativePullback F₂ (stageCollapse A) (d+n : ℕ) a =
        relativePullback F₂ (diskInclusion A.atlas A.norm) (d+n : ℕ) (multiply A.atlas d A.U x) ∧
      pointPairToReduced (thomStage n) (d+n : ℕ) a =
        cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ (thomStage n).space k))
          (by omega : (n : ℤ) + d = ((d+n : ℕ) : ℤ))) (A.comparison d x) := by
  obtain ⟨y, hy, hcmp⟩ := A.cupComparison d x
  let i := (n : ℤ) + d
  let j := ((d+n : ℕ) : ℤ)
  have hij : i = j := by dsimp [i, j]; omega
  let q := stageQuotientIso A
  let b := relativePullback F₂ q.inv i y
  have hb : relativePullback F₂ q.hom i b = y := by
    change relativePullback F₂ q.hom i (relativePullback F₂ q.inv i y) = y
    rw [relativePullback_comp, q.hom_inv_id]
    let R := relativeCohomologyFunctor F₂ i
    change R.map (𝟙 _).op y = y
    rw [op_id, R.map_id]
    rfl
  have hr : pointPairToReduced (thomStage n) i b = A.comparison d x := by
    let e : (thomPair A.atlas A.norm).space ≅ (thomStage n).space := TopCat.isoOfHomeo A.quotient
    let F := reducedCohomologyFunctor F₂ i
    apply (ConcreteCategory.bijective_of_isIso (F.map e.hom.op)).injective
    change F.map q.hom.map.op (relativeToReduced _ i b) = _
    rw [← relativeToReduced_natural q.hom, show (relativeCohomologyFunctor F₂ i).map q.hom.op b = y
      from hb]
    exact hcmp.symm
  refine ⟨cast (congrArg (fun k : ℤ => ↥(Relative F₂ (pointPair (thomStage n)) k)) hij) b, ?_, ?_⟩
  · rw [map_degree_cast (fun k => relativePullback F₂ (stageCollapse A) k) hij]
    have he : relativePullback F₂ (stageCollapse A) i b =
        relativePullback F₂ (diskInclusion A.atlas A.norm) i
          (cast (congrArg (fun k : ℤ => ↥(Relative F₂ (bundlePair A.atlas) k)) hij.symm)
            (multiply A.atlas d A.U x)) := by
      change relativePullback F₂ (collapse A.atlas A.norm ≫ q.hom) i b = _
      rw [← relativePullback_comp, hb]
      exact hy
    rw [he, ← map_degree_cast (fun k => relativePullback F₂ (diskInclusion A.atlas A.norm) k) hij]
    simp only [cast_cast, cast_eq, j]
  · rw [map_degree_cast (fun k => pointPairToReduced (thomStage n) k) hij, hr]

end StageComparison

section Assembly

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [TopologicalSpace (TotalSpace (Euclidean n) V)]

open P202Specs.SingularChains (Chains)
open P202Specs.RelativeSingularChains (ordinary)
open P202Specs.ChainLES (cycleClass)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (prismChain)

/-- The tests for the cone comparison follow by pulling back the next cup
class, deforming the rounding, and evaluating the exterior product. -/
private theorem stagePrismTests
    (product : PrismProduct.Specs.evaluateOnReflectedPrism_type)
    {maps : StructureMaps} (hmaps : UsesLineStabilization maps)
    (A : StageData n ι V) (C : AtlasCoordinates A)
    {B : ∀ m, UniversalModel m} (S : Stages B)
    {s : C(BO n, BO (n + 1))} (hs : IsStabilization s)
    (d : ℕ) (x : H F₂ (base (n+1)) d)
    (a : Relative F₂ (pointPair (thomStage n)) (d+n : ℕ))
    (b : Relative F₂ (pointPair (thomStage (n+1))) (d+(n+1) : ℕ))
    (ha : relativePullback F₂ (stageCollapse A) (d+n : ℕ) a =
      relativePullback F₂ (diskInclusion A.atlas A.norm) (d+n : ℕ)
        (multiply A.atlas d A.U (hPullback F₂ (TopCat.ofHom s) d x)))
    (hb : relativePullback F₂ (stageCollapse (S.succ n)) (d+(n+1) : ℕ) b =
      relativePullback F₂ (diskInclusion (S.succ n).atlas (S.succ n).norm) (d+(n+1) : ℕ)
        (multiply (S.succ n).atlas d (S.succ n).U x)) :
    ConePrism.Specs.PrismTests (stageCollapse A) (maps n) (d+n) a b := by
  let k := d+n
  let A' := S.succ n
  let L := lineSumAtlas A.atlas
  let P := diskPair A.atlas A.norm
  let Q := bundlePair A.atlas
  let T := DiskPrism A
  let j := stabilizationPairMap A.atlas L (lineSumTopology A.atlas)
  let i := diskInclusion A.atlas A.norm
  let i' := diskInclusion A'.atlas A'.norm
  let a₀ := multiply A.atlas d A.U (hPullback F₂ (TopCat.ofHom s) d x)
  let a₁ := multiply A'.atlas d A'.U x
  obtain ⟨e, he₀, he₁⟩ := pullbackModel hs
  obtain ⟨g, hg⟩ := exists_stabilizedBundleMap A C e he₀ he₁ (B n) A'.atlas
  obtain ⟨r, hround, hquot⟩ := roundedPrism_disk hmaps A C hs e he₀ he₁ S g hg
  obtain ⟨l, hl⟩ := exists_lineGenerator
  let z := relativeExterior F₂ EulerBundle.Specs.relativeProduct
    (PrismProduct.Specs.productOpen Q (punctured_open A.atlas)) k 1 a₀ l
  let u := relativePullback F₂ g.pairMap (n+1 : ℕ) A'.U
  have hu : Normalized L u := ThomIso.thomClass_pullback L A'.atlas g A'.U A'.normalized
  have hsus : relativePullback F₂ j (k+1 : ℕ) z =
      multiply L d u (hPullback F₂ (TopCat.ofHom s) d x) := by
    have h := normalizedProductCup A.atlas L (lineSumTopology A.atlas) A.U A.normalized u hu
      l hl d (hPullback F₂ (TopCat.ofHom s) d x)
    simpa only [suspendClass, cast_eq] using h
  have hpull : relativePullback F₂ g.pairMap (k+1 : ℕ) a₁ =
      relativePullback F₂ j (k+1 : ℕ) z :=
    (multiply_pullback L A'.atlas g d A'.U x).trans hsus.symm
  have hcomm : r ≫ stageCollapse A' = ConePrism.Specs.prismPairMap (stageCollapse A) (maps n) :=
    hquot
  have hround' : r ≫ i' = roundedPrism A ≫ g.pairMap := hround
  have hT : relativePullback F₂ (ConePrism.Specs.prismPairMap (stageCollapse A) (maps n))
        (k+1 : ℕ) b = relativePullback F₂ (roundedPrism A ≫ j) (k+1 : ℕ) z := by
    have hb' : relativePullback F₂ (stageCollapse A') (k+1 : ℕ) b =
        relativePullback F₂ i' (k+1 : ℕ) a₁ := hb
    rw [← hcomm, ← relativePullback_comp, hb', relativePullback_comp, hround',
      ← relativePullback_comp, hpull, relativePullback_comp]
  have hH := (P202.PrismHomotopy.relativeHomology F₂ F₂ (roundingHomotopy A) (k+1 : ℕ)).1
  intro c hc
  obtain ⟨hp, _⟩ := P202.RelativeFundamentalClass.PrismLiftGeneric.prismChain_connecting
    (R := F₂) P.subspace k c hc
  refine ⟨hp, ?_⟩
  let v := cycleClass (ordinary F₂ F₂ T) (k : ℤ) (by simp)
    (quotientChain F₂ T (k+1) (prismChain F₂ k c)) hp
  let w := cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
    (quotientChain F₂ P k c) hc
  change relativeEval F₂ (pointPair (thomStage (n+1))) (k+1 : ℕ) b
      ((relativeHomologyFunctor F₂ (k+1 : ℕ)).map
        (ConePrism.Specs.prismPairMap (stageCollapse A) (maps n)) v) =
    relativeEval F₂ (pointPair (thomStage n)) k a
      ((relativeHomologyFunctor F₂ k).map (stageCollapse A) w)
  rw [← relativeEvaluation_pullback F₂
    (ConePrism.Specs.prismPairMap (stageCollapse A) (maps n)) (k+1) b v,
    hT, relativeEvaluation_pullback]
  change relativeEval F₂ (productSubspaces Q realPair).unionPair (k+1 : ℕ) z
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (k+1 : ℕ)).map
        (roundedPrism A ≫ j) v) = _
  rw [show
    (P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (k+1 : ℕ)).map
      (roundedPrism A ≫ j) =
    (P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (k+1 : ℕ)).map
      (PrismProduct.Specs.reflectedPrismMap i) from hH]
  have hprod := product i (punctured_open A.atlas) k a₀ l hl c hc hp
  change _ = relativeEval F₂ _ k a ((relativeHomologyFunctor F₂ k).map (stageCollapse A) w)
  have ha' : relativePullback F₂ (stageCollapse A) k a = relativePullback F₂ i k a₀ := ha
  rw [← relativeEvaluation_pullback F₂ (stageCollapse A) k a w, ha', relativeEvaluation_pullback]
  exact hprod

end Assembly

private def ForwardEquation (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0})
    {A Y : BasedSpace.{0}} (hx : X.toBasedSpace = A)
    (g : BasedMap (suspension A) Y) (i : ℤ)
    (a : reducedHC F₂ A.space i) (b : reducedHC F₂ Y.space (i+1)) : Prop :=
  cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ (suspension T).space (i+1))) hx.symm)
      (pullback F₂ (i+1) g b) =
    (D.suspensionIso X i).hom
      (cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space i)) hx.symm) a)

private theorem forward_of_prisms
    (cone : ConePrism.Specs.pullback_eq_suspension_of_prisms)
    (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0})
    {A Y : BasedSpace.{0}} (hx : X.toBasedSpace = A)
    (g : BasedMap (suspension A) Y) (k : ℕ) {P : Pair}
    (f : P ⟶ pointPair A) (hf : IsIso ((relativeHomologyFunctor F₂ k).map f))
    (a : Relative F₂ (pointPair A) k) (b : Relative F₂ (pointPair Y) (k+1 : ℕ))
    (h : ConePrism.Specs.PrismTests f g k a b) :
    ForwardEquation D X hx g k (pointPairToReduced A k a)
      (pointPairToReduced Y (k+1 : ℕ) b) := by
  cases hx
  exact cone D X g k f hf a b h

private theorem forward_changeDegree (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0})
    {A Y : BasedSpace.{0}} (hx : X.toBasedSpace = A) (g : BasedMap (suspension A) Y)
    {i j : ℤ} (h : i = j)
    (a : reducedHC F₂ A.space i) (b : reducedHC F₂ Y.space (i+1))
    (hf : ForwardEquation D X hx g i a b) :
    ForwardEquation D X hx g j
      (cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ A.space k)) h) a)
      (cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ Y.space (k+1))) h) b) := by
  subst j
  exact hf

private theorem transition_of_atlas
    (cone : ConePrism.Specs.pullback_eq_suspension_of_prisms)
    (product : PrismProduct.Specs.evaluateOnReflectedPrism_type)
    {maps : StructureMaps} (hmaps : UsesLineStabilization maps)
    {n : ℕ} {ι : Type} {V : BO n → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace (Euclidean n) V)]
    (A : StageData n ι V) (C : AtlasCoordinates A)
    {B : ∀ m, UniversalModel m} (S : Stages B)
    {s : C(BO n, BO (n + 1))} (hs : IsStabilization s)
    (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0}) (hx : X.toBasedSpace = thomStage n)
    (d : ℕ) (x : H F₂ (base (n+1)) d) :
    Specs.transition maps D X hx d ((S.succ n).comparison d x) =
      A.comparison d (hPullback F₂ (TopCat.ofHom s) d x) := by
  let x₀ := hPullback F₂ (TopCat.ofHom s) d x
  obtain ⟨a, ha, har⟩ := stageRepresentative A d x₀
  obtain ⟨b, hb, hbr⟩ := stageRepresentative (S.succ n) d x
  have h := forward_of_prisms cone D X hx (maps n) (d+n) (stageCollapse A)
    (stageCollapse_homology A (d+n)) a b (stagePrismTests product hmaps A C S hs d x a b ha hb)
  have ht := forward_changeDegree D X hx (maps n)
    (show ((d+n : ℕ) : ℤ) = (n : ℤ) + d by omega) _ _ h
  have hb' : pointPairToReduced (thomStage (n+1)) ((d+n)+1 : ℕ) b = _ := hbr
  rw [har, hb', cast_cast, cast_cast, cast_eq] at ht
  exact (transition_eq_iff maps D X hx d _ _).mpr ht

/-- The ordinary stabilization formula follows from the closed-prism evaluation
and the cone-normalized cohomological suspension comparison. -/
theorem ordinaryTransition_conditional
    (cone : ConePrism.Specs.pullback_eq_suspension_of_prisms)
    (product : PrismProduct.Specs.evaluateOnReflectedPrism_type) :
    Specs.OrdinaryTransition := by
  intro B S maps hmaps s hs D X hx n d x
  cases n with
  | zero =>
    exact transition_of_atlas cone product hmaps S.zero (zeroCoordinates S) S
      (hs 0) D (X 0) (hx 0) d x
  | succ m =>
    exact transition_of_atlas cone product hmaps (S.succ m) (succCoordinates S m) S
      (hs (m+1)) D (X (m+1)) (hx (m+1)) d x

end JointGeometry.MOClasses.ThomStabilization

theorem _root_.«JointGeometry».«MOClasses».«ThomStabilization».«ordinaryTransition» : _root_.«JointGeometry».«MOClasses».«ThomStabilization».«Specs».«OrdinaryTransition» :=
  @_root_.«JointGeometry».«MOClasses».«ThomStabilization».«ordinaryTransition_conditional» (@_root_.«JointGeometry».«MOClasses».«ThomStabilization».«ConePrism».«pullback_eq_suspension_of_prisms») (@_root_.«JointGeometry».«MOClasses».«ThomStabilization».«PrismProduct».«evaluateOnReflectedPrism»)
