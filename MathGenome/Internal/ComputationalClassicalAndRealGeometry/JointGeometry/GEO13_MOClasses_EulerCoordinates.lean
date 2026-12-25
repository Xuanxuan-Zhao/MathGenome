import Mathlib.Topology.FiberBundle.Constructions
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_EulerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace JointGeometry.MOClasses.EulerCoordinates

open CategoryTheory Opposite
open JointGeometry.BO.Specs
open JointGeometry.MOClasses.EulerCoordinates.Specs

section ThomGeometry
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Cohomology.Spec (Relative)
open JointGeometry.MOClasses.Specs
open JointGeometry.UniversalBundle
open JointGeometry.MO.Specs (thomStage)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (relativeCohomologyFunctor reducedCohomologyFunctor reducedHC)
open JointGeometry.ThomIso.Specs hiding F₂ Disk
open P202Specs.CupProduct (H)

private theorem eqToIso_toLinearEquiv_apply {R : Type*} [Ring R] {A B : ModuleCat R}
    (h : A = B) (a : A) :
    (eqToIso h).toLinearEquiv a = cast (congrArg (fun X : ModuleCat R => ↥X) h) a := by
  subst B
  rfl

section Thom

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [instAdd : ∀ P, AddCommGroup (V P)] [instModule : ∀ P, Module ℝ (V P)]
  [instTop : TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]

variable (B : RealBundleAtlas n ι V) (m : FiberNorm B)
  (e : ThomIso.Specs.ThomSpace B m ≃ₜ UniversalThom n)

private def cohomologyIsoOfQuotientHomeo (k : ℤ) :
    reducedHC F₂ (thomStage n).space k ≅ reducedHC F₂ (thomPair B m).space k :=
  (reducedCohomologyFunctor F₂ k).mapIso (TopCat.isoOfHomeo e).op

private def compareThom (U : Relative F₂ (bundlePair B) n) (hU : Normalized B U) (d : ℕ) :
    H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d := by
  let k : ℤ := (n : ℤ) + (d : ℤ)
  let hdeg : ((d + n : ℕ) : ℤ) = k := by dsimp [k]; omega
  let cp := LinearEquiv.ofBijective (ThomIso.multiplyLinear B d U)
    ((ThomIso.cupIsomorphism B U hU).1 d)
  let transport := (eqToIso (congrArg (fun j : ℤ => Relative F₂ (bundlePair B) j) hdeg)).toLinearEquiv
  letI := ThomIso.diskInclusion_isIso B m k
  let := ThomIso.thomCollapse_isIso B m k
  letI := ThomIso.thomPairToReduced_isIso B m k
  let l := (asIso ((relativeCohomologyFunctor F₂ k).map (diskInclusion B m).op)).toLinearEquiv
  let r := (asIso ((relativeCohomologyFunctor F₂ k).map (collapse B m).op)).toLinearEquiv
  let T := (asIso (thomPairToReduced B m k)).toLinearEquiv
  exact cp.trans (transport.trans (l.trans (r.symm.trans
    (T.trans (cohomologyIsoOfQuotientHomeo B m e k).toLinearEquiv.symm))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Transport the Thom cup isomorphism along the disk and quotient models. -/
private def stageDataOfQuotient
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (hover : ∀ x, universalProjection n
      (colimitDesc (f := includeDisk n) (fun N p => ofStage (includeTotal n) N p.val)
        (fun N p => (Quot.sound (Next.step (f := includeTotal n) N p.val)).symm) (g x)) = x.val.proj)
    (hnorm : ∀ x, universalSquaredLength n (g x) = m.length x.val ^ 2)
    (hzero : ∀ N (P : Grassmannian n N),
      g ⟨⟨ofStage (coordinateInclusion n) N P, 0⟩,
        ((m.zero_iff _).2 rfl).trans_le zero_le_one⟩ =
        ofStage (includeDisk n) N (stageZeroDisk P))
    (hpoint : e (Quot.mk _ (Sum.inl ())) = basepoint _)
    (hclass : ∀ x, e (Quot.mk _ (Sum.inr x)) = diskClass _ (g x)) :
    StageData n ι V := by
  let h := ThomIso.thomClass_existsUnique B
  let U := h.choose
  have hU := h.choose_spec.1
  refine ⟨B, m, U, hU, g, e, hover, hnorm, hzero, hpoint, hclass,
    compareThom B m e U hU, ?_⟩
  intro d x
  let k : ℤ := (n : ℤ) + (d : ℤ)
  let R := relativeCohomologyFunctor F₂ k
  let ns : Relative F₂ (bundlePair B) k :=
    cast (congrArg (fun j : ℤ => ↥(Relative F₂ (bundlePair B) j)) (by dsimp [k]; omega))
      (multiply B d U x)
  let := ThomIso.thomCollapse_isIso B m k
  let I := asIso (R.map (collapse B m).op)
  let y := I.inv ((R.map (diskInclusion B m).op) ns)
  refine ⟨y, ?_, ?_⟩
  · exact congrArg (fun f => f ((R.map (diskInclusion B m).op) ns)) I.inv_hom_id
  · have hh := (cohomologyIsoOfQuotientHomeo B m e k).toLinearEquiv.apply_symm_apply
        (thomPairToReduced B m k y)
    change ((cohomologyIsoOfQuotientHomeo B m e k).hom)
      ((compareThom B m e U hU d) x) = _
    simp only [compareThom, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
      eqToIso_toLinearEquiv_apply]
    with_unfolding_all exact hh

private theorem comparison_below_rank (S : StageData n ι V) (q : ℤ) (hq : q < 0) :
    Subsingleton (stageCohomology n q) := by
  let k := (n : ℤ) + q
  let h := ThomIso.reducedCohomology_below_rank S.atlas S.norm k (by dsimp [k]; omega)
  exact ModuleCat.subsingleton_of_isZero
    (h.of_iso (cohomologyIsoOfQuotientHomeo S.atlas S.norm S.quotient k))

private theorem comparison_isThom (S : StageData n ι V) :
    IsThomComparison n S.comparison :=
  ⟨ι, V, instAdd, instModule, instTop, S.atlas, S.norm, S.U, S.disk, S.quotient,
    S.normalized, S.disk_over, S.disk_length, S.disk_zero, S.quotient_point,
    S.quotient_disk, S.cupComparison⟩

end Thom
open CategoryTheory Topology Set
open JointGeometry.UniversalBundle

private def totalSquaredLength (n : ℕ) : UniversalTotal n → ℝ :=
  colimitDesc (fun _ p => squaredLength p.val.2) (fun N p => squaredLength_includeTotal n N p)

private theorem continuous_totalSquaredLength (n : ℕ) : Continuous (totalSquaredLength n) := by
  rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
  intro N
  change Continuous (fun p : Tautological n (Fin N) => squaredLength p.val.2)
  unfold squaredLength
  fun_prop

private theorem continuous_diskIntoTotal (n : ℕ) : Continuous (diskIntoTotal n) := by
  rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
  intro N
  change Continuous (fun p : Disk n (Fin N) => ofStage (includeTotal n) N p.val)
  exact (continuous_quot_mk.comp continuous_sigmaMk).comp continuous_subtype_val

private theorem diskIntoTotal_length (n : ℕ) (x : UniversalDisk n) :
    totalSquaredLength n (diskIntoTotal n x) = universalSquaredLength n x := by
  induction x using Quot.inductionOn with
  | _ x => rfl

private theorem diskIntoTotal_le (n : ℕ) (x : UniversalDisk n) :
    totalSquaredLength n (diskIntoTotal n x) ≤ 1 := by
  induction x using Quot.inductionOn with
  | _ x => exact x.2.property

private theorem diskRepresentatives_eq {n : ℕ}
    {a b : Σ N, Tautological n (Fin N)}
    (h : Relation.EqvGen (Next (includeTotal n)) a b)
    (ha : squaredLength a.2.val.2 ≤ 1) (hb : squaredLength b.2.val.2 ≤ 1) :
    ofStage (includeDisk n) a.1 (⟨a.2, ha⟩ : Disk n (Fin a.1)) =
      ofStage (includeDisk n) b.1 (⟨b.2, hb⟩ : Disk n (Fin b.1)) := by
  induction h with
  | rel a b h =>
    cases h with
    | step N x =>
      exact Quot.sound (Next.step (f := includeDisk n) N (⟨x, ha⟩ : Disk n (Fin N)))
  | refl => rfl
  | symm _ _ _ ih => exact (ih hb ha).symm
  | trans a b c hab _ ih₁ ih₂ =>
    have he := congrArg (totalSquaredLength n) (Quot.eqvGen_sound hab)
    change squaredLength a.2.val.2 = squaredLength b.2.val.2 at he
    have hm : squaredLength b.2.val.2 ≤ 1 := he ▸ ha
    exact (ih₁ ha hm).trans (ih₂ hm hb)

private theorem diskIntoTotal_injective (n : ℕ) : Function.Injective (diskIntoTotal n) := by
  intro x y h
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      exact diskRepresentatives_eq (Quot.eqvGen_exact h) x.2.property y.2.property

private theorem diskIntoTotal_closed (n : ℕ) : IsClosedMap (diskIntoTotal n) := by
  intro U hU
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
  intro N
  change IsClosed (ofStage (includeTotal n) N ⁻¹' (diskIntoTotal n '' U))
  have eq : ofStage (includeTotal n) N ⁻¹' (diskIntoTotal n '' U) =
      Subtype.val '' (ofStage (includeDisk n) N ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      have hp : squaredLength p.val.2 ≤ 1 := by
        have h := congrArg (totalSquaredLength n) hxp
        change totalSquaredLength n (diskIntoTotal n x) = squaredLength p.val.2 at h
        exact h ▸ diskIntoTotal_le n x
      refine ⟨⟨p, hp⟩, ?_, rfl⟩
      change ofStage (includeDisk n) N ⟨p, hp⟩ ∈ U
      have hxx : x = ofStage (includeDisk n) N ⟨p, hp⟩ := diskIntoTotal_injective n hxp
      rw [← hxx]
      exact hx
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [eq]
  apply (isClosed_le (f := fun p : Tautological n (Fin N) => squaredLength p.val.2)
    (by unfold squaredLength; fun_prop) continuous_const).isClosedMap_subtype_val
  exact hU.preimage (continuous_quot_mk.comp continuous_sigmaMk)

/-- The final-topology universal disk is the closed unit disk in the actual
universal total space. -/
def universalDiskHomeo (n : ℕ) :
    UniversalDisk n ≃ₜ {p : UniversalTotal n // totalSquaredLength n p ≤ 1} := by
  let F : UniversalDisk n → {p : UniversalTotal n // totalSquaredLength n p ≤ 1} :=
    fun x => ⟨diskIntoTotal n x, diskIntoTotal_le n x⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact diskIntoTotal_injective n (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      induction q using Quot.inductionOn with
      | _ q =>
        exact ⟨ofStage (includeDisk n) q.1 ⟨q.2, hq⟩, rfl⟩
  have hclosed : IsClosedMap F := by
    intro U hU
    have he : F '' U = Subtype.val ⁻¹' (diskIntoTotal n '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, Subtype.ext h⟩
    rw [he]
    exact (diskIntoTotal_closed n U hU).preimage continuous_subtype_val
  exact (Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed
    ((continuous_diskIntoTotal n).subtype_mk _) hclosed


private def collapseHomeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : A → Prop} {T : B → Prop} (e : A ≃ₜ B) (h : ∀ a, S a ↔ T (e a)) :
    BasedCollapse S ≃ₜ BasedCollapse T := by
  let f := collapseMap e (fun a => (h a).1)
  let g := collapseMap e.symm (fun b hb => (h (e.symm b)).2 (by simpa using hb))
  have he₁ : Function.LeftInverse g f := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl u => rfl
      | inr a =>
        change Quot.mk _ (Sum.inr (e.symm (e a))) = Quot.mk _ (Sum.inr a)
        rw [e.symm_apply_apply]
  have he₂ : Function.RightInverse g f := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl u => rfl
      | inr b =>
        change Quot.mk _ (Sum.inr (e (e.symm b))) = Quot.mk _ (Sum.inr b)
        rw [e.apply_symm_apply]
  refine ⟨⟨f, g, he₁, he₂⟩, ?_, ?_⟩
  · rw [isQuotientMap_quot_mk.continuous_iff]
    change Continuous (Quot.mk _ ∘ Sum.map id e)
    exact continuous_quot_mk.comp
      (continuous_inl.sumElim (continuous_inr.comp e.continuous))
  · rw [isQuotientMap_quot_mk.continuous_iff]
    change Continuous (Quot.mk _ ∘ Sum.map id e.symm)
    exact continuous_quot_mk.comp
      (continuous_inl.sumElim (continuous_inr.comp e.symm.continuous))

open JointGeometry.UniversalClassifying (UniversalPullback universalVector)
open JointGeometry.BO.Specs (UniversalModel)
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open JointGeometry.ThomIso.Specs (FiberNorm)

private theorem totalSquaredLength_nonneg (n : ℕ) (p : UniversalTotal n) :
    0 ≤ totalSquaredLength n p := by
  induction p using Quot.inductionOn with
  | _ p => exact squaredLength_nonneg p.2.val.2

private theorem tsum_universalVector (n : ℕ) (p : UniversalTotal n) :
    (∑' j : ℕ, universalVector n p j * universalVector n p j) = totalSquaredLength n p := by
  induction p using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, p⟩
    change (∑' j : ℕ, (if h : j < N then p.val.2 ⟨j, h⟩ else 0) *
      (if h : j < N then p.val.2 ⟨j, h⟩ else 0)) = squaredLength p.val.2
    rw [tsum_eq_sum (s := Finset.range N), ← Fin.sum_univ_eq_sum_range]
    · unfold squaredLength
      exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt, pow_two]
    · intro j hj
      have hj' : ¬ j < N := fun hj' => hj (Finset.mem_range.mpr hj')
      rw [dite_eq_right hj', zero_mul]

private def projectionGraphHomeo (n : ℕ) :
    UniversalPullback (ContinuousMap.id (BO n)) ≃ₜ UniversalTotal n where
  toFun p := p.val.2
  invFun p := ⟨(universalProjection n p, p), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.property rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk ?_ continuous_id
    rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
    intro N
    exact (continuous_quot_mk.comp continuous_sigmaMk).comp
      (continuous_fst.comp continuous_subtype_val)

set_option backward.isDefEq.respectTransparency false in
private def tautologicalAtlas {n : ℕ} (B : UniversalModel n) :
    RealBundleAtlas (n + 1) B.Index B.Fiber where
  trivialization := B.bundle.chart
  covers := B.bundle.covers
  linear := B.bundle.linear
  zero_continuous := by
    let E := Bundle.TotalSpace (Euclidean (n + 1)) B.Fiber
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i, hi⟩ := B.bundle.covers x
    let e := B.bundle.chart i
    let := B.bundle.linear i
    have hz : ContinuousOn (fun y : BO (n + 1) => (⟨y, 0⟩ : E)) e.baseSet := by
      refine (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, Set.mem_univ (0 : Euclidean (n + 1))⟩)).congr ?_
      intro y hy
      have hh := (e.linearEquivAt_symm_apply (R := ℝ) y hy (0 : Euclidean (n + 1)))
      exact congrArg (fun v : B.Fiber y => (⟨y, v⟩ : E)) (hh.symm.trans (map_zero _)).symm
    exact (hz x hi).continuousAt (e.open_baseSet.mem_nhds hi)

private theorem metric_totalSquaredLength {n : ℕ} (B : UniversalModel n)
    (x : Bundle.TotalSpace (Euclidean (n + 1)) B.Fiber) :
    B.bundle.metric x.proj x.2 x.2 = totalSquaredLength (n + 1) (B.total x).val.2 := by
  rcases x with ⟨p, v⟩
  exact (B.metric p v v).trans (tsum_universalVector _ _)

set_option backward.isDefEq.respectTransparency false in
private def tautologicalNorm {n : ℕ} (B : UniversalModel n) : FiberNorm (tautologicalAtlas B) where
  length x := Real.sqrt (B.bundle.metric x.proj x.2 x.2)
  continuous_length := by
    simp_rw [metric_totalSquaredLength B]
    exact Real.continuous_sqrt.comp ((continuous_totalSquaredLength (n + 1)).comp
      (continuous_snd.comp (continuous_subtype_val.comp B.total.continuous)))
  nonnegative := fun _ => Real.sqrt_nonneg _
  zero_iff x := by
    constructor
    · intro h
      by_contra hz
      exact (Real.sqrt_pos.2 (B.bundle.positive x.proj x.2 hz)).ne' h
    · intro h
      simp [h]
  smul c x v := by
    change Real.sqrt (B.bundle.metric x (c • v) (c • v)) =
      |c| * Real.sqrt (B.bundle.metric x v v)
    rw [map_smul, map_smul, LinearMap.smul_apply]
    simp only [smul_eq_mul, ← mul_assoc, ← pow_two]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]


private def zeroTotal (n : ℕ) : BO n → UniversalTotal n :=
  colimitDesc (f := coordinateInclusion n) (fun N P => ofStage (includeTotal n) N (zeroVector P))
    (by
      intro N P
      have he : zeroVector (coordinateInclusion n N P) = includeTotal n N (zeroVector P) := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        change 0 = Sum.elim (0 : Fin N → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
      rw [he]
      exact (Quot.sound (Next.step (f := includeTotal n) N (zeroVector P))).symm)

private theorem total_eq_zeroTotal {n : ℕ} (x : UniversalTotal n) (h : universalVector n x = 0) :
    x = zeroTotal n (universalProjection n x) := by
  induction x using Quot.inductionOn with
  | _ y =>
    rcases y with ⟨N, y⟩
    change ofStage (includeTotal n) N y =
      ofStage (includeTotal n) N (zeroVector y.val.1)
    apply congrArg (ofStage (includeTotal n) N)
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    have hs := congrFun h i.val
    change (if h : i.val < N then y.val.2 ⟨i.val, h⟩ else 0) = 0 at hs
    exact (dite_eq_left i.isLt).symm.trans hs

set_option backward.isDefEq.respectTransparency false in
private def tautologicalDiskHomeo {n : ℕ} (B : UniversalModel n) :
    JointGeometry.ThomIso.Specs.Disk (tautologicalAtlas B) (tautologicalNorm B) ≃ₜ
      UniversalDisk (n + 1) :=
  ((B.total.trans (projectionGraphHomeo (n + 1))).subtype (fun x => by
    change Real.sqrt (B.bundle.metric x.proj x.2 x.2) ≤ 1 ↔
      totalSquaredLength (n + 1) (B.total x).val.2 ≤ 1
    rw [metric_totalSquaredLength, ← Real.sqrt_one,
      Real.sqrt_le_sqrt_iff zero_le_one]
    rw [Real.sqrt_one])).trans (universalDiskHomeo (n + 1)).symm

private theorem tautologicalDiskHomeo_inTotal {n : ℕ} (B : UniversalModel n)
    (x : JointGeometry.ThomIso.Specs.Disk (tautologicalAtlas B) (tautologicalNorm B)) :
    diskIntoTotal (n + 1) (tautologicalDiskHomeo B x) = (B.total x.val).val.2 :=
  congrArg Subtype.val ((universalDiskHomeo (n + 1)).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private def tautologicalStage {n : ℕ} (B : UniversalModel n) :
    StageData (n + 1) B.Index B.Fiber := by
  let g := tautologicalDiskHomeo B
  have hg (x : JointGeometry.ThomIso.Specs.Disk (tautologicalAtlas B) (tautologicalNorm B)) :
      universalSquaredLength (n + 1) (g x) = (tautologicalNorm B).length x.val ^ 2 := by
    rw [← diskIntoTotal_length, tautologicalDiskHomeo_inTotal]
    change totalSquaredLength _ _ = Real.sqrt (B.bundle.metric x.val.proj x.val.2 x.val.2) ^ 2
    rw [metric_totalSquaredLength, Real.sq_sqrt (totalSquaredLength_nonneg _ _)]
  let e := collapseHomeo g (S := fun x => (tautologicalNorm B).length x.val = 1)
    (T := universalOnSphere (n + 1)) (fun x => by
      unfold universalOnSphere
      rw [hg]
      have hn := (tautologicalNorm B).nonnegative x.val
      constructor <;> intro h <;> nlinarith)
  refine stageDataOfQuotient (tautologicalAtlas B) (tautologicalNorm B) e g
    ?_ hg ?_ rfl (fun _ => rfl)
  · intro x
    change universalProjection (n + 1) (diskIntoTotal (n + 1) (g x)) = x.val.proj
    rw [tautologicalDiskHomeo_inTotal]
    exact (B.total x.val).property.trans (B.over x.val)
  · intro N P
    apply diskIntoTotal_injective (n + 1)
    rw [tautologicalDiskHomeo_inTotal]
    have hv : universalVector (n + 1) (B.total ⟨ofStage (coordinateInclusion (n + 1)) N P, 0⟩).val.2 = 0 :=
      (B.linear _).map_zero
    rw [total_eq_zeroTotal _ hv]
    rw [(B.total ⟨ofStage (coordinateInclusion (n + 1)) N P, 0⟩).property,
      B.over]
    rfl
open private zeroDiskPoint universal_zero_disk_eq not_onSphere_zero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem subsingleton_zeroDisk : Subsingleton (UniversalDisk 0) :=
  ⟨fun x y => (universal_zero_disk_eq x).trans (universal_zero_disk_eq y).symm⟩

private theorem subsingleton_zeroBO : Subsingleton (BO 0) := by
  let := subsingleton_zeroDisk
  have hs : Function.Surjective (universalProjection 0 ∘ diskIntoTotal 0) := by
    intro b
    induction b using Quot.inductionOn with
    | _ p => exact ⟨ofStage (includeDisk 0) p.1 (stageZeroDisk p.2), rfl⟩
  exact hs.subsingleton

private def rankZeroAtlas : RealBundleAtlas 0 Unit rankZeroFiber where
  trivialization _ := Bundle.Trivial.trivialization (BO 0) (Euclidean 0)
  covers _ := ⟨(), trivial⟩
  linear _ := ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  zero_continuous := (Bundle.Trivial.homeomorphProd (BO 0) (Euclidean 0)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private def rankZeroNorm : FiberNorm rankZeroAtlas where
  length _ := 0
  continuous_length := continuous_const
  nonnegative _ := le_refl _
  zero_iff _ := ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  smul _ _ _ := by simp

private def rankZeroDiskHomeo : JointGeometry.ThomIso.Specs.Disk rankZeroAtlas rankZeroNorm ≃ₜ
    UniversalDisk 0 := by
  let := subsingleton_zeroDisk
  let := subsingleton_zeroBO
  have ht := (Bundle.Trivial.homeomorphProd (BO 0) (Euclidean 0)).injective.subsingleton
  let : Subsingleton (JointGeometry.ThomIso.Specs.Disk rankZeroAtlas rankZeroNorm) :=
    ⟨fun x y => Subtype.ext (ht.elim x.val y.val)⟩
  let x : JointGeometry.ThomIso.Specs.Disk rankZeroAtlas rankZeroNorm :=
    ⟨⟨ofStage (coordinateInclusion 0) 0 (zeroPlane (Fin 0)), 0⟩, zero_le_one⟩
  let y : UniversalDisk 0 := ofStage (includeDisk 0) 0 (zeroDiskPoint 0)
  exact ⟨⟨fun _ => y, fun _ => x, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    continuous_const, continuous_const⟩

private def rankZeroStage : StageData 0 Unit rankZeroFiber := by
  let := subsingleton_zeroDisk
  let := subsingleton_zeroBO
  have hlen (x : UniversalDisk 0) : universalSquaredLength 0 x = 0 := by
    rw [universal_zero_disk_eq x]
    change squaredLength (zeroDiskPoint 0).val.val.2 = 0
    simp [zeroDiskPoint, squaredLength, zeroVector]
  let g := rankZeroDiskHomeo
  let e := collapseHomeo g (S := fun x => rankZeroNorm.length x.val = 1)
    (T := universalOnSphere 0) (fun x => by
      change (0 : ℝ) = 1 ↔ _
      simp [universalOnSphere, hlen])
  refine stageDataOfQuotient rankZeroAtlas rankZeroNorm e g
    (fun _ => Subsingleton.elim _ _) ?_ (fun _ _ => Subsingleton.elim _ _) rfl (fun _ => rfl)
  intro x
  rw [hlen]
  simp [rankZeroNorm]

private def stages (B : ∀ m, UniversalModel m) : Stages B where
  zero := rankZeroStage
  zero_length _ := rfl
  succ m := tautologicalStage (B m)
  succ_chart _ _ := rfl
  succ_length m x := by
    change Real.sqrt ((B m).bundle.metric x.proj x.2 x.2) ^ 2 = _
    have h := metric_totalSquaredLength (B m) x
    exact Real.sq_sqrt (h.symm ▸ totalSquaredLength_nonneg _ _)
  succ_disk_total m := tautologicalDiskHomeo_inTotal (B m)

section PointPair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open HomologicalComplex
open P202Specs.RelativeSingularChains
open P202Specs.SingularChains
open P202.GoodPairQuotient
open P202Specs.CohomologyPairs (dualComplexFunctor)

private theorem ordinaryRelativeComparison_natural {P Q : Pair} (f : P ⟶ Q) :
    relativeMap (reducedFunctor F₂ F₂) f ≫ (relativeComparison F₂ Q).hom =
      (relativeComparison F₂ P).hom ≫ relativeMap (ordinaryFunctor F₂ F₂) f := by
  have ordinaryDegree (n : ℕ) :
      (relativeMap (ordinaryFunctor F₂ F₂) f).f (n : ℤ) ≫
        (ordinaryDegreeIso F₂ F₂ Q n).hom =
      (ordinaryDegreeIso F₂ F₂ P n).hom ≫ (relativeMap (chainFunctor F₂ F₂) f).f n := by
    have hr := congrArg (fun k => k.f (n : ℤ)) (projection_map (ordinaryFunctor F₂ F₂) f)
    have hn := congrArg (fun k => k.f n) (projection_map (chainFunctor F₂ F₂) f)
    have hmap : ((ordinaryFunctor F₂ F₂).map f.map).f (n : ℤ) ≫
        (ordinaryNonnegativeIso F₂ F₂ Q.space n).hom =
      (ordinaryNonnegativeIso F₂ F₂ P.space n).hom ≫ (chainMap F₂ F₂ f.map).f n := by
      change (extendMap (chainMap F₂ F₂ f.map) (degreeEmbedding 0)).f (n : ℤ) ≫ _ = _
      rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by simp [degreeEmbedding])]
      simp [ordinaryNonnegativeIso]
    apply (cancel_epi ((projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ))).mp
    change _ ≫ ((relativeMap (ordinaryFunctor F₂ F₂) f).f (n : ℤ) ≫ _) =
      _ ≫ (_ ≫ _)
    simp only [← Category.assoc]
    change (projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ) ≫
        (relativeMap (ordinaryFunctor F₂ F₂) f).f (n : ℤ) = _ at hr
    change (projection (chainFunctor F₂ F₂) P).f n ≫ (relativeMap (chainFunctor F₂ F₂) f).f n =
      (chainMap F₂ F₂ f.map).f n ≫ (projection (chainFunctor F₂ F₂) Q).f n at hn
    rw [hr, HomologicalComplex.comp_f, Category.assoc, P202.RelativeSingularChains.ordinary_degree,
      ← Category.assoc, hmap, Category.assoc, ← hn, ← Category.assoc,
      ← P202.RelativeSingularChains.ordinary_degree]
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc k =>
    exact (P202.RelativeSingularChains.ordinary_negative F₂ F₂ Q _ (by omega)).1.eq_of_tgt _ _
  | ofNat n =>
    change (relativeMap (reducedFunctor F₂ F₂) f).f (n : ℤ) ≫
        ((relativeComparison F₂ Q).hom.f (n : ℤ)) =
      ((relativeComparison F₂ P).hom.f (n : ℤ)) ≫
        (relativeMap (ordinaryFunctor F₂ F₂) f).f (n : ℤ)
    apply (cancel_mono (ordinaryDegreeIso F₂ F₂ Q n).hom).mp
    have hP : (relativeComparison F₂ P).hom.f (n : ℤ) ≫
        (ordinaryDegreeIso F₂ F₂ P n).hom = (reducedDegreeIso F₂ F₂ P n).hom :=
      relativeComparison_coordinates F₂ P n
    have hQ : (relativeComparison F₂ Q).hom.f (n : ℤ) ≫
        (ordinaryDegreeIso F₂ F₂ Q n).hom = (reducedDegreeIso F₂ F₂ Q n).hom :=
      relativeComparison_coordinates F₂ Q n
    rw [Category.assoc, hQ, Category.assoc, ordinaryDegree, ← Category.assoc, hP,
      reduced_relative_map_degree]

private def relativeToReducedChain (P : Pair) :=
  projection (reducedFunctor F₂ F₂) P ≫ (relativeComparison F₂ P).hom

private theorem relativeToReducedChain_natural {P Q : Pair} (f : P ⟶ Q) :
    (reducedFunctor F₂ F₂).map f.map ≫ relativeToReducedChain Q =
      relativeToReducedChain P ≫ relativeMap (ordinaryFunctor F₂ F₂) f := by
  unfold relativeToReducedChain
  rw [← Category.assoc, ← projection_map, Category.assoc,
    ordinaryRelativeComparison_natural, ← Category.assoc]

private def relativeToReduced (P : Pair) (k : ℤ) :
    Relative F₂ P k ⟶ reducedHC F₂ P.space k :=
  homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
    (relativeToReducedChain P).op) k

private theorem relativeToReduced_natural {P Q : Pair} (f : P ⟶ Q) (k : ℤ)
    (y : Relative F₂ Q k) :
    relativeToReduced P k (((relativeCohomologyFunctor F₂ k).map f.op) y) =
      ((reducedCohomologyFunctor F₂ k).map f.map.op) (relativeToReduced Q k y) := by
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  change (homologyMap (D.map (relativeMap (ordinaryFunctor F₂ F₂) f).op) k ≫
      homologyMap (D.map (relativeToReducedChain P).op) k) y =
    (homologyMap (D.map (relativeToReducedChain Q).op) k ≫
      homologyMap (D.map ((reducedFunctor F₂ F₂).map f.map).op) k) y
  simp only [← homologyMap_comp, ← D.map_comp, ← op_comp, relativeToReducedChain_natural]

end PointPair
section EulerRestriction

open scoped JointGeometry.BO.Specs
open JointGeometry.CohomologyRing.Specs (naturalRing)
open Geo0702.Cohomology.Spec (forgetRelative pullback relativePullback)
open Geo0702.ThomData.Spec (eulerClass zeroSection)
open P202Specs.CupProduct (hPullback)
open JointGeometry.Homology.Specs (Pair)
open private forget_natural_apply forget_multiply rankZero_normalized_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

private theorem unit_pullback {X Y : TopCat} (f : X ⟶ Y) :
    hPullback F₂ f 0 (Flags.Specs.cohomologyUnit Y) = Flags.Specs.cohomologyUnit X := by
  apply DirectSum.of_injective (β := H F₂ X) 0
  rw [← naturalRing.pullback_homogeneous]
  exact (JointGeometry.BO.Specs.pullback f).map_one

private theorem absolute_pullback_comp {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℤ) (x : Geo0702.Cohomology.Spec.Absolute F₂ Z k) :
    pullback F₂ f k (pullback F₂ g k x) = pullback F₂ (f ≫ g) k x := by
  change (((JointGeometry.Homology.Specs.cohomologyFunctor F₂ k).map g.op ≫
       (JointGeometry.Homology.Specs.cohomologyFunctor F₂ k).map f.op) x) = _
  rw [← Functor.map_comp, ← op_comp]
  rfl

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]

private theorem forget_cast (P : Pair) {k l : ℤ} (h : k = l) (a : Relative F₂ P k) :
    forgetRelative F₂ P l (cast (congrArg (fun j : ℤ => ↥(Relative F₂ P j)) h) a) =
      cast (congrArg (fun j : ℤ => ↥(Geo0702.Cohomology.Spec.Absolute F₂ P.space j)) h)
        (forgetRelative F₂ P k a) := by
  subst l
  rfl

private theorem forgetThomUnit (A : RealBundleAtlas n ι V)
    (U : Relative F₂ (bundlePair A) n) :
    forgetRelative F₂ (bundlePair A) n
      (cast (congrArg (fun k : ℤ => ↥(Relative F₂ (bundlePair A) k))
        (congrArg (fun m : ℕ => (m : ℤ)) (Nat.zero_add n)))
          (multiply A 0 U (Flags.Specs.cohomologyUnit (base n)))) =
      forgetRelative F₂ (bundlePair A) n U := by
  rw [forget_cast _ (congrArg (fun m : ℕ => (m : ℤ)) (Nat.zero_add n)),
    forget_multiply A 0 U (Flags.Specs.cohomologyUnit (base n))]
  change cast _ (P202.CupProduct.hCup F₂ (bundlePair A).space 0 n
    (hPullback F₂ (ThomIso.Specs.projection A) 0 (Flags.Specs.cohomologyUnit (base n))) _) = _
  rw [unit_pullback]
  let a := forgetRelative F₂ (bundlePair A) n U
  have h := (P202.CupProduct.represented_product_laws F₂ (bundlePair A).space
    (P202.CupProduct.hCup F₂ (bundlePair A).space) (P202.CupProduct.hOne F₂ (bundlePair A).space)
    (P202.CupProduct.hCup_represents F₂ (bundlePair A).space)
    ⟨P202.CupProduct.unitCycle F₂ (bundlePair A).space,
      P202.CupProduct.cocycleValue_unitCycle F₂ (bundlePair A).space, rfl⟩).1 n a
  exact eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj_iff.mp h).2)

private def diskZero (S : StageData n ι V) : base n ⟶ (diskPair S.atlas S.norm).space :=
  TopCat.ofHom ⟨fun x => ⟨⟨x, 0⟩, ((S.norm.zero_iff _).2 rfl).trans_le zero_le_one⟩,
    S.atlas.zero_continuous.subtype_mk _⟩

private def quotientPairMap (S : StageData n ι V) :
    thomPair S.atlas S.norm ⟶ pointPair (thomStage n) :=
  ⟨TopCat.ofHom ⟨S.quotient, S.quotient.continuous⟩, fun x hx => by
    change x = Quot.mk _ (Sum.inl ()) at hx
    change S.quotient x = basepoint _
    rw [hx, S.quotient_point]⟩

private def quotientPairInv (S : StageData n ι V) :
    pointPair (thomStage n) ⟶ thomPair S.atlas S.norm :=
  ⟨TopCat.ofHom ⟨S.quotient.symm, S.quotient.symm.continuous⟩, fun x hx => by
    change x = basepoint _ at hx
    change S.quotient.symm x = Quot.mk _ (Sum.inl ())
    rw [hx, ← S.quotient_point, S.quotient.symm_apply_apply]⟩

private theorem quotientPairMap_inv (S : StageData n ι V) :
    quotientPairMap S ≫ quotientPairInv S = 𝟙 _ := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  ext x
  exact S.quotient.symm_apply_apply x

private theorem zero_quotient (S : StageData n ι V) (z : base n ⟶ (thomStage n).space)
    (hz : IsZeroSection n z) :
    diskZero S ≫ (collapse S.atlas S.norm).map ≫ (quotientPairMap S).map = z := by
  ext P
  induction P using Quot.inductionOn with
  | _ P =>
    let x : ThomIso.Specs.Disk S.atlas S.norm :=
      ⟨⟨ofStage (coordinateInclusion n) P.1 P.2, 0⟩,
        ((S.norm.zero_iff _).2 rfl).trans_le zero_le_one⟩
    change S.quotient (Quot.mk _ (Sum.inr x)) = z (ofStage _ P.1 P.2)
    exact (S.quotient_disk x).trans
      ((congrArg (diskClass (universalOnSphere n)) (S.disk_zero P.1 P.2)).trans (hz P.1 P.2).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem eulerRestriction (S : StageData n ι V)
    (z : base n ⟶ (thomStage n).space) (hz : IsZeroSection n z) :
    ∃ y : Relative F₂ (pointPair (thomStage n)) n,
      pointPairToReduced (thomStage n) n y =
        (show reducedHC F₂ (thomStage n).space n from
          (by simpa [stageCohomology] using S.comparison 0 (Flags.Specs.cohomologyUnit (base n)))) ∧
      hPullback F₂ z n (forgetRelative F₂ (pointPair (thomStage n)) n y) =
        eulerClass F₂ S.atlas S.U := by
  obtain ⟨a, ha, hc⟩ := S.cupComparison 0 (Flags.Specs.cohomologyUnit (base n))
  let R := relativeCohomologyFunctor F₂ n
  let y := R.map (quotientPairInv S).op a
  have hy : R.map (quotientPairMap S).op y = a := by
    change (R.map (quotientPairInv S).op ≫ R.map (quotientPairMap S).op) a = a
    rw [← R.map_comp, ← op_comp, quotientPairMap_inv, op_id, R.map_id]
    rfl
  refine ⟨y, ?_, ?_⟩
  · let F := reducedCohomologyFunctor F₂ (n : ℤ)
    apply (ConcreteCategory.bijective_of_isIso
      (cohomologyIsoOfQuotientHomeo S.atlas S.norm S.quotient n).hom).injective
    change F.map (quotientPairMap S).map.op (relativeToReduced _ _ y) = _
    rw [← relativeToReduced_natural, hy]
    with_unfolding_all exact hc.symm
  · change pullback F₂ z n (forgetRelative F₂ (pointPair (thomStage n)) n y) = _
    rw [← zero_quotient S z hz, ← absolute_pullback_comp, ← absolute_pullback_comp]
    erw [← forget_natural_apply (quotientPairMap S) n y]
    change pullback F₂ (diskZero S) n
      (pullback F₂ (collapse S.atlas S.norm).map n
        (forgetRelative F₂ (thomPair S.atlas S.norm) n (R.map (quotientPairMap S).op y))) = _
    erw [hy, ← forget_natural_apply (collapse S.atlas S.norm) n a]
    change pullback F₂ (diskZero S) n
      (forgetRelative F₂ (diskPair S.atlas S.norm) n
        (R.map (collapse S.atlas S.norm).op a)) = _
    let b : Relative F₂ (bundlePair S.atlas) n :=
      cast (congrArg (fun j : ℤ => ↥(Relative F₂ (bundlePair S.atlas) j))
        (congrArg (fun m : ℕ => (m : ℤ)) (Nat.zero_add n)))
        (multiply S.atlas 0 S.U (Flags.Specs.cohomologyUnit (base n)))
    have h₁ : R.map (collapse S.atlas S.norm).op a =
      R.map (diskInclusion S.atlas S.norm).op b := ha
    rw [h₁]
    have h₂ := forget_natural_apply (diskInclusion S.atlas S.norm) n b
    erw [h₂]
    rw [absolute_pullback_comp]
    have h₃ : forgetRelative F₂ (bundlePair S.atlas) n b =
      forgetRelative F₂ (bundlePair S.atlas) n S.U := forgetThomUnit S.atlas S.U
    rw [h₃]
    rfl

private theorem rankZeroEuler :
    eulerClass F₂ rankZeroStage.atlas rankZeroStage.U = Flags.Specs.cohomologyUnit (base 0) := by
  unfold eulerClass
  erw [(rankZero_normalized_iff rankZeroStage.atlas rankZeroStage.U).mp rankZeroStage.normalized]
  exact unit_pullback _

end EulerRestriction

section EulerNaturality

open P202Specs.CupProduct (hPullback)
open private forget_natural_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open Bundle
open Geo0702.Thom.Spec (BundleMap)
open Geo0702.Cohomology.Spec (forgetRelative pullback relativePullback)
open Geo0702.ThomData.Spec (eulerClass zeroSection)

private theorem euler_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {d : ℕ} {I J : Type} {E : X → Type} {F : Y → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean d) E)]
    [TopologicalSpace (TotalSpace (Euclidean d) F)]
    (A : RealBundleAtlas d I E) (B : RealBundleAtlas d J F)
    {f : TopCat.of X ⟶ TopCat.of Y} (g : BundleMap A B f)
    (a : Relative F₂ (bundlePair A) d) (b : Relative F₂ (bundlePair B) d)
    (ha : Normalized A a) (hb : Normalized B b) :
    eulerClass F₂ A a = hPullback F₂ f d (eulerClass F₂ B b) := by
  obtain ⟨t, _, ht⟩ := ThomIso.thomClass_existsUnique A
  have he := ht _ ha
  rw [← (ht _ (ThomIso.thomClass_pullback A B g b hb)).trans he.symm]
  unfold eulerClass
  rw [forget_natural_apply, absolute_pullback_comp]
  change _ = pullback F₂ f d (pullback F₂ (zeroSection B) d _)
  rw [absolute_pullback_comp]
  have hzero : zeroSection A ≫ g.pairMap.map = f ≫ zeroSection B := by
    ext x
    change (⟨f x, g.fiber x 0⟩ : TotalSpace (Euclidean d) F) = ⟨f x, 0⟩
    rw [map_zero]
  rw [hzero]

end EulerNaturality

section ProductAtlas

open Bundle Topology
open JointGeometry.EulerBundle.Specs (IsWhitneyTopology whitneyEmbedding)

private def euclideanProduct (p q : ℕ) :
    (Euclidean p × Euclidean q) ≃L[ℝ] Euclidean (p + q) :=
  (LinearEquiv.ofFinrankEq (R := ℝ) _ _ (by
    rw [Module.finrank_prod]
    simp [Euclidean])).toContinuousLinearEquiv

variable {X : Type} [TopologicalSpace X] {p q : ℕ} {I J : Type}
  {E F : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean p) E)]
  [TopologicalSpace (TotalSpace (Euclidean q) F)]

private def productTotalCoordinates (p q : ℕ) (E F : X → Type) :
    TotalSpace (Euclidean (p + q)) (fun x => E x × F x) →
      TotalSpace (Euclidean p) E × TotalSpace (Euclidean q) F :=
  fun x => (⟨x.proj, x.2.1⟩, ⟨x.proj, x.2.2⟩)

@[instance_reducible] private def productTotalTopology (p q : ℕ) (E F : X → Type)
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean q) F)] :
    TopologicalSpace (TotalSpace (Euclidean (p + q)) (fun x => E x × F x)) :=
  TopologicalSpace.induced (productTotalCoordinates p q E F) inferInstance

local instance : TopologicalSpace (TotalSpace (Euclidean (p + q)) (fun x => E x × F x)) :=
  productTotalTopology p q E F

private def productRetag :
    TotalSpace (Euclidean (p + q)) (fun x => E x × F x) ≃ₜ
      TotalSpace (Euclidean p × Euclidean q) (E ×ᵇ F) where
  toFun x := ⟨x.proj, x.2⟩
  invFun x := ⟨x.proj, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (FiberBundle.Prod.isInducing_diag (Euclidean p) E (Euclidean q) F).continuous_iff.mpr
    exact continuous_induced_dom
  continuous_invFun := by
    apply (show IsInducing (productTotalCoordinates p q E F) from ⟨rfl⟩).continuous_iff.mpr
    exact (FiberBundle.Prod.isInducing_diag (Euclidean p) E (Euclidean q) F).continuous

private def productAtlas (A : RealBundleAtlas p I E) (B : RealBundleAtlas q J F) :
    RealBundleAtlas (p + q) (I × J) (fun x => E x × F x) where
  trivialization i :=
    (((A.trivialization i.1).prod (B.trivialization i.2)).compHomeomorph
      productRetag).transFiberHomeomorph (euclideanProduct p q).toHomeomorph
  covers x := by
    obtain ⟨i, hi⟩ := A.covers x
    obtain ⟨j, hj⟩ := B.covers x
    exact ⟨(i, j), hi, hj⟩
  linear i := by
    constructor
    intro x hx
    let a := A.trivialization i.1
    let b := B.trivialization i.2
    let := A.linear i.1
    let := B.linear i.2
    let e := euclideanProduct p q
    let f := ((a.linearEquivAt ℝ x hx.1).prodCongr (b.linearEquivAt ℝ x hx.2)).trans
      e.toLinearEquiv
    change IsLinearMap ℝ (fun v : E x × F x =>
      e ((a ⟨x, v.1⟩).2, (b ⟨x, v.2⟩).2))
    have hf : (fun v : E x × F x => e ((a ⟨x, v.1⟩).2, (b ⟨x, v.2⟩).2)) = f := by
      funext v
      rfl
    rw [hf]
    exact f.toLinearMap.isLinear
  zero_continuous := by
    apply (show IsInducing (productTotalCoordinates p q E F) from ⟨rfl⟩).continuous_iff.mpr
    exact A.zero_continuous.prodMk B.zero_continuous

private theorem productAtlas_whitney (A : RealBundleAtlas p I E) (B : RealBundleAtlas q J F) :
    IsWhitneyTopology A B (productAtlas A B) := ⟨rfl⟩

end ProductAtlas
section OrderedSum

open Bundle Topology
open scoped JointGeometry.BO.Specs
open JointGeometry.CohomologyRing.Specs (naturalRing)
open Geo0702.ThomData.Spec (eulerClass zeroSection)
open Geo0702.Cohomology.Spec (forgetRelative)
open P202Specs.CupProduct (hPullback)
open private rankZero_normalized_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

private def trivialZeroAtlas (X : Type) [TopologicalSpace X] :
    RealBundleAtlas 0 Unit (Bundle.Trivial X (Euclidean 0)) where
  trivialization _ := Bundle.Trivial.trivialization X (Euclidean 0)
  covers _ := ⟨(), trivial⟩
  linear _ := ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  zero_continuous := (Bundle.Trivial.homeomorphProd X (Euclidean 0)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem zeroEuler {X : Type} [TopologicalSpace X]
    {I : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 0) E)]
    (A : RealBundleAtlas 0 I E) (a : Relative F₂ (bundlePair A) 0) (ha : Normalized A a) :
    eulerClass F₂ A a = Flags.Specs.cohomologyUnit (TopCat.of X) := by
  unfold eulerClass
  erw [(rankZero_normalized_iff A a).mp ha]
  exact unit_pullback _

private def snocHomeomorph {n : ℕ} (V : Fin (n+1) → Type)
    [∀ i, TopologicalSpace (V i)] :
    ((∀ i, V (Fin.castSucc i)) × V (Fin.last n)) ≃ₜ (∀ i, V i) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv V)
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous (fun a : ((∀ j, V (Fin.castSucc j)) × V (Fin.last n)) =>
      Fin.snoc (α := V) a.1 a.2 i)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (fun a : ((∀ j, V (Fin.castSucc j)) × V (Fin.last n)) => a.2))
    · have hc : Continuous (fun a : (∀ j, V (Fin.castSucc j)) => a j) :=
        continuous_apply j
      simpa only [Fin.snoc_castSucc, Function.comp_def] using hc.comp
        (continuous_fst : Continuous
          (fun a : ((∀ j, V (Fin.castSucc j)) × V (Fin.last n)) => a.1))
  continuous_invFun := (continuous_pi fun i => continuous_apply (Fin.castSucc i)).prodMk
    (continuous_apply (Fin.last n))

private def snocLinear {n : ℕ} (V : Fin (n+1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] :
    ((∀ i, V (Fin.castSucc i)) × V (Fin.last n)) ≃ₗ[ℝ] (∀ i, V i) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv V)
  map_add' a b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [Fin.snocEquiv_apply]
  map_smul' c a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [Fin.snocEquiv_apply]

private def snocBaseHomeomorph {X : Type} [TopologicalSpace X] {n : ℕ}
    (V : Fin (n+1) → Type) [∀ i, TopologicalSpace (V i)] :
    (X × (∀ i, V (Fin.castSucc i))) × V (Fin.last n) ≃ₜ X × (∀ i, V i) :=
  (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl X).prodCongr (snocHomeomorph V))

/-- A finite sum atlas with its topology recorded through the actual line coordinates. -/
private structure OrderedSumAtlas {X : Type} [TopologicalSpace X] {n : ℕ}
    (L : Fin n → X → Type) [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℝ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace (Euclidean 1) (L i))] where
  Fiber : X → Type
  group : ∀ x, AddCommGroup (Fiber x)
  module : letI := group; ∀ x, Module ℝ (Fiber x)
  topology : TopologicalSpace (TotalSpace (Euclidean n) Fiber)
  Index : Type
  atlas : letI := group; letI := module; letI := topology; RealBundleAtlas n Index Fiber
  fiberEquiv : letI := group; letI := module; ∀ x, Fiber x ≃ₗ[ℝ] (∀ i, L i x)
  inducing : letI := topology; IsInducing
    (fun x : TotalSpace (Euclidean n) Fiber =>
      (x.proj, fun i => (⟨x.proj, fiberEquiv x.proj x.2 i⟩ : TotalSpace (Euclidean 1) (L i))))

attribute [local instance] OrderedSumAtlas.group OrderedSumAtlas.module OrderedSumAtlas.topology

private def emptySumAtlas {X : Type} [TopologicalSpace X] (L : Fin 0 → X → Type)
    [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℝ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace (Euclidean 1) (L i))] :
    OrderedSumAtlas L where
  Fiber := Bundle.Trivial X (Euclidean 0)
  group := inferInstance
  module := inferInstance
  topology := inferInstance
  Index := Unit
  atlas := trivialZeroAtlas X
  fiberEquiv _ := LinearEquiv.ofSubsingleton _ _
  inducing := by
    let h : TotalSpace (Euclidean 0) (Bundle.Trivial X (Euclidean 0)) ≃ₜ X :=
      (Bundle.Trivial.homeomorphProd X (Euclidean 0)).trans
        (.prodUnique X (Euclidean 0))
    have hi := (isInducing_prodMkLeft (fun i : Fin 0 => (Fin.elim0 i : TotalSpace (Euclidean 1) (L i)))).comp h.isInducing
    convert hi using 1
    funext x
    exact Prod.ext rfl (funext fun i => Fin.elim0 i)

private def appendSumAtlas {X : Type} [TopologicalSpace X] {n : ℕ}
    {L : Fin (n+1) → X → Type} [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℝ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace (Euclidean 1) (L i))]
    (S : OrderedSumAtlas (fun i => L (Fin.castSucc i)))
    {J : Type} (B : RealBundleAtlas 1 J (L (Fin.last n))) :
    OrderedSumAtlas L where
  Fiber x := S.Fiber x × L (Fin.last n) x
  group _ := inferInstance
  module _ := inferInstance
  topology := productTotalTopology n 1 S.Fiber (L (Fin.last n))
  Index := S.Index × J
  atlas := productAtlas S.atlas B
  fiberEquiv x := ((S.fiberEquiv x).prodCongr (LinearEquiv.refl ℝ _)).trans
    (snocLinear (fun i => L i x))
  inducing := by
    let := productTotalTopology n 1 S.Fiber (L (Fin.last n))
    let c := productTotalCoordinates n 1 S.Fiber (L (Fin.last n))
    let V i := TotalSpace (Euclidean 1) (L i)
    let h := snocBaseHomeomorph (X := X) V
    have hc : IsInducing c := ⟨rfl⟩
    have hi := h.isInducing.comp ((S.inducing.prodMap IsInducing.id).comp hc)
    convert hi using 1
    funext x
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (⟨x.proj, Fin.snoc (α := fun i => L i x.proj)
          (S.fiberEquiv x.proj x.2.1) x.2.2 (Fin.last n)⟩ : V _) =
        Fin.snoc (α := V) (fun i => ⟨x.proj, S.fiberEquiv x.proj x.2.1 i⟩)
          ⟨x.proj, x.2.2⟩ (Fin.last n)
      rw [Fin.snoc_last, Fin.snoc_last]
    · change (⟨x.proj, Fin.snoc (α := fun i => L i x.proj)
          (S.fiberEquiv x.proj x.2.1) x.2.2 (Fin.castSucc j)⟩ : V _) =
        Fin.snoc (α := V) (fun i => ⟨x.proj, S.fiberEquiv x.proj x.2.1 i⟩)
          ⟨x.proj, x.2.2⟩ (Fin.castSucc j)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Iterating the binary Whitney product computes the Euler class of the ordered sum. -/
private theorem exists_orderedSumAtlas {X : Type} [TopologicalSpace X] (n : ℕ)
    (L : Fin n → X → Type) [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℝ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace (Euclidean 1) (L i))]
    {J : Fin n → Type} (A : ∀ i, RealBundleAtlas 1 (J i) (L i))
    (a : ∀ i, Relative F₂ (bundlePair (A i)) 1) (ha : ∀ i, Normalized (A i) (a i)) :
    ∃ (S : OrderedSumAtlas L) (u : Relative F₂ (bundlePair S.atlas) n),
      Normalized S.atlas u ∧
      homogeneous n (eulerClass F₂ S.atlas u) =
        (List.ofFn fun i => homogeneous 1 (eulerClass F₂ (A i) (a i))).prod := by
  induction n with
  | zero =>
    let S := emptySumAtlas L
    obtain ⟨u, hu, _⟩ := ThomIso.thomClass_existsUnique S.atlas
    refine ⟨S, u, hu, ?_⟩
    rw [zeroEuler S.atlas u hu]
    rfl
  | succ n ih =>
    obtain ⟨P, t, ht, hp⟩ := ih (fun i => L (Fin.castSucc i)) (fun i => A (Fin.castSucc i))
      (fun i => a (Fin.castSucc i)) (fun i => ha (Fin.castSucc i))
    let j := Fin.last n
    let S := appendSumAtlas P (A j)
    obtain ⟨u, hu, _⟩ := ThomIso.thomClass_existsUnique S.atlas
    refine ⟨S, u, hu, ?_⟩
    let := productTotalTopology n 1 P.Fiber (L j)
    have hw := EulerBundle.eulerDirectSum P.atlas (A j) (productAtlas P.atlas (A j))
      (productAtlas_whitney P.atlas (A j)) t (a j) u ht (ha j) hu
    change homogeneous (n+1) (eulerClass F₂ (productAtlas P.atlas (A j)) u) = _
    erw [hw]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, ← hp,
      DirectSum.of_mul_of, (naturalRing.ring (TopCat.of X)).product_eq]

end OrderedSum

section UniversalEuler

open scoped JointGeometry.BO.Specs
open Bundle
open JointGeometry.CohomologyRing.Specs (naturalRing)
open JointGeometry.UniversalClassifying (OrderedFlags)
open JointGeometry.RPInfinite.Specs (Projective space)
open P202Specs.CupProduct (hPullback)
open Geo0702.Thom.Spec (BundleMap project_continuous)
open Geo0702.ThomData.Spec (eulerClass)
open Flags.Specs (lineAtlasOfMetric whitneyValue)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open private metric_zero_continuous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
attribute [local instance] OrderedSumAtlas.group OrderedSumAtlas.module OrderedSumAtlas.topology

private def atlasOfMetric {X : Type} [TopologicalSpace X] {m : ℕ} {I : Type}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) : RealBundleAtlas (m + 1) I E :=
  ⟨B.chart, B.covers, B.linear, metric_zero_continuous B⟩

private theorem topWhitney_flag {n : ℕ}
    (w : ∀ d, H F₂ (base (n + 1)) d) (p : C(OrderedFlags (n + 1), BO (n + 1)))
    (e : Projective ≃ₜ BO 1) (v : H F₂ space 1)
    (hflag : HasFlagRing v e (n + 1) p w) :
    pullback (TopCat.ofHom p) (homogeneous (n + 1) (w (n + 1))) =
      (List.ofFn fun i : Fin (n + 1) => homogeneous 1
        (hPullback F₂ (TopCat.ofHom ⟨fun L : OrderedFlags (n+1) => e.symm (L.val i),
          e.symm.continuous.comp (lineCoordinate (n+1) i).continuous⟩) 1 v)).prod := by
  obtain ⟨h, q, Q, hh, hq, hQ, _, _, _, hw⟩ := hflag
  have htop : pullback (TopCat.ofHom p) (homogeneous (n + 1) (w (n + 1))) =
      Q (MvPolynomial.esymm (Fin (n + 1)) F₂ (n + 1)) := hw (Fin.last n)
  rw [htop]
  have hp : Finset.powersetCard (n+1) (Finset.univ : Finset (Fin (n+1))) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (n+1)))
  have he : MvPolynomial.esymm (Fin (n + 1)) F₂ (n+1) =
      (List.ofFn fun i : Fin (n+1) => MvPolynomial.X i).prod := by
    rw [List.prod_ofFn, MvPolynomial.esymm, hp, Finset.sum_singleton]
  rw [he, map_list_prod Q, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change Q (MvPolynomial.X i) = _
  rw [hQ, hq, naturalRing.pullback_homogeneous]
  have hcomp :
      TopCat.ofHom h.toFun ≫ coordinate (n+1) i =
        TopCat.ofHom ⟨fun L : OrderedFlags (n+1) => e.symm (L.val i),
          e.symm.continuous.comp (lineCoordinate (n+1) i).continuous⟩ := by
    ext L
    exact hh L i
  unfold productGenerator
  change homogeneous 1
    (Geo0702.Cohomology.Spec.pullback F₂ (TopCat.ofHom h.toFun) 1
      (Geo0702.Cohomology.Spec.pullback F₂ (coordinate (n+1) i) 1 v)) = _
  rw [absolute_pullback_comp, hcomp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem universalEuler_succ {m : ℕ} (B : UniversalModel m) (A₁ : UniversalModel 0)
    (w : ∀ i, H F₂ (base (m + 1)) i) (w₁ : H F₂ (base 1) 1)
    (p : C(OrderedFlags (m + 1), BO (m + 1))) (e : Projective ≃ₜ BO 1) (v : H F₂ space 1)
    (hflag : HasFlagRing v e (m + 1) p w)
    (hs : HasOrderedSplitting B A₁ p
      (fun i => hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1 w₁))
    (hline : ∀ i, hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1 w₁ =
      hPullback F₂ (TopCat.ofHom ⟨fun L : OrderedFlags (m+1) => e.symm (L.val i),
        e.symm.continuous.comp (lineCoordinate (m+1) i).continuous⟩) 1 v) :
    eulerClass F₂ (tautologicalStage B).atlas (tautologicalStage B).U = w (m + 1) := by
  obtain ⟨_, A, D, S, ⟨g, _⟩, _, _, _, _, hD⟩ := hs
  let W i := lineAtlasOfMetric (D i).bundle
  have hW i := ThomIso.thomClass_existsUnique (W i)
  let a i := (hW i).choose
  have ha i : Normalized (W i) (a i) := (hW i).choose_spec.1
  obtain ⟨P, t, ht, hprod⟩ :=
    exists_orderedSumAtlas (m+1) (fun i => (D i).Fiber) W a ha
  let E := atlasOfMetric A.bundle
  obtain ⟨u, hu, _⟩ := ThomIso.thomClass_existsUnique E
  let gp : BundleMap E (tautologicalStage B).atlas (TopCat.ofHom p) :=
    ⟨g.fiber, g.continuous⟩
  have hnat := euler_natural E (tautologicalStage B).atlas gp u (tautologicalStage B).U
    hu (tautologicalStage B).normalized
  let splitMap : BundleMap E P.atlas (𝟙 (flagSpace (m + 1))) := by
    let f (x : OrderedFlags (m+1)) := (S.fiber x).trans (P.fiberEquiv x).symm
    refine ⟨f, ?_⟩
    apply P.inducing.continuous_iff.mpr
    have hh : Continuous (fun x : TotalSpace (Euclidean (m+1)) A.Fiber =>
        (x.proj, fun i => (⟨x.proj, S.fiber x.proj x.2 i⟩ :
          TotalSpace (Euclidean 1) (D i).Fiber))) :=
      (project_continuous E).prodMk S.inducing.continuous
    change Continuous (fun x : TotalSpace (Euclidean (m+1)) A.Fiber =>
      (x.proj, fun i => (⟨x.proj, P.fiberEquiv x.proj (f x.proj x.2) i⟩ :
        TotalSpace (Euclidean 1) (D i).Fiber)))
    have hval (x : TotalSpace (Euclidean (m+1)) A.Fiber) :
        P.fiberEquiv x.proj (f x.proj x.2) = S.fiber x.proj x.2 :=
      (P.fiberEquiv x.proj).apply_symm_apply _
    simp_rw [hval]
    exact hh
  have hsplit := euler_natural E P.atlas splitMap u t hu ht
  have hid : hPullback F₂ (𝟙 (flagSpace (m+1))) (m+1) (eulerClass F₂ P.atlas t) =
      eulerClass F₂ P.atlas t := by
    let G := JointGeometry.Homology.Specs.cohomologyFunctor F₂ ((m+1 : ℕ) : ℤ)
    let b : G.obj (op (flagSpace (m+1))) := eulerClass F₂ P.atlas t
    change G.map (𝟙 _).op b = b
    rw [op_id, G.map_id]
    rfl
  rw [hid] at hsplit
  have hlay i : eulerClass F₂ (W i) (a i) =
      hPullback F₂ (TopCat.ofHom ⟨fun L : OrderedFlags (m+1) => e.symm (L.val i),
        e.symm.continuous.comp (lineCoordinate (m+1) i).continuous⟩) 1 v :=
    (Flags.whitneyLine (D i).bundle (a i) (ha i)).symm.trans ((hD i).trans (hline i))
  have hwFlag := topWhitney_flag w p e v hflag
  obtain ⟨_, _, _, _, _, _, hInj, _, _, _⟩ := hflag
  apply DirectSum.of_injective (β := H F₂ (base (m+1))) (m+1)
  apply hInj
  rw [naturalRing.pullback_homogeneous, ← hnat, hsplit, hprod, hwFlag]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    congrArg (homogeneous 1) (hlay i)))

/-- The actual normalized Thom coordinates and their zero-section restrictions. -/
theorem eulerCoordinates : EulerCoordinates := by
  intro B w e v p h
  obtain ⟨hw, _, _, _, hp, hs, hl, _⟩ := h
  have hw0 : w 0 0 = Flags.Specs.cohomologyUnit (base 0) := by
    rw [hw.1 0]
    rfl
  refine ⟨stages B, ?_, ?_, hw0, ?_⟩
  · intro n
    cases n with
    | zero => exact comparison_isThom (stages B).zero
    | succ m => exact comparison_isThom ((stages B).succ m)
  · intro n q hq
    cases n with
    | zero => exact comparison_below_rank (stages B).zero q hq
    | succ m => exact comparison_below_rank ((stages B).succ m) q hq
  · intro n z hz
    cases n with
    | zero =>
      obtain ⟨y, hy, he⟩ := eulerRestriction rankZeroStage z hz
      exact ⟨y, hy, he.trans (rankZeroEuler.trans hw0.symm)⟩
    | succ m =>
      obtain ⟨y, hy, he⟩ := eulerRestriction (tautologicalStage (B m)) z hz
      exact ⟨y, hy, he.trans (universalEuler_succ (B m) (B 0) (w (m+1)) (w 1 1)
        (p (m+1)) e v (hp (m+1)).2.1 (hs m) (hl (m+1)))⟩

end UniversalEuler

end ThomGeometry
end JointGeometry.MOClasses.EulerCoordinates
