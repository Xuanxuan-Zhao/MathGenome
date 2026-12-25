import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT_FiniteStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing
import Batteries.Tactic.OpenPrivate

/-! Finite-stage lifts and normal derivative geometry for Pontryagin–Thom. -/

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open Matrix Set Topology
open scoped unitInterval

open private collapse_eq_iff diskClass_eq_basepoint_iff compactDisk thomLimitStep
  advance isClosedEmbedding_advance closedEmbeddingIncludeThom from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private normalMap_transpose_mulVec continuous_cubePoint continuous_finiteDiskClass
  appendZero appendZero_apply appendZero_injective ambientTangent_appendZero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private finiteToUniversal_closedEmbedding finiteThom_t2 advanceThom_universal
  advanceThom_basepoint from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- Compactness of the cube gives a finite Thom lift that carries the
entire cubical boundary to the finite-stage basepoint. -/
theorem exists_finite_lift {q n : ℕ} (f : CubicalLoop q (thomStage n)) :
    ∃ (N : ℕ) (g : CubicalLoop q (finiteThomStage n N)),
      ∀ x, finiteToUniversalThom n N (g x) = f x := by
  obtain ⟨N, g, hg⟩ := JointGeometry.Grassmann.finiteStageThom n (Fin q → I) f.val
  refine ⟨N, ⟨g, ?_⟩, hg⟩
  intro x hx
  apply (finiteToUniversal_closedEmbedding n N).injective
  exact (hg x).trans (GenLoop.boundary f x hx)

/-- Compactness of the whole homotopy cylinder gives a single finite
Thom stage for both lifted endpoints and their based homotopy. -/
theorem exists_finite_homotopy_lift {q n : ℕ} {f g : CubicalLoop q (thomStage n)}
    (h : GenLoop.Homotopic f g) :
    ∃ (N : ℕ) (u v : CubicalLoop q (finiteThomStage n N)),
      GenLoop.Homotopic u v ∧
      (∀ x, finiteToUniversalThom n N (u x) = f x) ∧
      (∀ x, finiteToUniversalThom n N (v x) = g x) := by
  obtain ⟨H⟩ := h
  obtain ⟨N, L, hL⟩ := JointGeometry.Grassmann.finiteStageThom n
    (I × (Fin q → I)) H.toContinuousMap
  have hlift t x (hx : x ∈ Cube.boundary (Fin q)) :
      L (t, x) = basepoint onSphere := by
    apply (finiteToUniversal_closedEmbedding n N).injective
    exact (hL _).trans ((H.prop t x hx).trans (GenLoop.boundary f x hx))
  let u : CubicalLoop q (finiteThomStage n N) :=
    ⟨⟨fun x => L (0, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => hlift 0 x hx⟩
  let v : CubicalLoop q (finiteThomStage n N) :=
    ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => hlift 1 x hx⟩
  refine ⟨N, u, v, ?_, ?_, ?_⟩
  · exact ⟨{ toContinuousMap := L
             map_zero_left := fun _ => rfl
             map_one_left := fun _ => rfl
             prop' := fun t x hx => (hlift t x hx).trans (hlift 0 x hx).symm }⟩
  · intro x
    exact (hL (0, x)).trans (H.apply_zero x)
  · intro x
    exact (hL (1, x)).trans (H.apply_one x)

@[simp] theorem toCube_cubePoint {q : ℕ} (x : Fin q → I) :
    toCube (cubePoint 1 x) = x := by
  funext i
  have h : (cubePoint 1 x i + 1) / 2 = (x i : ℝ) := by unfold cubePoint; ring
  rw [toCube, h, Set.projIcc_of_mem zero_le_one (x i).property]

private theorem zeroDisk_not_onSphere {n N : ℕ} {p : Disk n (Fin N)}
    (h : p.val.val.2 = 0) : ¬ onSphere p := by
  change squaredLength p.val.val.2 ≠ 1
  simp [h, squaredLength]

theorem diskClass_mem_zeroSection_iff {n N : ℕ} (p : Disk n (Fin N)) :
    diskClass onSphere p ∈ zeroSection n N ↔ p.val.val.2 = 0 := by
  constructor
  · rintro ⟨z, hz, hzp⟩
    rcases (collapse_eq_iff (S := onSphere) (Sum.inr z) (Sum.inr p)).mp hzp with h | h
    · exact (Sum.inr.inj h) ▸ hz
    · exact (zeroDisk_not_onSphere hz h.1).elim
  · intro h
    exact ⟨p, h, rfl⟩

theorem squaredLength_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ℝ) :
    squaredLength v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg (v j))).mp h i (Finset.mem_univ i)
    simpa using hi
  · rintro rfl
    simp [squaredLength]

/-- The line stabilization has its zero section precisely at the midpoint
of the suspension coordinate and the old zero section. This uses the
rounding of product disks in the specified structure map. -/
theorem stabilized_disk_mem_zeroSection_iff {n N : ℕ} (t : I) (p : Disk n (Fin N)) :
    stabilizeThom n N (diskClass _ (lineParameter t, p)) ∈ zeroSection (n + 1) (1 + N) ↔
      (t : ℝ) = 1 / 2 ∧ diskClass onSphere p ∈ zeroSection n N := by
  change diskClass onSphere (stabilizeDisk n N (lineParameter t) p) ∈ zeroSection _ _ ↔ _
  rw [diskClass_mem_zeroSection_iff, diskClass_mem_zeroSection_iff,
    ← squaredLength_eq_zero_iff, ← squaredLength_eq_zero_iff]
  change squaredLength ((roundBlock (lineDisk (lineParameter t)) p).val.2 ∘ finSumFinEquiv.symm) =
    0 ↔ (t : ℝ) = 1 / 2 ∧ squaredLength p.val.val.2 = 0
  rw [squaredLength_reindex, roundBlock_length]
  have ht : squaredLength (lineDisk (lineParameter t)).val.val.2 = (2 * (t : ℝ) - 1)^2 := by
    simp [squaredLength, lineDisk, lineParameter]
  rw [ht]
  have hpt : squaredLength p.val.val.2 ≤ 1 := p.property
  have hp0 := squaredLength_nonneg p.val.val.2
  constructor
  · intro h
    have hprod : (1 - (2 * (t : ℝ) - 1)^2) * (1 - squaredLength p.val.val.2) = 1 := by
      linarith
    have hline : (2 * (t : ℝ) - 1)^2 ≤ 1 := (lineParameter t).property
    have h1 : 1 ≤ 1 - (2 * (t : ℝ) - 1)^2 := by
      calc
        1 = (1 - (2 * (t : ℝ) - 1)^2) * (1 - squaredLength p.val.val.2) := hprod.symm
        _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr hline) (by linarith)
    have ht₀ : (2 * (t : ℝ) - 1)^2 = 0 := by nlinarith
    have ht' : 2 * (t : ℝ) - 1 = 0 := by simpa using ht₀
    rw [ht', zero_pow (by decide), sub_zero, one_mul] at hprod
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨he, hp⟩
    rw [he, hp]
    norm_num

/-- Lift the specified suspension of a finite representative in the
finite stage obtained by adjoining one line, with its exact midpoint
zero-locus formula in cubical coordinates. -/
theorem finite_suspension_lift {q n N : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) {f : CubicalLoop q (thomStage n)}
    (u : CubicalLoop q (finiteThomStage n N))
    (hu : ∀ x, finiteToUniversalThom n N (u x) = f x) :
    ∃ v : CubicalLoop (q + 1) (finiteThomStage (n + 1) (1 + N)),
      (∀ x, finiteToUniversalThom (n + 1) (1 + N) (v x) =
        mapLoop (maps n) (suspendLoop f) x) ∧
      ∀ x, v x ∈ zeroSection (n + 1) (1 + N) ↔
        (x (Fin.last q) : ℝ) = 1 / 2 ∧ u (Fin.init x) ∈ zeroSection n N := by
  obtain ⟨e, he₀, he⟩ := MO.finiteSuspensionModel n N
  let stepMap : BasedMap (suspension (finiteThomStage n N)) (finiteThomStage (n + 1) (1 + N)) :=
    ⟨⟨stabilizeThom n N ∘ e,
      (UniversalBundle.continuousThomStabilization n N).comp e.continuous⟩,
      show stabilizeThom n N (e (suspension (finiteThomStage n N)).point) =
        basepoint onSphere by rw [he₀]; rfl⟩
  let v := mapLoop stepMap (suspendLoop u)
  have eval (t : I) (p : Disk n (Fin N)) :
      stepMap (suspMk (finiteThomStage n N) t (diskClass onSphere p)) =
        stabilizeThom n N (diskClass _ (lineParameter t, p)) :=
    congrArg (stabilizeThom n N) (he t p)
  have eval_base (X : BasedSpace.{0}) (t : I) :
      suspMk X t X.point = (suspension X).point :=
    suspMk_eq_point (Or.inr (Or.inr rfl))
  have hzero (r K : ℕ) : basepoint onSphere ∉ zeroSection r K := by
    rintro ⟨p, hp, heq⟩
    exact zeroDisk_not_onSphere hp ((diskClass_eq_basepoint_iff p).mp heq)
  refine ⟨v, ?_, ?_⟩
  · intro x
    let t := x (Fin.last q)
    change finiteToUniversalThom (n + 1) (1 + N)
      (stepMap (suspMk (finiteThomStage n N) t (u (Fin.init x)))) =
        maps n (suspMk (thomStage n) t (f (Fin.init x)))
    rw [← hu]
    generalize u (Fin.init x) = p
    induction p using Quot.inductionOn with
    | _ p =>
      cases p with
      | inl p =>
        cases p
        change finiteToUniversalThom (n + 1) (1 + N)
          (stepMap (suspMk (finiteThomStage n N) t (finiteThomStage n N).point)) =
            maps n (suspMk (thomStage n) t (thomStage n).point)
        rw [eval_base, eval_base, stepMap.point_eq, (maps n).point_eq]
        rfl
      | inr p =>
        change finiteToUniversalThom (n + 1) (1 + N)
          (stepMap (suspMk (finiteThomStage n N) t (diskClass onSphere p))) = _
        rw [eval]
        exact (hm n N t p).symm
  · intro x
    let t := x (Fin.last q)
    change stepMap (suspMk (finiteThomStage n N) t (u (Fin.init x))) ∈ zeroSection _ _ ↔ _
    generalize u (Fin.init x) = p
    induction p using Quot.inductionOn with
    | _ p =>
      cases p with
      | inl p =>
        cases p
        change stepMap (suspMk (finiteThomStage n N) t (finiteThomStage n N).point) ∈ zeroSection _ _ ↔
          (t : ℝ) = 1 / 2 ∧ basepoint onSphere ∈ zeroSection n N
        rw [eval_base, stepMap.point_eq]
        exact ⟨fun h => (hzero _ _ h).elim, fun h => (hzero _ _ h.2).elim⟩
      | inr p =>
        change stepMap (suspMk (finiteThomStage n N) t (diskClass onSphere p)) ∈ zeroSection _ _ ↔ _
        rw [eval]
        exact stabilized_disk_mem_zeroSection_iff t p

section NormalDerivative

open scoped ContDiff Matrix.Norms.Elementwise
open SmoothManifolds.ModelData (Euclidean)

private theorem coordinates_projector_vector {n N : ℕ} (p : FiniteThom n (Fin N)) :
    (coordinates p).2.1 *ᵥ (coordinates p).2.2 = (coordinates p).1 • (coordinates p).2.2 := by
  induction p using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl u =>
      cases u
      change (0 : Matrix (Fin N) (Fin N) ℝ) *ᵥ 0 = (0 : ℝ) • (0 : Fin N → ℝ)
      simp
    | inr p =>
      change (_ • p.val.val.1.val) *ᵥ (_ • p.val.val.2) = _ • (_ • p.val.val.2)
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, p.val.property]
      rfl

/-- At a smooth zero the ambient vector derivative lands in the target
tautological plane, before any surjectivity hypothesis is imposed. -/
theorem normalDerivative_range_le_smooth {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) (p : Disk n (Fin N))
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateMap f) x)
    (hp : f (toCube x) = diskClass onSphere p) (h₀ : p.val.val.2 = 0) :
    LinearMap.range (normalDerivative f x).toLinearMap ≤ plane p.val.val.1 := by
  let c := coordinateMap f
  let a (y : Euclidean q) := (c y).1
  let P (y : Euclidean q) := (c y).2.1
  let w (y : Euclidean q) := (c y).2.2
  let D := normalDerivative f x
  have hc : c x = (1, p.val.val.1.val, 0) := by
    change coordinates (f (toCube x)) = _
    rw [hp]
    change diskCoordinates p = _
    simp [diskCoordinates, h₀, squaredLength]
  have ha : a x = 1 := congrArg Prod.fst hc
  have hP : P x = p.val.val.1.val := congrArg (fun y : ThomCoordinates N => y.2.1) hc
  have hw : w x = 0 := congrArg (fun y : ThomCoordinates N => y.2.2) hc
  have hD : HasFDerivAt w D x := (hf.snd.snd.differentiableAt (by decide)).hasFDerivAt
  rintro _ ⟨v, rfl⟩
  rw [UniversalBundle.memPlane]
  funext i
  let B : Fin N → Euclidean q →L[ℝ] ℝ := fun j =>
    P x i j • (ContinuousLinearMap.proj j).comp D
  have hs (j : Fin N) :
      HasFDerivAt (fun y => P y i j * w y j) (B j) x := by
    have hPij : DifferentiableAt ℝ (fun y => P y i j) x :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hf.snd.fst i) j).differentiableAt (by decide)
    have hWj : HasFDerivAt (fun y => w y j) ((ContinuousLinearMap.proj j).comp D) x := by
      change HasFDerivAt ((⇑(ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ)) ∘ w) _ x
      exact (ContinuousLinearMap.proj j).hasFDerivAt.comp x hD
    have h := hPij.hasFDerivAt.mul hWj
    change HasFDerivAt ((fun y => P y i j) * ((fun y => w y j))) (B j) x
    have hwj : w x j = 0 := congrFun hw j
    simpa [B, hwj] using h
  have hsum : HasFDerivAt (fun y => ∑ j, P y i j * w y j) (∑ j, B j) x :=
    by
      have heq : (∑ j, fun y => P y i j * w y j) = (fun y => ∑ j, P y i j * w y j) := by
        funext y
        rw [Finset.sum_apply]
      rw [← heq]
      exact HasFDerivAt.sum (fun j _ => hs j)
  have hprod : HasFDerivAt (fun y => a y * w y i) ((ContinuousLinearMap.proj i).comp D) x := by
    have hA : HasFDerivAt a (fderiv ℝ a x) x :=
      (hf.fst.differentiableAt (by decide)).hasFDerivAt
    have hWi : HasFDerivAt (fun y => w y i) ((ContinuousLinearMap.proj i).comp D) x := by
      change HasFDerivAt ((⇑(ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)) ∘ w) _ x
      exact (ContinuousLinearMap.proj i).hasFDerivAt.comp x hD
    have h := hA.mul hWi
    have hwi : w x i = 0 := congrFun hw i
    change HasFDerivAt (a * (fun y => w y i)) _ x
    simpa [ha, hwi] using h
  have he : (fun y => ∑ j, P y i j * w y j) = (fun y => a y * w y i) := by
    funext y
    exact congrFun (coordinates_projector_vector (f (toCube y))) i
  rw [he] at hsum
  have hh := DFunLike.congr_fun (hsum.fderiv.symm.trans hprod.fderiv) v
  simpa [B, hP, Matrix.mulVec, dotProduct] using hh

/-- The derivative test also applies to an analytic finite-stage representative. -/
theorem normalDerivative_range_le {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) (x : Euclidean q) (p : Disk n (Fin N))
    (hf : ContDiffAt ℝ ω (coordinateMap f) x)
    (hp : f (toCube x) = diskClass onSphere p) (h₀ : p.val.val.2 = 0) :
    LinearMap.range (normalDerivative f x).toLinearMap ≤ plane p.val.val.1 :=
  normalDerivative_range_le_smooth f x p (hf.of_le le_top) hp h₀

private theorem normalDerivative_range {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier) :
    ∃ p : Disk n (Fin F.ambientDim), p.val.val.2 = 0 ∧
      F.loop (toCube x.val) = diskClass onSphere p ∧
      LinearMap.range (normalDerivative F.loop x.val).toLinearMap = plane p.val.val.1 := by
  obtain ⟨V, hV, hsub, hbase, hsm, hr⟩ := F.transverse
  exact hr x.val (F.carrier_eq ▸ x.property)

/-- The classifying plane of a transverse zero is obtained by reading
its projector coordinate. Compactness of the chosen finite stage is
not needed for continuity along the zero set. -/
noncomputable def transverseClassifying {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) : C(F.preimage.carrier, Grassmannian n F.ambientDim) := by
  let P (x : F.preimage.carrier) := ((normalDerivative_range F x).choose).val.val.1
  have hP (x : F.preimage.carrier) :
      (P x).val = (coordinateMap F.loop x.val).2.1 := by
    obtain ⟨h₀, hdisc, _⟩ := (normalDerivative_range F x).choose_spec
    change (P x).val = (coordinates (F.loop (toCube x.val))).2.1
    rw [hdisc]
    change (P x).val = (1 - squaredLength ((normalDerivative_range F x).choose).val.val.2) •
      (P x).val
    simp [h₀, squaredLength]
  refine ⟨P, ?_⟩
  apply Continuous.subtype_mk
  have hToCube : Continuous (toCube (q := d + n)) := continuous_pi fun i =>
    continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const _)
  have h : Continuous (fun x : F.preimage.carrier => (coordinateMap F.loop x.val).2.1) :=
    ((continuousCoordinates n F.ambientDim).comp
    (F.loop.val.continuous.comp (hToCube.comp continuous_subtype_val))).snd.fst
  exact h.congr fun x => (hP x).symm

theorem transverseClassifying_at_zero {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier) :
    ∃ p : Disk n (Fin F.ambientDim), p.val.val.2 = 0 ∧ p.val.val.1 = transverseClassifying F x ∧
      F.loop (toCube x.val) = diskClass onSphere p := by
  obtain ⟨h₀, hz, _⟩ := (normalDerivative_range F x).choose_spec
  exact ⟨(normalDerivative_range F x).choose, h₀, rfl, hz⟩

/-- The normal derivatives vary continuously along the zero manifold
in its fixed ambient coordinates. -/
theorem continuous_normalDerivative {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) :
    Continuous (fun x : F.preimage.carrier => normalDerivative F.loop x.val) := by
  obtain ⟨V, hV, hsub, _, hf, _⟩ := F.transverse
  have hD := hf.snd.snd.continuousOn_fderiv_of_isOpen hV (by simp)
  exact hD.comp_continuous continuous_subtype_val (fun x => hsub (F.carrier_eq ▸ x.property))

/-- The transverse vertical derivative restricts to a linear isomorphism
from the orthogonal normal fiber to the actual pulled-back plane. -/
theorem normalDerivative_fiber_equiv {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (x : F.preimage.carrier) :
    ∃ e : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x ≃ₗ[ℝ]
        plane (transverseClassifying F x),
      ∀ v, (e v).val = normalDerivative F.loop x.val v.val := by
  let N := JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x
  let T := JointGeometry.Smooth.ambientTangent F.preimage.manifold Subtype.val x
  let D := (normalDerivative F.loop x.val).toLinearMap
  let P := plane (transverseClassifying F x)
  have hR : LinearMap.range D = P := (normalDerivative_range F x).choose_spec.2.2
  have hT : T = LinearMap.ker D := F.tangent_eq x
  let L : N →ₗ[ℝ] P :=
    (D.comp N.subtype).codRestrict P fun v => hR ▸ LinearMap.mem_range_self D v.val
  have hCompl : IsCompl T N := SmoothManifolds.EuclideanTubular.isCompl_dotOrthogonal T
  have hL : Function.Bijective L := by
    constructor
    · apply (LinearMap.ker_eq_bot.mp ?_)
      apply le_antisymm _ bot_le
      intro v hv
      have hD : D v.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      have hVT : v.val ∈ T := hT.symm ▸ LinearMap.mem_ker.mpr hD
      have hv0 : v.val = 0 :=
        hCompl.disjoint.le_bot ⟨hVT, v.property⟩
      have hv' : v = 0 := Subtype.ext hv0
      simp [hv']
    · intro y
      have hy : y.val ∈ LinearMap.range D := hR.symm ▸ y.property
      obtain ⟨w, hw⟩ := hy
      let E := T.prodEquivOfIsCompl N hCompl
      let z := E.symm w
      have hsplit : z.1.val + z.2.val = w := E.apply_symm_apply w
      have hzT : D z.1.val = 0 := LinearMap.mem_ker.mp (hT ▸ z.1.property)
      refine ⟨z.2, Subtype.ext ?_⟩
      change D z.2.val = y.val
      rw [← hsplit, map_add, hzT, zero_add] at hw
      exact hw
  exact ⟨LinearEquiv.ofBijective L hL, fun _ => rfl⟩

end NormalDerivative

section SuspensionDerivative

open scoped ContDiff Matrix.Norms.Elementwise
open SmoothManifolds.ModelData (Euclidean)
open ContinuousLinearMap

private def initLinear (q : ℕ) : Euclidean (q + 1) →L[ℝ] Euclidean q :=
  ContinuousLinearMap.pi fun i : Fin q => ContinuousLinearMap.proj i.castSucc

private theorem initLinear_apply {q : ℕ} (x : Euclidean (q + 1)) :
    initLinear q x = Fin.init x := rfl

private def joinDerivatives {q N : ℕ} (D : Euclidean q →L[ℝ] (Fin N → ℝ)) :
    Euclidean (q + 1) →L[ℝ] (Fin (1 + N) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    Sum.elim (fun _ : Fin 1 => ContinuousLinearMap.proj (Fin.last q))
      (fun j : Fin N => (ContinuousLinearMap.proj j).comp (D.comp (initLinear q)))
      (finSumFinEquiv.symm i)

private theorem joinDerivatives_apply {q N : ℕ} (D : Euclidean q →L[ℝ] (Fin N → ℝ))
    (x : Euclidean (q + 1)) (i : Fin 1 ⊕ Fin N) :
    joinDerivatives D x (finSumFinEquiv i) =
      Sum.elim (fun _ => x (Fin.last q)) (D (Fin.init x)) i := by
  cases i <;> simp [joinDerivatives, initLinear_apply]

private theorem stabilized_plane_mem {n N : ℕ} (P : Grassmannian n N)
    (w : Fin (1 + N) → ℝ) :
    w ∈ plane (stabilize n N P) ↔ (w ∘ finSumFinEquiv ∘ Sum.inr) ∈ plane P := by
  rw [UniversalBundle.memPlane, UniversalBundle.memPlane]
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks line.val 0 0 P.val) *ᵥ w = w ↔ _
  have he (a b : Fin (1 + N) → ℝ) : a = b ↔ a ∘ finSumFinEquiv = b ∘ finSumFinEquiv :=
    ⟨fun h => congrArg (fun v => v ∘ finSumFinEquiv) h, fun h => by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply]
        using congrFun h (finSumFinEquiv.symm i)⟩
  rw [he]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add]
  constructor
  · intro h
    funext j
    exact congrFun h (.inr j)
  · intro h
    funext i
    cases i with
    | inl j => simp [line]
    | inr j => exact congrFun h j

private theorem range_joinDerivatives {q n N : ℕ} {P : Grassmannian n N}
    {D : Euclidean q →L[ℝ] (Fin N → ℝ)}
    (hD : LinearMap.range D.toLinearMap = plane P) :
    LinearMap.range (joinDerivatives D).toLinearMap = plane (stabilize n N P) := by
  ext w
  rw [stabilized_plane_mem, ← hD]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Fin.init x, ?_⟩
    funext j
    exact (joinDerivatives_apply D x (.inr j)).symm
  · rintro ⟨x, hx⟩
    refine ⟨Fin.snoc x (w (finSumFinEquiv (.inl 0))), ?_⟩
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [ContinuousLinearMap.coe_coe, joinDerivatives_apply, Fin.init_snoc, Fin.snoc_last]
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      rfl
    | inr j => exact congrFun hx j

private theorem ker_joinDerivatives {q N : ℕ} (D : Euclidean q →L[ℝ] (Fin N → ℝ)) :
    LinearMap.ker (joinDerivatives D).toLinearMap =
      (LinearMap.ker D.toLinearMap).map (appendZero q).toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · intro hx
    have hlast : x (Fin.last q) = 0 := by
      simpa only [joinDerivatives_apply, Sum.elim_inl, Pi.zero_apply] using
        congrFun hx (finSumFinEquiv (.inl (0 : Fin 1)))
    refine ⟨Fin.init x, ?_, ?_⟩
    · funext j
      simpa only [joinDerivatives_apply, Sum.elim_inr, Pi.zero_apply] using
        congrFun hx (finSumFinEquiv (.inr j))
    · rw [appendZero_apply, ← hlast, Fin.snoc_init_self]
  · rintro ⟨y, hy, rfl⟩
    rw [appendZero_apply]
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [joinDerivatives_apply, Fin.init_snoc, Fin.snoc_last, hy]
    cases j <;> rfl

private noncomputable def suspensionCoordinates {N : ℕ} (r : ℝ) (c : ThomCoordinates N) :
    ThomCoordinates (1 + N) :=
  let a := (1 - r ^ 2) * c.1
  let w := c.1⁻¹ • c.2.2
  (a, a • Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks line.val 0 0 (c.1⁻¹ • c.2.1)),
    (Sum.elim (fun _ : Fin 1 => (a * Real.sqrt (1 - squaredLength w / 2)) * r)
      ((a * c.1⁻¹ * Real.sqrt (1 - r ^ 2 / 2)) • c.2.2)) ∘ finSumFinEquiv.symm)

private theorem suspensionCoordinates_disk {n N : ℕ} (t : I) (p : Disk n (Fin N))
    (hp : ¬ onSphere p) :
    diskCoordinates (stabilizeDisk n N (lineParameter t) p) =
      suspensionCoordinates (2 * (t : ℝ) - 1) (diskCoordinates p) := by
  let a := 1 - squaredLength p.val.val.2
  have ha : a ≠ 0 := by
    intro h
    exact hp (sub_eq_zero.mp h).symm
  have hl : squaredLength (lineDisk (lineParameter t)).val.val.2 = (2 * (t : ℝ) - 1)^2 := by
    simp [squaredLength, lineDisk, lineParameter]
  have hlen : 1 - squaredLength (stabilizeDisk n N (lineParameter t) p).val.val.2 =
      (1 - (2 * (t : ℝ) - 1)^2) * a := by
    change 1 - squaredLength ((roundBlock (lineDisk (lineParameter t)) p).val.2 ∘
      finSumFinEquiv.symm) = _
    rw [squaredLength_reindex, roundBlock_length, hl, sub_sub_cancel]
  have hP : a⁻¹ • (a • p.val.val.1.val) = p.val.val.1.val := by
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hw : a⁻¹ • (a • p.val.val.2) = p.val.val.2 := by
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  simp only [suspensionCoordinates, diskCoordinates, hlen]
  change ((1 - (2 * (t : ℝ) - 1)^2) * a, _, _) = (_, _, _)
  rw [hP, hw]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  change (_ : ℝ) * ((Sum.elim _ _) (finSumFinEquiv.symm (finSumFinEquiv j))) =
    Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv j))
  simp only [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    dsimp [scaleTotal, lineDisk, lineParameter]
    ring
  | inr j =>
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hl]
    dsimp only [scaleTotal, Pi.smul_apply, smul_eq_mul]
    have hc : (1 - squaredLength p.val.val.2)⁻¹ * (1 - squaredLength p.val.val.2) = 1 :=
      inv_mul_cancel₀ ha
    field_simp
    ring


private theorem smooth_joined_coordinates {q N : ℕ} (c : Euclidean q → ThomCoordinates N)
    (x : Euclidean (q + 1)) (hc : ContDiffAt ℝ (⊤ : ℕ∞) c (Fin.init x))
    (ha₀ : (c (Fin.init x)).1 ≠ 0)
    (hr₂ : x (Fin.last q)^2 ≤ 1)
    (hw₂ : squaredLength ((c (Fin.init x)).1⁻¹ • (c (Fin.init x)).2.2) ≤ 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => suspensionCoordinates (y (Fin.last q)) (c (Fin.init y))) x ∧
    (x (Fin.last q) = 0 → (c (Fin.init x)).1 = 1 → (c (Fin.init x)).2.2 = 0 →
    HasFDerivAt (fun y => (suspensionCoordinates (y (Fin.last q)) (c (Fin.init y))).2.2)
      (joinDerivatives (fderiv ℝ (fun u => (c u).2.2) (Fin.init x))) x) := by
  let r : Euclidean (q + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last q)
  let a (y : Euclidean (q + 1)) := (1 - (r y)^2) * (c (Fin.init y)).1
  let w (y : Euclidean (q + 1)) := (c (Fin.init y)).1⁻¹ • (c (Fin.init y)).2.2
  let b (y : Euclidean (q + 1)) := a y * Real.sqrt (1 - squaredLength (w y) / 2)
  let k (y : Euclidean (q + 1)) :=
    a y * (c (Fin.init y)).1⁻¹ * Real.sqrt (1 - (r y)^2 / 2)
  have hc' : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => c (Fin.init y)) x :=
    hc.comp x (initLinear q).contDiff.contDiffAt
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) r x := r.contDiff.contDiffAt
  have hi := hc'.fst.inv ha₀
  have hOne : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Euclidean (q + 1) => (1 : ℝ)) x := contDiffAt_const
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) a x := (hOne.sub (hr.pow 2)).mul hc'.fst
  have hW := hi.smul hc'.snd.snd
  have hlen : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => squaredLength (w y)) x := by
    unfold squaredLength
    exact ContDiffAt.sum fun i _ => ((contDiffAt_pi.mp hW i).pow 2)
  have hb : ContDiffAt ℝ (⊤ : ℕ∞) b x := by
    apply hA.mul ((hOne.sub (hlen.div_const 2)).sqrt _)
    change 1 - squaredLength (w x) / 2 ≠ 0
    exact ne_of_gt (by dsimp [w]; linarith)
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k x := by
    apply (hA.mul hi).mul ((hOne.sub ((hr.pow 2).div_const 2)).sqrt _)
    exact ne_of_gt (by change r x ^ 2 ≤ 1 at hr₂; linarith)
  have hP := hi.smul hc'.snd.fst
  have hmat : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks line.val 0 0 ((c (Fin.init y)).1⁻¹ • (c (Fin.init y)).2.1))) x := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Matrix.fromBlocks line.val 0 0
      ((c (Fin.init y)).1⁻¹ • (c (Fin.init y)).2.1)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) x
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    all_goals first | exact contDiffAt_const | exact contDiffAt_pi.mp (contDiffAt_pi.mp hP _) _
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (suspensionCoordinates (r y) (c (Fin.init y))).2.2) x := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Sum.elim (fun _ => b y * r y) (k y • (c (Fin.init y)).2.2)
      (finSumFinEquiv.symm i)) x
    cases finSumFinEquiv.symm i with
    | inl j => exact hb.mul hr
    | inr j => exact hk.mul (contDiffAt_pi.mp hc'.snd.snd j)
  refine ⟨hA.prodMk ((hA.smul hmat).prodMk hvec), ?_⟩
  intro hx ha hw
  have hr₀ : r x = 0 := hx
  have hWx : w x = 0 := by simp [w, hw]
  have hb₁ : b x = 1 := by simp [b, a, hr₀, ha, hWx, squaredLength]
  have hk₁ : k x = 1 := by simp [k, a, hr₀, ha]
  apply hasFDerivAt_pi''
  intro i
  change HasFDerivAt (fun y => Sum.elim (fun _ => b y * r y) (k y • (c (Fin.init y)).2.2)
    (finSumFinEquiv.symm i)) _ x
  cases hi' : finSumFinEquiv.symm i with
  | inl j =>
    have h := (hb.differentiableAt (by decide)).hasFDerivAt.mul r.hasFDerivAt
    have h' : (ContinuousLinearMap.proj i).comp
        (joinDerivatives (fderiv ℝ (fun u => (c u).2.2) (Fin.init x))) = r := by
      ext y
      simp [joinDerivatives, hi', r]
    rw [h']
    change HasFDerivAt (b * (r : _ → ℝ)) r x
    simpa [hr₀, hb₁] using h
  | inr j =>
    let D := fderiv ℝ (fun u => (c u).2.2) (Fin.init x)
    have hD : HasFDerivAt (fun y => (c (Fin.init y)).2.2) (D.comp (initLinear q)) x :=
      ((hc.snd.snd.differentiableAt (by decide)).hasFDerivAt).comp x (initLinear q).hasFDerivAt
    have h := (hk.differentiableAt (by decide)).hasFDerivAt.mul
      ((ContinuousLinearMap.proj j).hasFDerivAt.comp x hD)
    have h' : (ContinuousLinearMap.proj i).comp (joinDerivatives D) =
        (ContinuousLinearMap.proj j).comp (D.comp (initLinear q)) := by
      ext y
      simp [joinDerivatives, hi']
    rw [h']
    have hwj : (c (Fin.init x)).2.2 j = 0 := congrFun hw j
    change HasFDerivAt (k * (((ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ) : _ → ℝ) ∘
      fun y => (c (Fin.init y)).2.2)) _ x
    simpa [hwj, hk₁] using h

private theorem lineParameter_toCube {q : ℕ} {x : Euclidean q} {i : Fin q}
    (hi : |x i| < 1) : (lineParameter (toCube x i)).val = x i := by
  have h := abs_lt.mp hi
  have hr : (x i + 1) / 2 ∈ I := ⟨by linarith, by linarith⟩
  unfold lineParameter toCube
  rw [Set.projIcc_of_mem zero_le_one hr]
  push_cast
  ring

private theorem cubePoint_snoc_unit {q : ℕ} (u : Fin q → I) (t : I) :
    cubePoint 1 (Fin.snoc u t) = Fin.snoc (cubePoint 1 u) (2 * (t : ℝ) - 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cubePoint]
  · simp [cubePoint]

private theorem suspended_zeroLocus {q n N : ℕ}
    {u : CubicalLoop q (finiteThomStage n N)}
    {v : CubicalLoop (q + 1) (finiteThomStage (n + 1) (1 + N))}
    (hv : ∀ x, v x ∈ zeroSection (n + 1) (1 + N) ↔
        (x (Fin.last q) : ℝ) = 1 / 2 ∧ u (Fin.init x) ∈ zeroSection n N) :
    zeroLocus v = (fun y : Euclidean q => Fin.snoc y 0) '' zeroLocus u := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ht, h₀⟩ := (hv x).1 hx
    refine ⟨cubePoint 1 (Fin.init x), ⟨Fin.init x, h₀, rfl⟩, ?_⟩
    conv_rhs => rw [← Fin.snoc_init_self x, cubePoint_snoc_unit]
    rw [ht]
    norm_num
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
    refine ⟨Fin.snoc x t, (hv _).2 ?_, ?_⟩
    · change u x ∈ zeroSection n N at hx
      simpa [t] using hx
    · rw [cubePoint_snoc_unit]
      congr 1
      norm_num [t]

private theorem stabilized_coordinate_at {q n N : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) {f : CubicalLoop q (thomStage n)}
    {u : CubicalLoop q (finiteThomStage n N)}
    {v : CubicalLoop (q + 1) (finiteThomStage (n + 1) (1 + N))}
    (hu : ∀ y, finiteToUniversalThom n N (u y) = f y)
    (hv : ∀ y, finiteToUniversalThom (n + 1) (1 + N) (v y) =
      mapLoop (maps n) (suspendLoop f) y)
    {x : Euclidean (q + 1)} {p : Disk n (Fin N)}
    (hp : u (toCube (Fin.init x)) = diskClass onSphere p) :
    v (toCube x) = diskClass onSphere
      (stabilizeDisk n N (lineParameter (toCube x (Fin.last q))) p) := by
  apply (finiteToUniversal_closedEmbedding (n + 1) (1 + N)).injective
  rw [hv]
  change maps n (suspMk (thomStage n) (toCube x (Fin.last q)) (f (toCube (Fin.init x)))) = _
  rw [← hu, hp]
  exact hm n N _ p

theorem exists_nonboundary_disk {n N : ℕ} {y : FiniteThom n (Fin N)}
    (hy : y ≠ basepoint onSphere) :
    ∃ p : Disk n (Fin N), y = diskClass onSphere p ∧ ¬ onSphere p := by
  revert hy
  refine Quot.inductionOn y ?_
  rintro (⟨⟩ | p) hy
  · exact (hy rfl).elim
  · exact ⟨p, rfl, fun h => hy ((diskClass_eq_basepoint_iff p).2 h)⟩

private theorem suspension_transversality {q n N : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) {f : CubicalLoop q (thomStage n)}
    {u : CubicalLoop q (finiteThomStage n N)}
    {v : CubicalLoop (q + 1) (finiteThomStage (n + 1) (1 + N))}
    (hu : ∀ x, finiteToUniversalThom n N (u x) = f x)
    (hv : ∀ x, finiteToUniversalThom (n + 1) (1 + N) (v x) =
      mapLoop (maps n) (suspendLoop f) x)
    (hz : ∀ x, v x ∈ zeroSection (n + 1) (1 + N) ↔
        (x (Fin.last q) : ℝ) = 1 / 2 ∧ u (Fin.init x) ∈ zeroSection n N)
    (htrans : IsTransverse u) :
    IsTransverse v ∧ ∀ x ∈ zeroLocus v,
      normalDerivative v x = joinDerivatives (normalDerivative u (Fin.init x)) := by
  obtain ⟨V, hV, hUV, hVbase, hVdiff, hVderiv⟩ := htrans
  let W : Set (Euclidean (q + 1)) := {x | Fin.init x ∈ V ∧ |x (Fin.last q)| < 1}
  have hW : IsOpen W := (hV.preimage (initLinear q).continuous).inter
    (isOpen_lt (continuous_apply _).abs continuous_const)
  have hWzero : zeroLocus v ⊆ W := by
    intro x hx
    rw [suspended_zeroLocus hz] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change Fin.init (Fin.snoc (α := fun _ => ℝ) y 0) ∈ V ∧
      |Fin.snoc (α := fun _ => ℝ) y 0 (Fin.last q)| < 1
    simpa using hUV hy
  have hlocal (x) (hx : x ∈ W) :
      (∀ i, |x i| < 1) ∧ v (toCube x) ≠ basepoint onSphere ∧
      coordinateMap v x = suspensionCoordinates (x (Fin.last q)) (coordinateMap u (Fin.init x)) ∧
      (coordinateMap u (Fin.init x)).1 ≠ 0 ∧ x (Fin.last q)^2 ≤ 1 ∧
      squaredLength ((coordinateMap u (Fin.init x)).1⁻¹ • (coordinateMap u (Fin.init x)).2.2) ≤ 1 := by
    obtain ⟨p, hp, hpn⟩ := exists_nonboundary_disk (hVbase _ hx.1).2
    have hvp := stabilized_coordinate_at maps hm hu hv hp
    have hxu : (lineParameter (toCube x (Fin.last q))).val = x (Fin.last q) :=
      lineParameter_toCube hx.2
    have hz₁ : 2 * (toCube x (Fin.last q) : ℝ) - 1 = x (Fin.last q) := hxu
    have ha : 1 - squaredLength p.val.val.2 ≠ 0 := fun h => hpn (sub_eq_zero.mp h).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.lastCases hx.2 (fun j => (hVbase _ hx.1).1 j) i
    · rw [hvp]
      change ¬ (diskClass onSphere (stabilizeDisk n N (lineParameter (toCube x (Fin.last q))) p) =
        basepoint onSphere)
      rw [diskClass_eq_basepoint_iff]
      intro h
      change squaredLength ((roundBlock (lineDisk (lineParameter (toCube x (Fin.last q)))) p).val.2
        ∘ finSumFinEquiv.symm) = 1 at h
      rw [squaredLength_reindex, roundBlock_length] at h
      have hl : squaredLength (lineDisk (lineParameter (toCube x (Fin.last q)))).val.val.2 =
          x (Fin.last q)^2 := by simp [squaredLength, lineDisk, hxu]
      rw [hl] at h
      have h₁ : 1 - x (Fin.last q)^2 ≠ 0 := by
        have hh := abs_lt.mp hx.2
        nlinarith
      exact (mul_ne_zero h₁ ha) (by linarith)
    · change coordinates (v (toCube x)) = suspensionCoordinates _ (coordinates (u _))
      rw [hvp, hp]
      exact (suspensionCoordinates_disk _ p hpn).trans (by rw [hz₁]; rfl)
    · change (coordinates (u (toCube (Fin.init x)))).1 ≠ 0
      rwa [hp]
    · have h := (lineParameter (toCube x (Fin.last q))).property
      rwa [hxu] at h
    · change squaredLength ((coordinates (u (toCube (Fin.init x)))).1⁻¹ •
        (coordinates (u (toCube (Fin.init x)))).2.2) ≤ 1
      rw [hp]
      change squaredLength ((1 - squaredLength p.val.val.2)⁻¹ •
        ((1 - squaredLength p.val.val.2) • p.val.val.2)) ≤ 1
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      exact p.property
  have hform {x} (hx : x ∈ W) :
      coordinateMap v =ᶠ[nhds x]
        (fun y => suspensionCoordinates (y (Fin.last q)) (coordinateMap u (Fin.init y))) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW.mem_nhds hx, fun y hy => (hlocal y hy).2.2.1⟩
  have hcalc {x} (hx : x ∈ W) := smooth_joined_coordinates (coordinateMap u) x
    (hVdiff.contDiffAt (hV.mem_nhds hx.1)) (hlocal x hx).2.2.2.1 (hlocal x hx).2.2.2.2.1
      (hlocal x hx).2.2.2.2.2
  have hold {x} (hx : x ∈ zeroLocus v) : Fin.init x ∈ zeroLocus u ∧ x (Fin.last q) = 0 := by
    rw [suspended_zeroLocus hz] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa
  have hderiv {x} (hx : x ∈ zeroLocus v) :
      normalDerivative v x = joinDerivatives (normalDerivative u (Fin.init x)) := by
    obtain ⟨p, h₀, hp, _⟩ := hVderiv _ (hold hx).1
    have hC : coordinateMap u (Fin.init x) = diskCoordinates p := congrArg coordinates hp
    have hA : (coordinateMap u (Fin.init x)).1 = 1 := by simp [hC, diskCoordinates, h₀, squaredLength]
    have hB : (coordinateMap u (Fin.init x)).2.2 = 0 := by simp [hC, diskCoordinates, h₀]
    have hh := (hcalc (hWzero hx)).2 (hold hx).2 hA hB
    exact (hh.congr_of_eventuallyEq ((hform (hWzero hx)).fun_comp (fun p => p.2.2))).fderiv
  refine ⟨⟨W, hW, hWzero, fun x hx => ⟨(hlocal x hx).1, (hlocal x hx).2.1⟩, ?_, ?_⟩,
    fun x hx => hderiv hx⟩
  · intro x hx
    exact ((hcalc hx).1.congr_of_eventuallyEq (hform hx)).contDiffWithinAt
  · intro x hx
    obtain ⟨p, h₀, hp, hD⟩ := hVderiv _ (hold hx).1
    let P := stabilizeDisk n N (lineParameter (toCube x (Fin.last q))) p
    have hvP : v (toCube x) = diskClass onSphere P := stabilized_coordinate_at maps hm hu hv hp
    have hv0 : v (toCube x) ∈ zeroSection (n + 1) (1 + N) := by
      obtain ⟨y, hy, rfl⟩ := hx
      change v y ∈ zeroSection (n + 1) (1 + N) at hy
      simpa only [toCube_cubePoint] using hy
    exact ⟨P, (diskClass_mem_zeroSection_iff P).mp (hvP ▸ hv0), hvP,
      (hderiv hx) ▸ range_joinDerivatives hD⟩

/-- Line suspension has a transverse lift whose embedded preimage is the
old preimage with one zero coordinate appended. -/
theorem transverse_suspension_lift {d n : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) :
    ∃ (G : TransverseLift (d := d) (n := n + 1) (mapLoop (maps n) (suspendLoop f)))
      (hN : G.ambientDim = 1 + F.ambientDim)
      (e : JointGeometry.Smooth.Diffeomorph F.preimage.manifold G.preimage.manifold),
      IsZeroStabilization F.preimage G.preimage ∧
      ∀ x : F.preimage.carrier,
        (e.toEquiv x).val = Fin.snoc x.val 0 ∧
        (hN ▸ transverseClassifying G (e.toEquiv x) : Grassmannian (n + 1) (1 + F.ambientDim)) =
          stabilize n F.ambientDim (transverseClassifying F x) := by
  obtain ⟨v, hv, hz⟩ := finite_suspension_lift maps hm F.loop F.lifts
  obtain ⟨E, hE, e, he⟩ := PTCollapse.Closed.zeroStabilization_exists F.preimage
  obtain ⟨hvt, hvD⟩ := suspension_transversality maps hm F.lifts hv hz F.transverse
  have hcar : E.carrier = zeroLocus v := by
    rw [suspended_zeroLocus hz, ← F.carrier_eq]
    exact hE
  let G : TransverseLift (d := d) (n := n + 1) (mapLoop (maps n) (suspendLoop f)) :=
    ⟨1 + F.ambientDim, v, hv, hvt, E, hcar, by
      intro x
      obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
      rw [ambientTangent_appendZero e (by simpa only [appendZero_apply] using he),
        F.tangent_eq, hvD _ (hcar ▸ (e.toEquiv y).property), he, Fin.init_snoc, ker_joinDerivatives]⟩
  refine ⟨G, rfl, e, ⟨hE, e, he⟩, ?_⟩
  intro x
  refine ⟨he x, ?_⟩
  obtain ⟨p, hp₀, hpP, hp⟩ := transverseClassifying_at_zero F x
  obtain ⟨z, hz₀, hzP, hz⟩ := transverseClassifying_at_zero G (e.toEquiv x)
  let y := (e.toEquiv x).val
  have hinit : Fin.init y = x.val := by
    change Fin.init (e.toEquiv x).val = _
    rw [he, Fin.init_snoc]
  have hvp := stabilized_coordinate_at maps hm F.lifts hv (x := y) (by rw [hinit]; exact hp)
  let s := stabilizeDisk n F.ambientDim (lineParameter (toCube y (Fin.last (d + n)))) p
  have hzs : diskClass onSphere z = diskClass onSphere s := hz.symm.trans hvp
  have h : z = s := by
    rcases (collapse_eq_iff (S := onSphere) (Sum.inr z) (Sum.inr s)).mp hzs with h | h
    · exact Sum.inr.inj h
    · exact (zeroDisk_not_onSphere hz₀ h.1).elim
  rw [← hzP, h, ← hpP]
  rfl

end SuspensionDerivative

/-- The zero set is compact prior to transversality. This permits the
smooth perturbation to be supported away from the collapsed faces. -/
theorem isCompact_zeroLocus {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)) :
    IsCompact (zeroLocus f) := by
  let := compactDisk (ι := Fin N) n
  let := finiteThom_t2 n N
  have hc : IsClosed {p : Disk n (Fin N) | p.val.val.2 = 0} :=
    isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const
  have hz : IsClosed (zeroSection n N) :=
    (hc.isCompact.image (continuous_finiteDiskClass n N)).isClosed
  exact ((hz.preimage f.val.continuous).isCompact).image (continuous_cubePoint 1)

theorem zeroLocus_inside_cube {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    {x} (hx : x ∈ zeroLocus f) (i : Fin q) : |x i| < 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hfan : ¬ y ∈ Cube.boundary (Fin q) := by
    intro hb
    change f y ∈ zeroSection n N at hy
    rw [GenLoop.boundary f y hb] at hy
    obtain ⟨p, hp, he⟩ := hy
    exact zeroDisk_not_onSphere hp ((diskClass_eq_basepoint_iff p).mp he)
  have hlo : 0 < (y i : ℝ) := by
    apply lt_of_le_of_ne (y i).property.1
    intro h
    exact hfan ⟨i, Or.inl (Subtype.ext h.symm)⟩
  have hhi : (y i : ℝ) < 1 := by
    apply lt_of_le_of_ne (y i).property.2
    intro h
    exact hfan ⟨i, Or.inr (Subtype.ext h)⟩
  unfold cubePoint
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The pointwise collapse prescription hits the zero section exactly
on the zero vectors of its normal tube, including for continuous
choices of the finite normal map. -/
theorem collapse_zero_locus {d n N : ℕ} {E : Embedded d n} {G : GaussMap E}
    {U : Placement E} {A : NormalMap G N} {f : CubicalLoop (d + n) (thomStage n)}
    (hf : IsCollapse U A f) (x : Fin (d + n) → I) :
    f x ∈ finiteToUniversalThom n N '' zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hqf⟩
    have hq₀ : q.val.val.2 = 0 := hq
    have hopen : ∃ z : NormalTotal E.manifold Subtype.val,
        squaredLength z.val.2 < U.radius ^ 2 ∧
        cubePoint U.extent x = normalAddition E.manifold Subtype.val z := by
      by_contra hz
      have he : diskClass onSphere q = basepoint onSphere :=
        (finiteToUniversal_closedEmbedding n N).injective (hqf.trans (hf.2 x hz))
      exact zeroDisk_not_onSphere hq₀ ((diskClass_eq_basepoint_iff q).mp he)
    obtain ⟨z, hz, he⟩ := hopen
    obtain ⟨p, _, hv, hpf⟩ := hf.1 x z hz.le he
    have hpq := (finiteToUniversal_closedEmbedding n N).injective (hpf.symm.trans hqf.symm)
    have hpq' := (collapse_eq_iff (Sum.inr p) (Sum.inr q)).mp hpq
    have hp : p = q := by
      rcases hpq' with h | h
      · exact Sum.inr.inj h
      · exact (zeroDisk_not_onSphere hq₀ h.2).elim
    have hA : A.matrix z.val.1 *ᵥ z.val.2 = 0 := by
      rw [hp, hq₀] at hv
      exact (smul_eq_zero.mp hv.symm).resolve_left (inv_ne_zero U.radius_pos.ne')
    have hzero : z.val.2 = 0 := by
      rw [← normalMap_transpose_mulVec A z, hA, Matrix.mulVec_zero]
    rw [he]
    simp [normalAddition, hzero]
  · intro hx
    let y : E.carrier := ⟨cubePoint U.extent x, hx⟩
    let z : NormalTotal E.manifold Subtype.val := ⟨(y, 0), (JointGeometry.Smooth.normalFiber
      E.manifold Subtype.val y).zero_mem⟩
    have hz : squaredLength z.val.2 ≤ U.radius ^ 2 := by
      simpa [z, squaredLength] using sq_nonneg U.radius
    have he : cubePoint U.extent x = normalAddition E.manifold Subtype.val z := by
      simp [normalAddition, z, y]
    obtain ⟨p, _, hv, hpf⟩ := hf.1 x z hz he
    exact ⟨diskClass onSphere p, ⟨p, by simpa [z] using hv, rfl⟩, hpf.symm⟩

/-- A collapse with a specified finite normal map lifts in that exact
stage, with the original embedded manifold as its zero set in placement
coordinates. -/
theorem collapse_finite_lift {d n N : ℕ} {E : Embedded d n} {G : GaussMap E}
    {U : Placement E} {A : NormalMap G N} {f : CubicalLoop (d + n) (thomStage n)}
    (hf : IsCollapse U A f) :
    ∃ g : CubicalLoop (d + n) (finiteThomStage n N),
      (∀ x, finiteToUniversalThom n N (g x) = f x) ∧
      (∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier) := by
  classical
  have hmem (x : Fin (d + n) → I) : ∃ p, finiteToUniversalThom n N p = f x := by
    by_cases hx : ∃ z : NormalTotal E.manifold Subtype.val,
        squaredLength z.val.2 < U.radius ^ 2 ∧
        cubePoint U.extent x = normalAddition E.manifold Subtype.val z
    · obtain ⟨z, hz, hzx⟩ := hx
      obtain ⟨p, _, _, hp⟩ := hf.1 x z hz.le hzx
      exact ⟨diskClass onSphere p, hp.symm⟩
    · exact ⟨basepoint onSphere, (hf.2 x hx).symm⟩
  choose g hg using hmem
  have he := finiteToUniversal_closedEmbedding n N
  have hcont : Continuous g :=
    he.isEmbedding.continuous_iff.mpr (f.val.continuous.congr (fun x => (hg x).symm))
  let loop : CubicalLoop (d + n) (finiteThomStage n N) :=
    ⟨⟨g, hcont⟩, fun x hx => he.injective ((hg x).trans (GenLoop.boundary f x hx))⟩
  refine ⟨loop, hg, fun x => ?_⟩
  change g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier
  rw [← collapse_zero_locus hf x, ← hg x]
  exact ⟨fun hx => ⟨g x, hx, rfl⟩, fun ⟨p, hp, hpx⟩ => he.injective hpx ▸ hp⟩

section FiniteStage

open scoped ContDiff Matrix.Norms.Elementwise
open SmoothManifolds.ModelData (Euclidean)

private def extendProjector {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0
    (0 : Matrix (Fin 1) (Fin 1) ℝ))

private theorem extendProjector_smul {N : ℕ} (a : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    extendProjector (a • P) = a • extendProjector P := by
  ext i j
  unfold extendProjector
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private theorem coordinates_includeThom {n N : ℕ} (p : FiniteThom n (Fin N)) :
    coordinates (includeThom n N p) =
      ((coordinates p).1, extendProjector (coordinates p).2.1, appendZero N (coordinates p).2.2) := by
  induction p using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl z =>
      cases z
      change (0 : ThomCoordinates (N + 1)) = (0, extendProjector 0, appendZero N 0)
      rw [map_zero]
      have h := extendProjector_smul (0 : ℝ) (0 : Matrix (Fin N) (Fin N) ℝ)
      have h0 : extendProjector (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by simpa using h
      rw [h0]
      rfl
    | inr p =>
      change diskCoordinates (includeDisk n N p) =
        ((diskCoordinates p).1, extendProjector (diskCoordinates p).2.1,
          appendZero N (diskCoordinates p).2.2)
      have hlen : squaredLength (includeDisk n N p).val.val.2 = squaredLength p.val.val.2 :=
        squaredLength_includeTotal n N p.val
      have hvec : (includeDisk n N p).val.val.2 = appendZero N p.val.val.2 := by
        rw [appendZero_apply]
        change (Sum.elim p.val.val.2 (0 : Fin 1 → ℝ)) ∘ finSumFinEquiv.symm =
          Fin.snoc p.val.val.2 0
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [finSumFinEquiv_symm_last]
        · simp [finSumFinEquiv_symm_apply_castSucc]
      have hmat : (includeDisk n N p).val.val.1.val = extendProjector p.val.val.1.val := rfl
      simp only [diskCoordinates]
      rw [hlen, hvec, hmat, extendProjector_smul, map_smul]

private theorem includeThom_mem_zeroSection_iff {n N : ℕ} (p : FiniteThom n (Fin N)) :
    includeThom n N p ∈ zeroSection n (N + 1) ↔ p ∈ zeroSection n N := by
  induction p using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl p =>
      cases p
      have hzero (K : ℕ) : basepoint onSphere ∉ zeroSection n K := by
        rintro ⟨z, hz, he⟩
        exact zeroDisk_not_onSphere hz ((diskClass_eq_basepoint_iff z).mp he)
      exact ⟨fun h => (hzero _ h).elim, fun h => (hzero _ h).elim⟩
    | inr p =>
      change diskClass onSphere (includeDisk n N p) ∈ zeroSection _ _ ↔
        diskClass onSphere p ∈ zeroSection _ _
      rw [diskClass_mem_zeroSection_iff, diskClass_mem_zeroSection_iff,
        ← squaredLength_eq_zero_iff, ← squaredLength_eq_zero_iff]
      exact iff_of_eq (congrArg (· = 0) (squaredLength_includeTotal n N p.val))

private theorem include_plane {n N : ℕ} (P : Grassmannian n N) :
    plane (coordinateInclusion n N P) = (plane P).map (appendZero N).toLinearMap := by
  ext w
  rw [UniversalBundle.memPlane]
  change extendProjector P.val *ᵥ w = w ↔ ∃ x ∈ plane P, appendZero N x = w
  have he (a b : Fin (N + 1) → ℝ) : a = b ↔ a ∘ finSumFinEquiv = b ∘ finSumFinEquiv :=
    ⟨fun h => congrArg (fun v => v ∘ finSumFinEquiv) h, fun h => by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply]
        using congrFun h (finSumFinEquiv.symm i)⟩
  rw [he]
  simp only [extendProjector, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero]
  change Sum.elim (P.val *ᵥ Fin.init w) (0 : Fin 1 → ℝ) = w ∘ finSumFinEquiv ↔ _
  have hlast : finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin N ⊕ Fin 1) = Fin.last N := by
    apply Fin.ext
    simp [finSumFinEquiv_apply_right]
  constructor
  · intro h
    have hw : w (Fin.last N) = 0 := by
      simpa [Function.comp_apply, hlast] using (congrFun h (.inr (0 : Fin 1))).symm
    refine ⟨Fin.init w, (UniversalBundle.memPlane _ _).mpr ?_, ?_⟩
    · exact funext (fun i => congrFun h (.inl i))
    · rw [appendZero_apply, ← hw, Fin.snoc_init_self]
  · rintro ⟨x, hx, rfl⟩
    rw [appendZero_apply, Fin.init_snoc, (UniversalBundle.memPlane _ _).mp hx]
    funext j
    cases j with
    | inl i =>
      change x i = Fin.snoc (α := fun _ => ℝ) x 0 i.castSucc
      simp
    | inr i =>
      have hi' : i = 0 := Subsingleton.elim _ _
      subst i
      simp [Function.comp_apply, hlast]

private noncomputable def finiteStageStep (n N : ℕ) :
    BasedMap (finiteThomStage n N) (finiteThomStage n (N + 1)) :=
  ⟨⟨includeThom n N, (UniversalBundle.continuousThomInclusion n N).1⟩, rfl⟩

/-- Enlarging the Grassmannian ambient coordinates of a transverse lift
preserves its smooth embedded zero set and includes its normal derivative
by the corresponding coordinate inclusion on the fiber. -/
private theorem transverseLift_step {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) :
    ∃ G : TransverseLift f, G.ambientDim = F.ambientDim + 1 ∧ G.preimage = F.preimage := by
  let N := F.ambientDim
  let v := mapLoop (finiteStageStep n N) F.loop
  have hv (x : Fin (d + n) → I) : v x = includeThom n N (F.loop x) := rfl
  have hlift (x) : finiteToUniversalThom n (N + 1) (v x) = f x :=
    (thomLimitStep n N (F.loop x)).trans (F.lifts x)
  have hzero : zeroLocus v = zeroLocus F.loop := by
    unfold zeroLocus
    congr 1
    ext x
    exact includeThom_mem_zeroSection_iff (F.loop x)
  have hcoord (x : Euclidean (d + n)) :
      coordinateMap v x = ((coordinateMap F.loop x).1,
        extendProjector (coordinateMap F.loop x).2.1,
        appendZero N (coordinateMap F.loop x).2.2) := coordinates_includeThom (F.loop (toCube x))
  obtain ⟨V, hV, hsub, hbase, hsmooth, hderiv⟩ := F.transverse
  have hD (x : Euclidean (d + n)) (hx : x ∈ V) :
      normalDerivative v x = (appendZero N).comp (normalDerivative F.loop x) := by
    have h := ((hsmooth.contDiffAt (hV.mem_nhds hx)).snd.snd.differentiableAt
      (by decide)).hasFDerivAt
    refine ((appendZero N).hasFDerivAt.comp x h).congr_of_eventuallyEq ?_ |>.fderiv
    exact Filter.Eventually.of_forall fun y => congrArg (fun c : ThomCoordinates (N + 1) => c.2.2) (hcoord y)
  have vt : IsTransverse v := by
    refine ⟨V, hV, hzero.symm ▸ hsub, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨(hbase x hx).1, ?_⟩
      intro h
      apply (hbase x hx).2
      exact (finiteToUniversal_closedEmbedding n N).injective
        ((F.lifts (toCube x)).trans ((hlift (toCube x)).symm.trans
          (congrArg (finiteToUniversalThom n (N + 1)) h)))
    · intro x hx
      have hc := hsmooth.contDiffAt (hV.mem_nhds hx)
      have hmat : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => extendProjector (coordinateMap F.loop y).2.1) x := by
        apply contDiffAt_pi.mpr
        intro i
        apply contDiffAt_pi.mpr
        intro j
        change ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Matrix.fromBlocks (coordinateMap F.loop y).2.1 0 0
          (0 : Matrix (Fin 1) (Fin 1) ℝ) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) x
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
        all_goals first | exact contDiffAt_const | exact contDiffAt_pi.mp (contDiffAt_pi.mp hc.snd.fst _) _
      have h := hc.fst.prodMk (hmat.prodMk ((appendZero N).contDiff.contDiffAt.comp x hc.snd.snd))
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord)).contDiffWithinAt
    · intro x hx
      rw [hzero] at hx
      obtain ⟨p, hp₀, hp, hr⟩ := hderiv x hx
      refine ⟨includeDisk n N p, ?_, ?_, ?_⟩
      · change (Sum.elim p.val.val.2 (0 : Fin 1 → ℝ)) ∘ finSumFinEquiv.symm = 0
        rw [hp₀]
        funext j
        change Sum.elim (0 : Fin N → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm j) = 0
        cases finSumFinEquiv.symm j <;> rfl
      · rw [hv, hp]
        rfl
      · rw [hD x (hsub hx)]
        change LinearMap.range ((appendZero N).toLinearMap.comp
          (normalDerivative F.loop x).toLinearMap) = plane (coordinateInclusion n N p.val.val.1)
        rw [LinearMap.range_comp, hr, include_plane]
  refine ⟨⟨N + 1, v, hlift, vt, F.preimage, F.carrier_eq.trans hzero.symm, ?_⟩, rfl, rfl⟩
  intro x
  rw [F.tangent_eq, hD _ (hsub (F.carrier_eq ▸ x.property))]
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h =>
    appendZero_injective N (h.trans (map_zero (appendZero N)).symm)⟩

/-- Enlarge a transverse lift to any larger finite ambient dimension,
keeping the same embedded preimage. -/
theorem transverseLift_enlarge {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) {K : ℕ} (h : F.ambientDim ≤ K) :
    ∃ G : TransverseLift f, G.ambientDim = K ∧ G.preimage = F.preimage := by
  induction K, h using Nat.le_induction with
  | base => exact ⟨F, rfl, rfl⟩
  | succ K _ ih =>
    obtain ⟨G, hG, hE⟩ := ih
    obtain ⟨G', hG', hE'⟩ := transverseLift_step G
    exact ⟨G', hG'.trans (congrArg (· + 1) hG), hE'.trans hE⟩

private noncomputable def finiteStageInclusion {n N K : ℕ} (h : N ≤ K) :
    BasedMap (finiteThomStage n N) (finiteThomStage n K) :=
  ⟨⟨advance (includeThom n) h,
    (isClosedEmbedding_advance (includeThom n) (closedEmbeddingIncludeThom n) h).continuous⟩,
    advanceThom_basepoint h⟩

private theorem cast_lift_inclusion {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) {K : ℕ} (h : F.ambientDim = K) (x : Fin (d + n) → I) :
    finiteToUniversalThom n K ((h ▸ F.loop : CubicalLoop (d + n) (finiteThomStage n K)) x) =
      f x := by
  subst K
  exact F.lifts x

/-- A homotopy between two transverse lifts can be taken in one common
finite stage with its endpoints the enlarged lifts. Both embedded
preimages, including their smooth structures, are preserved. -/
theorem exists_common_finite_homotopy {d n : ℕ} {f g : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : TransverseLift g) (h : GenLoop.Homotopic f g) :
    ∃ (K : ℕ) (F' : TransverseLift f) (G' : TransverseLift g)
      (hF : F'.ambientDim = K) (hG : G'.ambientDim = K),
      F'.preimage = F.preimage ∧ G'.preimage = G.preimage ∧
      GenLoop.Homotopic (hF ▸ F'.loop : CubicalLoop (d + n) (finiteThomStage n K))
        (hG ▸ G'.loop) := by
  obtain ⟨N, u, v, huv, hu, hv⟩ := exists_finite_homotopy_lift h
  let K := max N (max F.ambientDim G.ambientDim)
  have hNK : N ≤ K := le_max_left _ _
  obtain ⟨F', hF, hFE⟩ := transverseLift_enlarge F (K := K) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨G', hG, hGE⟩ := transverseLift_enlarge G (K := K) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hU : mapLoop (finiteStageInclusion hNK) u =
      (hF ▸ F'.loop : CubicalLoop (d + n) (finiteThomStage n K)) := by
    apply GenLoop.ext
    intro x
    exact (finiteToUniversal_closedEmbedding n K).injective
      (((advanceThom_universal hNK (u x)).trans (hu x)).trans (cast_lift_inclusion F' hF x).symm)
  have hV : mapLoop (finiteStageInclusion hNK) v =
      (hG ▸ G'.loop : CubicalLoop (d + n) (finiteThomStage n K)) := by
    apply GenLoop.ext
    intro x
    exact (finiteToUniversal_closedEmbedding n K).injective
      (((advanceThom_universal hNK (v x)).trans (hv x)).trans (cast_lift_inclusion G' hG x).symm)
  exact ⟨K, F', G', hF, hG, hFE, hGE, hU ▸ hV ▸ mapLoop_homotopic _ huv⟩

end FiniteStage

/-- A based cubical homotopy can be chosen to be constant on both time
collars while still fixing every spatial boundary face. -/
theorem exists_collared_homotopy {q : ℕ} {X : BasedSpace.{0}} {f g : CubicalLoop q X}
    (h : GenLoop.Homotopic f g) :
    ∃ H : f.val.HomotopyRel g.val (Cube.boundary (Fin q)),
      (∀ t : I, (t : ℝ) ≤ 1 / 4 → ∀ x, H (t, x) = f x) ∧
      (∀ t : I, 3 / 4 ≤ (t : ℝ) → ∀ x, H (t, x) = g x) := by
  obtain ⟨H⟩ := h
  let s (t : I) := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1 / 2)
  have hs : Continuous s := continuous_projIcc.comp (by fun_prop)
  have hs₀ (t : I) (ht : (t : ℝ) ≤ 1 / 4) : s t = 0 :=
    Set.projIcc_of_le_left zero_le_one (by linarith)
  have hs₁ (t : I) (ht : 3 / 4 ≤ (t : ℝ)) : s t = 1 :=
    Set.projIcc_of_right_le zero_le_one (by linarith)
  let H' : f.val.HomotopyRel g.val (Cube.boundary (Fin q)) :=
    { toContinuousMap := ⟨fun y => H (s y.1, y.2), H.toHomotopy.continuous.comp
        ((hs.comp continuous_fst).prodMk continuous_snd)⟩
      map_zero_left := fun x => by change H (s 0, x) = f x; rw [hs₀ 0 (by norm_num)]; exact H.apply_zero x
      map_one_left := fun x => by change H (s 1, x) = g x; rw [hs₁ 1 (by norm_num)]; exact H.apply_one x
      prop' := fun t x hx => H.prop (s t) x hx }
  exact ⟨H', fun t ht x => (congrArg (fun a => H (a, x)) (hs₀ t ht)).trans (H.apply_zero x),
    fun t ht x => (congrArg (fun a => H (a, x)) (hs₁ t ht)).trans (H.apply_one x)⟩


end JointGeometry.PT
