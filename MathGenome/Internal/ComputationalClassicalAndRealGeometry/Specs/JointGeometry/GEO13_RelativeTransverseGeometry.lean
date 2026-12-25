import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverse
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Topology Filter
open scoped ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open SmoothManifolds.TangentData SmoothManifolds.TransversePreimageData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open Specs.Geo06.TangentDifferential (differentialValue)

open scoped Matrix.Norms.Elementwise Module
open Matrix SmoothManifolds.FrameData SmoothManifolds.QuotientData

namespace JointGeometry.RelativeTransverse.GeometrySpecs

open UniversalBundle RelativeSmoothing

universe u

private theorem exists_openDisk_representative {n N : ℕ} (y : OpenDisk n N) :
    ∃ d : Disk n (Fin N), diskClass onSphere d = y.val ∧ squaredLength d.val.val.2 < 1 := by
  rcases y with ⟨y, hy⟩
  change y ≠ basepoint onSphere at hy
  revert hy
  refine Quot.inductionOn y ?_
  rintro (_ | d) h
  · exact (h rfl).elim
  · refine ⟨d, rfl, lt_of_le_of_ne d.property ?_⟩
    intro hd
    exact h (Quot.sound (show basedCollapseRel onSphere (.inr d) (.inl ()) from ⟨hd, trivial⟩))

/-- A disk representative of a point in the complement of the basepoint. -/
noncomputable def diskRepresentative {n N : ℕ} (y : OpenDisk n N) : Disk n (Fin N) :=
  (exists_openDisk_representative y).choose

theorem diskRepresentative_class {n N : ℕ} (y : OpenDisk n N) :
    diskClass onSphere (diskRepresentative y) = y.val :=
  (exists_openDisk_representative y).choose_spec.1

theorem diskRepresentative_interior {n N : ℕ} (y : OpenDisk n N) :
    squaredLength (diskRepresentative y).val.val.2 < 1 :=
  (exists_openDisk_representative y).choose_spec.2

private theorem squaredLength_project_le {n N : ℕ} (P : Grassmannian n N)
    (v : Fin N → ℝ) : squaredLength (P.val *ᵥ v) ≤ squaredLength v := by
  let w := P.val *ᵥ v
  have hw : P.val *ᵥ w = w := by
    dsimp [w]
    rw [mulVec_mulVec, P.property.2.1]
  have ho : w ⬝ᵥ (v - w) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, P.property.1, hw, sub_self]
  have hsum : squaredLength v =
      squaredLength w + squaredLength (v - w) + 2 * (w ⬝ᵥ (v - w)) := by
    simp only [squaredLength, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ho] at hsum
  linarith [squaredLength_nonneg (v - w)]

abbrev ParameterDisk (N : ℕ) := {v : Fin N → ℝ // squaredLength v < 1}

noncomputable def fiberDisplacement {N : ℕ} (u w : Fin N → ℝ) (t : unitInterval) : Fin N → ℝ :=
  u + ((t : ℝ) * (1 - squaredLength u) / 2) • w

private theorem squaredLength_displacement_lt {N : ℕ} (u w : Fin N → ℝ)
    (hu : squaredLength u < 1) (hw : squaredLength w < 1) (t : unitInterval) :
    squaredLength (fiberDisplacement u w t) < 1 := by
  let U : _root_.EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  let W : _root_.EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
  let a := (t : ℝ) * (1 - squaredLength u) / 2
  have hu' : ‖U‖ ^ 2 = squaredLength u := _root_.EuclideanSpace.real_norm_sq_eq U
  have hw' : ‖W‖ ^ 2 = squaredLength w := _root_.EuclideanSpace.real_norm_sq_eq W
  have hu₁ : ‖U‖ < 1 := by nlinarith [norm_nonneg U]
  have hw₁ : ‖W‖ < 1 := by nlinarith [norm_nonneg W]
  have ha₀ : 0 ≤ a := div_nonneg (mul_nonneg t.property.1 (sub_pos.mpr hu).le) (by norm_num)
  have ha₁ : a ≤ (1 - ‖U‖ ^ 2) / 2 := by
    dsimp [a]
    rw [hu']
    linarith [mul_le_mul_of_nonneg_right t.property.2 (sub_pos.mpr hu).le]
  have hsum : ‖U + a • W‖ ≤ ‖U‖ + a := by
    calc
      ‖U + a • W‖ ≤ ‖U‖ + ‖a • W‖ := norm_add_le _ _
      _ ≤ ‖U‖ + a := by
        rw [norm_smul, Real.norm_of_nonneg ha₀]
        linarith [mul_le_mul_of_nonneg_left hw₁.le ha₀]
  have hstrict : ‖U + a • W‖ < 1 := by
    linarith [sq_pos_of_pos (sub_pos.mpr hu₁)]
  have heq : squaredLength (fiberDisplacement u w t) = ‖U + a • W‖ ^ 2 :=
    (_root_.EuclideanSpace.real_norm_sq_eq (U + a • W)).symm
  rw [heq]
  nlinarith [norm_nonneg (U + a • W)]

/-- Translate by the ambient parameter projected into the same plane.
The factor vanishing at the sphere keeps the vector strictly in the disk. -/
noncomputable def perturbDisk {n N : ℕ} (y : OpenDisk n N) (t : unitInterval)
    (v : ParameterDisk N) : Disk n (Fin N) :=
  let d := diskRepresentative y
  let w := fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ v.val) t
  ⟨⟨(d.val.val.1, w), by
    simp only [w, fiberDisplacement, mulVec_add, mulVec_smul, d.val.property, mulVec_mulVec,
      d.val.val.1.property.2.1]⟩,
    (squaredLength_displacement_lt _ _ (diskRepresentative_interior y)
      ((squaredLength_project_le d.val.val.1 v.val).trans_lt v.property) t).le⟩

theorem perturbDisk_interior {n N : ℕ} (y : OpenDisk n N) (t : unitInterval)
    (v : ParameterDisk N) : squaredLength (perturbDisk y t v).val.val.2 < 1 :=
  squaredLength_displacement_lt _ _ (diskRepresentative_interior y)
    ((squaredLength_project_le (diskRepresentative y).val.val.1 v.val).trans_lt v.property) t

noncomputable def perturbOpenDisk {n N : ℕ} (y : OpenDisk n N) (t : unitInterval)
    (v : ParameterDisk N) : OpenDisk n N :=
  ⟨diskClass onSphere (perturbDisk y t v), fun h => by
    have hz := congrArg (fun q : FiniteThom n (Fin N) => (coordinates q).1) h
    change 1 - squaredLength (perturbDisk y t v).val.val.2 = 0 at hz
    exact (sub_pos.mpr (perturbDisk_interior y t v)).ne' hz⟩

def intervalProduct (t s : unitInterval) : unitInterval :=
  ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.property.1 s.property.1,
    (mul_le_mul_of_nonneg_right t.property.2 s.property.1).trans (by simpa using s.property.2)⟩

variable {M : Type} [TopologicalSpace M] {n N : ℕ}
  (f : C(M, FiniteThom n (Fin N))) {V : Set M}
  (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))

/-- The perturbation applied on the open region and extended by the
original map on its complement. -/
noncomputable def relativeFamily (z : ParameterDisk N × (unitInterval × M)) :
    FiniteThom n (Fin N) := by
  classical
  exact if h : z.2.2 ∈ V then
    (perturbOpenDisk ⟨f z.2.2, hv z.2.2 h⟩
      (intervalProduct z.2.1 (χ z.2.2)) z.1).val
  else f z.2.2

noncomputable def unflatten {N : ℕ}
    (p : Euclidean (Fintype.card (CoordIndex N))) : ThomCoordinates N :=
  let e := Fintype.equivFin (CoordIndex N)
  (p (e (.inl ())), (fun i j => p (e (.inr (.inl (i,j)))),
    fun i => p (e (.inr (.inr i)))))

noncomputable def displacementCoordinates {N : ℕ}
    (z : ThomCoordinates N × (ℝ × (Fin N → ℝ))) : ThomCoordinates N :=
  let a := z.1.1
  let P := a⁻¹ • z.1.2.1
  let u := a⁻¹ • z.1.2.2
  let w := u + (z.2.1 * a / 2) • (P *ᵥ z.2.2)
  let b := 1 - squaredLength w
  (b, b • P, b • w)

def isCompact_localZeroType : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [CompactSpace M]
    {n N : ℕ} (g : C(M, FiniteThom n (Fin N))) {V : Set M}
    (hV : g ⁻¹' zeroSection n N ⊆ V) (gV : V → OpenDisk n N)
    (hgV : ∀ x, (gV x).val = g x.val),
    IsCompact (gV ⁻¹' openZero n N)

def compact_transverse_preimageType : Prop :=
  ∀ {m k l : ℕ} {a b c : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (hTb : intrinsicBoundary T = ∅) (hRb : intrinsicBoundary R = ∅)
    (hSb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (hfull : ∀ x (hx : f x ∈ Z), TransverseAt S.smoothStructure.property.1.1
      T.smoothStructure.property.1.1 R.smoothStructure.property.1.1 f x hx)
    (hface : ∀ x (hx : f x.val ∈ Z), TransverseAt hSb.1
      T.smoothStructure.property.1.1 R.smoothStructure.property.1.1
      (fun q => f q.val) x hx)
    (hcompact : IsCompact (f ⁻¹' Z)),
    IsCompact (f ⁻¹' Z) ∧
    ∃ (P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z))
      (hP : IsSmoothEmbedding P S Subtype.val),
      intrinsicBoundary P = Subtype.val ⁻¹' intrinsicBoundary S ∧
      ((f ⁻¹' Z).Nonempty → (m - (k - l)) + (k - l) = m) ∧
      ∀ p : f ⁻¹' Z,
        let L := differentialValue S T f hf p.val
        let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
        let K := differentialValue P S Subtype.val hP.1 p
        ∃ e : (SmoothManifolds.QuotientData.QuotientFiber
            (E := fun _ : Unit => TangentSpace S p.val) (fun _ => LinearMap.range K) ()) ≃ₗ[ℝ]
            (SmoothManifolds.QuotientData.QuotientFiber
            (E := fun _ : Unit => TangentSpace T (f p.val)) (fun _ => LinearMap.range J) ()),
          ∀ v : TangentSpace S p.val,
            e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v)

def exists_perturbation_homotopyType : Prop :=
  ∀ {M : Type} [TopologicalSpace M]
    {n N : ℕ} (f : C(M, FiniteThom n (Fin N))) {V F : Set M}
    (hV : IsOpen V) (hf : f ⁻¹' zeroSection n N ⊆ V)
    (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V \ F) (v : ParameterDisk N),
    ∃ (g : C(M, FiniteThom n (Fin N))) (H : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t x, H (t, x) = relativeFamily f hv χ (v, t, x)) ∧
      (∀ (x : V), g x.val =
        (perturbOpenDisk ⟨f x.val, hv x.val x.property⟩
          (intervalProduct 1 (χ x.val)) v).val) ∧
      (∀ t : unitInterval, ∀ x : V, H (t, x.val) ≠ basepoint onSphere) ∧
      ∀ t : unitInterval, (fun x => H (t, x)) ⁻¹' zeroSection n N ⊆ V

def transverse_normal_bundleType : Prop :=
  ∀ {m k l : ℕ} {a b c : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothEmbedding R T Subtype.val) (hTb : intrinsicBoundary T = ∅)
    (P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z))
    (hP : IsSmoothEmbedding P S Subtype.val)
    (hquot : ∀ p : f ⁻¹' Z,
      let L := differentialValue S T f hf p.val
      let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
      let K := differentialValue P S Subtype.val hP.1 p
      ∃ e : (QuotientFiber (E := fun _ : Unit => TangentSpace S p.val)
          (fun _ => LinearMap.range K) ()) ≃ₗ[ℝ]
          (QuotientFiber (E := fun _ : Unit => TangentSpace T (f p.val))
          (fun _ => LinearMap.range J) ()),
        ∀ v : TangentSpace S p.val,
          e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v)),
    HasNormalIdentification S T R f hf P

def smooth_perturbOpenDiskType : Prop :=
  ∀ {n N m : ℕ} {b : ModelKind} {X : Type}
    [TopologicalSpace X] (S : SmoothManifold m b X) (B : BundleModels n N)
    (y : X → OpenDisk n N) (t : X → unitInterval) (v : X → ParameterDisk N)
    (hy : IsSmoothMap S B.total y)
    (ht : VectorSmooth S.smoothStructure.val (fun x => (t x : ℝ)))
    (hv : VectorSmooth S.smoothStructure.val (fun x => (v x : Fin N → ℝ))),
    IsSmoothMap S B.total (fun x => perturbOpenDisk (y x) (t x) (v x))

def select_perturbationType : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [CompactSpace M]
    {n N m : ℕ} {a q : ModelKind} (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) {V F : Set M}
    (S : SmoothManifold m a V) (hV : IsOpen V) (hf : f ⁻¹' zeroSection n N ⊆ V)
    (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V \ F)
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (Q : SmoothManifold (m + N) q (V × ParameterDisk N))
    (hQ : IsFamilyProduct S A Q)
    (hSb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val))
    (ε : ℝ) (hε : 0 < ε),
    let Φ : ParameterDisk N × V → OpenDisk n N := fun z =>
      perturbOpenDisk ⟨f z.2.val, hv z.2.val z.2.property⟩
        (intervalProduct 1 (χ z.2.val)) z.1
    IsSmoothMap Q B.total (fun z => Φ (z.2, z.1)) →
    (∀ z (hz : Φ (z.2, z.1) ∈ openZero n N),
      TransverseAt Q.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => Φ (y.2, y.1)) z hz) →
    (∀ (z : atlasBoundary Q.smoothStructure.val) (hz : Φ (z.val.2, z.val.1) ∈ openZero n N),
      TransverseAt hQb.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => Φ (y.val.2, y.val.1)) z hz) →
    ∃ (g : C(M, FiniteThom n (Fin N))) (H : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t : unitInterval, ∀ x : M,
        dist (coordinates (H (t, x))) (coordinates (f x)) < ε) ∧
      (∀ t : unitInterval, ∀ x : V, H (t, x.val) ≠ basepoint onSphere) ∧
      (∀ t : unitInterval, (fun x => H (t, x)) ⁻¹' zeroSection n N ⊆ V) ∧
      ∃ (gV : V → OpenDisk n N), (∀ x, (gV x).val = g x.val) ∧
        ∃ hg : IsSmoothMap S B.total gV, CompactPreimage S B.total B.zero gV hg

def smooth_productPerturbationType : Prop :=
  ∀ {n N m : ℕ} {a q : ModelKind} {X : Type}
    [TopologicalSpace X] (B : BundleModels n N)
    (S : SmoothManifold m a X)
    (E : SmoothManifold N .euclidean (Euclidean N))
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (ha : IsSmoothMap A E Subtype.val)
    (Q : SmoothManifold (m + N) q (X × ParameterDisk N)) (hQ : IsFamilyProduct S A Q)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (χ : X → unitInterval)
    (hχ : VectorSmooth S.smoothStructure.val (fun x => (χ x : ℝ))),
    IsSmoothMap Q B.total
      (fun z => perturbOpenDisk (f z.1) (intervalProduct 1 (χ z.1)) z.2)

def range_sup_eq_top_of_vertical_rankType : Prop :=
  ∀ {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (L : U →ₗ[ℝ] V) (D : V →ₗ[ℝ] W) (J : Submodule ℝ V)
    (hJ : J ≤ LinearMap.ker D)
    (hL : Module.finrank ℝ V - Module.finrank ℝ J ≤ Module.finrank ℝ (D.comp L).range),
    LinearMap.range L ⊔ J = ⊤

def scaledVector_parameter_derivativeType : Prop :=
  ∀ {n N : ℕ} (y : OpenDisk n N)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (v : ParameterDisk N)
    (hy : perturbOpenDisk y t v ∈ openZero n N),
    let d := diskRepresentative y
    let w := fun p => fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ p) t
    ∃ L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt (fun p => (1 - squaredLength (w p)) • w p) L v.val ∧
      LinearMap.range L.toLinearMap = plane d.val.val.1

def exists_squaredRelativeCutoffType : Prop :=
  ∀ {m n N : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold m a M) (f : C(M, FiniteThom n (Fin N)))
    {V F A : Set M} (hV : IsOpen V) (hF : IsClosed F) (hA : IsOpen A)
    (hK : f ⁻¹' zeroSection n N ⊆ V) (hFA : F ∩ f ⁻¹' zeroSection n N ⊆ A),
    ∃ (b : C(M, unitInterval)),
      SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
        (fun x => (b x : ℝ)) ∧
      (∀ x ∈ f ⁻¹' zeroSection n N \ A, b x = 1) ∧
      tsupport (fun x => (b x : ℝ)) ⊆ V \ F ∧
      ∃ χ : C(M, unitInterval),
        SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
          (fun x => (χ x : ℝ)) ∧ ∀ x, (b x : ℝ) = (χ x : ℝ) * (χ x : ℝ)

def intrinsicBoundary_openRestrictionType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold m a M) {V : Set M} (hV : IsOpen V)
    (R : SmoothManifold m a V)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV)),
    intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S

def coordinates_perturbOpenDiskType : Prop :=
  ∀ {n N : ℕ} (y : OpenDisk n N)
    (t : unitInterval) (v : ParameterDisk N),
    coordinates (perturbOpenDisk y t v).val =
      displacementCoordinates (coordinates y.val, t.val, v.val)

def continuous_diskRepresentativeType : Prop :=
  ∀ {n N : ℕ}, Continuous (diskRepresentative : OpenDisk n N → Disk n (Fin N))

def contDiff_unflattenType : Prop :=
  ∀ {N : ℕ}, ContDiff ℝ ∞ (unflatten (N := N))

def unflatten_flatCoordinatesType : Prop :=
  ∀ {n N : ℕ} (y : OpenDisk n N), unflatten (flatCoordinates y) = coordinates y.val

def contDiffOn_displacementCoordinatesType : Prop :=
  ∀ {N : ℕ}, ContDiffOn ℝ ∞ (displacementCoordinates (N := N)) {z | z.1.1 ≠ 0}

private abbrev typeOf {α : Sort*} (_ : α) := α

def diskRepresentativeType := typeOf (@diskRepresentative)
def ParameterDiskType := typeOf (@ParameterDisk)
def fiberDisplacementType := typeOf (@fiberDisplacement)
def perturbDiskType := typeOf (@perturbDisk)
def perturbOpenDiskType := typeOf (@perturbOpenDisk)
def intervalProductType := typeOf (@intervalProduct)
def relativeFamilyType := typeOf (@relativeFamily)
def unflattenType := typeOf (@unflatten)
def displacementCoordinatesType := typeOf (@displacementCoordinates)

end JointGeometry.RelativeTransverse.GeometrySpecs
