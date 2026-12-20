import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Frames
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.LocalAtTarget

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Core.Frames

open Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (Mat O)
open SmoothManifolds.ModelData
open InnerProductSpace
open scoped Matrix ContDiff

abbrev MetricFrame := @Geo0702.FrameData.MetricFrame
abbrev frameBasis := @Geo0702.FrameData.frameBasis
abbrev FrameTotal := @Geo0702.FrameData.FrameTotal
abbrev BundleOrientation := @Geo0702.FrameData.BundleOrientation
abbrev IsPositiveFrame := @Geo0702.FrameData.IsPositiveFrame

@[instance_reducible] private def innerCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x) : InnerProductSpace.Core ℝ V where
  inner := fun x y => g x y
  conj_inner_symm x y := hs y x
  re_inner_nonneg x := by
    change 0 ≤ g x x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le
  add_left x y z := by rw [map_add]; rfl
  smul_left x y s := by rw [map_smul]; rfl
  definite x h := by
    by_contra hn
    exact (hp x hn).ne' h

theorem metricFrameExists : metricFrameExistsType := by
  intro r V _ _ g b hs hp
  letI core : InnerProductSpace.Core ℝ V := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let ob := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  let e : Euclidean r ≃ₗ[ℝ] V :=
    (WithLp.linearEquiv 2 ℝ (Euclidean r)).symm.trans ob.repr.symm.toLinearEquiv
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  change inner ℝ (ob.repr.symm (WithLp.toLp 2 x)) (ob.repr.symm (WithLp.toLp 2 y)) = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem changeInitialFrame : changeInitialFrameType := by
  intro r V W _ _ _ _ e f
  let A := f.trans e.symm
  have he : f = A.trans e := by
    apply LinearEquiv.ext
    intro z
    exact (e.apply_symm_apply (f z)).symm
  refine ⟨A, ⟨he, ?_, ?_⟩, ?_⟩
  · intro T
    apply LinearEquiv.ext
    intro z
    exact congrArg T (LinearEquiv.congr_fun he z)
  · intro T
    apply LinearEquiv.ext
    intro z
    change f.symm (T (f z)) = A.symm (e.symm (T (e (A z))))
    change f.symm (T (f z)) = f.symm (e (e.symm (T (e (e.symm (f z))))))
    simp
  · intro C hC
    apply LinearEquiv.ext
    intro z
    exact e.injective ((LinearEquiv.congr_fun hC.1 z).symm.trans (LinearEquiv.congr_fun he z))

theorem orthogonalChange : orthogonalChangeType := by
  intro r V _ _ g e f
  let T : Euclidean r ≃ₗ[ℝ] Euclidean r := f.val.trans e.val.symm
  let A : Mat r := LinearMap.toMatrix' T.toLinearMap
  have hA (z : Euclidean r) : A *ᵥ z = T z := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hT (z : Euclidean r) : e.val (T z) = f.val z := e.val.apply_symm_apply _
  have hdot (x y : Euclidean r) : dotProduct (A *ᵥ x) (A *ᵥ y) = dotProduct x y := by
    rw [hA, hA, ← e.property, hT, hT, f.property]
  have hortho : A ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have h := hdot (Pi.single j 1) (Pi.single i 1)
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, dotProduct_comm, Matrix.one_apply, eq_comm, Pi.single_apply] using h
  refine ⟨⟨A, hortho⟩, fun z => by rw [hA, hT], ?_⟩
  intro C hC
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  apply e.val.injective
  rw [← hC, hA, hT]

section FrameMatrices

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  {g : LinearMap.BilinForm ℝ V}

private def transitionMatrix (e f : MetricFrame (r := r) g) : Mat r :=
  LinearMap.toMatrix' (f.val.trans e.val.symm).toLinearMap

private theorem transitionMatrix_mulVec (e f : MetricFrame (r := r) g) (z : Euclidean r) :
    transitionMatrix e f *ᵥ z = e.val.symm (f.val z) := by
  rw [← Matrix.toLin'_apply, transitionMatrix, Matrix.toLin'_toMatrix']
  rfl

private theorem transitionMatrix_eval (e f : MetricFrame (r := r) g) (z : Euclidean r) :
    e.val (transitionMatrix e f *ᵥ z) = f.val z := by
  rw [transitionMatrix_mulVec, LinearEquiv.apply_symm_apply]

private theorem transitionMatrix_mem (e f : MetricFrame (r := r) g) :
    transitionMatrix e f ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  obtain ⟨A, hA, _⟩ := orthogonalChange e f
  convert A.property using 1
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  exact e.val.injective ((transitionMatrix_eval e f z).trans (hA z))

private theorem transitionMatrix_one (e : MetricFrame (r := r) g) :
    transitionMatrix e e = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp [Matrix.toLin'_apply, transitionMatrix_mulVec]

private theorem transitionMatrix_mul (e f k : MetricFrame (r := r) g) :
    transitionMatrix e f * transitionMatrix f k = transitionMatrix e k := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, transitionMatrix_mulVec,
    LinearEquiv.apply_symm_apply]

private theorem transitionMatrix_mem_special (e f : MetricFrame (r := r) g)
    (h : (frameBasis e.val).orientation = (frameBasis f.val).orientation) :
    transitionMatrix e f ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨transitionMatrix_mem e f, ?_⟩
  let T := f.val.trans e.val.symm
  have hT : T.trans e.val = f.val := by
    apply LinearEquiv.ext
    intro z
    exact e.val.apply_symm_apply (f.val z)
  have hPos : 0 < (transitionMatrix e f).det := by
    rw [transitionMatrix, LinearMap.det_toMatrix']
    change 0 < LinearMap.det T.toLinearMap
    apply (Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos
      (Pi.basisFun ℝ (Fin r)) T).mp
    apply (Orientation.map (Fin r) e.val).injective
    rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_map]
    have hBasis : ((Pi.basisFun ℝ (Fin r)).map T).map e.val = frameBasis f.val := by
      ext i
      exact LinearEquiv.congr_fun hT _
    rw [hBasis]
    exact h.symm
  have hA := transitionMatrix_mem e f
  rw [Matrix.mem_orthogonalGroup_iff'] at hA
  have hSq := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hSq
  nlinarith

private theorem transitionMatrix_entry (e f : MetricFrame (r := r) g) (i j : Fin r) :
    transitionMatrix e f i j = g (e.val (Pi.single i 1)) (f.val (Pi.single j 1)) := by
  rw [← transitionMatrix_eval e f (Pi.single j 1), e.property]
  simp [Matrix.mulVec_single, single_dotProduct]

private def frameOfBasis (g : LinearMap.BilinForm ℝ V)
    (b : Module.Basis (Fin r) ℝ V) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) : MetricFrame (r := r) g := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  let e : Euclidean r ≃ₗ[ℝ] V :=
    (WithLp.linearEquiv 2 ℝ (Euclidean r)).symm.trans ob.repr.symm.toLinearEquiv
  refine ⟨b.equivFun.symm, ?_⟩
  have he : b.equivFun.symm = e := by
    apply LinearEquiv.symm_bijective.injective
    apply LinearEquiv.ext
    intro z
    funext i
    rfl
  rw [he]
  intro x y
  change inner ℝ (ob.repr.symm (WithLp.toLp 2 x)) (ob.repr.symm (WithLp.toLp 2 y)) = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

end FrameMatrices

section RightFrame

open Geo0702.FrameData

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  {g : LinearMap.BilinForm ℝ V}

private def rightFrame (e : MetricFrame (r := r) g) (A : O r) :
    MetricFrame (r := r) g := by
  let L : Euclidean r ≃ₗ[ℝ] Euclidean r := Matrix.toLin'OfInv
    (Matrix.mem_orthogonalGroup_iff' _ _ |>.mp A.property)
    (Matrix.mem_orthogonalGroup_iff _ _ |>.mp A.property)
  refine ⟨L.trans e.val, ?_⟩
  intro x y
  change g (e.val ((A : Mat r) *ᵥ x)) (e.val ((A : Mat r) *ᵥ y)) = _
  rw [e.property, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp A.property, Matrix.one_mulVec]
  exact dotProduct_comm _ _

private theorem rightFrame_apply (e : MetricFrame (r := r) g) (A : O r) (z : Euclidean r) :
    (rightFrame e A).val z = e.val ((A : Mat r) *ᵥ z) := rfl

private theorem rightFrame_mul (e : MetricFrame (r := r) g) (A D : O r) :
    rightFrame (rightFrame e A) D = rightFrame e (A * D) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  simp only [rightFrame_apply, Matrix.mulVec_mulVec]
  rfl

private theorem rightFrame_transition (e f : MetricFrame (r := r) g) :
    rightFrame e ⟨transitionMatrix e f, transitionMatrix_mem e f⟩ = f := by
  apply Subtype.ext
  apply LinearEquiv.ext
  exact transitionMatrix_eval e f

private theorem rightFrame_injective (e : MetricFrame (r := r) g) :
    Function.Injective (rightFrame e) := by
  intro A D h
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact e.val.injective (congrArg (fun t : MetricFrame (r := r) g => t.val z) h)

private theorem rightFrame_special (e : MetricFrame (r := r) g) (A : O r)
    (hA : (A : Mat r).det = 1) :
    (frameBasis (rightFrame e A).val).orientation = (frameBasis e.val).orientation := by
  let L : Euclidean r ≃ₗ[ℝ] Euclidean r := Matrix.toLin'OfInv
    (Matrix.mem_orthogonalGroup_iff' _ _ |>.mp A.property)
    (Matrix.mem_orthogonalGroup_iff _ _ |>.mp A.property)
  have hL : 0 < LinearMap.det L.toLinearMap := by
    change 0 < LinearMap.det (Matrix.toLin' (A : Mat r))
    rw [LinearMap.det_toLin', hA]
    exact zero_lt_one
  have he := (Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos
    (Pi.basisFun ℝ (Fin r)) L).mpr hL
  have hh := congrArg (Orientation.map (Fin r) e.val) he
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_map] at hh
  have hBasis : frameBasis (rightFrame e A).val = ((Pi.basisFun ℝ (Fin r)).map L).map e.val := by
    ext i
    rfl
  rw [hBasis]
  exact hh

end RightFrame

section GramSchmidt

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.FrameData
open scoped Topology

universe u w
variable {r : ℕ} {V : Type w} [AddCommGroup V] [Module ℝ V]
  (g : LinearMap.BilinForm ℝ V) (hs : ∀ x y, g x y = g y x)
  (hp : ∀ x ≠ 0, 0 < g x x) (b : Module.Basis (Fin r) ℝ V)

private def gramVector (i : Fin r) : V :=
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  gramSchmidt ℝ b i

private theorem gramVector_ne_zero (i : Fin r) : gramVector g hs hp b i ≠ 0 := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  exact gramSchmidt_ne_zero i b.linearIndependent

private theorem gramVector_eq (i : Fin r) :
    gramVector g hs hp b i = b i - ∑ j ∈ Finset.Iio i,
      (g (gramVector g hs hp b j) (b i) /
        g (gramVector g hs hp b j) (gramVector g hs hp b j)) • gramVector g hs hp b j := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  change gramSchmidt ℝ b i = _
  apply eq_sub_iff_add_eq.mpr
  conv_rhs => rw [gramSchmidt_def'' ℝ b i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖gramSchmidt ℝ b j‖ ^ 2 = g (gramVector g hs hp b j) (gramVector g hs hp b j) :=
    norm_sq_eq_re_inner (𝕜 := ℝ) _
  change ((g (gramVector g hs hp b j)) (b i) /
    (g (gramVector g hs hp b j)) (gramVector g hs hp b j)) • gramVector g hs hp b j =
    ((g (gramVector g hs hp b j)) (b i) / ‖gramSchmidt ℝ b j‖ ^ 2) • gramVector g hs hp b j
  rw [hn]

private def normalizedBasis : Module.Basis (Fin r) ℝ V :=
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  (gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis

private theorem normalizedBasis_ortho (i j : Fin r) :
    g (normalizedBasis g hs hp b i) (normalizedBasis g hs hp b j) = if i = j then 1 else 0 := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  exact (orthonormal_iff_ite.mp
    (gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).orthonormal) i j

private theorem normalizedBasis_apply (i : Fin r) :
    normalizedBasis g hs hp b i =
      (Real.sqrt (g (gramVector g hs hp b i) (gramVector g hs hp b i)))⁻¹ •
        gramVector g hs hp b i := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  change gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b i = _
  have hn : gramSchmidt ℝ b i ≠ 0 := gramSchmidt_ne_zero i b.linearIndependent
  have hnorm : gramSchmidtNormed ℝ b i ≠ 0 := by
    simp [gramSchmidtNormed, norm_ne_zero_iff.mpr hn, hn]
  rw [gramSchmidtOrthonormalBasis_apply _ hnorm]
  rfl

private theorem normalizedBasis_orientation :
    (normalizedBasis g hs hp b).orientation = b.orientation := by
  letI core := innerCore g hs hp
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  rw [Module.Basis.orientation_eq_iff_det_pos]
  let ob := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  change 0 < ob.toBasis.det b
  rw [gramSchmidtOrthonormalBasis_det]
  apply Finset.prod_pos
  intro i _
  have hn : gramSchmidt ℝ b i ≠ 0 := gramSchmidt_ne_zero i b.linearIndependent
  have hnorm : gramSchmidtNormed ℝ b i ≠ 0 := by
    simp [gramSchmidtNormed, norm_ne_zero_iff.mpr hn, hn]
  change 0 < inner ℝ (ob i) (b i)
  rw [show ob i = gramSchmidtNormed ℝ b i from gramSchmidtOrthonormalBasis_apply _ hnorm]
  suffices he : inner ℝ (gramSchmidt ℝ b i) (b i) =
      inner ℝ (gramSchmidt ℝ b i) (gramSchmidt ℝ b i) by
    rw [gramSchmidtNormed, real_inner_smul_left, he, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  conv_lhs => rw [gramSchmidt_def' ℝ b i]
  rw [inner_add_right, inner_sum]
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  rw [Submodule.starProjection_singleton, inner_smul_right,
    gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hj).ne', mul_zero]

end GramSchmidt

section LocalSmoothness

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.FrameData
open scoped Topology

universe u v w
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private theorem smoothMetric_apply {g : SmoothFiberMetric B}
    {i : ι} {p : U} (hi : p.val ∈ B.baseSet i)
    {s t : (x : U) → E x.val}
    (hs : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (SmoothManifolds.Frames.sectionCoordinates B U i s) p)
    (ht : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (SmoothManifolds.Frames.sectionCoordinates B U i t) p) :
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => g.form x.val (s x) (t x)) p := by
  let α := SmoothManifolds.Frames.sectionCoordinates B U i s
  let β := SmoothManifolds.Frames.sectionCoordinates B U i t
  let γ (j k : Fin r) (x : M) := g.form x ((B.trivialization i).symm x (Pi.single j 1))
    ((B.trivialization i).symm x (Pi.single k 1))
  have hγ (j k : Fin r) : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x : U => γ j k x.val) p := by
    have h := g.smooth i j k p.val hi
    refine ⟨h.1.comp continuous_subtype_val.continuousAt, ?_⟩
    rintro _ ⟨hne, c, hc, rfl⟩ hp
    have hpc : p.val ∈ c.source := by simpa using hp
    obtain ⟨W, hW, hpW, F, hF, hEq⟩ := h.2 c hc hpc
    exact ⟨W, hW, hpW, F, hF, hEq.comp_tendsto continuous_subtype_val.continuousAt⟩
  have hsum : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x : U => ∑ j, ∑ k, α x j * β x k * γ j k x.val) p := by
    refine VectorSmoothAt.sum (fun j => VectorSmoothAt.sum (fun k => ?_))
    have hj : VectorSmoothAt _ (fun x => α x j) p :=
      hs.postcomp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).contDiff
    have hk : VectorSmoothAt _ (fun x => β x k) p :=
      ht.postcomp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) k).contDiff
    exact (((hj.prod hk).postcomp (contDiff_fst.mul contDiff_snd)).prod (hγ j k)).postcomp
      (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  have hOpen : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
    (B.trivialization i).open_baseSet
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hi)]
    with x hx
  have hx' : x.val ∈ B.baseSet i := hx
  let L := B.fiberCoordinates i x.val hx'
  have expand (v : E x.val) : v =
      ∑ j : Fin r, L v j • (B.trivialization i).symm x.val (Pi.single j 1) := by
    have h := congrArg L.symm (((Pi.basisFun ℝ (Fin r)).sum_repr (L v)).symm)
    change L.symm (L v) = _ at h
    rw [L.symm_apply_apply] at h
    simpa [L, Pi.basisFun_apply, map_sum, map_smul] using h
  rw [expand (s x), expand (t x)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change L (s x) k * L (t x) j * γ k j x.val =
    L (t x) j * (L (s x) k * γ k j x.val)
  ring

private theorem gramSection_smoothAt (g : SmoothFiberMetric B) (b : LocalFrame B U hU)
    {i : ι} {p : U} (hi : p.val ∈ B.baseSet i) (j : Fin r) :
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (SmoothManifolds.Frames.sectionCoordinates B U i (fun x =>
        gramVector (g.form x.val) (g.symmetric x.val) (g.positive x.val) (b.basis x) j)) p := by
  let s (j : Fin r) (x : U) := gramVector (g.form x.val) (g.symmetric x.val)
    (g.positive x.val) (b.basis x) j
  let coord := SmoothManifolds.Frames.sectionCoordinates B U i
  change VectorSmoothAt _ (coord (s j)) p
  refine (wellFounded_lt (α := Fin r)).induction (C := fun k =>
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) (coord (s k)) p) j ?_
  intro j ih
  let b_j (x : U) := b.basis x j
  have hb : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) (coord b_j) p := by
    have h : b_j = b.section_ j := funext (fun x => b.basis_eq x j)
    rw [h]
    exact SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU i _ p hi (b.smooth j p)
  let I := ↥(Finset.Iio j)
  let q (k : I) (x : U) := g.form x.val (s k.val x) (s k.val x)
  let t (k : I) (x : U) := (g.form x.val (s k.val x) (b_j x) / q k x) • coord (s k.val) x
  have ht : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x => ∑ k : I, t k x) p := by
    apply VectorSmoothAt.sum
    intro k
    have hk := ih k.val (Finset.mem_Iio.mp k.property)
    have hd := smoothMetric_apply (g := g) hi hk hk
    have hn := smoothMetric_apply (g := g) hi hk hb
    have hq : q k p ≠ 0 :=
      (g.positive p.val _ (gramVector_ne_zero _ _ _ _ _)).ne'
    have hinv : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (fun x => (q k x)⁻¹) p :=
      hd.postcompOn isClosed_singleton.isOpen_compl hq (contDiffOn_inv ℝ)
    have hdiv := (hn.prod hinv).postcomp (contDiff_fst.mul contDiff_snd)
    exact (hdiv.prod hk).postcomp (by simpa [t, div_eq_mul_inv] using
      (contDiff_fst.smul contDiff_snd :
        ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Euclidean r => z.1 • z.2)))
  apply ((hb.prod ht).postcomp (contDiff_fst.sub contDiff_snd)).congr
  have hOpen : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
    (B.trivialization i).open_baseSet
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hi)]
    with x hx
  have hx' : x.val ∈ B.baseSet i := hx
  let L := B.fiberCoordinates i x.val hx'
  change L (b_j x) - (∑ k : I, (g.form x.val (s k.val x) (b_j x) / q k x) • L (s k.val x))
    = L (s j x)
  simp only [s, q, b_j, gramVector_eq _ _ _ _ j, map_sub, map_sum, map_smul]
  congr 1
  exact Finset.sum_coe_sort (Finset.Iio j)
    (fun k : Fin r => (g.form x.val (s k x) (b_j x) /
      g.form x.val (s k x) (s k x)) • L (s k x))

theorem localOrthonormalFrame : localOrthonormalFrameType := by
  intro n r a M _ S ι E _ _ _ B g U hU b
  let e (x : U) := normalizedBasis (g.form x.val) (g.symmetric x.val) (g.positive x.val) (b.basis x)
  refine ⟨⟨fun j x => e x j, e, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro j x
    obtain ⟨i, hi⟩ := B.covers x.val
    apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates B U hU i _ x hi
    let s (y : U) := gramVector (g.form y.val) (g.symmetric y.val) (g.positive y.val) (b.basis y) j
    let q (y : U) := g.form y.val (s y) (s y)
    have hs := gramSection_smoothAt g b hi j
    have hq := smoothMetric_apply (g := g) hi hs hs
    have hx : 0 < q x := g.positive x.val _ (gramVector_ne_zero _ _ _ _ _)
    have hroot : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (fun y => Real.sqrt (q y)) x :=
      hq.postcompOn isOpen_Ioi hx (contDiffOn_id.sqrt (fun _ hy => ne_of_gt hy))
    have hinv : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (fun y => (Real.sqrt (q y))⁻¹) x :=
      hroot.postcompOn isClosed_singleton.isOpen_compl (Real.sqrt_pos.2 hx).ne' (contDiffOn_inv ℝ)
    apply ((hinv.prod hs).postcomp (contDiff_fst.smul contDiff_snd)).congr
    have hOpen : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
      (B.trivialization i).open_baseSet
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hi)]
      with y hy
    have hy' : y.val ∈ B.baseSet i := hy
    let L := B.fiberCoordinates i y.val hy'
    change (Real.sqrt (q y))⁻¹ • L (s y) = L (e y j)
    rw [normalizedBasis_apply, map_smul]
  · intro x
    exact ⟨normalizedBasis_ortho _ _ _ _, normalizedBasis_orientation _ _ _ _⟩

end LocalSmoothness


section FrameOverlaps

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.FrameData
open scoped Topology Matrix.Norms.Elementwise

universe u v w
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U V : Set M} {hU : IsOpen U} {hV : IsOpen V}

private def restrictLocalFrame (b : LocalFrame B U hU) (hVU : V ⊆ U) : LocalFrame B V hV := by
  let j : V → U := fun x => ⟨x.val, hVU x.property⟩
  have hcont : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨fun i x => b.section_ i (j x), fun x => b.basis (j x),
    fun x i => b.basis_eq (j x) i, ?_⟩
  intro i x
  have hb := b.smooth i (j x)
  refine ⟨hb.1.comp hcont.continuousAt, ?_⟩
  rintro _ ⟨hVne, c, hc, rfl⟩ k hk hx hx'
  let d := c.subtypeRestr (s := ⟨U, hU⟩) ⟨j x⟩
  have hd : d ∈ openSubsetAtlas S.smoothStructure.val U hU := ⟨⟨j x⟩, c, hc, rfl⟩
  have hdx : j x ∈ d.source := by
    simpa [d, j] using hx
  obtain ⟨K, hK, hxK, F, hF, hEq⟩ := hb.2 d hd k hk hdx hx'
  exact ⟨K, hK, hxK, F, hF, hEq.comp_tendsto hcont.continuousAt⟩

private theorem overlapMatrix_smooth (g : SmoothFiberMetric B) (b c : LocalFrame B U hU)
    (hb : ∀ x i j, g.form x.val (b.basis x i) (b.basis x j) = if i = j then 1 else 0)
    (hc : ∀ x i j, g.form x.val (c.basis x i) (c.basis x j) = if i = j then 1 else 0) :
    VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU) (fun x =>
      transitionMatrix (frameOfBasis (g.form x.val) (b.basis x)
        (g.symmetric x.val) (g.positive x.val) (hb x))
        (frameOfBasis (g.form x.val) (c.basis x) (g.symmetric x.val) (g.positive x.val) (hc x))) := by
  intro x
  obtain ⟨i, hi⟩ := B.covers x.val
  apply VectorSmoothAt.pi
  intro j
  apply VectorSmoothAt.pi
  intro k
  have hb' := SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU i _ x hi (b.smooth j x)
  have hc' := SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU i _ x hi (c.smooth k x)
  apply (smoothMetric_apply (g := g) hi hb' hc').congr
  apply Eventually.of_forall
  intro p
  change _ = transitionMatrix (frameOfBasis (g.form p.val) (b.basis p) _ _ (hb p))
    (frameOfBasis (g.form p.val) (c.basis p) _ _ (hc p)) j k
  rw [transitionMatrix_entry]
  change g.form p.val (b.section_ j p) (c.section_ k p) =
    g.form p.val ((b.basis p).equivFun.symm (Pi.single j 1))
      ((c.basis p).equivFun.symm (Pi.single k 1))
  rw [← b.basis_eq, ← c.basis_eq]
  have hb_eq : (b.basis p) j = (b.basis p).equivFun.symm (Pi.single j 1) := by
    apply (b.basis p).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext l
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hc_eq : (c.basis p) k = (c.basis p).equivFun.symm (Pi.single k 1) := by
    apply (c.basis p).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext l
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [← hb_eq, ← hc_eq]

end FrameOverlaps

section SmoothGroups

open SmoothManifolds (exists_productCoordinates productAtlas_isContDiffAtlas
  subset_maximalExtension maximalExtension_isContDiffAtlas manifoldContDiff_maximalExtension_iff
  manifoldContDiffAt_iff_oneChart productChart_source)
open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ProductData
  SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal
open scoped Topology

universe u
variable {G : Type u} [TopologicalSpace G] [Group G] {d : ℕ}
  (L : SmoothManifold d .euclidean G) (χ : G → ModelChart d .euclidean G)

/-- The Euclidean model with its redundant membership in the whole space. -/
private def modelPoint (x : Euclidean d) : ModelSpace d .euclidean := ⟨x, mem_univ x⟩

private theorem modelPoint_continuous :
    Continuous (modelPoint : Euclidean d → ModelSpace d .euclidean) :=
  continuous_id.subtype_mk _

private def groupOfCharts
    (center : ∀ g : G, g ∈ (χ g).source)
    (hAtlas : L.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (range χ))
    (hA : IsContDiffAtlas (⊤ : ℕ∞) (range χ))
    (cmul : Continuous (fun xy : G × G => xy.1 * xy.2))
    (cinv : Continuous (fun x : G => x⁻¹))
    (hmul : ∀ (g h k : G) (x y : ModelSpace d .euclidean),
      x ∈ (χ g).target → y ∈ (χ h).target → (χ g).symm x * (χ h).symm y ∈ (χ k).source →
      ContDiffAt ℝ ∞ (fun z : Euclidean d × Euclidean d =>
        (χ k ((χ g).symm (modelPoint z.1) * (χ h).symm (modelPoint z.2))).val) (x.val, y.val))
    (hinv : ∀ (g h : G) (x : ModelSpace d .euclidean),
      x ∈ (χ g).target → ((χ g).symm x)⁻¹ ∈ (χ h).source →
      ContDiffAt ℝ ∞ (fun z : Euclidean d =>
        (χ h (((χ g).symm (modelPoint z))⁻¹)).val) x.val) :
    LieGroupStructure L := by
  let K : ProductCoordinates d .euclidean d .euclidean .euclidean :=
    (exists_productCoordinates (Or.inl rfl)).some
  let Z := principalProduct L L K
  refine ⟨K, Z.manifold, Z.atlas_eq, ?_, ?_⟩
  · change ManifoldContDiff (⊤ : ℕ∞) Z.manifold.smoothStructure.val L.smoothStructure.val _
    rw [Z.atlas_eq, hAtlas]
    have hPmax := productAtlas_isContDiffAtlas K (⊤ : ℕ∞) _ _
      (maximalExtension_isContDiffAtlas hA) (maximalExtension_isContDiffAtlas hA)
    apply (manifoldContDiff_maximalExtension_iff _ _ _ hPmax hA _).mpr
    intro p
    have h₁ : χ p.1 ∈ maximalExtension (⊤ : ℕ∞) (range χ) :=
      subset_maximalExtension hA (mem_range_self p.1)
    have h₂ : χ p.2 ∈ maximalExtension (⊤ : ℕ∞) (range χ) :=
      subset_maximalExtension hA (mem_range_self p.2)
    let k := p.1 * p.2
    let e := productChart K (χ p.1) (χ p.2)
    apply (manifoldContDiffAt_iff_oneChart _ _ _ hPmax hA _ p).mpr
    refine ⟨cmul.continuousAt, e, ⟨χ p.1, h₁, χ p.2, h₂, rfl⟩, χ k, mem_range_self k,
      ?_, center k, ?_⟩
    · rw [productChart_source]
      exact ⟨center _, center _⟩
    let W : Set (Euclidean d × Euclidean d) :=
      (fun z => modelPoint z.1) ⁻¹' (χ p.1).target ∩
      (fun z => modelPoint z.2) ⁻¹' (χ p.2).target
    have hW : IsOpen W := ((χ p.1).open_target.preimage
      (modelPoint_continuous.comp continuous_fst)).inter ((χ p.2).open_target.preimage
      (modelPoint_continuous.comp continuous_snd))
    let prodParam (z : Euclidean d × Euclidean d) :=
      (χ p.1).symm (modelPoint z.1) * (χ p.2).symm (modelPoint z.2)
    have hprod : ContinuousOn prodParam W := by
      have h₁ : ContinuousOn (fun z : Euclidean d × Euclidean d =>
          (χ p.1).symm (modelPoint z.1)) W :=
        (χ p.1).continuousOn_symm.comp (modelPoint_continuous.comp continuous_fst).continuousOn
          (fun _ hz => hz.1)
      have h₂ : ContinuousOn (fun z : Euclidean d × Euclidean d =>
          (χ p.2).symm (modelPoint z.2)) W :=
        (χ p.2).continuousOn_symm.comp (modelPoint_continuous.comp continuous_snd).continuousOn
          (fun _ hz => hz.2)
      exact cmul.comp_continuousOn (h₁.prodMk h₂)
    let U := W ∩ prodParam ⁻¹' (χ k).source
    have hU := hprod.isOpen_inter_preimage hW (χ k).open_source
    refine ⟨K.linearEquiv.symm ⁻¹' U, hU.preimage K.linearEquiv.symm.continuous, ?_,
      fun z => (χ k (prodParam (K.linearEquiv.symm z))).val, ?_, ?_⟩
    · change K.linearEquiv.symm (K.linearEquiv (((χ p.1) p.1).val, ((χ p.2) p.2).val)) ∈ U
      rw [K.linearEquiv.symm_apply_apply]
      refine ⟨⟨(χ p.1).map_source (center _), (χ p.2).map_source (center _)⟩, ?_⟩
      change (χ p.1).symm ((χ p.1) p.1) * (χ p.2).symm ((χ p.2) p.2) ∈ (χ k).source
      rw [(χ p.1).left_inv (center _), (χ p.2).left_inv (center _)]
      exact center _
    · intro z hz
      exact ((hmul p.1 p.2 k (modelPoint (K.linearEquiv.symm z).1)
        (modelPoint (K.linearEquiv.symm z).2) hz.1.1 hz.1.2 hz.2).comp z
        K.linearEquiv.symm.contDiff.contDiffAt).contDiffWithinAt
    · change (fun q : G × G => (χ k (prodParam
        (K.linearEquiv.symm (K.linearEquiv (((χ p.1) q.1).val, ((χ p.2) q.2).val))))).val)
          =ᶠ[𝓝 p] fun q => (χ k (q.1 * q.2)).val
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((χ p.1).open_source.mem_nhds (center _)),
        continuous_snd.continuousAt.preimage_mem_nhds
          ((χ p.2).open_source.mem_nhds (center _))] with q hq₁ hq₂
      rw [K.linearEquiv.symm_apply_apply]
      change (χ k ((χ p.1).symm ((χ p.1) q.1) * (χ p.2).symm ((χ p.2) q.2))).val = _
      rw [(χ p.1).left_inv hq₁, (χ p.2).left_inv hq₂]
  · change ManifoldContDiff (⊤ : ℕ∞) L.smoothStructure.val L.smoothStructure.val _
    rw [hAtlas]
    apply (manifoldContDiff_maximalExtension_iff _ _ _ hA hA _).mpr
    intro p
    let k := p⁻¹
    apply (manifoldContDiffAt_iff_oneChart _ _ _ hA hA _ p).mpr
    refine ⟨cinv.continuousAt, χ p, mem_range_self p, χ k, mem_range_self k,
      center _, center _, ?_⟩
    let W := modelPoint ⁻¹' (χ p).target
    have hW := (χ p).open_target.preimage modelPoint_continuous
    let invParam (z : Euclidean d) := ((χ p).symm (modelPoint z))⁻¹
    have hInv : ContinuousOn invParam W :=
      cinv.comp_continuousOn ((χ p).continuousOn_symm.comp modelPoint_continuous.continuousOn
        (fun _ hz => hz))
    let U := W ∩ invParam ⁻¹' (χ k).source
    refine ⟨U, hInv.isOpen_inter_preimage hW (χ k).open_source, ?_,
      fun z => (χ k (invParam z)).val, ?_, ?_⟩
    · refine ⟨(χ p).map_source (center p), ?_⟩
      change ((χ p).symm ((χ p) p))⁻¹ ∈ (χ k).source
      rw [(χ p).left_inv (center _)]
      exact center _
    · intro z hz
      exact (hinv p k (modelPoint z) hz.1 hz.2).contDiffWithinAt
    · filter_upwards [(χ p).open_source.mem_nhds (center p)] with y hy
      change (χ k (((χ p).symm ((χ p) y))⁻¹)).val = _
      rw [(χ p).left_inv hy]

open Specs.Geo0702.Core.OrthogonalGroup (CayleyGroupAtlas dim uncayley)
open SmoothManifolds (contDiffCompatible_symm contDiffCompatible_of_germs
  maximalExtension_isMaximal transportAtlas_isContDiffAtlas transportAtlas_maps
  mem_transportedChart_source)

private theorem cayleyAtlas_compatible {r : ℕ} {J : Submonoid (Mat r)} [Group ↥J]
    (C : CayleyGroupAtlas r J) : IsContDiffAtlas (⊤ : ℕ∞) (range C.chart) := by
  let A := C.manifold.smoothStructure.val
  have hA : IsMaximalContDiffAtlas (⊤ : ℕ∞) A := C.manifold.smoothStructure.property
  have hsub : range C.chart ⊆ A := by
    intro c hc
    have hcompat (e : ModelChart (dim r) .euclidean ↥J) (he : e ∈ A) :
        ContDiffCompatible (⊤ : ℕ∞) c e := by
      have he' : e ∈ maximalExtension (⊤ : ℕ∞) (range C.chart) := C.maximal_eq ▸ he
      exact contDiffCompatible_symm (he' c hc)
    have hinsert : IsContDiffAtlas (⊤ : ℕ∞) (insert c A) := by
      refine ⟨fun p => ?_, ?_⟩
      · obtain ⟨e, he, hp⟩ := hA.1.1 p
        exact ⟨e, mem_insert_of_mem _ he, hp⟩
      · intro e he k hk
        rcases mem_insert_iff.mp he with he | he
        · subst e
          rcases mem_insert_iff.mp hk with hk | hk
          · subst k
            apply contDiffCompatible_of_germs <;>
                exact fun _ _ _ => ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id,
                  Eventually.of_forall (fun _ => rfl)⟩
          · exact hcompat k hk
        · rcases mem_insert_iff.mp hk with hk | hk
          · subst k
            exact contDiffCompatible_symm (hcompat e he)
          · exact hA.1.2 e he k hk
    have hEq := hA.2 _ hinsert (subset_insert c A)
    exact hEq ▸ mem_insert c A
  exact ⟨fun x => ⟨C.chart x, mem_range_self x, C.center x⟩,
    fun c hc d hd => hA.1.2 c (hsub hc) d (hsub hd)⟩

private def LiftedCayleyGroup {r : ℕ} {J : Submonoid (Mat r)} [Group ↥J]
    (C : CayleyGroupAtlas r J) : Type u :=
  Σ L : SmoothManifold (dim r) .euclidean (ULift.{u} ↥J),
    {_H : LieGroupStructure L //
      IsSmoothMap L C.manifold ULift.down ∧ IsSmoothMap C.manifold L ULift.up}

private def liftCayleyGroup {r : ℕ} {J : Submonoid (Mat r)} [grp : Group ↥J]
    (C : CayleyGroupAtlas r J)
    (hmul : ∀ x y : ↥J, @Mul.mul _ grp.toMulOneClass.toMulOne.toMul x y =
      @Mul.mul _ J.mul x y) : LiftedCayleyGroup.{u} C := by
  let e : ↥J ≃ₜ ULift.{u} ↥J := Homeomorph.ulift.symm
  let χ (p : ULift.{u} ↥J) := e.symm.toOpenPartialHomeomorph.trans (C.chart p.down)
  have hRange : range χ = SmoothManifolds.transportAtlas e (range C.chart) := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨C.chart p.down, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨ULift.up p, rfl⟩
  have hC := cayleyAtlas_compatible C
  have hχ : IsContDiffAtlas (⊤ : ℕ∞) (range χ) :=
    hRange.symm ▸ transportAtlas_isContDiffAtlas _ _ e hC
  let _ : T2Space ↥J := C.manifold.topologicalManifold.hausdorff
  let _ : SecondCountableTopology ↥J := C.manifold.topologicalManifold.secondCountable
  let L : SmoothManifold (dim r) .euclidean (ULift.{u} ↥J) :=
    ⟨⟨e.t2Space, e.symm.secondCountableTopology, _, hχ.1⟩, ⟨_, maximalExtension_isMaximal hχ⟩⟩
  have hm := transportAtlas_maps (⊤ : ℕ∞) _ e hC
  rw [← hRange] at hm
  have hup := (manifoldContDiff_maximalExtension_iff _ _ _ hC hχ _).2 hm.1
  have hdown := (manifoldContDiff_maximalExtension_iff _ _ _ hχ hC _).2 hm.2
  change ManifoldContDiff (⊤ : ℕ∞) (maximalExtension (⊤ : ℕ∞) (range C.chart))
    L.smoothStructure.val e at hup
  change ManifoldContDiff (⊤ : ℕ∞) L.smoothStructure.val
    (maximalExtension (⊤ : ℕ∞) (range C.chart)) e.symm at hdown
  rw [← C.maximal_eq] at hup hdown
  have htarget (p : ULift.{u} ↥J) :
      (χ p).target = (C.chart p.down).target := by
    simp [χ]
  refine ⟨L, ⟨groupOfCharts L χ ?_ rfl hχ ?_ ?_ ?_ ?_, hdown, hup⟩⟩
  · intro p
    exact (mem_transportedChart_source e _ p).mpr (C.center p.down)
  · have hm' := e.continuous.comp (C.mul_continuous.comp
      ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)))
    convert hm' using 1
    funext xy
    apply ULift.ext
    exact hmul xy.1.down xy.2.down
  · exact e.continuous.comp (C.inv_continuous.comp e.symm.continuous)
  · intro p q s x y hx hy hk
    have hks : @Mul.mul _ J.mul ((C.chart p.down).symm x) ((C.chart q.down).symm y) ∈
        (C.chart s.down).source := by
      rw [← hmul]
      exact hk.2
    have h := C.mul_smooth p.down q.down s.down x y (htarget p ▸ hx) (htarget q ▸ hy) hks
    convert h using 1
    funext z
    exact congrArg (fun w => (C.chart s.down w).val) (hmul _ _)
  · intro p q x hx hq
    exact C.inv_smooth p.down q.down x (htarget p ▸ hx) (by simpa [χ, e, Homeomorph.ulift, Equiv.ulift] using hq.2)

open private smooth_matrix_mul smooth_uncayley from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
open scoped Matrix.Norms.Elementwise

private theorem cayleyMap_smooth {n r : ℕ} {a : ModelKind}
    {X : Type u} [TopologicalSpace X] (A : Set (ModelChart n a X))
    (hA : IsContDiffAtlas (⊤ : ℕ∞) A) {J : Submonoid (Mat r)} [Group ↥J] (C : CayleyGroupAtlas r J)
    (f : X → ↥J)
    (hf : SmoothManifolds.FrameData.VectorSmooth A (fun x => (f x : Mat r))) :
    ManifoldContDiff (⊤ : ℕ∞) (maximalExtension (⊤ : ℕ∞) A) C.manifold.smoothStructure.val f := by
  have hC := cayleyAtlas_compatible C
  have h (p : X) : ManifoldSmoothAt A (range C.chart) f p := by
    apply (manifoldContDiffAt_iff_oneChart _ _ _ hA hC _ p).mpr
    obtain ⟨e, he, hp⟩ := hA.1 p
    have hfP := hf p
    have hcont : ContinuousAt f p := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      exact hfP.1
    refine ⟨hcont, e, he, C.chart (f p), mem_range_self _, hp, C.center _, ?_⟩
    obtain ⟨K, hK, hpK, F, hF, hEq⟩ := hfP.2 e he hp
    obtain ⟨L, hL⟩ := LinearMap.exists_extend C.skewCoordinates.symm.toLinearMap
    let v (q : Mat r) := (f p : Mat r)ᵀ * q
    let D : Set (Mat r) := {q | (v q + 1).det ≠ 0}
    have hD : IsOpen D := isOpen_ne.preimage
      (((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det)
    have hpD : (f p : Mat r) ∈ D := by
      have hc := C.center (f p)
      rw [C.source_eq] at hc
      exact hc
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => L (uncayley (v q))) D := by
      intro q hq
      have hv : ContDiffAt ℝ ∞ v q := smooth_matrix_mul contDiffAt_const contDiffAt_id
      have hs := smooth_uncayley hv hq
      exact (hs.continuousLinearMap_comp L.toContinuousLinearMap).contDiffWithinAt
    refine ⟨K ∩ F ⁻¹' D, hF.continuousOn.isOpen_inter_preimage hK hD,
      ⟨hpK, ?_⟩, fun z => L (uncayley (v (F z))),
      hsm.comp (hF.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
    · change F (e p).val ∈ D
      rw [hEq.eq_of_nhds]
      exact hpD
    · filter_upwards [hEq, hcont.preimage_mem_nhds
          ((C.chart (f p)).open_source.mem_nhds (C.center (f p)))] with x hx hx'
      rw [hx, ← C.coord (f p) (f x) hx']
      have he := LinearMap.congr_fun hL (C.skewCoordinates (C.chart (f p) (f x)).val)
      exact he.trans (C.skewCoordinates.symm_apply_apply _)
  rw [C.maximal_eq]
  exact (manifoldContDiff_maximalExtension_iff _ _ _ hA hC _).mpr h

end SmoothGroups

section FrameCocycles

open Geo0702.FrameData Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open SmoothManifolds (openSubsetAtlas_isContDiffAtlas exists_openSubset_smoothManifold
  manifoldContDiff_comp)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Core.OrthogonalGroup (CayleyGroupAtlas)
open scoped Matrix.Norms.Elementwise

universe u v
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- A covering by local orthonormal frames, indexed by base points. -/
private structure OrthonormalCover (g : SmoothFiberMetric B) extends Cover M M where
  frame : ∀ i, LocalFrame B (U i) (isOpen_U i)
  orthonormal : ∀ i (x : U i) j k,
    g.form x.val ((frame i).basis x j) ((frame i).basis x k) = if j = k then 1 else 0

private def OrthonormalCover.equiv {g : SmoothFiberMetric B} (D : OrthonormalCover g)
    (i : M) (x : D.U i) : MetricFrame (r := r) (g.form x.val) :=
  frameOfBasis (g.form x.val) ((D.frame i).basis x) (g.symmetric x.val) (g.positive x.val)
    (D.orthonormal i x)

private def makeOrthonormalCover (g : SmoothFiberMetric B) (o : Option (BundleOrientation B)) :
    {D : OrthonormalCover g // ∀ (o₀ : BundleOrientation B) (_ : o₀ ∈ o), ∀ i x,
      ((D.frame i).basis x).orientation = o₀.fiber x.val} := by
  classical
  have h (p : M) : ∃ (U : Set M) (hU : IsOpen U) (_ : p ∈ U) (b : LocalFrame B U hU),
      ∀ (o₀ : BundleOrientation B) (_ : o₀ ∈ o), ∀ x, (b.basis x).orientation = o₀.fiber x.val := by
    cases o with
    | none =>
      obtain ⟨U, hU, hp, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame B p
      exact ⟨U, hU, hp, b, fun _ hm => by simp at hm⟩
    | some o =>
      obtain ⟨U, hU, hp, b, hb⟩ := o.local_positive p
      refine ⟨U, hU, hp, b, ?_⟩
      intro o' ho'
      have he : o = o' := by simpa using ho'
      subst o'
      exact hb
  choose U hU hp b hb using h
  choose e he using fun p => localOrthonormalFrame g (b p)
  exact ⟨⟨⟨U, hU, fun p => ⟨p, hp p⟩⟩, e, fun i x => (he i x).1⟩,
    fun o₀ ho₀ i x => (he i x).2.trans (hb i o₀ ho₀ x)⟩

variable {g : SmoothFiberMetric B} (D : OrthonormalCover g)

private def coverMatrix (i j : M) (x : ↥(D.U i ∩ D.U j)) : Mat r :=
  transitionMatrix (D.equiv i ⟨x.val, x.property.1⟩) (D.equiv j ⟨x.val, x.property.2⟩)

private theorem coverMatrix_smooth (i j : M) :
    SmoothManifolds.FrameData.VectorSmooth
      (openSubsetAtlas S.smoothStructure.val (D.U i ∩ D.U j)
        ((D.isOpen_U i).inter (D.isOpen_U j))) (coverMatrix D i j) :=
  overlapMatrix_smooth g (restrictLocalFrame (D.frame i) inter_subset_left)
    (restrictLocalFrame (D.frame j) inter_subset_right)
    (fun x => D.orthonormal i ⟨x.val, x.property.1⟩)
    (fun x => D.orthonormal j ⟨x.val, x.property.2⟩)

private def matrixCocycle {J : Submonoid (Mat r)} [grp : Group ↥J] (C : CayleyGroupAtlas r J)
    (H : LiftedCayleyGroup.{u} C)
    (hmul : ∀ x y : ↥J, @Mul.mul _ grp.toMulOneClass.toMulOne.toMul x y =
      @Mul.mul _ J.mul x y)
    (hone : ((@One.one _ grp.toMulOneClass.toMulOne.toOne : ↥J) : Mat r) = 1)
    (hMem : ∀ i j x, coverMatrix D i j x ∈ J) :
    {c : Cocycle D.toCover (ULift.{u} ↥J) // c.IsSmooth S H.1} := by
  let f (i j : M) (x : ↥(D.U i ∩ D.U j)) : ↥J := ⟨coverMatrix D i j x, hMem i j x⟩
  have hSmooth (i j : M) : IsSmoothMap
      (openManifold S (D.U i ∩ D.U j) ((D.isOpen_U i).inter (D.isOpen_U j))) C.manifold (f i j) := by
    let W := D.U i ∩ D.U j
    let hW := (D.isOpen_U i).inter (D.isOpen_U j)
    have hA := openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ S.smoothStructure.property.1 W hW
    have h := cayleyMap_smooth _ hA C (f i j) (coverMatrix_smooth D i j)
    change ManifoldContDiff (⊤ : ℕ∞) (openManifold S W hW).smoothStructure.val
      C.manifold.smoothStructure.val (f i j)
    have hMax := (exists_openSubset_smoothManifold S W hW).choose_spec.2.1
    change (openManifold S W hW).smoothStructure.val = _ at hMax
    rw [hMax]
    exact h
  let c : Cocycle D.toCover (ULift.{u} ↥J) :=
    { g := fun i j x => ⟨f i j x⟩
      one := by
        intro i x hi
        apply ULift.ext
        apply Subtype.ext
        change coverMatrix D i i ⟨x, hi, hi⟩ = ((@One.one _ grp.toMulOneClass.toMulOne.toOne : ↥J) : Mat r)
        rw [hone]
        exact transitionMatrix_one _
      mul := by
        intro i j k x hi hj hk
        apply ULift.ext
        change @Mul.mul _ grp.toMulOneClass.toMulOne.toMul (f i j ⟨x, hi, hj⟩)
          (f j k ⟨x, hj, hk⟩) = f i k ⟨x, hi, hk⟩
        exact (hmul _ _).trans (Subtype.ext (transitionMatrix_mul
          (D.equiv i ⟨x, hi⟩) (D.equiv j ⟨x, hj⟩) (D.equiv k ⟨x, hk⟩)))
      continuous_g := by
        intro i j
        exact Homeomorph.ulift.symm.continuous.comp
          (continuous_iff_continuousAt.mpr (fun p => (hSmooth i j p).1)) }
  refine ⟨c, fun i j => ?_⟩
  exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ C.manifold.smoothStructure.property.1.1
    (f i j) ULift.up (hSmooth i j) H.2.property.2

end FrameCocycles

section StandardRepresentation

open Specs.Geo0702.Core.Principal
open Set

universe u
variable {r : ℕ} {G : Type u} [Group G] [TopologicalSpace G]

private def matrixRepresentation (A : G →* Mat r)
    (hA : Continuous A) : ContinuousRepresentation G (ULift.{u} (Euclidean r)) where
  rep :=
    { toFun := fun h =>
        { toFun := fun x => ⟨A h *ᵥ x.down⟩
          invFun := fun x => ⟨A h⁻¹ *ᵥ x.down⟩
          left_inv := fun x => by
            apply ULift.ext
            change A h⁻¹ *ᵥ (A h *ᵥ x.down) = x.down
            rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
          right_inv := fun x => by
            apply ULift.ext
            change A h *ᵥ (A h⁻¹ *ᵥ x.down) = x.down
            rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] }
      map_one' := by
        ext x : 1
        apply ULift.ext
        change A 1 *ᵥ x.down = x.down
        rw [map_one, Matrix.one_mulVec]
      map_mul' := by
        intro h k
        ext x : 1
        apply ULift.ext
        change A (h * k) *ᵥ x.down = A h *ᵥ (A k *ᵥ x.down)
        rw [map_mul, Matrix.mulVec_mulVec] }
  continuous_apply := by
    let D : ULift.{u} (Euclidean r) ≃ₜ Euclidean r := Homeomorph.ulift
    apply D.symm.continuous.comp
    exact (hA.comp continuous_fst).matrix_mulVec (D.continuous.comp continuous_snd)

private theorem matrixRepresentation_apply (A : G →* Mat r) (hA : Continuous A)
    (h : G) (z : ULift.{u} (Euclidean r)) :
    ((matrixRepresentation A hA).rep h z).down = A h *ᵥ z.down := rfl

end StandardRepresentation

section PrincipalTransport

open Set Specs.Geo0702.Core.Principal
universe u
variable {G M P Q : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace P] [TopologicalSpace Q]

private def transportAction (A : RightAction G P) (e : P ≃ₜ Q) : RightAction G Q where
  act q h := e (A.act (e.symm q) h)
  act_one q := by rw [A.act_one, e.apply_symm_apply]
  act_mul q g h := by rw [e.symm_apply_apply, A.act_mul]

private def transportChart {C : PrincipalBundle G M P} (e : P ≃ₜ Q)
    (c : PrincipalChart C.proj C.action) :
    PrincipalChart (C.proj ∘ e.symm) (transportAction C.action e) where
  baseSet := c.baseSet
  isOpen_baseSet := c.isOpen_baseSet
  trivialization :=
    (e.symm.sets rfl).trans c.trivialization
  over_base := by intro q; exact c.over_base ⟨e.symm q.val, q.property⟩
  equivariant := by
    intro q h hh
    have hbase : C.proj (C.action.act (e.symm q.val) h) ∈ c.baseSet := by
      rw [C.proj_act]
      exact q.property
    change (c.trivialization ⟨e.symm (e (C.action.act (e.symm q.val) h)), _⟩).2 =
      (c.trivialization ⟨e.symm q.val, q.property⟩).2 * h
    convert c.equivariant ⟨e.symm q.val, q.property⟩ h hbase using 3
    exact Subtype.ext (e.symm_apply_apply _)

private def transportPrincipal (C : PrincipalBundle G M P) (e : P ≃ₜ Q) :
    PrincipalBundle G M Q where
  group_topology := C.group_topology
  proj := C.proj ∘ e.symm
  continuous_proj := C.continuous_proj.comp e.symm.continuous
  action := transportAction C.action e
  continuous_action := e.continuous.comp (C.continuous_action.comp
    ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  proj_act q h := by
    change C.proj (e.symm (e (C.action.act (e.symm q) h))) = C.proj (e.symm q)
    rw [e.symm_apply_apply, C.proj_act]
  charts := transportChart e '' C.charts
  covers x := by
    obtain ⟨c, hc, hx⟩ := C.covers x
    exact ⟨transportChart e c, ⟨c, hc, rfl⟩, hx⟩

private def transportIso (C : PrincipalBundle G M P) (e : P ≃ₜ Q) :
    PrincipalIso C (transportPrincipal C e) where
  toHomeomorph := e
  over_base p := by
    change C.proj (e.symm (e p)) = C.proj p
    rw [e.symm_apply_apply]
  equivariant p h := by
    change e (C.action.act p h) = e (C.action.act (e.symm (e p)) h)
    rw [e.symm_apply_apply]

end PrincipalTransport

section PrincipalAssembly

open Set Bundle
open Geo0702.FrameData
open SmoothManifolds (ModelKind exists_productCoordinates)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData SmoothManifolds.ProductData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Core.OrthogonalGroup (dim)

open private core transition transition_eq action chart charts smoothBundle transportBundle
  lieGroup_topological from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u v
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}

private def assemblePrincipal {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} (H : LieGroupStructure L)
    (A : G →* O r) (hA : Function.Injective A)
    (carrier : FrameTotal g → Prop) (D : OrthonormalCover g)
    (c : Cocycle D.toCover G) (hC : c.IsSmooth S L)
    (hMatrix : ∀ i j x, (A (c.g i j x) : Mat r) = coverMatrix D i j x)
    (hCover : ∀ i x h, carrier ⟨x.val, rightFrame (D.equiv i x) (A h)⟩)
    (hEx : ∀ (p : {p : FrameTotal g // carrier p}) i (hi : p.val.1 ∈ D.U i),
      ∃ h : G, rightFrame (D.equiv i ⟨p.val.1, hi⟩) (A h) = p.val.2) :
    FramePrincipal (fun h => (A h : Mat r)) g carrier L H := by
  letI := lieGroup_topological H
  let K := core c
  let P := K.TotalSpace
  let Q := {p : FrameTotal g // carrier p}
  let frameAt (p : M) := D.equiv (K.indexAt p) ⟨p, K.mem_baseSet_at p⟩
  let f (p : P) : Q :=
    ⟨⟨p.proj, rightFrame (frameAt p.proj) (A p.snd)⟩,
      hCover (K.indexAt p.proj) ⟨p.proj, K.mem_baseSet_at p.proj⟩ p.snd⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, h⟩ ⟨y, k⟩ heq
      have hxy := congrArg (fun p : Q => p.val.1) heq
      change x = y at hxy
      subst y
      have hframe : rightFrame (frameAt x) (A h) = rightFrame (frameAt x) (A k) :=
        eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val heq)).2
      exact congrArg (TotalSpace.mk x) (hA (rightFrame_injective _ hframe))
    · intro q
      obtain ⟨h, hh⟩ := hEx q (K.indexAt q.val.1) (K.mem_baseSet_at q.val.1)
      refine ⟨⟨q.val.1, h⟩, Subtype.ext ?_⟩
      exact Sigma.ext rfl (heq_of_eq hh)
  let eqv := Equiv.ofBijective f hf
  let t : TopologicalSpace Q := TopologicalSpace.induced eqv.symm inferInstance
  letI := t
  let e : P ≃ₜ Q := (eqv.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let R : ProductCoordinates n a (dim r) .euclidean (productKind n a (dim r) .euclidean) :=
    (exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let F := smoothBundle c R H hC
  let F' := transportPrincipal F.toPrincipalBundle e
  let iso := transportIso F.toPrincipalBundle e
  let C' : Charts D.toCover F' :=
    { chart := fun i => transportChart (C := F.toPrincipalBundle) e (chart c i)
      mem_charts := fun i => ⟨chart c i, mem_range_self i, rfl⟩
      baseSet_eq := fun _ => rfl }
  have hChart : ∀ i x h, iso.toHomeomorph ((charts c).point i x h) = C'.point i x h := by
    intro i x h
    change e ((chart c i).trivialization.symm (x, h)).val =
      (((e.symm.sets rfl).trans (chart c i).trivialization).symm (x, h)).val
    rfl
  have hCharts : F'.charts = range C'.chart := by
    ext d
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨chart c i, mem_range_self i, rfl⟩
  let F'' := transportBundle F (charts c) C' hCharts iso hChart
  have hProj (p : Q) : F''.proj p = p.val.1 := by
    have hz := congrArg (fun q : Q => q.val.1) (e.apply_symm_apply p)
    exact hz
  refine ⟨t, F'', hProj, ?_, ?_⟩
  · intro p h z
    apply eq_of_heq
    apply (cast_heq _ _).trans
    let p₀ := e.symm p
    have hp : f p₀ = p := e.apply_symm_apply p
    change HEq ((rightFrame (frameAt p₀.proj) (A ((show G from p₀.snd) * h))).val z)
      (p.val.2.val ((A h : Mat r) *ᵥ z))
    have hcongr {p q : Q} (hpq : p = q) (w : Euclidean r) :
        HEq (p.val.2.val w) (q.val.2.val w) := by
      cases hpq
      rfl
    refine HEq.trans ?_ (hcongr hp _)
    change HEq ((rightFrame (frameAt p₀.proj) (A ((show G from p₀.snd) * h))).val z)
      ((rightFrame (frameAt p₀.proj) (A p₀.snd)).val ((A h : Mat r) *ᵥ z))
    rw [map_mul, ← rightFrame_mul, rightFrame_apply]
  · intro q hq
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hq
    refine ⟨D.frame i, ?_⟩
    intro x z
    let k := K.indexAt x.val
    let hk := K.mem_baseSet_at x.val
    have htrans : (A (transition c k i x.val) : Mat r) =
        transitionMatrix (D.equiv k ⟨x.val, hk⟩) (D.equiv i x) := by
      rw [transition_eq c k i x.val hk x.property]
      exact hMatrix k i _
    change HEq
      ((rightFrame (D.equiv k ⟨x.val, hk⟩) (A (transition c k i x.val * 1))).val z)
      ((D.frame i).basis x |>.equivFun.symm z)
    rw [mul_one]
    have ha : A (transition c k i x.val) =
        ⟨transitionMatrix (D.equiv k ⟨x.val, hk⟩) (D.equiv i x), transitionMatrix_mem _ _⟩ :=
      Subtype.ext htrans
    rw [ha, rightFrame_transition]
    rfl

open Specs.Geo0702.Core.OrthogonalGroup (SO CayleyGroupAtlas)

private def orthogonalDown (r : ℕ) : ULift.{u} (O r) →* O r :=
  { toFun := ULift.down
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

private def specialDown (r : ℕ) : ULift.{u} (SO r) →* O r :=
  { toFun := fun h => ⟨h.down.val, (Matrix.mem_specialOrthogonalGroup_iff.mp h.down.property).1⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

private theorem orthogonalDown_injective {r : ℕ} : Function.Injective (orthogonalDown.{u} r) :=
  fun _ _ h => ULift.ext h

private theorem specialDown_injective {r : ℕ} : Function.Injective (specialDown.{u} r) :=
  fun _ _ h => ULift.ext (Subtype.ext (congrArg (fun y : O r => y.val) h))

private theorem frameOfBasis_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin r) ℝ V)
    (hs : ∀ x y, g x y = g y x) (hp : ∀ x ≠ 0, 0 < g x x)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) :
    frameBasis (frameOfBasis g b hs hp hb).val = b := by
  ext i
  change b.equivFun.symm ((Pi.basisFun ℝ (Fin r)) i) = b i
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  simp [Module.Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private def orthogonalFramePrincipal (g : SmoothFiberMetric B)
    (C : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ)) :
    Σ H : LiftedCayleyGroup.{u} C,
      FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) H.1 H.2.val := by
  let H := liftCayleyGroup C (fun _ _ => rfl)
  let D := (makeOrthonormalCover g none).val
  let c := matrixCocycle D C H (fun _ _ => rfl) rfl
    (fun _ _ _ => transitionMatrix_mem _ _)
  refine ⟨H, assemblePrincipal H.2.val (orthogonalDown r) orthogonalDown_injective
    (fun _ => True) D c.val c.property (fun _ _ _ => rfl) (fun _ _ _ => trivial) ?_⟩
  intro p i hi
  let e := D.equiv i ⟨p.val.1, hi⟩
  exact ⟨⟨⟨transitionMatrix e p.val.2, transitionMatrix_mem e p.val.2⟩⟩,
    rightFrame_transition e p.val.2⟩

private def specialOrthogonalFramePrincipal (g : SmoothFiberMetric B)
    (C : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ)) (o : BundleOrientation B) :
    Σ H : LiftedCayleyGroup.{u} C,
      FramePrincipal (fun h : ULift.{u} (SO r) => (h.down : Mat r))
        g (IsPositiveFrame o) H.1 H.2.val := by
  let H := liftCayleyGroup C (fun _ _ => rfl)
  let D := makeOrthonormalCover g (some o)
  have hD (i : M) (x : D.val.U i) :
      (frameBasis (D.val.equiv i x).val).orientation = o.fiber x.val := by
    unfold OrthonormalCover.equiv
    rw [frameOfBasis_basis]
    exact D.property o (by simp) i x
  let c := matrixCocycle D.val C H (fun _ _ => rfl) rfl
    (fun i j x => transitionMatrix_mem_special _ _
      ((hD i ⟨x.val, x.property.1⟩).trans (hD j ⟨x.val, x.property.2⟩).symm))
  refine ⟨H, assemblePrincipal H.2.val (specialDown r) specialDown_injective
    (IsPositiveFrame o) D.val c.val c.property (fun _ _ _ => rfl) ?_ ?_⟩
  · intro i x h
    change (frameBasis (rightFrame (D.val.equiv i x) (specialDown r h)).val).orientation = o.fiber x.val
    refine (rightFrame_special _ _ ?_).trans (hD i x)
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp h.down.property).2
  · intro p i hi
    let e := D.val.equiv i ⟨p.val.1, hi⟩
    have hp : (frameBasis e.val).orientation = (frameBasis p.val.2.val).orientation :=
      (hD i ⟨p.val.1, hi⟩).trans p.property.symm
    refine ⟨⟨⟨transitionMatrix e p.val.2, transitionMatrix_mem_special e p.val.2 hp⟩⟩, ?_⟩
    exact rightFrame_transition e p.val.2

end PrincipalAssembly

section Evaluation

open Set Bundle Topology
open Specs.Geo0702.Core.Principal
open Geo0702.FrameData
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.FrameData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.OrthogonalGroup (dim)

universe u v
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}

private def frameHomeomorph {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) :
    (U × Euclidean r) ≃ₜ {q : TotalSpace (Euclidean r) E // q.proj ∈ U} := by
  have h := SmoothManifolds.Frames.frame_maps B U hU b
  have h₁ : ContinuousOn (frameSynthesis b) (U ×ˢ univ) := fun q hq => (h.2.2.1 q hq).1.continuousWithinAt
  have h₂ : ContinuousOn (frameAnalysis b) {q | q.proj ∈ U} := fun q hq => (h.2.1 q hq).1.continuousWithinAt
  refine
    { toFun := fun q => ⟨⟨q.1.val, (b.basis q.1).equivFun.symm q.2⟩, q.1.property⟩
      invFun := fun q => (⟨q.val.proj, q.property⟩, (b.basis ⟨q.val.proj, q.property⟩).equivFun q.val.snd)
      left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro q
    exact Prod.ext rfl ((b.basis q.1).equivFun.apply_symm_apply q.2)
  · intro q
    apply Subtype.ext
    cases q with
    | mk q hq =>
      cases q
      simp
  · apply Continuous.subtype_mk
    apply ((continuousOn_iff_continuous_domRestrict.mp h₁).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.subtype_mk
        (fun q => ⟨q.1.property, mem_univ _⟩))).congr
    intro q
    exact SmoothManifolds.Frames.frameSynthesis_of_mem B U hU b
      (q.1.val, q.2) q.1.property
  · have hp : Continuous (fun q : {q : TotalSpace (Euclidean r) E // q.proj ∈ U} =>
        (⟨q.val.proj, q.property⟩ : U)) :=
      ((continuous_iff_continuousAt.mpr (fun p => (B.projection_smooth p).1)).comp
        continuous_subtype_val).subtype_mk _
    exact hp.prodMk ((continuousOn_iff_continuous_domRestrict.mp h₂).snd.congr (fun q => by
      exact (congrArg Prod.snd (SmoothManifolds.Frames.frameAnalysis_of_mem B U hU b q.val q.property))))

private def associatedFrameEvaluation {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
    (A : G →* Mat r) (hA : Continuous A) {carrier : FrameTotal g → Prop}
    (F : FramePrincipal (fun h => A h) g carrier L H) :
    letI := F.topology
    AssociatedEvaluation F.bundle.toPrincipalBundle
      (fun p z => (F.projection p).symm ▸ p.val.2.val z) A := by
  letI := F.topology
  let P := {p : FrameTotal g // carrier p}
  let C := F.bundle.toPrincipalBundle
  let R := matrixRepresentation A hA
  let e₀ (p : P) (z : ULift.{u} (Euclidean r)) : TotalSpace (Euclidean r) E :=
    ⟨p.val.1, p.val.2.val z.down⟩
  have hAct (p : P) (h : G) (z : ULift.{u} (Euclidean r)) :
      e₀ (C.action.act p h) z = e₀ p (R.rep h z) := by
    have hb := (F.projection (C.action.act p h)).symm.trans
      ((C.proj_act p h).trans (F.projection p))
    exact Bundle.TotalSpace.ext hb
      ((cast_heq (congrArg E hb) _).symm.trans (heq_of_eq (F.action p h z.down)))
  let f : AssociatedTotal C R.rep → TotalSpace (Euclidean r) E :=
    Quotient.lift (fun p : P × ULift.{u} (Euclidean r) => e₀ p.1 p.2) (by
      rintro p q ⟨h, hp, hv⟩
      change e₀ p.1 p.2 = e₀ q.1 q.2
      rw [hp, hv, hAct, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl)
  have hproj (q : AssociatedTotal C R.rep) : (f q).proj = associatedProj C R.rep q := by
    induction q using Quotient.ind with
    | _ q => exact (F.projection q.1).symm
  let W (c : {c // c ∈ C.charts}) : Set (TotalSpace (Euclidean r) E) :=
    {q | q.proj ∈ c.val.baseSet}
  have hW (c : {c // c ∈ C.charts}) : IsOpen (W c) :=
    c.val.isOpen_baseSet.preimage (continuous_iff_continuousAt.mpr (fun p => (B.projection_smooth p).1))
  have hlocal (c : {c // c ∈ C.charts}) : IsHomeomorph ((W c).restrictPreimage f) := by
    obtain ⟨b, hb⟩ := F.local_frames c.val c.property
    let V := associatedProj C R.rep ⁻¹' c.val.baseSet
    have hV : f ⁻¹' W c = V := by
      ext q
      change (f q).proj ∈ c.val.baseSet ↔ _
      rw [hproj]
      rfl
    let γ := (associatedChart C R c.val).trans
      ((Homeomorph.refl c.val.baseSet).prodCongr Homeomorph.ulift)
    let F' := frameHomeomorph b
    let φ := (Homeomorph.setCongr hV).trans (γ.trans F')
    have hEq : (W c).restrictPreimage f = φ := by
      funext q
      obtain ⟨z, hz⟩ := γ.symm.surjective ((Homeomorph.setCongr hV) q)
      have hq : q.val = associatedMk C R.rep (c.val.section z.1) ⟨z.2⟩ := by
        exact (congrArg Subtype.val hz).symm
      apply Subtype.ext
      change f q.val = (F' (γ ((Homeomorph.setCongr hV) q))).val
      rw [hq, ← hz, γ.apply_symm_apply]
      change e₀ (c.val.section z.1) ⟨z.2⟩ = ⟨z.1.val, (b.basis z.1).equivFun.symm z.2⟩
      have hbase := (F.projection (c.val.section z.1)).symm.trans (c.val.section_proj z.1)
      exact Bundle.TotalSpace.ext hbase (hb z.1 z.2)
    rw [hEq]
    exact φ.isHomeomorph
  have hContinuous : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨c, hc, hq⟩ := C.covers (associatedProj C R.rep q)
    let d : {c // c ∈ C.charts} := ⟨c, hc⟩
    have hOn : ContinuousOn f (f ⁻¹' W d) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (continuous_subtype_val.comp (hlocal d).continuous)
    have hOpen : IsOpen (f ⁻¹' W d) := by
      have hEq : f ⁻¹' W d = associatedProj C R.rep ⁻¹' c.baseSet := by
        ext z
        change (f z).proj ∈ c.baseSet ↔ associatedProj C R.rep z ∈ c.baseSet
        rw [hproj]
      rw [hEq]
      exact c.isOpen_baseSet.preimage (continuous_associatedProj C R.rep)
    exact hOn.continuousAt (hOpen.mem_nhds (by change (f q).proj ∈ c.baseSet; rwa [hproj]))
  let opens (c : {c // c ∈ C.charts}) : TopologicalSpace.Opens (TotalSpace (Euclidean r) E) :=
    ⟨W c, hW c⟩
  have hCover : TopologicalSpace.IsOpenCover opens := by
    apply TopologicalSpace.IsOpenCover.of_sets hW
    ext q
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨c, hc, hq⟩ := C.covers q.proj
    exact ⟨⟨c, hc⟩, hq⟩
  have hHomeo := (hCover.isHomeomorph_iff_restrictPreimage hContinuous).2 hlocal
  refine ⟨R, matrixRepresentation_apply A hA, hHomeo.homeomorph f, ?_⟩
  intro p z
  change e₀ p ⟨z⟩ = _
  exact Bundle.TotalSpace.ext (F.projection p).symm
    ((eqRec_heq (F.projection p).symm (p.val.2.val z)).symm)

end Evaluation

section Reduction

open Set Bundle Filter
open Geo0702.FrameData
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ProductData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (SO CayleyGroupAtlas dim)
open SmoothManifolds (manifoldContDiff_maximalExtension_iff maximalExtension_isContDiffAtlas
  subset_maximalExtension manifoldContDiff_comp)
open scoped Topology Matrix.Norms.Elementwise

private def specialIntoOrthogonal {r : ℕ} (q : SO r) : O r :=
  ⟨q.val, (Matrix.mem_specialOrthogonalGroup_iff.mp q.property).1⟩

private theorem cayleyInclusion_smooth {r : ℕ}
    (C : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ))
    (D : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ)) :
    IsSmoothMap C.manifold D.manifold specialIntoOrthogonal := by
  have hs : SmoothManifolds.FrameData.VectorSmooth (range C.chart) (fun q => (q : Mat r)) := by
    intro p
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    rintro _ ⟨q, rfl⟩ hp
    let U := modelPoint ⁻¹' (C.chart q).target
    refine ⟨U, (C.chart q).open_target.preimage modelPoint_continuous, (C.chart q).map_source hp,
      fun z => ((C.chart q).symm (modelPoint z) : Mat r), ?_, ?_⟩
    · intro x hx
      exact (C.inclusion_smooth q (modelPoint x) hx).contDiffWithinAt
    · filter_upwards [(C.chart q).open_source.mem_nhds hp] with x hx
      change ((C.chart q).symm ((C.chart q) x) : Mat r) = _
      rw [(C.chart q).left_inv hx]
  have h := cayleyMap_smooth _ (cayleyAtlas_compatible C) D specialIntoOrthogonal hs
  change ManifoldContDiff (⊤ : ℕ∞) C.manifold.smoothStructure.val D.manifold.smoothStructure.val _
  rwa [C.maximal_eq]

universe u v
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}

private def sameBaseFrame (p : FrameTotal g) (x : M) (h : p.1 = x) :
    MetricFrame (r := r) (g.form x) :=
  h ▸ p.2

private theorem sameBaseFrame_apply (p : FrameTotal g) (x : M) (h : p.1 = x)
    (v : Euclidean r) : HEq ((sameBaseFrame p x h).val v) (p.2.val v) := by
  cases h
  rfl

variable {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop} (F : FramePrincipal A g carrier L H)

private def sectionFrame :
    letI := F.topology
    (c : PrincipalChart F.bundle.proj F.bundle.action) →
    (x : c.baseSet) → MetricFrame (r := r) (g.form x.val) := by
  letI := F.topology
  intro c x
  exact sameBaseFrame (PrincipalChart.section c x).val x.val
    ((F.projection (PrincipalChart.section c x)).symm.trans (c.section_proj x))

private theorem sectionFrame_eval :
    letI := F.topology
    ∀ (c : PrincipalChart F.bundle.proj F.bundle.action)
    (b : LocalFrame B c.baseSet c.isOpen_baseSet)
    (_hb : ∀ x z, HEq ((PrincipalChart.section c x).val.2.val z) ((b.basis x).equivFun.symm z))
    (x : c.baseSet) (z : Euclidean r),
    (sectionFrame F c x).val z = (b.basis x).equivFun.symm z := by
  letI := F.topology
  intro c b hb x z
  exact eq_of_heq ((sameBaseFrame_apply _ _ _ _).trans (hb x z))

private theorem chart_decompose {P : Type u} [TopologicalSpace P]
    {C : PrincipalBundle G M P} (c : PrincipalChart C.proj C.action) (p : ↥(C.proj ⁻¹' c.baseSet)) :
    C.action.act (PrincipalChart.section c (c.trivialization p).1) (c.trivialization p).2 = p.val := by
  let x := (c.trivialization p).1
  let h := (c.trivialization p).2
  let q := c.trivialization.symm (x, 1)
  have hq : C.proj (C.action.act q.val h) ∈ c.baseSet := by
    rw [C.proj_act]
    exact q.property
  apply congrArg Subtype.val (c.trivialization.injective (a₁ := ⟨C.action.act q.val h, hq⟩) (a₂ := p) ?_)
  apply Prod.ext
  · apply Subtype.ext
    rw [c.over_base, C.proj_act, ← c.over_base q, c.trivialization.apply_symm_apply]
  · rw [c.equivariant q h hq, c.trivialization.apply_symm_apply, one_mul]

private theorem localFrameCoordinates :
    letI := F.topology
    ∀ (c : PrincipalChart F.bundle.proj F.bundle.action)
    (p : ↥(F.bundle.proj ⁻¹' c.baseSet)) (z : Euclidean r),
    HEq (p.val.val.2.val z)
      ((sectionFrame F c (c.trivialization p).1).val (A (c.trivialization p).2 *ᵥ z)) := by
  letI := F.topology
  intro c p z
  let x := (c.trivialization p).1
  let h := (c.trivialization p).2
  have hAction := F.action (PrincipalChart.section c x) h z
  have hEq := chart_decompose c p
  have hf : HEq ((F.bundle.action.act (PrincipalChart.section c x) h).val.2.val z)
      ((PrincipalChart.section c x).val.2.val (A h *ᵥ z)) :=
    (cast_heq _ _).symm.trans (heq_of_eq hAction)
  have hSame {p q : {p : FrameTotal g // carrier p}} (h : p = q) :
      HEq (p.val.2.val z) (q.val.2.val z) := by cases h; rfl
  exact ((hSame hEq).symm.trans hf).trans (sameBaseFrame_apply _ _ _ _).symm

open private smooth_of_restrictions smooth_open_inclusion smooth_restrict smooth_comp
  smooth_pair from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open SmoothManifolds (differential_product exists_openSubset_smoothManifold openSubsetAtlas_isContDiffAtlas)

private theorem frame_ext {p q : FrameTotal g} (hp : p.1 = q.1)
    (h : ∀ z, HEq (p.2.val z) (q.2.val z)) : p = q := by
  rcases p with ⟨x, e⟩
  rcases q with ⟨y, f⟩
  change x = y at hp
  subst y
  have he : e = f := Subtype.ext (LinearEquiv.ext (fun z => eq_of_heq (h z)))
  rw [he]

set_option maxHeartbeats 1800000 in
private theorem positiveInclusion_smooth (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (OC : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (SC : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ))
    (OL : LiftedCayleyGroup.{u} OC) (SL : LiftedCayleyGroup.{u} SC)
    (F : FramePrincipal (fun q : ULift.{u} (O r) => (q.down : Mat r))
      g (fun _ => True) OL.1 OL.2.val)
    (F₀ : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r))
      g (IsPositiveFrame o) SL.1 SL.2.val) :
    letI := F.topology
    letI := F₀.topology
    IsSmoothMap F₀.bundle.totalManifold F.bundle.totalManifold (fun q => ⟨q.val, trivial⟩) := by
  letI := F.topology
  letI := F₀.topology
  let C := F.bundle
  let C₀ := F₀.bundle
  let X := {p : FrameTotal g // IsPositiveFrame o p}
  let Y := {p : FrameTotal g // True}
  let f (q : X) : Y := ⟨q.val, trivial⟩
  let m (q : ULift.{u} (SO r)) : ULift.{u} (O r) := ⟨specialIntoOrthogonal q.down⟩
  have hm₀ := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ OC.manifold.smoothStructure.property.1.1
    specialIntoOrthogonal ULift.up (cayleyInclusion_smooth SC OC) OL.2.property.2
  have hm : IsSmoothMap SL.1 OL.1 m :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ SC.manifold.smoothStructure.property.1.1
      ULift.down (ULift.up ∘ specialIntoOrthogonal) SL.2.property.1 hm₀
  let I := {c // c ∈ C.charts} × {c // c ∈ C₀.charts}
  let V (i : I) : Set X := C₀.proj ⁻¹' (i.1.val.baseSet ∩ i.2.val.baseSet)
  have hV (i : I) : IsOpen (V i) :=
    (i.1.val.isOpen_baseSet.inter i.2.val.isOpen_baseSet).preimage C₀.continuous_proj
  have hcov (q : X) : ∃ i, q ∈ V i := by
    obtain ⟨c, hc, hq⟩ := C.covers (C₀.proj q)
    obtain ⟨c₀, hc₀, hq₀⟩ := C₀.covers (C₀.proj q)
    exact ⟨(⟨c, hc⟩, ⟨c₀, hc₀⟩), hq, hq₀⟩
  apply smooth_of_restrictions V hV hcov f
  rintro ⟨⟨c, hc⟩, ⟨c₀, hc₀⟩⟩
  let i : I := (⟨c, hc⟩, ⟨c₀, hc₀⟩)
  let W := c.baseSet ∩ c₀.baseSet
  let hW := c.isOpen_baseSet.inter c₀.isOpen_baseSet
  let FDom := openManifold C₀.totalManifold (V i) (hV i)
  let WB := openManifold S W hW
  let fstW (x : W) : c.baseSet := ⟨x.val, x.property.1⟩
  let sndW (x : W) : c₀.baseSet := ⟨x.val, x.property.2⟩
  let δ (x : W) : O r :=
    ⟨transitionMatrix (sectionFrame F c (fstW x)) (sectionFrame F₀ c₀ (sndW x)), transitionMatrix_mem _ _⟩
  have hδ : IsSmoothMap WB OL.1 (fun x => ULift.up (δ x)) := by
    obtain ⟨b, hb⟩ := F.local_frames c hc
    obtain ⟨b₀, hb₀⟩ := F₀.local_frames c₀ hc₀
    have hδvec : SmoothManifolds.FrameData.VectorSmooth
        (openSubsetAtlas S.smoothStructure.val W hW) (fun x => (δ x : Mat r)) := by
      intro x
      obtain ⟨j, hj⟩ := B.covers x.val
      apply SmoothManifolds.FrameData.VectorSmoothAt.pi
      intro k
      apply SmoothManifolds.FrameData.VectorSmoothAt.pi
      intro l
      let b₁ := restrictLocalFrame b (hV := hW) inter_subset_left
      let b₂ := restrictLocalFrame b₀ (hV := hW) inter_subset_right
      have h₁ := SmoothManifolds.Frames.sectionCoordinates_smoothAt B W hW j _ x hj (b₁.smooth k x)
      have h₂ := SmoothManifolds.Frames.sectionCoordinates_smoothAt B W hW j _ x hj (b₂.smooth l x)
      apply (smoothMetric_apply (g := g) hj h₁ h₂).congr
      apply Eventually.of_forall
      intro y
      change _ = transitionMatrix (sectionFrame F c (fstW y)) (sectionFrame F₀ c₀ (sndW y)) k l
      rw [transitionMatrix_entry, sectionFrame_eval F c b hb, sectionFrame_eval F₀ c₀ b₀ hb₀]
      have eqBasis (s : Module.Basis (Fin r) ℝ (E y.val)) (j : Fin r) :
          s.equivFun.symm (Pi.single j 1) = s j := by
        apply s.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        ext a
        simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
      rw [eqBasis (b.basis (fstW y)) k, eqBasis (b₀.basis (sndW y)) l,
        b.basis_eq (fstW y) k, b₀.basis_eq (sndW y) l]
      rfl
    have hh := cayleyMap_smooth _ (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 W hW)
      OC δ hδvec
    have hsδ : IsSmoothMap WB OC.manifold δ := by
      change ManifoldContDiff (⊤ : ℕ∞) WB.smoothStructure.val OC.manifold.smoothStructure.val δ
      have hmax := (exists_openSubset_smoothManifold S W hW).choose_spec.2.1
      change WB.smoothStructure.val = _ at hmax
      rw [hmax]
      exact hh
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ OC.manifold.smoothStructure.property.1.1
      δ ULift.up hsδ OL.2.property.2
  obtain ⟨Z₀, hZ₀, _⟩ := C₀.smooth_charts c₀ hc₀
  obtain ⟨Z, _, hZ⟩ := C.smooth_charts c hc
  let u (p : V i) : W := ⟨C₀.proj p.val, p.property⟩
  have hu : IsSmoothMap FDom WB u :=
    smooth_restrict (hV i) hW C₀.proj C₀.smooth_proj (fun _ h => h)
  let liftDom (p : V i) : C₀.proj ⁻¹' c₀.baseSet := ⟨p.val, p.property.2⟩
  have hDom : IsSmoothMap FDom
      (openManifold C₀.totalManifold (C₀.proj ⁻¹' c₀.baseSet)
        (c₀.isOpen_baseSet.preimage C₀.continuous_proj)) liftDom :=
    smooth_open_inclusion (hV i) (c₀.isOpen_baseSet.preimage C₀.continuous_proj) (fun _ h => h.2)
  let h₀ (p : V i) := (c₀.trivialization (liftDom p)).2
  have hsnd : IsSmoothMap Z₀.manifold SL.1 Prod.snd :=
    (differential_product (openManifold S c₀.baseSet c₀.isOpen_baseSet) SL.1
      Z₀.coordinates Z₀.manifold Z₀.atlas_eq).2.1
  have hh₀ : IsSmoothMap FDom SL.1 h₀ :=
    smooth_comp (f := liftDom) (g := fun q => (c₀.trivialization q).2) hDom
      (smooth_comp (f := c₀.trivialization) (g := Prod.snd) hZ₀ hsnd)
  let GG : PrincipalProduct (c := .euclidean) OL.1 OL.1 :=
    ⟨OL.2.val.productCoordinates, OL.2.val.productManifold, OL.2.val.productAtlas⟩
  let z (p : V i) : c.baseSet × ULift.{u} (O r) :=
    (fstW (u p), ULift.up (δ (u p)) * m (h₀ p))
  have hz : IsSmoothMap FDom Z.manifold z := by
    have hf : IsSmoothMap FDom (openManifold S c.baseSet c.isOpen_baseSet)
        (fun q => fstW (u q)) := smooth_comp hu (smooth_open_inclusion hW c.isOpen_baseSet inter_subset_left)
    have hg : IsSmoothMap FDom GG.manifold (fun p => (ULift.up (δ (u p)), m (h₀ p))) :=
      smooth_pair GG _ _ (smooth_comp hu hδ) (smooth_comp hh₀ hm)
    exact smooth_pair Z _ _ hf (smooth_comp (f := fun p => (ULift.up (δ (u p)), m (h₀ p)))
      (g := fun q => q.1 * q.2) hg OL.2.val.multiplication_smooth)
  have hBack : IsSmoothMap Z.manifold C.totalManifold (fun w => (c.trivialization.symm w).val) :=
    smooth_comp (f := c.trivialization.symm) (g := Subtype.val) hZ
      ((exists_openSubset_smoothManifold C.totalManifold _ _).choose_spec.2.2)
  have hloc := smooth_comp (f := z) (g := fun w => (c.trivialization.symm w).val) hz hBack
  have hpoint (p : V i) : f p.val = (c.trivialization.symm (z p)).val := by
    let q := c.trivialization.symm (z p)
    have hq : c.trivialization q = z p := c.trivialization.apply_symm_apply (z p)
    have hx : (c₀.trivialization (liftDom p)).1 = sndW (u p) :=
      Subtype.ext (c₀.over_base (liftDom p))
    change f p.val = q.val
    apply Subtype.ext
    have hbase : p.val.val.1 = q.val.val.1 := by
      have h := c.over_base q
      rw [hq] at h
      exact (F₀.projection p.val).symm.trans (h.trans (F.projection q.val))
    apply frame_ext hbase
    intro v
    have he := localFrameCoordinates F c q v
    rw [hq] at he
    have he₀ := localFrameCoordinates F₀ c₀ (liftDom p) v
    rw [hx] at he₀
    refine he₀.trans (HEq.trans ?_ he.symm)
    change HEq ((sectionFrame F₀ c₀ (sndW (u p))).val ((h₀ p).down.val *ᵥ v))
      ((sectionFrame F c (fstW (u p))).val
        (((δ (u p) : Mat r) * (h₀ p).down.val) *ᵥ v))
    rw [← Matrix.mulVec_mulVec, transitionMatrix_eval]
  exact (funext hpoint).symm ▸ hloc

end Reduction

theorem smoothFrameBundles : smoothFrameBundlesType := by
  intro n r a M _ S ι E _ _ _ B g OC SC
  let OData := orthogonalFramePrincipal g OC
  let F := OData.2
  let OA : ULift (Specs.Geo0702.Core.OrthogonalGroup.O r) →* Mat r :=
    { toFun := fun h => h.down.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hOA : Continuous OA := continuous_subtype_val.comp Homeomorph.ulift.continuous
  refine ⟨OData.1.1, OData.1.2.val, F, OData.1.2.property.1, OData.1.2.property.2,
    ⟨associatedFrameEvaluation OA hOA F⟩, ?_⟩
  intro o
  let SData := specialOrthogonalFramePrincipal g SC o
  let F₀ := SData.2
  let SA : ULift (Specs.Geo0702.Core.OrthogonalGroup.SO r) →* Mat r :=
    { toFun := fun h => h.down.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hSA : Continuous SA := continuous_subtype_val.comp Homeomorph.ulift.continuous
  exact ⟨SData.1.1, SData.1.2.val, F₀, SData.1.2.property.1, SData.1.2.property.2,
    positiveInclusion_smooth g o OC SC OData.1 SData.1 F F₀,
    ⟨associatedFrameEvaluation SA hSA F₀⟩⟩




section Pullback

open Geo0702.FrameData Set Specs.Geo0702.Core.Principal
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData

universe u v
variable {n r : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}
  {carrier : FrameTotal g → Prop}

private def pullFrameFiber (x : M) (p : {p : FrameTotal g // carrier p})
    (h : x = p.val.1) : {e : MetricFrame (r := r) (g.form x) // carrier ⟨x, e⟩} := by
  rcases p with ⟨⟨y, e⟩, he⟩
  change x = y at h
  subst y
  exact ⟨e, he⟩

private theorem pullFrameFiber_eq (x : M) (p : {p : FrameTotal g // carrier p})
    (h : x = p.val.1) :
    (⟨⟨x, (pullFrameFiber x p h).val⟩, (pullFrameFiber x p h).property⟩ :
      {p : FrameTotal g // carrier p}) = p := by
  rcases p with ⟨⟨y, e⟩, he⟩
  change x = y at h
  subst y
  rfl

private theorem pullFrameFiber_apply (x : M) (p : {p : FrameTotal g // carrier p})
    (h : x = p.val.1) (z : Euclidean r) :
    HEq ((pullFrameFiber x p h).val.val z) (p.val.2.val z) := by
  rcases p with ⟨⟨y, e⟩, he⟩
  change x = y at h
  subst y
  rfl

theorem pullbackFrames : pullbackFramesType := by
  intro n r a M N _ _ S ι E _ _ _ B g G _ _ L H A carrier F f hf
  letI := F.topology
  let C := pullback F.bundle.toPrincipalBundle f hf
  let e : PullbackTotal F.bundle.toPrincipalBundle f ≃ PulledFrames g carrier f :=
    { toFun := fun p => ⟨p.val.1, pullFrameFiber (f p.val.1) p.val.2
        (p.property.trans (F.projection p.val.2))⟩
      invFun := fun q => ⟨⟨q.1, ⟨⟨f q.1, q.2.val⟩, q.2.property⟩⟩,
        (F.projection ⟨⟨f q.1, q.2.val⟩, q.2.property⟩).symm⟩
      left_inv := fun p => Subtype.ext <| Prod.ext rfl (pullFrameFiber_eq _ _ _)
      right_inv := by
        rintro ⟨x, e, he⟩
        rfl }
  let t : TopologicalSpace (PulledFrames g carrier f) := TopologicalSpace.induced e.symm inferInstance
  letI := t
  let h : PullbackTotal F.bundle.toPrincipalBundle f ≃ₜ PulledFrames g carrier f :=
    (e.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  have hp (p : PullbackTotal F.bundle.toPrincipalBundle f) (z : Euclidean r) :
      HEq ((h p).2.val.val z) (p.val.2.val.2.val z) := pullFrameFiber_apply _ _ _ _
  refine ⟨t, transportPrincipal C h, transportIso C h, fun _ => rfl, hp, ?_⟩
  intro q s z
  change HEq ((h (C.action.act (h.symm q) s)).2.val.val z) (q.2.val.val (A s *ᵥ z))
  let p := h.symm q
  have ha := F.action p.val.2 s z
  change cast _ ((C.action.act p s).val.2.val.2.val z) =
    p.val.2.val.2.val (A s *ᵥ z) at ha
  have he := (cast_heq _ _).symm.trans (heq_of_eq ha)
  have hq := hp p (A s *ᵥ z)
  rw [show h p = q from h.apply_symm_apply q] at hq
  exact (hp (C.action.act p s) z).trans (he.trans hq.symm)

end Pullback

end Geo0702.Core.Frames
