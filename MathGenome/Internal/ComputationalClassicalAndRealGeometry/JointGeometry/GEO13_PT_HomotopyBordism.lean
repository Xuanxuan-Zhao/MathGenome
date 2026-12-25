import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT_HomotopyBordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import Mathlib.Topology.Piecewise
import Batteries.Tactic.OpenPrivate

/-! Collared finite homotopies and their zero sets in a smooth slab. -/

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open SmoothManifolds.ModelData (Euclidean)
open Set Topology
open scoped unitInterval

namespace HomotopyBordism

/-- Affine coordinates on the interior of a spatial cube undo clamping. -/
theorem cubePoint_toCube_of_interior {q : ℕ} {x : Euclidean q}
    (hx : ∀ i, |x i| < 1) : cubePoint 1 (toCube x) = x := by
  funext i
  have hi := abs_lt.mp (hx i)
  have hm : (x i + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hi.1], by linarith [hi.2]⟩
  unfold cubePoint
  have hc : ((toCube x i : I) : ℝ) = (x i + 1) / 2 := by
    unfold toCube
    rw [Set.projIcc_of_mem zero_le_one hm]
  rw [hc]
  ring

theorem continuous_toCube {q : ℕ} : Continuous (toCube (q := q)) :=
  continuous_pi fun i =>
    continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const _)

/-- A homotopy written as a continuous map on the Euclidean slab,
extended by the basepoint past the spatial faces. -/
noncomputable def slabMap {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) :
    C(Euclidean q × I, finiteThomStage n N) :=
  H.toContinuousMap.comp
    ⟨fun z => (z.2, toCube z.1), continuous_snd.prodMk
      (continuous_toCube.comp continuous_fst)⟩

theorem slabMap_off_interior {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (z : Euclidean q × I) {i : Fin q} (hi : 1 ≤ |z.1 i|) :
    slabMap H z = basepoint onSphere := by
  have hb : toCube z.1 ∈ Cube.boundary (Fin q) := by
    refine ⟨i, ?_⟩
    rcases le_total 0 (z.1 i) with h | h
    · rw [abs_of_nonneg h] at hi
      exact Or.inr (Set.projIcc_of_right_le zero_le_one (by linarith))
    · rw [abs_of_nonpos h] at hi
      exact Or.inl (Set.projIcc_of_le_left zero_le_one (by linarith))
  change H (z.2, toCube z.1) = _
  exact (H.prop z.2 _ hb).trans (GenLoop.boundary u _ hb)

theorem slabMap_zero_inside {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) {z : Euclidean q × I}
    (hz : slabMap H z ∈ zeroSection n N) (i : Fin q) : |z.1 i| < 1 := by
  by_contra! hi
  exact basepoint_not_mem_zeroSection n N (slabMap_off_interior H z hi ▸ hz)

/-- Compactness of the zero set, even on the unbounded spatial slab. -/
theorem isCompact_slabMap_zeros {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) :
    IsCompact (slabMap H ⁻¹' zeroSection n N) := by
  let j : I × (Fin q → I) → Euclidean q × I := fun z => (cubePoint 1 z.2, z.1)
  have hj : Continuous j := (continuous_pi fun i => by
    change Continuous (fun z : I × (Fin q → I) => 1 * (2 * (z.2 i : ℝ) - 1))
    fun_prop).prodMk continuous_fst
  have hEq : j '' (H ⁻¹' zeroSection n N) = slabMap H ⁻¹' zeroSection n N := by
    ext z
    constructor
    · rintro ⟨⟨t, x⟩, hx, rfl⟩
      change H (t, toCube (cubePoint 1 x)) ∈ zeroSection n N
      change H (t, x) ∈ zeroSection n N at hx
      simpa using hx
    · intro hz
      refine ⟨(z.2, toCube z.1), hz, Prod.ext ?_ rfl⟩
      exact cubePoint_toCube_of_interior (slabMap_zero_inside H hz)
  rw [← hEq]
  exact (((isClosed_zeroSection n N).preimage H.toContinuousMap.continuous).isCompact).image hj

theorem mem_zeroLocus_iff_of_interior {q n N : ℕ} (u : CubicalLoop q (finiteThomStage n N))
    {x : Euclidean q} (hx : ∀ i, |x i| < 1) :
    x ∈ zeroLocus u ↔ u (toCube x) ∈ zeroSection n N := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change u y ∈ zeroSection n N at hy
    simpa using hy
  · intro hz
    exact ⟨toCube x, hz, cubePoint_toCube_of_interior hx⟩

/-- Throughout a fixed time slice the slab inverse image is exactly the
original embedded inverse image, in its own spatial coordinates. -/
theorem slabMap_slice_zeros {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    {t : I} (w : CubicalLoop q (finiteThomStage n N)) (ht : ∀ y, H (t, y) = w y) :
    {x : Euclidean q | slabMap H (x, t) ∈ zeroSection n N} = zeroLocus w := by
  ext x
  constructor
  · intro hx
    have hz : slabMap H (x, t) ∈ zeroSection n N := hx
    apply (mem_zeroLocus_iff_of_interior w (slabMap_zero_inside H hz)).mpr
    change H (t, toCube x) ∈ zeroSection n N at hz
    rwa [ht] at hz
  · intro hx
    have hz := (mem_zeroLocus_iff_of_interior w (zeroLocus_inside_cube w hx)).mp hx
    change H (t, toCube x) ∈ zeroSection n N
    rwa [ht]

/-- Choose a common finite stage and constant end collars, retaining the
actual embedded manifolds supplied with both endpoint lifts. -/
theorem exists_slabMap {d n : ℕ} {f g : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : TransverseLift g) (h : GenLoop.Homotopic f g) :
    ∃ (K : ℕ) (F' : TransverseLift f) (G' : TransverseLift g)
      (hF : F'.ambientDim = K) (hG : G'.ambientDim = K)
      (H : (hF ▸ F'.loop : CubicalLoop (d + n) (finiteThomStage n K)).val.HomotopyRel
        (hG ▸ G'.loop : CubicalLoop (d + n) (finiteThomStage n K)).val
        (Cube.boundary (Fin (d + n)))),
      F'.preimage = F.preimage ∧ G'.preimage = G.preimage ∧
      (∀ (t : I) (_ht : (t : ℝ) ≤ 1 / 4) y, H (t, y) =
        (hF ▸ F'.loop : CubicalLoop (d + n) (finiteThomStage n K)) y) ∧
      (∀ (t : I) (_ht : 3 / 4 ≤ (t : ℝ)) y, H (t, y) =
        (hG ▸ G'.loop : CubicalLoop (d + n) (finiteThomStage n K)) y) := by
  obtain ⟨K, F', G', hF, hG, heF, heG, hh⟩ := exists_common_finite_homotopy F G h
  obtain ⟨H, hleft, hright⟩ := exists_collared_homotopy hh
  exact ⟨K, F', G', hF, hG, H, heF, heG, hleft, hright⟩


open SmoothManifolds (exists_rightHalfSpace_productCoordinates exists_product_smoothManifold
  subset_maximalExtension productAtlas_isContDiffAtlas productChart_source
  productChart_val intrinsicBoundary_iff_chart)
open SmoothManifolds.ModelData (ModelChart)
open SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
open SmoothManifolds.ProductData SmoothManifolds.EmbeddedData
open SmoothManifolds.TransverseHomotopy SmoothManifolds.TransverseHomotopyData
open scoped ContDiff Matrix.Norms.Elementwise

/-- The standard slab has product charts whose last coordinate is time at
the left end and reflected time at the right end. -/
theorem exists_slab_structure {q : ℕ} {X : Type} [TopologicalSpace X]
    (E : SmoothManifold q .euclidean X) :
    ∃ (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
      (S : SmoothManifold (q + 1) .halfSpace (X × I)),
      (∀ z, C.linearEquiv z (Fin.last q) = z.2 (Fin.last 0)) ∧
      S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val) ∧
      intrinsicBoundary S = {z | z.2 = 0 ∨ z.2 = 1} := by
  obtain ⟨C, hC⟩ := exists_rightHalfSpace_productCoordinates q 0
  change ∀ z, C.linearEquiv z (Fin.last q) = z.2 (Fin.last 0) at hC
  obtain ⟨S, _, hS⟩ := exists_product_smoothManifold E intervalManifold C
  refine ⟨C, S, hC, hS, ?_⟩
  have hsub := subset_maximalExtension
    (productAtlas_isContDiffAtlas C ⊤ _ _ E.smoothStructure.property.1
      intervalManifold.smoothStructure.property.1)
  ext z
  obtain ⟨e, he, hzE⟩ := E.smoothStructure.property.1.1 z.1
  by_cases hz : (z.2 : ℝ) < 1
  · let c := productChart C e intervalLeftChart
    have hc : c ∈ S.smoothStructure.val := by
      rw [hS]
      exact hsub ⟨_, he, _, intervalLeftChart_mem _ intervalManifold_standard, rfl⟩
    have hp : z ∈ c.source := by
      rw [show c = _ from rfl, productChart_source, intervalLeftChart_source]
      exact ⟨hzE, hz⟩
    rw [intrinsicBoundary_iff_chart S c hc z hp]
    change C.linearEquiv ((e z.1).val, (intervalLeftChart z.2).val)
        (Fin.last q) = 0 ↔ z.2 = 0 ∨ z.2 = 1
    rw [hC, intervalLeftChart_val]
    constructor
    · exact fun h => Or.inl (Subtype.ext h)
    · rintro (h | h)
      · exact congrArg Subtype.val h
      · rw [h] at hz
        change (1 : ℝ) < 1 at hz
        exact (lt_irrefl _ hz).elim
  · have ht : z.2 = 1 := Subtype.ext (le_antisymm z.2.property.2 (not_lt.mp hz))
    let c := productChart C e intervalRightChart
    have hc : c ∈ S.smoothStructure.val := by
      rw [hS]
      exact hsub ⟨_, he, _, intervalRightChart_mem _ intervalManifold_standard, rfl⟩
    have hp : z ∈ c.source := by
      rw [show c = _ from rfl, productChart_source, intervalRightChart_source]
      exact ⟨hzE, by simp [ht]⟩
    rw [intrinsicBoundary_iff_chart S c hc z hp]
    change C.linearEquiv ((e z.1).val, (intervalRightChart z.2).val)
        (Fin.last q) = 0 ↔ z.2 = 0 ∨ z.2 = 1
    rw [hC, intervalRightChart_val]
    simp [ht]


open JointGeometry.RelativeTransverse hiding scaledVector
open JointGeometry.RelativeTransverse.ParameterSpecs (scaledVector)
open SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.FrameData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open private differential_range_eq_fderiv_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseParameter

/-- In any genuine source chart, an ambient smooth extension whose vector
coordinate has rank at least the fiber rank gives manifold transversality. -/
theorem transverse_of_vector_extension {q n N : ℕ} {a : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (S : SmoothManifold q a X)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (x : X) (hz : f x ∈ openZero n N)
    (c : ModelChart q a X) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    {U : Set (Euclidean q)} (hU : IsOpen U) (hxU : (c x).val ∈ U)
    {v : Euclidean q → Euclidean N} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (he : (fun y => v (c y).val) =ᶠ[nhds x] (scaledVector ∘ f))
    (hr : n ≤ Module.finrank ℝ (fderiv ℝ v (c x).val).toLinearMap.range) :
    TransverseAt S.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f x hz := by
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have hvec := smooth_scaledVector B E hE
  obtain ⟨hcomp, hcompD⟩ := Geo06.TangentDifferential.differential_comp_eq
    S B.total E f scaledVector hf hvec x
  have heq := differential_range_eq_fderiv_range S E (scaledVector ∘ f) hcomp
    x c hc hx hE U v hU hxU hv he
  apply transverse_of_scaledVector_rank B E S f hf x hz hvec
  rw [← hcompD]
  exact hr.trans_eq heq.symm

/-- The frozen derivative range test gives rank equal to the normal rank. -/
theorem normalDerivative_rank_at_zero {q n N : ℕ}
    {u : CubicalLoop q (finiteThomStage n N)} (hu : IsTransverse u)
    {x : Euclidean q} (hx : x ∈ zeroLocus u) :
    Module.finrank ℝ (normalDerivative u x).toLinearMap.range = n := by
  obtain ⟨_, _, _, _, _, h⟩ := hu
  obtain ⟨p, _, _, hp⟩ := h x hx
  rw [hp, planeRank]


open SmoothManifolds.SphereTorusData (Sphere squareSum omitCoordinate)
open SmoothManifolds.SphereTorus (continuous_squareSum)

private theorem sq_le_squareSum {q : ℕ} (x : Euclidean q) (i : Fin q) :
    (x i) ^ 2 ≤ squareSum x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem compactSpace_spatialSphere (q : ℕ) : CompactSpace (Sphere q) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : Euclidean (q + 1) | squareSum x = 1}
  refine (isCompact_univ_pi fun _ : Fin (q + 1) => isCompact_Icc
    (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (continuous_squareSum _) continuous_const) ?_
  intro x hx
  rw [mem_univ_pi]
  intro i
  have h := sq_le_squareSum x i
  change squareSum x = 1 at hx
  rw [hx] at h
  exact ⟨by nlinarith, by nlinarith⟩

/-- The spatial atlas coordinate used to insert the cube in the upper
hemisphere of a compact source. -/
def sphereSpatial {q : ℕ} (z : Sphere q) : Euclidean q :=
  (q + 1 : ℝ) • omitCoordinate 0 z.val

theorem continuous_sphereSpatial {q : ℕ} : Continuous (sphereSpatial (q := q)) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : Sphere q => (q + 1 : ℝ) * z.val ((0 : Fin (q + 1)).succAbove i))
  exact continuous_const.mul
    ((continuous_apply ((0 : Fin (q + 1)).succAbove i)).comp continuous_subtype_val)

private theorem sphereSpatial_large_on_equator {q : ℕ} (z : Sphere q)
    (h : z.val 0 = 0) : ∃ i, 1 ≤ |sphereSpatial z i| := by
  by_contra! hsmall
  have he : squareSum (omitCoordinate 0 z.val) = 1 := by
    have hz := z.property
    unfold squareSum at hz ⊢
    rw [Fin.sum_univ_succ, h] at hz
    simpa [omitCoordinate] using hz
  have hbound : ∀ i, (sphereSpatial z i) ^ 2 ≤ 1 := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    nlinarith
  have hsum : squareSum (sphereSpatial z) ≤ q := by
    unfold squareSum
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
  have hscale : squareSum (sphereSpatial z) = (q + 1 : ℝ) ^ 2 := by
    unfold sphereSpatial squareSum at *
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, he, mul_one]
  rw [hscale] at hsum
  nlinarith [show (0 : ℝ) ≤ q by positivity]

/-- Extend the homotopy to a compact sphere times the interval. All its
non-basepoint values remain in a single spatial chart. -/
noncomputable def compactSlabMap {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) :
    C(Sphere q × I, finiteThomStage n N) := by
  classical
  let U : Set (Sphere q × I) := {z | 0 < z.1.val 0}
  let j : Sphere q × I → Euclidean q × I := fun z => (sphereSpatial z.1, z.2)
  have hU : IsOpen U :=
    isOpen_lt continuous_const (((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst)
  have hc : Continuous (slabMap H ∘ j) :=
    (slabMap H).continuous.comp ((continuous_sphereSpatial.comp continuous_fst).prodMk continuous_snd)
  refine ⟨U.piecewise (slabMap H ∘ j) (fun _ => basepoint onSphere),
    hc.piecewise ?_ continuous_const⟩
  intro z hz
  have hz' : z.1.val 0 = 0 := by
    have h₁ : z ∈ closure U := hz.1
    have h₂ : z ∉ U := by simpa [frontier, hU.interior_eq] using hz.2
    refine le_antisymm (le_of_not_gt h₂) ?_
    exact closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le continuous_const
        (((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst)) h₁
  obtain ⟨i, hi⟩ := sphereSpatial_large_on_equator z.1 hz'
  exact slabMap_off_interior H (j z) hi

theorem compactSlabMap_of_positive {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) {z : Sphere q × I}
    (hz : 0 < z.1.val 0) :
    compactSlabMap H z = slabMap H (sphereSpatial z.1, z.2) := by
  classical
  simp [compactSlabMap, Set.piecewise, hz]

theorem compactSlabMap_zero_inside {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q))) {z : Sphere q × I}
    (hz : compactSlabMap H z ∈ zeroSection n N) :
    0 < z.1.val 0 ∧ ∀ i, |sphereSpatial z.1 i| < 1 := by
  classical
  by_cases hp : 0 < z.1.val 0
  · rw [compactSlabMap_of_positive H hp] at hz
    exact ⟨hp, slabMap_zero_inside H hz⟩
  · have hv : compactSlabMap H z = basepoint onSphere := by
      simp [compactSlabMap, Set.piecewise, hp]
      rfl
    rw [hv] at hz
    exact (basepoint_not_mem_zeroSection n N hz).elim


open SmoothManifolds.SphereTorus (hemisphereChart)

/-- The affine scaling places the entire closed spatial cube in the
target of the positive hemisphere chart. -/
theorem sphereChart_scaled_mem {q : ℕ} {x : Euclidean q} (hx : ∀ i, |x i| ≤ 1) :
    (⟨(q + 1 : ℝ)⁻¹ • x, mem_univ _⟩ :
      SmoothManifolds.ModelData.ModelSpace q .euclidean) ∈
      (hemisphereChart (0 : Fin (q + 1)) true).target := by
  change squareSum ((q + 1 : ℝ)⁻¹ • x) < 1
  have hq : 0 < (q + 1 : ℝ) := by positivity
  have h : squareSum x ≤ q := by
    unfold squareSum
    calc
      (∑ i, x i ^ 2) ≤ ∑ _i : Fin q, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by
          have hi := abs_le.mp (hx i)
          nlinarith
      _ = q := by simp
  simp only [squareSum, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change ((q + 1 : ℝ)⁻¹) ^ 2 * squareSum x < 1
  rw [inv_pow, mul_comm, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [show (0 : ℝ) ≤ q by positivity]

/-- Lift a spatial point through the positive hemisphere coordinates. -/
noncomputable def spherePoint {q : ℕ} (x : Euclidean q) : Sphere q :=
  (hemisphereChart (0 : Fin (q + 1)) true).symm
    ⟨(q + 1 : ℝ)⁻¹ • x, mem_univ _⟩

theorem spherePoint_positive {q : ℕ} {x : Euclidean q} (hx : ∀ i, |x i| ≤ 1) :
    0 < (spherePoint x).val 0 :=
  (hemisphereChart _ _).map_target (sphereChart_scaled_mem hx)

theorem sphereSpatial_spherePoint {q : ℕ} {x : Euclidean q} (hx : ∀ i, |x i| ≤ 1) :
    sphereSpatial (spherePoint x) = x := by
  have h := congrArg Subtype.val ((hemisphereChart _ _).right_inv (sphereChart_scaled_mem hx))
  change omitCoordinate 0 (spherePoint x).val = (q + 1 : ℝ)⁻¹ • x at h
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  simp [sphereSpatial, h, smul_smul, hq]

theorem spherePoint_sphereSpatial {q : ℕ} {y : Sphere q} (hy : 0 < y.val 0) :
    spherePoint (sphereSpatial y) = y := by
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  have he : (q + 1 : ℝ)⁻¹ • sphereSpatial y = omitCoordinate 0 y.val := by
    simp [sphereSpatial, smul_smul, hq]
  unfold spherePoint
  rw [he]
  exact (hemisphereChart _ _).left_inv hy

/-- The compact extension has exactly the same zeros in each fixed slice,
via the specified spatial chart. -/
theorem compactSlabMap_slice_zeros {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    {t : I} (w : CubicalLoop q (finiteThomStage n N)) (ht : ∀ y, H (t, y) = w y) :
    {z : Sphere q | compactSlabMap H (z, t) ∈ zeroSection n N} =
      spherePoint '' zeroLocus w := by
  ext z
  constructor
  · intro hz
    change compactSlabMap H (z, t) ∈ zeroSection n N at hz
    have hz' := compactSlabMap_zero_inside H hz
    rw [compactSlabMap_of_positive H hz'.1] at hz
    refine ⟨sphereSpatial z, ?_, spherePoint_sphereSpatial hz'.1⟩
    rw [← slabMap_slice_zeros H w ht]
    exact hz
  · rintro ⟨x, hx, rfl⟩
    have hx' (i) := (zeroLocus_inside_cube w hx i).le
    change compactSlabMap H (spherePoint x, t) ∈ zeroSection n N
    rw [compactSlabMap_of_positive H (spherePoint_positive hx'), sphereSpatial_spherePoint hx']
    rw [← slabMap_slice_zeros H w ht] at hx
    exact hx


/-- Closed time collars on which approximation and perturbation can be fixed. -/
def fixedCollars (X : Type) : Set (X × I) :=
  {z | (z.2 : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (z.2 : ℝ)}

theorem isClosed_fixedCollars {X : Type} [TopologicalSpace X] :
    IsClosed (fixedCollars X) :=
  (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))

/-- The open end neighborhoods include the fixed collars near each zero.
Their spatial factors are the regions of smoothness of the given ends. -/
def openEndRegions {q : ℕ} (L R : Set (Euclidean q)) : Set (Sphere q × I) :=
  {z | 0 < z.1.val 0} ∩
    ({z | (z.2 : ℝ) < 1 / 4} ∩ {z | sphereSpatial z.1 ∈ L} ∪
      {z | 3 / 4 < (z.2 : ℝ)} ∩ {z | sphereSpatial z.1 ∈ R})

theorem isOpen_openEndRegions {q : ℕ} {L R : Set (Euclidean q)}
    (hL : IsOpen L) (hR : IsOpen R) : IsOpen (openEndRegions L R) := by
  have ht : Continuous (fun z : Sphere q × I => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun z : Sphere q × I => sphereSpatial z.1) :=
    continuous_sphereSpatial.comp continuous_fst
  exact (isOpen_lt continuous_const
    (((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst)).inter
      (((isOpen_lt ht continuous_const).inter (hL.preimage hx)).union
        ((isOpen_lt continuous_const ht).inter (hR.preimage hx)))

theorem fixedCollars_zeros_subset_endRegions {q n N : ℕ}
    {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (hleft : ∀ (t : I), (t : ℝ) ≤ 1 / 4 → ∀ y, H (t, y) = u y)
    (hright : ∀ (t : I), 3 / 4 ≤ (t : ℝ) → ∀ y, H (t, y) = v y)
    {L R : Set (Euclidean q)} (hL : zeroLocus u ⊆ L) (hR : zeroLocus v ⊆ R) :
    fixedCollars (Sphere q) ∩ compactSlabMap H ⁻¹' zeroSection n N ⊆ openEndRegions L R := by
  intro z hz
  have hp := (compactSlabMap_zero_inside H hz.2).1
  have hzero : slabMap H (sphereSpatial z.1, z.2) ∈ zeroSection n N := by
    rw [← compactSlabMap_of_positive H hp]
    exact hz.2
  refine ⟨hp, ?_⟩
  rcases hz.1 with hl | hr
  · have hlt : (z.2 : ℝ) < 1 / 4 := lt_of_le_of_lt hl (by norm_num)
    refine Or.inl ⟨hlt, hL ?_⟩
    rw [← slabMap_slice_zeros H u (hleft z.2 hlt.le)]
    exact hzero
  · have hlt : 3 / 4 < (z.2 : ℝ) := lt_of_lt_of_le (by norm_num) hr
    refine Or.inr ⟨hlt, hR ?_⟩
    rw [← slabMap_slice_zeros H v (hright z.2 hlt.le)]
    exact hzero

/-- Nested compact-source neighborhoods for relative smoothing at the zeros,
including the necessary collar compatibility. -/
theorem exists_compactSlab_smoothing_regions {q n N : ℕ}
    {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (hleft : ∀ (t : I), (t : ℝ) ≤ 1 / 4 → ∀ y, H (t, y) = u y)
    (hright : ∀ (t : I), 3 / 4 ≤ (t : ℝ) → ∀ y, H (t, y) = v y)
    {L R : Set (Euclidean q)} (hLo : IsOpen L) (hRo : IsOpen R)
    (hL : zeroLocus u ⊆ L) (hR : zeroLocus v ⊆ R) :
    ∃ V U : Set (Sphere q × I),
      IsOpen V ∧ IsOpen U ∧ compactSlabMap H ⁻¹' zeroSection n N ⊆ V ∧
      closure V ⊆ U ∧ U ⊆ {z | compactSlabMap H z ≠ basepoint onSphere} ∧
      fixedCollars (Sphere q) ∩ closure V ⊆ openEndRegions L R := by
  let := compactSpace_spatialSphere q
  exact exists_smoothingNeighborhoods (compactSlabMap H) (isOpen_openEndRegions hLo hRo)
    isClosed_fixedCollars (fixedCollars_zeros_subset_endRegions H hleft hright hL hR)


/-- A time-independent endpoint formula keeps the full normal rank in the
slab chart. The same calculation also applies to the horizontal boundary
chart, where the spatial coordinate change is invertible. -/
theorem endpoint_vector_rank_in_chart {q m n N : ℕ}
    {u : CubicalLoop q (finiteThomStage n N)} (hu : IsTransverse u)
    (A : Euclidean m →L[ℝ] Euclidean q) (hA : Function.Surjective A)
    {z : Euclidean m} (hz : A z ∈ zeroLocus u) :
    Module.finrank ℝ
      (fderiv ℝ (fun y => (coordinateMap u (A y)).2.2) z).toLinearMap.range = n := by
  have hr := normalDerivative_rank_at_zero hu hz
  obtain ⟨V, hV, hzero, _, hs, _⟩ := hu
  have hd : DifferentiableAt ℝ (fun x => (coordinateMap u x).2.2) (A z) := by
    apply (hs.snd.snd.contDiffAt (hV.mem_nhds (hzero hz))).differentiableAt
    simp
  have he := (hd.hasFDerivAt.comp z A.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (coordinateMap u (A y)).2.2) z =
    (normalDerivative u (A z)).comp A at he
  rw [he]
  change Module.finrank ℝ
    ((normalDerivative u (A z)).toLinearMap.comp A.toLinearMap).range = n
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hA)]
  exact hr


/-- Spatial projection in the compact cylinder's ambient product coordinates,
including the scaling of its spatial hemisphere chart. -/
noncomputable def slabSpatialProjection {q : ℕ}
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace) :
    Euclidean (q + 1) →L[ℝ] Euclidean q :=
  (q + 1 : ℝ) • (ContinuousLinearMap.fst ℝ
    (Euclidean q) (Euclidean 1)).comp C.linearEquiv.symm.toContinuousLinearMap

theorem slabSpatialProjection_surjective {q : ℕ}
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace) :
    Function.Surjective (slabSpatialProjection C) := by
  intro x
  refine ⟨C.linearEquiv ((q + 1 : ℝ)⁻¹ • x, 0), ?_⟩
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  simp [slabSpatialProjection, smul_smul, hq]

theorem slabSpatialProjection_chart {q : ℕ}
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
    (b : ModelChart 1 .halfSpace I) (z : Sphere q × I) :
    slabSpatialProjection C
      (productChart C (hemisphereChart (0 : Fin (q + 1)) true) b z).val =
      sphereSpatial z.1 := by
  rw [productChart_val]
  change (q + 1 : ℝ) •
    (C.linearEquiv.symm (C.linearEquiv
      (omitCoordinate 0 z.1.val, (b z.2).val))).1 = _
  rw [C.linearEquiv.symm_apply_apply]
  rfl

/-- The finite disk coordinates are already smooth on the relevant part of
each constant end collar, including the actual time boundary. -/
theorem vectorSmoothAt_compactSlabMap_collar {q n N : ℕ}
    {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (E : SmoothManifold q .euclidean (Sphere q))
    (hE : hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (q + 1) .halfSpace (Sphere q × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    (b : ModelChart 1 .halfSpace I) (hb : b ∈ intervalManifold.smoothStructure.val)
    (w : CubicalLoop q (finiteThomStage n N)) {J : Set I} (hJ : IsOpen J)
    (hH : ∀ t ∈ J, ∀ y, H (t, y) = w y)
    {V : Set (Euclidean q)} (hV : IsOpen V)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap w) V)
    (z : Sphere q × I) (hz : 0 < z.1.val 0) (hzJ : z.2 ∈ J)
    (hzb : z.2 ∈ b.source) (hzV : sphereSpatial z.1 ∈ V) :
    VectorSmoothAt S.smoothStructure.val (coordinates ∘ compactSlabMap H) z := by
  let c := productChart C (hemisphereChart (0 : Fin (q + 1)) true) b
  have hc : c ∈ S.smoothStructure.val := by
    rw [hS]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas C ⊤ _ _ E.smoothStructure.property.1
        intervalManifold.smoothStructure.property.1) ⟨_, hE, _, hb, rfl⟩
  have hzc : z ∈ c.source := by
    change z ∈ (productChart C (hemisphereChart (0 : Fin (q + 1)) true) b).source
    rw [productChart_source]
    exact ⟨hz, hzb⟩
  let A := slabSpatialProjection C
  have ha (p : Sphere q × I) : A (c p).val = sphereSpatial p.1 :=
    slabSpatialProjection_chart C b p
  apply SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart S _ z c hc hzc
    (A ⁻¹' V) (hV.preimage A.continuous) (show A (c z).val ∈ V from ha z ▸ hzV)
    (coordinateMap w ∘ A) (hw.comp A.contDiff.contDiffOn (fun _ h => h))
  have hp : ∀ᶠ p : Sphere q × I in nhds z, 0 < p.1.val 0 :=
    (isOpen_lt continuous_const
      (((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst)).mem_nhds hz
  filter_upwards [hp, (hJ.preimage continuous_snd).mem_nhds hzJ] with p hp ht
  rw [Function.comp_apply, ha]
  change coordinates (w (toCube (sphereSpatial p.1))) = coordinates (compactSlabMap H p)
  rw [compactSlabMap_of_positive H hp]
  change coordinates (w (toCube (sphereSpatial p.1))) =
    coordinates (H (p.2, toCube (sphereSpatial p.1)))
  rw [hH p.2 ht]


open private continuous_intervalProduct from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry

/-- Relative smoothing inside the open disk bundle, formulated directly
in the ambient-extension atlas used for the transverse inverse image. -/
theorem exists_smooth_disk_near_zeros {m n N : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type} [TopologicalSpace M]
    (S : SmoothManifold m a M) (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) {V U F : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hF : IsClosed F)
    (hVU : closure V ⊆ U) (hzeros : f ⁻¹' zeroSection n N ⊆ V)
    (hbp : ∀ x ∈ U, f x ≠ basepoint onSphere)
    (SU : SmoothManifold m a U)
    (hloc : LocallySmoothOnSubsetToManifold SU.smoothStructure.val B.total.smoothStructure.val
      (Subtype.val ⁻¹' F) (fun x => ⟨f x.val.val, hbp _ x.val.property⟩))
    (SV : SmoothManifold m a V)
    (hi : IsSmoothMap SV SU (fun x => ⟨x.val, hVU (subset_closure x.property)⟩)) :
    ∃ (g : C(M, FiniteThom n (Fin N))) (H : f.HomotopyRel g (Uᶜ ∪ F))
      (gV : V → OpenDisk n N),
      (∀ x, (gV x).val = g x.val) ∧ IsSmoothMap SV B.total gV ∧
      ∀ t, (fun x => H (t, x)) ⁻¹' zeroSection n N ⊆ V := by
  classical
  let fU : U → OpenDisk n N := fun x => ⟨f x.val, hbp x.val x.property⟩
  let O : Set (U × OpenDisk n N) :=
    {z | z.1.val ∈ V} ∪ {z | z.2 ∉ openZero n N}
  have hO : IsOpen O := (hV.preimage (continuous_subtype_val.comp continuous_fst)).union
    (((isClosed_zeroSection n N).preimage continuous_subtype_val).isOpen_compl.preimage continuous_snd)
  have hgraph (x : U) : (x, fU x) ∈ O := by
    by_cases hx : x.val ∈ V
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (hzeros h))
  obtain ⟨gU, hgU, _, K, hK, hK0, hK1, hKF, hKO, _⟩ :=
    SmoothManifolds.RelativeManifoldApproximation.relative_manifold_approximation
      SU B.total (Subtype.val ⁻¹' F) fU O (hF.preimage continuous_subtype_val)
      ((f.continuous.comp continuous_subtype_val).subtype_mk _) hloc hO hgraph
  obtain ⟨r, hr, hrI, ⟨W, _, hVW, hr1⟩, hrU⟩ :=
    SmoothManifolds.exists_smooth_cutoff S (closure V) U isClosed_closure hU hVU
  have hrc : Continuous r :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuous_apply (0 : Fin 1)).continuousAt.comp (hr x).1
  let χ : C(M, I) := ⟨fun x => ⟨r x, hrI x⟩, hrc.subtype_mk _⟩
  let L (z : I × M) : FiniteThom n (Fin N) :=
    if hz : z.2 ∈ U then (K (intervalProduct z.1 (χ z.2), ⟨z.2, hz⟩)).val else f z.2
  have hLp (t : I) (x : M) (hx : x ∈ U) :
      L (t, x) = (K (intervalProduct t (χ x), ⟨x, hx⟩)).val := dite_eq_left hx
  have hLn (t : I) (x : M) (hx : x ∉ U) : L (t, x) = f x := dite_eq_right hx
  have hK0' (x : U) : (K ((0 : I), x)).val = f x.val :=
    congrArg Subtype.val (hK0 x)
  have hK1' (x : U) : K ((1 : I), x) = gU x := hK1 x
  have hL0 (x : M) : L (0, x) = f x := by
    by_cases hx : x ∈ U
    · have h : intervalProduct 0 (χ x) = 0 := Subtype.ext (zero_mul _)
      rw [hLp 0 x hx, h]
      exact hK0' ⟨x, hx⟩
    · exact hLn 0 x hx
  have hLf (t : I) (x : M) (hx : x ∉ tsupport r) : L (t, x) = f x := by
    by_cases hxU : x ∈ U
    · have hx0 : r x = 0 := Function.notMem_support.mp fun h => hx (subset_closure h)
      have h : intervalProduct t (χ x) = 0 := Subtype.ext (by
        change (t : ℝ) * r x = 0
        rw [hx0, mul_zero])
      rw [hLp t x hxU, h]
      exact hK0' ⟨x, hxU⟩
    · exact hLn t x hxU
  have hLc : Continuous L := by
    let P : Set (I × M) := Prod.snd ⁻¹' U
    let Q : Set (I × M) := Prod.snd ⁻¹' (tsupport r)ᶜ
    have hP : IsOpen P := hU.preimage continuous_snd
    have hQ : IsOpen Q := isClosed_closure.isOpen_compl.preimage continuous_snd
    have hp : ContinuousOn L P := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let i : P → U := fun z => ⟨z.val.2, z.property⟩
      have hi' : Continuous i := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have ht : Continuous (fun z : P => intervalProduct z.val.1 (χ z.val.2)) :=
        continuous_intervalProduct.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (χ.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      refine (continuous_subtype_val.comp (hK.comp (ht.prodMk hi'))).congr ?_
      intro z
      exact (hLp z.val.1 z.val.2 z.property).symm
    have hq : ContinuousOn L Q :=
      (f.continuous.comp continuous_snd).continuousOn.congr fun z hz => hLf z.1 z.2 hz
    have hcov : P ∪ Q = univ := eq_univ_of_forall fun z =>
      (em (z.2 ∈ tsupport r)).elim (fun hm => Or.inl (hrU hm)) Or.inr
    exact continuousOn_univ.mp (hcov ▸ hp.union_of_isOpen hq hP hQ)
  let g : C(M, FiniteThom n (Fin N)) :=
    ⟨fun x => L (1, x), hLc.comp (continuous_const.prodMk continuous_id)⟩
  let H : f.HomotopyRel g (Uᶜ ∪ F) :=
    { toHomotopy :=
        { toContinuousMap := ⟨L, hLc⟩
          map_zero_left := hL0
          map_one_left := fun _ => rfl }
      prop' := by
        intro t x hx
        change L (t, x) = f x
        by_cases hxU : x ∈ U
        · have hxF := hx.resolve_left (fun h => h hxU)
          rw [hLp t x hxU]
          exact congrArg Subtype.val (hKF _ ⟨x, hxU⟩ hxF)
        · exact hLn t x hxU }
  let i : V → U := fun x => ⟨x.val, hVU (subset_closure x.property)⟩
  refine ⟨g, H, gU ∘ i, ?_, ?_, ?_⟩
  · intro x
    have hχ : χ x.val = 1 := Subtype.ext (hr1 (hVW (subset_closure x.property)))
    have ht : intervalProduct 1 (χ x.val) = 1 := by
      rw [hχ]
      exact Subtype.ext (one_mul _)
    change (gU (i x)).val = L (1, x.val)
    rw [hLp 1 x.val (i x).property, ht]
    exact congrArg Subtype.val (hK1' (i x)).symm
  · exact fun x => SmoothManifolds.manifoldContDiffAt_comp SU.smoothStructure.property.1.1
      (hi x) (hgU (i x))
  · intro t x hx
    change L (t, x) ∈ zeroSection n N at hx
    by_cases hxU : x ∈ U
    · rw [hLp t x hxU] at hx
      exact (hKO _ ⟨x, hxU⟩).resolve_right (fun hn => hn hx)
    · rw [hLn t x hxU] at hx
      exact hzeros hx


/-- Nested open subsets inherit compatible smooth structures from their
common ambient atlas. -/
theorem smooth_nested_open_subset {m : ℕ} {a : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X] (S : SmoothManifold m a X)
    {V U : Set X} (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U)
    (SV : SmoothManifold m a V) (SU : SmoothManifold m a U)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    (hSU : SU.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val U hU)) :
    IsSmoothMap SV SU (fun x => ⟨x.val, hVU x.property⟩) := by
  let f : V → U := fun x => ⟨x.val, hVU x.property⟩
  intro x
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x.val
  let v := c.subtypeRestr (s := ⟨V, hV⟩) ⟨x⟩
  let u := c.subtypeRestr (s := ⟨U, hU⟩) ⟨f x⟩
  have hv : v ∈ SV.smoothStructure.val := by
    rw [hSV]
    exact subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 V hV)
      ⟨⟨x⟩, c, hc, rfl⟩
  have hu : u ∈ SU.smoothStructure.val := by
    rw [hSU]
    exact subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
      ⟨⟨f x⟩, c, hc, rfl⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    SV.smoothStructure.property.1 SU.smoothStructure.property.1 f x).mpr
  refine ⟨(continuous_subtype_val.subtype_mk _).continuousAt, v, hv, u, hu,
    by simpa [v] using hx, by simpa [u, f] using hx, ?_⟩
  exact SmoothManifolds.LocalCoordinateExtension.self _ (fun y => (v y).val) x

open private flatten contDiff_flatten from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry

/-- The vector coordinate smoothness criterion is local, so a continuous
map into the open bundle can be smooth on a specified collar alone. -/
theorem smoothAt_openDisk_of_coordinates {m n N : ℕ} {a : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X] (S : SmoothManifold m a X) (B : BundleModels n N)
    (f : X → OpenDisk n N) (x : X)
    (hf : VectorSmoothAt S.smoothStructure.val (fun y => coordinates (f y).val) x) :
    ManifoldSmoothAt S.smoothStructure.val B.total.smoothStructure.val f x := by
  have hf' : VectorSmoothAt S.smoothStructure.val (flatCoordinates ∘ f) x :=
    hf.postcomp contDiff_flatten
  have hcont : ContinuousAt f x := isEmbedding_flatCoordinates.isInducing.continuousAt_iff.mpr hf'.1
  obtain ⟨d, hd, hx⟩ := B.total.smoothStructure.property.1.1 (f x)
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  let e := euclideanChart (Fintype.card (CoordIndex N))
  have hret := SmoothManifolds.TransversePreimage.immersion_coordinate_retraction
    B.total B.ambient flatCoordinates B.coordinates_embedding.1 (f x)
    (B.coordinates_embedding.2.2.1 (f x)) d e hd B.ambient_chart hx (mem_univ _)
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 B.total.smoothStructure.property.1 f x).mpr
  refine ⟨hcont, c, hc, d, hd, hxc, hx, ?_⟩
  exact SmoothManifolds.LocalCoordinateExtension.comp
    (SmoothManifolds.LocalCoordinateExtension.precomp (h := f) hret hcont rfl) (hf'.2 c hc hxc)


/-- Smooth the compactified homotopy near its entire zero set, with the
actual transverse end representatives fixed on the closed time collars. -/
theorem exists_smoothed_compactSlabMap {q n N : ℕ}
    {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (hleft : ∀ (t : I), (t : ℝ) ≤ 1 / 4 → ∀ y, H (t, y) = u y)
    (hright : ∀ (t : I), 3 / 4 ≤ (t : ℝ) → ∀ y, H (t, y) = v y)
    (hu : IsTransverse u) (hv : IsTransverse v) (B : BundleModels n N) :
    ∃ (E : SmoothManifold q .euclidean (Sphere q))
      (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
      (S : SmoothManifold (q + 1) .halfSpace (Sphere q × I))
      (V : Set (Sphere q × I)) (hV : IsOpen V)
      (SV : SmoothManifold (q + 1) .halfSpace V)
      (g : C(Sphere q × I, FiniteThom n (Fin N)))
      (gV : V → OpenDisk n N),
      hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val ∧
      (∀ z, C.linearEquiv z (Fin.last q) = z.2 (Fin.last 0)) ∧
      S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val) ∧
      intrinsicBoundary S = {z | z.2 = 0 ∨ z.2 = 1} ∧
      SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val V hV) ∧
      intrinsicBoundary SV = Subtype.val ⁻¹' intrinsicBoundary S ∧
      g ⁻¹' zeroSection n N ⊆ V ∧
      EqOn g (compactSlabMap H) (fixedCollars (Sphere q)) ∧
      (∀ x, (gV x).val = g x.val) ∧ IsSmoothMap SV B.total gV := by
  obtain ⟨L, hlo, hlz, _, hls, _⟩ := hu
  obtain ⟨R, hro, hrz, _, hrs, _⟩ := hv
  obtain ⟨V, U, hV, hU, hz, hVU, hbp, hFA⟩ :=
    exists_compactSlab_smoothing_regions H hleft hright hlo hro hlz hrz
  obtain ⟨_, hAtlas, E, _, hE⟩ := SmoothManifolds.SphereTorus.sphereManifold q
  have he : hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val := by
    rw [hE]
    exact subset_maximalExtension hAtlas
      ⟨0, true, SmoothManifolds.SphereTorus.hemisphereChart_spec 0 true⟩
  obtain ⟨C, S, hC, hS, hboundary⟩ := exists_slab_structure E
  let A := openEndRegions L R
  let F := fixedCollars (Sphere q)
  let U' := U \ (F \ A)
  have ha : IsOpen A := isOpen_openEndRegions hlo hro
  have hf : IsClosed F := isClosed_fixedCollars
  have ho : IsOpen U' := hU.sdiff (hf.sdiff ha)
  have hVU' : closure V ⊆ U' :=
    fun _ hx => ⟨hVU hx, fun hh => hh.2 (hFA ⟨hh.1, hx⟩)⟩
  obtain ⟨SU, _, hSU, hui, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S U' ho
  obtain ⟨SV, _, hSV, _, hSVb⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S V hV
  have hbp' (x : Sphere q × I) (hx : x ∈ U') : compactSlabMap H x ≠ basepoint onSphere :=
    hbp hx.1
  let fU : U' → OpenDisk n N := fun x => ⟨compactSlabMap H x.val, hbp' x.val x.property⟩
  have hloc : LocallySmoothOnSubsetToManifold SU.smoothStructure.val B.total.smoothStructure.val
      (Subtype.val ⁻¹' F) (fun x => fU x.val) := by
    intro x
    refine ⟨Subtype.val ⁻¹' A, ha.preimage continuous_subtype_val, ?_, fU, ?_, fun _ _ => rfl⟩
    · by_contra h
      exact x.val.property.2 ⟨x.property, h⟩
    · intro y hy
      have hvec : VectorSmoothAt S.smoothStructure.val (coordinates ∘ compactSlabMap H) y.val := by
        have hp : 0 < y.val.1.val 0 := hy.1
        rcases hy.2 with hl | hr
        · refine vectorSmoothAt_compactSlabMap_collar H E he C S hS intervalLeftChart
            (intervalLeftChart_mem _ intervalManifold_standard) u
            (J := {t | (t : ℝ) < 1 / 4}) (isOpen_lt continuous_subtype_val continuous_const)
            (fun t ht => hleft t (le_of_lt ht)) hlo hls y.val hp hl.1 ?_ hl.2
          rw [intervalLeftChart_source]
          exact lt_trans (show (y.val.2 : ℝ) < 1 / 4 from hl.1) (by norm_num)
        · refine vectorSmoothAt_compactSlabMap_collar H E he C S hS intervalRightChart
            (intervalRightChart_mem _ intervalManifold_standard) v
            (J := {t | 3 / 4 < (t : ℝ)}) (isOpen_lt continuous_const continuous_subtype_val)
            (fun t ht => hright t (le_of_lt ht)) hro hrs y.val hp hr.1 ?_ hr.2
          rw [intervalRightChart_source]
          exact lt_trans (by norm_num) (show 3 / 4 < (y.val.2 : ℝ) from hr.1)
      exact smoothAt_openDisk_of_coordinates SU B fU y
        (VectorSmoothAt.comp (g := (Subtype.val : U' → _))
          S.smoothStructure.property.1.1 hvec (hui y))
  obtain ⟨g, K, gV, hgV, hsmooth, hz'⟩ :=
    exists_smooth_disk_near_zeros S B (compactSlabMap H) ho hV hf hVU' hz hbp'
      SU hloc SV (smooth_nested_open_subset S hV ho (subset_closure.trans hVU') SV SU hSV hSU)
  refine ⟨E, C, S, V, hV, SV, g, gV, he, hC, hS, hboundary, hSV, hSVb, ?_, ?_, hgV, hsmooth⟩
  · intro x hx
    apply hz' 1
    change g x ∈ zeroSection n N at hx
    change K.toHomotopy.toContinuousMap (1, x) ∈ zeroSection n N
    exact (K.apply_one x).symm ▸ hx
  · intro x hx
    exact ((K.apply_one x).symm.trans (K.prop 1 x (Or.inr hx)))


open SmoothManifolds.BoundaryRegularLevels (snocZero snocZero_apply)

/-- Restricting to the genuine face of the product chart still projects
surjectively to all original spatial directions. -/
theorem slabSpatialProjection_face_surjective {q : ℕ}
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
    (hC : ∀ z, C.linearEquiv z (Fin.last q) = z.2 (Fin.last 0)) :
    Function.Surjective ((slabSpatialProjection C).comp (snocZero q)) := by
  intro x
  let z := C.linearEquiv ((q + 1 : ℝ)⁻¹ • x, 0)
  have hz : z (Fin.last q) = 0 := hC _
  have he : snocZero q (Fin.init z) = z := by
    rw [snocZero_apply, ← hz, Fin.snoc_init_self]
  refine ⟨Fin.init z, ?_⟩
  simp only [ContinuousLinearMap.comp_apply, he]
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  simp [z, slabSpatialProjection, smul_smul, hq]

/-- Either a full slab chart or an induced face chart can test an end
representative by the same surjective projection onto its spatial chart. -/
theorem transverse_of_end_chart {q m n N : ℕ} {a : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (S : SmoothManifold m a X)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (x : X) (hz : f x ∈ openZero n N)
    (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (w : CubicalLoop q (finiteThomStage n N)) (hw : IsTransverse w)
    (A : Euclidean m →L[ℝ] Euclidean q) (hA : Function.Surjective A)
    (hx0 : A (c x).val ∈ zeroLocus w)
    (he : (fun y => w (toCube (A (c y).val))) =ᶠ[nhds x] (fun y => (f y).val)) :
    TransverseAt S.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f x hz := by
  have hr := (endpoint_vector_rank_in_chart hw A hA hx0).ge
  obtain ⟨V, hV, hzeros, _, hdiff, _⟩ := hw
  apply transverse_of_vector_extension B S f hf x hz c hc hx
    (U := A ⁻¹' V) (hV.preimage A.continuous) (hzeros hx0)
    (v := fun y => (coordinateMap w (A y)).2.2)
    (hdiff.snd.snd.comp A.contDiff.contDiffOn (fun _ h => h)) ?_ hr
  exact he.fun_comp (fun y => (coordinates y).2.2)


/-- The smoothed representative retains the original coordinate germ on
every open portion of a fixed end collar. -/
theorem end_chart_data {q n N : ℕ} {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (E : SmoothManifold q .euclidean (Sphere q))
    (hE : hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (q + 1) .halfSpace (Sphere q × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    {V : Set (Sphere q × I)} (hV : IsOpen V) (SV : SmoothManifold (q + 1) .halfSpace V)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    (g : C(Sphere q × I, FiniteThom n (Fin N))) (gV : V → OpenDisk n N)
    (hgV : ∀ x, (gV x).val = g x.val)
    (hfix : EqOn g (compactSlabMap H) (fixedCollars (Sphere q)))
    (b : ModelChart 1 .halfSpace I) (hb : b ∈ intervalManifold.smoothStructure.val)
    (w : CubicalLoop q (finiteThomStage n N)) {J : Set I} (hJ : IsOpen J)
    (hF : ∀ t ∈ J, ∀ p, (p, t) ∈ fixedCollars (Sphere q))
    (hH : ∀ t ∈ J, ∀ y, H (t, y) = w y)
    (z : V) (hz : gV z ∈ openZero n N) (hzJ : z.val.2 ∈ J) (hzb : z.val.2 ∈ b.source) :
    ∃ c : ModelChart (q + 1) .halfSpace V,
      c ∈ SV.smoothStructure.val ∧ z ∈ c.source ∧
      slabSpatialProjection C (c z).val ∈ zeroLocus w ∧
      (fun y => w (toCube (slabSpatialProjection C (c y).val))) =ᶠ[nhds z]
        (fun y => (gV y).val) := by
  have hzero : compactSlabMap H z.val ∈ zeroSection n N := by
    rw [← hfix (hF z.val.2 hzJ z.val.1), ← hgV]
    exact hz
  have hpos := (compactSlabMap_zero_inside H hzero).1
  let e := productChart C (hemisphereChart (0 : Fin (q + 1)) true) b
  let c := e.subtypeRestr (s := ⟨V, hV⟩) ⟨z⟩
  have he : e ∈ S.smoothStructure.val := by
    rw [hS]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas C ⊤ _ _ E.smoothStructure.property.1
        intervalManifold.smoothStructure.property.1) ⟨_, hE, _, hb, rfl⟩
  have hc : c ∈ SV.smoothStructure.val := by
    rw [hSV]
    exact subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 V hV)
      ⟨⟨z⟩, e, he, rfl⟩
  have hze : z.val ∈ e.source := by
    change z.val ∈ (productChart C (hemisphereChart (0 : Fin (q + 1)) true) b).source
    rw [productChart_source]
    exact ⟨hpos, hzb⟩
  have ha (p : V) : slabSpatialProjection C (c p).val = sphereSpatial p.val.1 :=
    slabSpatialProjection_chart C b p.val
  refine ⟨c, hc, by simpa [c] using hze, ?_, ?_⟩
  · rw [ha, ← slabMap_slice_zeros H w (hH z.val.2 hzJ)]
    change slabMap H (sphereSpatial z.val.1, z.val.2) ∈ zeroSection n N
    rw [← compactSlabMap_of_positive H hpos]
    exact hzero
  · have hp : ∀ᶠ p : V in nhds z, 0 < p.val.1.val 0 :=
      (isOpen_lt continuous_const (((continuous_apply 0).comp continuous_subtype_val).comp
        (continuous_fst.comp continuous_subtype_val))).mem_nhds hpos
    have ht : ∀ᶠ p : V in nhds z, p.val.2 ∈ J :=
      (hJ.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds hzJ
    filter_upwards [hp, ht] with p hp ht
    rw [ha, hgV, hfix (hF p.val.2 ht p.val.1), compactSlabMap_of_positive H hp]
    change w (toCube (sphereSpatial p.val.1)) = H (p.val.2, toCube (sphereSpatial p.val.1))
    rw [hH p.val.2 ht]


open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open private faceChart_exists face_insertion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
open private smoothFromAtlas smoothFromAtlas_map smooth_transverseAt_subatlas_iff from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank

/-- Apply the endpoint rank test to the intrinsic face of a full slab chart. -/
theorem transverse_face_of_end_chart {q n N : ℕ} {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (S : SmoothManifold (q + 1) .halfSpace X)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (hface : IsContDiffAtlas (⊤ : ℕ∞) (boundaryAtlas S.smoothStructure.val))
    (x : atlasBoundary S.smoothStructure.val) (hz : f x.val ∈ openZero n N)
    (c : ModelChart (q + 1) .halfSpace X) (hc : c ∈ S.smoothStructure.val)
    (hx : x.val ∈ c.source)
    (w : CubicalLoop q (finiteThomStage n N)) (hw : IsTransverse w)
    (A : Euclidean (q + 1) →L[ℝ] Euclidean q)
    (hA : Function.Surjective (A.comp (snocZero q)))
    (hx0 : A (c x.val).val ∈ zeroLocus w)
    (he : (fun y => w (toCube (A (c y).val))) =ᶠ[nhds x.val] (fun y => (f y).val)) :
    TransverseAt hface.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 (fun y => f y.val) x hz := by
  have hr : (1 : ℕ∞) ≤ ⊤ := le_top
  obtain ⟨d, hd, hds, hdval⟩ := faceChart_exists hr S.smoothStructure.property.1 hc ⟨x, hx⟩
  have hxd : x ∈ d.source := hds.symm ▸ hx
  have hins := face_insertion hr S.smoothStructure.property.1 hc hds hdval hxd
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let D := smoothFromAtlas hface
  have hD : IsSmoothMap D S Subtype.val := smoothFromAtlas_map hface S _
    (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top _ S.smoothStructure.property.1).2
  let fD : atlasBoundary S.smoothStructure.val → OpenDisk n N := f ∘ Subtype.val
  have hfD : IsSmoothMap D B.total fD :=
    fun y => SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hD y) (hf y.val)
  have hdD : d ∈ D.smoothStructure.val := subset_maximalExtension hface hd
  have hbase : (A.comp (snocZero q)) (d x).val = A (c x.val).val := by
    change A (snocZero q (d x).val) = _
    rw [snocZero_apply, hins.eq_of_nhds]
  have heD : (fun y => w (toCube ((A.comp (snocZero q)) (d y).val))) =ᶠ[nhds x]
      (fun y => (fD y).val) := by
    have he' := he.comp_tendsto (continuous_subtype_val.continuousAt (x := x))
    filter_upwards [hins, he'] with y hy hy'
    change w (toCube (A (snocZero q (d y).val))) = (f y.val).val
    rw [snocZero_apply, hy]
    exact hy'
  have htrans := transverse_of_end_chart B D fD hfD x hz d hdD hxd w hw
    (A.comp (snocZero q)) hA (hbase.symm ▸ hx0) heD
  have hiff := Geo06.TransverseInverseImage.smooth_transverseAt_iff
    D B.total (openZero n N) B.zero fD hfD B.zero_embedding.1 x hz
  exact (smooth_transverseAt_subatlas_iff D B.total B.zero (atlas_one (by simp) hface)
    (atlas_one (by simp) B.total.smoothStructure.property.1)
    (atlas_one (by simp) B.zero.smoothStructure.property.1)
    (subset_maximalExtension hface) subset_rfl subset_rfl hfD B.zero_embedding.1 x hz).mpr
      (hiff.mp htrans)


/-- The perturbed finite homotopy has a compact embedded zero set with
intrinsic boundary exactly over the endpoint times. -/
theorem exists_compactSlab_preimage {q n N : ℕ}
    {u v : CubicalLoop q (finiteThomStage n N)}
    (H : u.val.HomotopyRel v.val (Cube.boundary (Fin q)))
    (hleft : ∀ (t : I), (t : ℝ) ≤ 1 / 4 → ∀ y, H (t, y) = u y)
    (hright : ∀ (t : I), 3 / 4 ≤ (t : ℝ) → ∀ y, H (t, y) = v y)
    (hu : IsTransverse u) (hv : IsTransverse v) :
    ∃ (E : SmoothManifold q .euclidean (Sphere q))
      (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
      (S : SmoothManifold (q + 1) .halfSpace (Sphere q × I))
      (V : Set (Sphere q × I)) (hV : IsOpen V)
      (SV : SmoothManifold (q + 1) .halfSpace V)
      (g : C(Sphere q × I, FiniteThom n (Fin N)))
      (W : Set V) (P : SmoothManifold (q + 1 - n) .halfSpace W),
      hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val ∧
      S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val) ∧
      SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val V hV) ∧
      IsCompact W ∧ IsSmoothEmbedding P SV Subtype.val ∧
      intrinsicBoundary P = {x | x.val.val.2 = 0 ∨ x.val.val.2 = 1} ∧
      W = Subtype.val ⁻¹' (g ⁻¹' zeroSection n N) ∧
      g ⁻¹' zeroSection n N ⊆ V ∧
      (∀ z : Sphere q, g (z, 0) = compactSlabMap H (z, 0)) ∧
      (∀ z : Sphere q, g (z, 1) = compactSlabMap H (z, 1)) := by
  let := compactSpace_spatialSphere q
  obtain ⟨B⟩ := bundleModels n N
  obtain ⟨E, C, S, V, hV, SV, f, fV, he, hC, hS, hsB, hSV, hSVb, hz, hfix, hfV, hsm⟩ :=
    exists_smoothed_compactSlabMap H hleft hright hu hv B
  let F : Set (Sphere q × I) := {z | (z.2 : ℝ) ≤ 1 / 16 ∨ 15 / 16 ≤ (z.2 : ℝ)}
  have hF : IsClosed F :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  have hb (x : Sphere q × I) (hx : x ∈ V) : f x ≠ basepoint onSphere :=
    hfV ⟨x, hx⟩ ▸ (fV ⟨x, hx⟩).property
  have hface := (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top
    _ SV.smoothStructure.property.1).1
  have hdata (x : V) (hx : x.val ∈ F) (hzero : fV x ∈ openZero n N) :
      ∃ w : CubicalLoop q (finiteThomStage n N), IsTransverse w ∧
        ∃ c : ModelChart (q + 1) .halfSpace V,
          c ∈ SV.smoothStructure.val ∧ x ∈ c.source ∧
          slabSpatialProjection C (c x).val ∈ zeroLocus w ∧
          (fun y => w (toCube (slabSpatialProjection C (c y).val))) =ᶠ[nhds x]
            (fun y => (fV y).val) := by
    rcases hx with hl | hr
    · have ht : (x.val.2 : ℝ) < 1 / 8 := lt_of_le_of_lt hl (by norm_num)
      refine ⟨u, hu, end_chart_data H E he C S hS hV SV hSV f fV hfV hfix
        intervalLeftChart (intervalLeftChart_mem _ intervalManifold_standard) u
        (J := {t | (t : ℝ) < 1 / 8}) (isOpen_lt continuous_subtype_val continuous_const)
        (fun t ht p => Or.inl (le_of_lt ht))
        (fun t ht => hleft t (le_trans (le_of_lt ht) (by norm_num))) x hzero ht ?_⟩
      rw [intervalLeftChart_source]
      exact lt_trans ht (by norm_num)
    · have ht : 7 / 8 < (x.val.2 : ℝ) := lt_of_lt_of_le (by norm_num) hr
      refine ⟨v, hv, end_chart_data H E he C S hS hV SV hSV f fV hfV hfix
        intervalRightChart (intervalRightChart_mem _ intervalManifold_standard) v
        (J := {t | 7 / 8 < (t : ℝ)}) (isOpen_lt continuous_const continuous_subtype_val)
        (fun t ht p => Or.inr (le_of_lt ht))
        (fun t ht => hright t (le_trans (by norm_num) (le_of_lt ht))) x hzero ht ?_⟩
      rw [intervalRightChart_source]
      exact lt_trans (by norm_num) ht
  let fV' : V → OpenDisk n N := fun x => ⟨f x.val, hb x.val x.property⟩
  have heq : fV' = fV := funext fun x => Subtype.ext (hfV x).symm
  have hsm' : IsSmoothMap SV B.total fV' := heq.symm ▸ hsm
  have hfull (f' : V → OpenDisk n N) (h : f' = fV) (x : V) (hx : x.val ∈ F)
      (hzero : f' x ∈ openZero n N) :
      TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 f' x hzero := by
    subst f'
    obtain ⟨w, hw, c, hc, hxc, hx0, hEq⟩ := hdata x hx hzero
    exact transverse_of_end_chart B SV fV hsm x hzero c hc hxc w hw
      (slabSpatialProjection C) (slabSpatialProjection_surjective C) hx0 hEq
  have hfaceTest (f' : V → OpenDisk n N) (h : f' = fV)
      (x : atlasBoundary SV.smoothStructure.val) (hx : x.val.val ∈ F)
      (hzero : f' x.val ∈ openZero n N) :
      TransverseAt hface.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => f' y.val) x hzero := by
    subst f'
    obtain ⟨w, hw, c, hc, hxc, hx0, hEq⟩ := hdata x.val hx hzero
    exact transverse_face_of_end_chart B SV fV hsm hface x hzero c hc hxc w hw
      (slabSpatialProjection C) (slabSpatialProjection_face_surjective C hC) hx0 hEq
  obtain ⟨g, K, _, _, hz', gV, hgV, hgSm, _, _, hKcompact, P, hP, hPb, _, _⟩ :=
    relativeTransverse_withBoundary n N (q + 1) .halfSpace (Sphere q × I) S B f
      V F hV hF SV hSV hz hb hsm' hface (hfull fV' heq) (hfaceTest fV' heq) 1 zero_lt_one
  let W := gV ⁻¹' openZero n N
  have hW : W = Subtype.val ⁻¹' (g ⁻¹' zeroSection n N) := by
    ext x
    change (gV x).val ∈ zeroSection n N ↔ g x.val ∈ zeroSection n N
    rw [hgV]
  have hzEnd : g ⁻¹' zeroSection n N ⊆ V := by
    intro x hx
    apply hz' 1
    change g x ∈ zeroSection n N at hx
    change K.toHomotopy.toContinuousMap (1, x) ∈ zeroSection n N
    exact (K.apply_one x).symm ▸ hx
  have hEnd (z : Sphere q × I) (hzF : z ∈ F) (hzFix : z ∈ fixedCollars (Sphere q)) :
      g z = compactSlabMap H z :=
    (K.fst_eq_snd (Or.inr hzF)).symm.trans (hfix hzFix)
  have transport {k : ℕ} (hk : k = n) (Q : SmoothManifold (q + 1 - k) .halfSpace W)
      (hQ : IsSmoothEmbedding Q SV Subtype.val)
      (hQb : intrinsicBoundary Q = Subtype.val ⁻¹' intrinsicBoundary SV) :
      ∃ Q' : SmoothManifold (q + 1 - n) .halfSpace W,
        IsSmoothEmbedding Q' SV Subtype.val ∧
        intrinsicBoundary Q' = {x | x.val.val.2 = 0 ∨ x.val.val.2 = 1} := by
    subst k
    refine ⟨Q, hQ, ?_⟩
    rw [hQb, hSVb, hsB]
    rfl
  obtain ⟨Q, hQ, hQb⟩ := transport (Nat.add_sub_cancel_left (n * (N - n)) n) P hP hPb
  refine ⟨E, C, S, V, hV, SV, g, W, Q, he, hS, hSV, hKcompact, hQ, hQb, hW, hzEnd, ?_, ?_⟩
  · intro z
    exact hEnd (z, 0) (Or.inl (by norm_num)) (Or.inl (by norm_num))
  · intro z
    exact hEnd (z, 1) (Or.inr (by norm_num)) (Or.inr (by norm_num))


open private productMapProperty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

theorem continuous_spherePoint_on_cube {q : ℕ} :
    ContinuousOn (spherePoint (q := q)) {x | ∀ i, |x i| ≤ 1} := by
  have h : Continuous (fun x : Euclidean q =>
      (⟨(q + 1 : ℝ)⁻¹ • x, mem_univ _⟩ : SmoothManifolds.ModelData.ModelSpace q .euclidean)) :=
    (((q + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Euclidean q)).continuous).subtype_mk _
  exact (hemisphereChart (0 : Fin (q + 1)) true).continuousOn_symm.comp h.continuousOn
    (fun _ hx => sphereChart_scaled_mem hx)

/-- The inverse hemisphere chart gives a smooth parametrization of an
embedded spatial end in any fixed-time slice. -/
theorem smooth_spherePoint_in_slice {d n : ℕ} (A : Embedded d n)
    (hx : ∀ x : A.carrier, ∀ i, |x.val i| ≤ 1)
    (E : SmoothManifold (d + n) .euclidean (Sphere (d + n)))
    (hE : hemisphereChart (0 : Fin (d + n + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates (d + n) .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (d + n + 1) .halfSpace (Sphere (d + n) × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    (t : I) : IsSmoothMap A.manifold S (fun x => (spherePoint x.val, t)) := by
  let e := hemisphereChart (0 : Fin (d + n + 1)) true
  have hcont : Continuous (fun x : A.carrier => spherePoint x.val) :=
    continuousOn_univ.mp (continuous_spherePoint_on_cube.comp continuous_subtype_val.continuousOn
      (fun x _ => hx x))
  have hsp : IsSmoothMap A.manifold E (fun x => spherePoint x.val) := by
    intro x
    obtain ⟨c, hc, hxc⟩ := A.manifold.smoothStructure.property.1.1 x
    have hxe : spherePoint x.val ∈ e.source := spherePoint_positive (hx x)
    have hphi := (A.embedding.1 x).2 c hc _ A.standard hxc (mem_univ _)
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : Euclidean (d + n) => (d + n + 1 : ℝ)⁻¹ • y) :=
      ((d + n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Euclidean (d + n))).contDiff
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
      A.manifold.smoothStructure.property.1 E.smoothStructure.property.1 _ x).mpr
    refine ⟨hcont.continuousAt, c, hc, e, hE, hxc, hxe, ?_⟩
    obtain ⟨U, hU, hxU, G, hG, hEq⟩ := hphi
    refine ⟨U, hU, hxU, fun p => (d + n + 1 : ℝ)⁻¹ • G p, hs.comp_contDiffOn hG, ?_⟩
    filter_upwards [hEq] with y hy
    change G (c y).val = y.val at hy
    rw [hy]
    have heq := congrArg Subtype.val (e.right_inv (sphereChart_scaled_mem (hx y)))
    change (e (spherePoint y.val)).val = (↑(d + n) + 1 : ℝ)⁻¹ • y.val at heq
    rw [Nat.cast_add] at heq
    exact heq.symm
  exact ((productMapProperty E intervalManifold C S hS).2.2 A.manifold _).mpr
    ⟨hsp, SmoothManifolds.TransverseHomotopy.constant_smooth _ _ t⟩

/-- Smooth maps into an open subset can be checked in the ambient manifold. -/
theorem smooth_lift_open_subset {m k : ℕ} {a b : SmoothManifolds.ModelKind}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : SmoothManifold m a X) (S : SmoothManifold k b Y)
    {V : Set Y} (hV : IsOpen V) (SV : SmoothManifold k b V)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    (f : X → Y) (hf : IsSmoothMap A S f) (hmem : ∀ x, f x ∈ V) :
    IsSmoothMap A SV (fun x => ⟨f x, hmem x⟩) := by
  intro x
  obtain ⟨c, hc, hx⟩ := A.smoothStructure.property.1.1 x
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 (f x)
  let d := e.subtypeRestr (s := ⟨V, hV⟩) ⟨⟨f x, hmem x⟩⟩
  have hd : d ∈ SV.smoothStructure.val := by
    rw [hSV]
    exact subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 V hV)
      ⟨⟨⟨f x, hmem x⟩⟩, e, he, rfl⟩
  have hcont := continuous_iff_continuousAt.mpr (fun y => (hf y).1)
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    A.smoothStructure.property.1 SV.smoothStructure.property.1 _ x).mpr
      ⟨(hcont.subtype_mk hmem).continuousAt, c, hc, d, hd, hx, by simpa [d] using hxe,
        (hf x).2 c hc e he hx hxe⟩


open SmoothManifolds.BoundaryRegularLevelData (IsNaturalBoundaryStructure)

/-- Parametrize a boundary end of the perturbed preimage by the original
embedded end, using its own smooth structure. -/
theorem exists_smooth_end_map {d n : ℕ} (A : Embedded d n)
    (hx : ∀ x : A.carrier, ∀ i, |x.val i| ≤ 1)
    (E : SmoothManifold (d + n) .euclidean (Sphere (d + n)))
    (hE : hemisphereChart (0 : Fin (d + n + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates (d + n) .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (d + n + 1) .halfSpace (Sphere (d + n) × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    {V : Set (Sphere (d + n) × I)} (hV : IsOpen V)
    (SV : SmoothManifold (d + n + 1) .halfSpace V)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    {W : Set V} (P : SmoothManifold (d + 1) .halfSpace W)
    (hP : IsSmoothEmbedding P SV Subtype.val)
    (hPb : intrinsicBoundary P = {x | x.val.val.2 = 0 ∨ x.val.val.2 = 1})
    (B : SmoothManifold d .euclidean (intrinsicBoundary P)) (hB : IsNaturalBoundaryStructure P B)
    (t : I) (ht : t = 0 ∨ t = 1)
    (hVmem : ∀ x : A.carrier, (spherePoint x.val, t) ∈ V)
    (hWmem : ∀ x : A.carrier, (⟨(spherePoint x.val, t), hVmem x⟩ : V) ∈ W) :
    ∃ e : A.carrier → intrinsicBoundary P,
      IsSmoothMap A.manifold B e ∧ ∀ x, (e x).val.val.val = (spherePoint x.val, t) := by
  let f := fun x : A.carrier => (spherePoint x.val, t)
  have hf := smooth_spherePoint_in_slice A hx E hE C S hS t
  let j : A.carrier → V := fun x => ⟨f x, hVmem x⟩
  have hj : IsSmoothMap A.manifold SV j := smooth_lift_open_subset A.manifold S hV SV hSV f hf hVmem
  let l : A.carrier → W := fun x => ⟨j x, hWmem x⟩
  have hl : IsSmoothMap A.manifold P l :=
    SmoothManifolds.TransversePreimage.smooth_factor_of_immersion A.manifold P SV Subtype.val
      hP.1 hP.2.2.1 l ((continuous_iff_continuousAt.mpr fun x => (hj x).1).subtype_mk _ ) hj
  have hmem (x : A.carrier) : l x ∈ intrinsicBoundary P :=
    (Set.ext_iff.mp hPb (l x)).mpr ht
  exact ⟨fun x => ⟨l x, hmem x⟩, boundary_lift_smooth P B A.manifold hB l hl hmem, fun _ => rfl⟩


/-- Spatial projection from the upper hemisphere cylinder is smooth at
each point in that hemisphere, including the boundary. -/
theorem smoothAt_spatialProjection {q : ℕ}
    (E : SmoothManifold q .euclidean (Sphere q))
    (hE : hemisphereChart (0 : Fin (q + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates q .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (q + 1) .halfSpace (Sphere q × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    (T : SmoothManifold q .euclidean (Euclidean q)) (hT : euclideanChart q ∈ T.smoothStructure.val)
    (z : Sphere q × I) (hz : 0 < z.1.val 0) :
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val (fun p => sphereSpatial p.1) z := by
  obtain ⟨b, hb, hzb⟩ := intervalManifold.smoothStructure.property.1.1 z.2
  let c := productChart C (hemisphereChart (0 : Fin (q + 1)) true) b
  have hc : c ∈ S.smoothStructure.val := by
    rw [hS]
    exact subset_maximalExtension
      (productAtlas_isContDiffAtlas C ⊤ _ _ E.smoothStructure.property.1
        intervalManifold.smoothStructure.property.1) ⟨_, hE, _, hb, rfl⟩
  have hzc : z ∈ c.source := by
    change z ∈ (productChart C (hemisphereChart (0 : Fin (q + 1)) true) b).source
    rw [productChart_source]
    exact ⟨hz, hzb⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 _ z).mpr
  refine ⟨(continuous_sphereSpatial.comp continuous_fst).continuousAt,
    c, hc, euclideanChart q, hT, hzc, mem_univ _, ?_⟩
  exact ⟨univ, isOpen_univ, mem_univ _, slabSpatialProjection C,
    (slabSpatialProjection C).contDiff.contDiffOn,
    Filter.Eventually.of_forall (slabSpatialProjection_chart C b)⟩

/-- A local inverse to an immersed inclusion is smooth whenever its
ambient realization is smooth at the point under consideration. -/
theorem smoothAt_factor_of_immersion {m k l : ℕ} {a b c : SmoothManifolds.ModelKind}
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) (U : SmoothManifold l c Z)
    (i : Y → Z) (hi : IsSmoothMap T U i) (himm : IsImmersion T U i)
    (g : X → Y) (p : X) (hgc : ContinuousAt g p)
    (hg : ManifoldSmoothAt S.smoothStructure.val U.smoothStructure.val (i ∘ g) p) :
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val g p := by
  obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 (g p)
  obtain ⟨d, hd, hpd⟩ := U.smoothStructure.property.1.1 (i (g p))
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  have hret := SmoothManifolds.TransversePreimage.immersion_coordinate_retraction
    T U i hi (g p) (himm (g p)) e d he hd hpe hpd
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 g p).mpr
    ⟨hgc, c, hc, e, he, hpc, hpe, SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.LocalCoordinateExtension.precomp (h := g) hret hgc rfl)
      (hg.2 c hc d hd hpc hpd)⟩


open _root_.Specs.JointGeometry.GEO13_Bordism (HasBordism onePiece disjointUnion)
open JointGeometry.Smooth (FiniteManifold)
open private onePieceHomeomorph disjointUnionEquiv finiteDiffeomorph_symm from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

/-- Package two smooth open summands in the finite-manifold interface. -/
theorem finite_boundary_diffeomorph {d : ℕ} {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : SmoothManifold d .euclidean X) (B : SmoothManifold d .euclidean Y)
    (T : SmoothManifold d .euclidean Z) (e : X ⊕ Y ≃ₜ Z)
    (hL : IsSmoothMap A T (e ∘ Sum.inl)) (hR : IsSmoothMap B T (e ∘ Sum.inr))
    (hLinv : ∀ x, ∃ f : Z → X, ManifoldSmoothAt T.smoothStructure.val A.smoothStructure.val f
      (e (.inl x)) ∧ e.symm =ᶠ[nhds (e (.inl x))] (Sum.inl ∘ f))
    (hRinv : ∀ x, ∃ f : Z → Y, ManifoldSmoothAt T.smoothStructure.val B.smoothStructure.val f
      (e (.inr x)) ∧ e.symm =ᶠ[nhds (e (.inr x))] (Sum.inr ∘ f)) :
    Nonempty ((onePiece T).Diffeomorph (disjointUnion (onePiece A) (onePiece B))) := by
  let p := onePieceHomeomorph A
  let q := onePieceHomeomorph B
  let r := onePieceHomeomorph T
  let s := disjointUnionEquiv (onePiece A) (onePiece B)
  let f := s.symm.trans ((p.sumCongr q).toEquiv.trans (e.toEquiv.trans r.symm.toEquiv))
  apply Nonempty.intro
  apply finiteDiffeomorph_symm
  refine ⟨f, ?_, ?_⟩
  · intro i
    change Fin (1 + 1) at i
    induction i using Fin.addCases with
    | left i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      intro x
      exact ⟨(0 : Fin 1), e ∘ Sum.inl, hL x, Filter.EventuallyEq.rfl⟩
    | right i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      intro x
      exact ⟨(0 : Fin 1), e ∘ Sum.inr, hR x, Filter.EventuallyEq.rfl⟩
  · intro i z
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨x | x, rfl⟩ := e.surjective z
    · obtain ⟨g, hg, he⟩ := hLinv x
      refine ⟨(0 : Fin 1).castAdd 1, g, hg, ?_⟩
      filter_upwards [he] with y hy
      change s ((p.sumCongr q).symm (e.symm y)) = ⟨(0 : Fin 1).castAdd 1, g y⟩
      rw [hy]
      rfl
    · obtain ⟨g, hg, he⟩ := hRinv x
      refine ⟨(0 : Fin 1).natAdd 1, g, hg, ?_⟩
      filter_upwards [he] with y hy
      change s ((p.sumCongr q).symm (e.symm y)) = ⟨(0 : Fin 1).natAdd 1, g y⟩
      rw [hy]
      rfl


/-- Recover the given smooth structure at a boundary end from its original
spatial immersion and the smooth spatial projection on the bordism. -/
theorem smooth_left_inverse_at_end {d n : ℕ} (A : Embedded d n) {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (T : SmoothManifold d .euclidean Z) (e : A.carrier ⊕ Y ≃ₜ Z)
    (π : Z → Euclidean (d + n)) (x : A.carrier)
    (hπ : ManifoldSmoothAt T.smoothStructure.val A.ambient.smoothStructure.val π (e (.inl x)))
    (hπx : ∀ y : A.carrier, π (e (.inl y)) = y.val) :
    ∃ f : Z → A.carrier,
      ManifoldSmoothAt T.smoothStructure.val A.manifold.smoothStructure.val f (e (.inl x)) ∧
      e.symm =ᶠ[nhds (e (.inl x))] (Sum.inl ∘ f) := by
  let f := Sum.elim id (fun _ => x) ∘ e.symm
  have hf : Continuous f := (continuous_sumElim.mpr ⟨continuous_id, continuous_const⟩).comp e.symm.continuous
  have hnear : ∀ᶠ z in nhds (e (.inl x)), e.symm z ∈ range (Sum.inl : A.carrier → A.carrier ⊕ Y) :=
    e.symm.continuous.continuousAt.eventually
      (isOpen_range_inl.mem_nhds ⟨x, e.symm_apply_apply (.inl x) |>.symm⟩)
  have hfπ : (Subtype.val ∘ f) =ᶠ[nhds (e (.inl x))] π := by
    filter_upwards [hnear] with z ⟨y, hy⟩
    have hz : e (.inl y) = z := (congrArg e hy).trans (e.apply_symm_apply z)
    change (Sum.elim id (fun _ => x) (e.symm z)).val = π z
    rw [← hy, ← hz, hπx]
    rfl
  refine ⟨f, smoothAt_factor_of_immersion T A.manifold A.ambient Subtype.val
    A.embedding.1 A.embedding.2.2.1 f _ hf.continuousAt
    (SmoothManifolds.manifoldContDiffAt_congr hπ hfπ.symm), ?_⟩
  filter_upwards [hnear] with z ⟨y, hy⟩
  change e.symm z = Sum.inl (Sum.elim id (fun _ => x) (e.symm z))
  rw [← hy]
  rfl


set_option maxHeartbeats 1000000 in
/-- The compact inverse image, with its full induced boundary, is the
requested unoriented bordism. -/
theorem bordism_from_embedded_preimage {d n k N : ℕ} (A D : Embedded d n)
    (hA : ∀ x : A.carrier, ∀ i, |x.val i| ≤ 1)
    (hD : ∀ x : D.carrier, ∀ i, |x.val i| ≤ 1)
    (E : SmoothManifold (d + n) .euclidean (Sphere (d + n)))
    (hE : hemisphereChart (0 : Fin (d + n + 1)) true ∈ E.smoothStructure.val)
    (C : ProductCoordinates (d + n) .euclidean 1 .halfSpace .halfSpace)
    (S : SmoothManifold (d + n + 1) .halfSpace (Sphere (d + n) × I))
    (hS : S.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val intervalManifold.smoothStructure.val))
    {V : Set (Sphere (d + n) × I)} (hV : IsOpen V)
    (SV : SmoothManifold (d + n + 1) .halfSpace V)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    {W : Set V} (P : SmoothManifold k .halfSpace W) (hk : k = d + 1)
    (hW : IsCompact W) (hP : IsSmoothEmbedding P SV Subtype.val)
    (hPb : intrinsicBoundary P = {x | x.val.val.2 = 0 ∨ x.val.val.2 = 1})
    (g : C(Sphere (d + n) × I, FiniteThom n (Fin N)))
    (hWg : W = Subtype.val ⁻¹' (g ⁻¹' zeroSection n N))
    (hgV : g ⁻¹' zeroSection n N ⊆ V)
    (hL : {z | g (z, 0) ∈ zeroSection n N} = spherePoint '' A.carrier)
    (hR : {z | g (z, 1) ∈ zeroSection n N} = spherePoint '' D.carrier) :
    HasBordism d (onePiece A.manifold) (onePiece D.manifold) := by
  subst k
  obtain ⟨T, hi, hc⟩ := JointGeometry.Smooth.boundaryAtlasExists P
  have hT : IsNaturalBoundaryStructure P T := ⟨hi, hc⟩
  have hzL (x : A.carrier) : g (spherePoint x.val, 0) ∈ zeroSection n N := by
    change spherePoint x.val ∈ {z | g (z, 0) ∈ zeroSection n N}
    exact hL.symm ▸ mem_image_of_mem _ x.property
  have hzR (x : D.carrier) : g (spherePoint x.val, 1) ∈ zeroSection n N := by
    change spherePoint x.val ∈ {z | g (z, 1) ∈ zeroSection n N}
    exact hR.symm ▸ mem_image_of_mem _ x.property
  obtain ⟨f, hf, hfv⟩ := exists_smooth_end_map A hA E hE C S hS hV SV hSV P hP hPb T hT
    0 (Or.inl rfl) (fun x => hgV (hzL x))
    (fun x => (Set.ext_iff.mp hWg _).mpr (hzL x))
  obtain ⟨j, hj, hjv⟩ := exists_smooth_end_map D hD E hE C S hS hV SV hSV P hP hPb T hT
    1 (Or.inr rfl) (fun x => hgV (hzR x))
    (fun x => (Set.ext_iff.mp hWg _).mpr (hzR x))
  let i : intrinsicBoundary P → Sphere (d + n) × I := fun p => p.val.val.val
  let e₀ : A.carrier ⊕ D.carrier → intrinsicBoundary P := Sum.elim f j
  have hinj : Function.Injective e₀ := by
    intro x y he
    rcases x with x | x <;> rcases y with y | y
    · have h := congrArg i he
      change (f x).val.val.val = (f y).val.val.val at h
      rw [hfv, hfv] at h
      have hh := congrArg (sphereSpatial ∘ Prod.fst) h
      rw [Function.comp_apply, Function.comp_apply] at hh
      change sphereSpatial (spherePoint x.val) = sphereSpatial (spherePoint y.val) at hh
      rw [sphereSpatial_spherePoint (hA x), sphereSpatial_spherePoint (hA y)] at hh
      exact congrArg Sum.inl (Subtype.ext hh)
    · have h := congrArg i he
      change (f x).val.val.val = (j y).val.val.val at h
      rw [hfv, hjv] at h
      exact (zero_ne_one (congrArg Prod.snd h)).elim
    · have h := congrArg i he
      change (j x).val.val.val = (f y).val.val.val at h
      rw [hjv, hfv] at h
      exact (one_ne_zero (congrArg Prod.snd h)).elim
    · have h := congrArg i he
      change (j x).val.val.val = (j y).val.val.val at h
      rw [hjv, hjv] at h
      have hh := congrArg (sphereSpatial ∘ Prod.fst) h
      rw [Function.comp_apply, Function.comp_apply] at hh
      change sphereSpatial (spherePoint x.val) = sphereSpatial (spherePoint y.val) at hh
      rw [sphereSpatial_spherePoint (hD x), sphereSpatial_spherePoint (hD y)] at hh
      exact congrArg Sum.inr (Subtype.ext hh)
  have hsurj : Function.Surjective e₀ := by
    intro p
    have hz : g (i p) ∈ zeroSection n N := (Set.ext_iff.mp hWg _).mp p.val.property
    have ht : (i p).2 = 0 ∨ (i p).2 = 1 := (Set.ext_iff.mp hPb _).mp p.property
    rcases ht with ht | ht
    · have hp : (i p).1 ∈ {z | g (z, 0) ∈ zeroSection n N} := by
        change g ((i p).1, 0) ∈ zeroSection n N
        rw [← ht]
        exact hz
      rw [hL] at hp
      obtain ⟨x, hx, heq⟩ := hp
      refine ⟨Sum.inl ⟨x, hx⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (f ⟨x, hx⟩).val.val.val = i p
      rw [hfv]
      exact Prod.ext heq ht.symm
    · have hp : (i p).1 ∈ {z | g (z, 1) ∈ zeroSection n N} := by
        change g ((i p).1, 1) ∈ zeroSection n N
        rw [← ht]
        exact hz
      rw [hR] at hp
      obtain ⟨x, hx, heq⟩ := hp
      refine ⟨Sum.inr ⟨x, hx⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (j ⟨x, hx⟩).val.val.val = i p
      rw [hjv]
      exact Prod.ext heq ht.symm
  let : CompactSpace A.carrier := isCompact_iff_compactSpace.mp A.compact
  let : CompactSpace D.carrier := isCompact_iff_compactSpace.mp D.compact
  let e₁ := Equiv.ofBijective e₀ ⟨hinj, hsurj⟩
  have hec : Continuous e₁ := continuous_sumElim.mpr
    ⟨continuous_iff_continuousAt.mpr fun x => (hf x).1,
      continuous_iff_continuousAt.mpr fun x => (hj x).1⟩
  let e : A.carrier ⊕ D.carrier ≃ₜ intrinsicBoundary P := hec.homeoOfEquivCompactToT2
  have heL (x : A.carrier) : i (e (.inl x)) = (spherePoint x.val, 0) := hfv x
  have heR (x : D.carrier) : i (e (.inr x)) = (spherePoint x.val, 1) := hjv x
  obtain ⟨SV', _, hSV', hiV⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  have hiV' : IsSmoothMap SV S Subtype.val := by
    change ManifoldSmooth SV.smoothStructure.val S.smoothStructure.val Subtype.val
    have h := hSV'.trans hSV.symm
    exact h ▸ (show ManifoldSmooth SV'.smoothStructure.val S.smoothStructure.val Subtype.val from hiV)
  have hiS : IsSmoothMap T S i := fun x =>
    SmoothManifolds.manifoldContDiffAt_comp SV.smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1
        (hi x) (hP.1 x.val)) (hiV' x.val.val)
  let π : intrinsicBoundary P → Euclidean (d + n) := fun p => sphereSpatial (i p).1
  have hπ (p : intrinsicBoundary P) (hp : 0 < (i p).1.val 0)
      (Q : SmoothManifold (d + n) .euclidean (Euclidean (d + n)))
      (hQ : euclideanChart (d + n) ∈ Q.smoothStructure.val) :
      ManifoldSmoothAt T.smoothStructure.val Q.smoothStructure.val π p :=
    SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hiS p)
      (smoothAt_spatialProjection E hE C S hS Q hQ (i p) hp)
  have hπL (x : A.carrier) : π (e (.inl x)) = x.val := by
    change sphereSpatial (i (e (.inl x))).1 = _
    rw [heL, sphereSpatial_spherePoint (hA x)]
  have hπR (x : D.carrier) : π (e (.inr x)) = x.val := by
    change sphereSpatial (i (e (.inr x))).1 = _
    rw [heR, sphereSpatial_spherePoint (hD x)]
  have hIL (x : A.carrier) : 0 < (i (e (.inl x))).1.val 0 := by
    rw [heL]; exact spherePoint_positive (hA x)
  have hIR (x : D.carrier) : 0 < (i (e (.inr x))).1.val 0 := by
    rw [heR]; exact spherePoint_positive (hD x)
  let e' := (Homeomorph.sumComm D.carrier A.carrier).trans e
  have hrightInv (x : D.carrier) :
      ∃ b : intrinsicBoundary P → D.carrier,
        ManifoldSmoothAt T.smoothStructure.val D.manifold.smoothStructure.val b (e (.inr x)) ∧
        e.symm =ᶠ[nhds (e (.inr x))] (Sum.inr ∘ b) := by
    obtain ⟨b, hb, hEq⟩ := smooth_left_inverse_at_end D T e' π x
      (hπ _ (hIR x) D.ambient D.standard) hπR
    refine ⟨b, hb, ?_⟩
    filter_upwards [hEq] with y hy
    change Sum.swap (e.symm y) = Sum.inl (b y) at hy
    change e.symm y = Sum.inr (b y)
    simpa using congrArg Sum.swap hy
  exact ⟨W, inferInstance, .halfSpace, P, isCompact_iff_compactSpace.mp hW, T, hi, hc,
    finite_boundary_diffeomorph A.manifold D.manifold T e hf hj
      (fun x => smooth_left_inverse_at_end A T e π x
        (hπ _ (hIL x) A.ambient A.standard) hπL) hrightInv⟩

/-- The actual transverse inverse images of homotopic representatives
are bordant. The derivation uses the prescribed transverse ends. -/
theorem homotopyInvariance : Specs.HomotopyBordism.expected := by
  intro d n f g F G hg
  obtain ⟨N, F', G', hF, hG, H, heF, heG, hleft, hright⟩ := exists_slabMap F G hg
  let u : CubicalLoop (d + n) (finiteThomStage n N) := hF ▸ F'.loop
  let v : CubicalLoop (d + n) (finiteThomStage n N) := hG ▸ G'.loop
  have hu : IsTransverse u := by
    dsimp only [u]
    cases hF
    exact F'.transverse
  have hv : IsTransverse v := by
    dsimp only [v]
    cases hG
    exact G'.transverse
  have hzu : F'.preimage.carrier = zeroLocus u := by
    dsimp only [u]
    cases hF
    exact F'.carrier_eq
  have hzv : G'.preimage.carrier = zeroLocus v := by
    dsimp only [v]
    cases hG
    exact G'.carrier_eq
  obtain ⟨E, C, S, V, hV, SV, g', W, P, hE, hS, hSV, hW, hP, hPb, hWg, hz, h₀, h₁⟩ :=
    exists_compactSlab_preimage H hleft hright hu hv
  have hL : {z | g' (z, 0) ∈ zeroSection n N} = spherePoint '' F'.preimage.carrier := by
    rw [hzu, ← compactSlabMap_slice_zeros H u (hleft 0 (by norm_num))]
    ext z
    change g' (z, 0) ∈ zeroSection n N ↔ compactSlabMap H (z, 0) ∈ zeroSection n N
    rw [h₀]
    exact Iff.rfl
  have hR : {z | g' (z, 1) ∈ zeroSection n N} = spherePoint '' G'.preimage.carrier := by
    rw [hzv, ← compactSlabMap_slice_zeros H v (hright 1 (by norm_num))]
    ext z
    change g' (z, 1) ∈ zeroSection n N ↔ compactSlabMap H (z, 1) ∈ zeroSection n N
    rw [h₁]
    exact Iff.rfl
  have hFu (x : F'.preimage.carrier) (i) :
      |x.val i| ≤ 1 := (zeroLocus_inside_cube u (hzu ▸ x.property) i).le
  have hGv (x : G'.preimage.carrier) (i) :
      |x.val i| ≤ 1 := (zeroLocus_inside_cube v (hzv ▸ x.property) i).le
  have h := bordism_from_embedded_preimage F'.preimage G'.preimage hFu hGv E hE C S hS
    hV SV hSV P (by omega) hW hP hPb g' hWg hz hL hR
  rw [heF, heG] at h
  exact h

end HomotopyBordism

end JointGeometry.PT
