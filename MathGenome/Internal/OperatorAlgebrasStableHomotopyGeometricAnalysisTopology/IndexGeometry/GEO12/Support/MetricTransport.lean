import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Abel

noncomputable section
open scoped Manifold ContDiff Topology Matrix
open Filter P202.ConnectionData P202.LeviCivitaData
open SmoothManifolds.BundleOperationsData
open SmoothManifolds (derivation_coordinate_formula coordinateGerm scalarContDiffAt_iff)
set_option maxHeartbeats 1200000
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas Support.AtlasComparison

/-- Implementation export of the shared field map used in the independent statements. -/
abbrev fieldTransport : Specs.IndexGeometry.GEO12.Transport.fieldType := @field

variable {M : Manifold} {U : Set M} {X Y Z : TangentField M}
theorem symbols : Specs.IndexGeometry.GEO12.Transport.symbols := by
  intro M g h C _ hc
  exact Geo0701.C0103.christoffel_formula h C hc

theorem derivative_eq : Specs.IndexGeometry.GEO12.Transport.derivative_eq := by
  intro M U ho f hf x hx v
  have hs := (scalars M U ho f).mp hf x hx
  have hm := M.compatible (chart_mem_atlas _ x)
  obtain ⟨V,hV,hp,H,hH,he⟩ := ((scalarContDiffAt_iff _ _ _ _).mp hs).2
    (chart M x) hm (mem_chart_source _ _)
  have hh : SmoothManifolds.GermChartExtension M.presentation x (chart M x)
      (scalarGerm M.presentation f x) H := by
    refine ⟨⟨V,hV,hp,hH⟩, ?_⟩
    simp only [scalarGerm, dite_eq_left hs]
    exact Filter.Germ.coe_eq.mpr he
  have ge : writtenInExtChartAt M.model 𝓘(ℝ, ℝ) x f =ᶠ[𝓝[Set.range M.model] extChartAt M.model x x] H := by
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hy'
    change f ((extChartAt M.model x).symm (extChartAt M.model x y)) = H (extChartAt M.model x y)
    rw [(extChartAt M.model x).left_inv hy', extValue, hy]
  rw [← extValue] at hp
  have eq := (((hH.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ge
    (ge.self_of_nhdsWithin (Set.mem_range_self _))).fderivWithin M.model.uniqueDiffWithinAt_image
  have md := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  change (tangentEquiv M x v).val (scalarGerm M.presentation f x) = _
  rw [derivation_coordinate_formula _ _ _ hm (mem_chart_source _ _) _ _ _ hh, ← extValue]
  let w := tangentSpaceCastModel M.model x v
  have hw : coords M x (tangentEquiv M x v) = w := LinearEquiv.apply_symm_apply _ _
  change (∑ i, coords M x (tangentEquiv M x v) i * _) = _
  rw [hw]
  have ew : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [d, mfderiv, ite_eq_left md, eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change _ = fderiv ℝ H (extChartAt M.model x x) w
  conv_rhs => rw [ew, map_sum]
  simp only [map_smul, smul_eq_mul]

abbrev TB (M : Manifold) := tangentBundle M.presentation

theorem base (a : M) : (TB M).baseSet (index a) = (chart M a).source :=
  (P202.MetricData.tangentRealization M.presentation).baseSet _

theorem coordinates (a x : M) (hx : x ∈ (chart M a).source) (v : Tangent M x) :
    ((TB M).trivialization (index a) ⟨x, tangentEquiv M x v⟩).2 = components a x v := by
  have hc := (P202.MetricData.tangentRealization M.presentation).coordinates (index a) x hx
  rw [hc]
  obtain ⟨c,hc',hv⟩ := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates.isCoordinates
    (chart M a) (index a).property x hx
  funext i
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := π ∘ extChartAt M.model a
  have hf : ScalarOn M (chart M a).source f := by
    intro y hy
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) y :=
      contMDiffAt_extChartAt' hy
    exact (π.contMDiff.contMDiffAt.comp y he).contMDiffWithinAt
  have ho := (chart M a).open_source
  have hs := (scalars M _ ho f).mp hf x hx
  have heq : c i = scalarGerm M.presentation f x := by
    apply Subtype.ext
    rw [hc']
    simp only [scalarGerm, dite_eq_left hs]
    exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun y => congrFun (extValue M a y).symm i)
  refine (hv (tangentEquiv M x v) i).trans ?_
  rw [heq]
  change scalarDerivative M.presentation f x (tangentEquiv M x v) = _
  rw [derivative_eq ho hf hx]
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (extChartAt M.model a x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  unfold d f
  rw [mfderiv_comp_apply x hp (mdifferentiableAt_extChartAt hx), mfderiv_eq_fderiv, π.fderiv]
  rfl

theorem frame_eq : Specs.IndexGeometry.GEO12.Transport.frame_eq := by
  intro M a x hx i
  have hb : x ∈ (TB M).baseSet (index a) := by rwa [base]
  let e := (TB M).fiberCoordinates (index a) x hb
  apply e.injective
  have h : coordinateVector (index a) i x = e.symm (Pi.single i 1) :=
    ((TB M).fiberCoordinates_symm_apply (index a) x hb _).symm
  rw [h, LinearEquiv.apply_symm_apply]
  refine (coordinates a x hx _).trans ?_
  have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a)
    (show x ∈ (extChartAt M.model a).source by simpa using hx)
  unfold coordField extend components
  refine (hi.inverse_apply_eq.mp rfl).symm.trans ?_
  rw [mfderiv_extChartAt_self]
  simp [basis]
  rfl

def native (a : M) (X : TangentField M) (x : M) :=
  (trivializationAt (Model M) (Tangent M) a ⟨x, X x⟩).2

theorem native_eq (a : M) (X : TangentField M) :
    ∀ y ∈ (chart M a).source, native a X y = ((TB M).trivialization (index a) ⟨y, field X y⟩).2 := by
  intro y hy
  unfold native field
  have ht : y ∈ (trivializationAt (Model M) (Tangent M) a).baseSet := hy
  rw [coordinates a y hy, ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

open SmoothManifolds.SectionExtension
def GenomeOn (U : Set M) (X : TangentField M) :=
  SmoothManifolds.MapData.ManifoldSmoothOn M.presentation.smoothStructure.val
    (TB M).totalManifold.smoothStructure.val
      (fun x => (⟨x, field X x⟩ : Bundle.TotalSpace (Model M)
        (SmoothManifolds.TangentData.TangentSpace M.presentation))) U

theorem smooth_genome (ho : IsOpen U) (X : TangentField M) :
    VectorFieldOn M U X ↔ GenomeOn U X := by
  constructor
  · intro h x hx
    have hb : x ∈ (TB M).baseSet (index x) := by rw [base]; exact mem_chart_source _ _
    apply smoothAt_of_coordinates (TB M) (s := field X) (index x) hb
    have hN : ContMDiffOn M.model 𝓘(ℝ, Model M) ∞ (native x X) (U ∩ (chart M x).source) := by
      intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      exact (Bundle.Trivialization.contMDiffAt_section_iff (s := X)
        (trivializationAt (Model M) (Tangent M) x) hy.2).mp
        (h.contMDiffAt (ho.mem_nhds hy.1))
    have hv : SmoothManifolds.FrameData.VectorSmoothAt M.presentation.smoothStructure.val (native x X) x := by
      apply SmoothManifolds.FrameData.VectorSmoothAt.pi
      intro i
      apply (scalarContDiffAt_iff _ _ _ _).mp
      have op := ho.inter (chart M x).open_source
      apply (scalars M _ op _).mp _ x ⟨hx, mem_chart_source _ _⟩
      intro y hy
      exact (contMDiffAt_pi_module_iff.mp (hN.contMDiffAt (op.mem_nhds hy)) i).contMDiffWithinAt
    exact hv.congr (eventuallyEq_of_mem ((chart M x).open_source.mem_nhds (mem_chart_source _ _))
      (native_eq x X))
  · intro h x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (Bundle.contMDiffAt_section (s := X) x).mpr
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have op := ho.inter (chart M x).open_source
    apply ContMDiffOn.contMDiffAt _ (op.mem_nhds ⟨hx, mem_chart_source _ _⟩)
    apply (scalars M _ op (fun y => native x X y i)).mpr
    intro y hy
    have hb : y ∈ (TB M).baseSet (index x) := by rw [base]; exact hy.2
    have hv := coordinates_smoothAt (TB M) (s := field X) (index x) hb (h y hy.1)
    apply (scalarContDiffAt_iff _ _ _ _).mpr
    apply (hv.postcomp (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contDiff).congr
    filter_upwards [(chart M x).open_source.mem_nhds hy.2] with z hz
    exact congrFun (native_eq x X z hz).symm i

theorem smooth_iff : Specs.IndexGeometry.GEO12.Transport.smooth_iff := by
  intro M U ho X
  rw [smooth_genome ho]
  constructor
  · exact fun h => P202.Geometry.ConnectionForms.exists_section_representative (TB M) U ho (field X) h
  · intro h x hx
    obtain ⟨A,ha⟩ := h x hx
    exact section_smoothAt_congr (TB M) (s := A.val) (t := field X) (A.property x) ha

def back (A : ∀ x, SmoothManifolds.TangentData.TangentSpace M.presentation x) : TangentField M :=
  fun x => (tangentEquiv M x).symm (A x)

theorem back_field (A : ∀ x, SmoothManifolds.TangentData.TangentSpace M.presentation x) :
    field (back (M := M) A) = A := funext fun _ => LinearEquiv.apply_symm_apply _ _

theorem frame_smooth (c : TangentIndex M.presentation) (i : Fin M.dim) :
    VectorFieldOn M ((TB M).baseSet c) (back (coordinateVector c i)) := by
  have ho : IsOpen ((TB M).baseSet c) :=
    (TB M).trivialization_baseSet c ▸ ((TB M).trivialization c).open_baseSet
  rw [smooth_genome ho]
  unfold GenomeOn
  rw [back_field]
  intro x hx
  apply smoothAt_of_coordinates (TB M) (s := coordinateVector c i) c hx
  apply (SmoothManifolds.FrameData.VectorSmoothAt.const _ (Pi.single i (1 : ℝ)) x).congr
  filter_upwards [ho.mem_nhds hx] with y hy
  let e := (TB M).fiberCoordinates c y hy
  have h : coordinateVector c i y = e.symm (Pi.single i 1) :=
    ((TB M).fiberCoordinates_symm_apply c y hy _).symm
  change _ = e (coordinateVector c i y)
  rw [h, LinearEquiv.apply_symm_apply]

def metric (g : RiemannianMetric M) : P202.MetricData.RiemannianMetric M.presentation where
  form x := (g.g x).compl₁₂ (tangentEquiv M x).symm.toLinearMap (tangentEquiv M x).symm.toLinearMap
  symmetric x v w := g.symm x _ _
  positive x v hv := g.positive x _ ((map_ne_zero_iff _ (tangentEquiv M x).symm.injective).mpr hv)
  smooth c i j x hx := by
    have ho : IsOpen ((TB M).baseSet c) :=
      (TB M).trivialization_baseSet c ▸ ((TB M).trivialization c).open_baseSet
    have hs := g.smooth _ ho _ _ (frame_smooth c i) (frame_smooth c j)
    exact (scalarContDiffAt_iff _ _ _ _).mp ((scalars M _ ho _).mp hs x hx)

theorem pairing_eq (g : RiemannianMetric M) : Matches g (metric g) := by
  intro x v w
  change g.g x ((tangentEquiv M x).symm _) ((tangentEquiv M x).symm _) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

def connection (g : RiemannianMetric M) : Connection (TB M) :=
  (Geo0701.C0103.exists_unique (metric g)).exists.choose

theorem isLeviCivita (g : RiemannianMetric M) : IsLeviCivita (metric g) (connection g) :=
  (Geo0701.C0103.exists_unique (metric g)).exists.choose_spec

theorem existence : Specs.IndexGeometry.GEO12.Transport.existence :=
  fun g => ⟨metric g, pairing_eq g, connection g, isLeviCivita g⟩

-- Native field calculus adapted from the parent draft. The scalar commutator
-- follows from Jacobi applied to a product with a nonzero test section.
namespace Native
open VectorField Bundle
variable (g : RiemannianMetric M) (x : M)
theorem gramPositive (b : Frame M x) : (gram g x b).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, gram, g.symm x (b j) (b i)]
  intro v hv
  have hn : b.equivFun.symm v ≠ 0 := (map_ne_zero_iff _ b.equivFun.symm.injective).mpr hv
  have h := g.positive x _ hn
  rw [b.equivFun_symm_apply] at h
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, gram, Matrix.of_apply,
    Finset.mul_sum, g.symm, mul_comm, mul_left_comm, mul_assoc] using h

theorem sharp_basis (f : Tangent M x → ℝ) (i : Fin M.dim) :
    g.g x (basis x i) (sharp g x f) = f (basis x i) := by
  have h := congrFun (Matrix.mulVec_mulVec (fun j => f (basis x j))
    (gram g x (basis x)) (gram g x (basis x))⁻¹) i
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (gramPositive g x (basis x)).det_pos.ne'), Matrix.one_mulVec] at h
  simpa only [sharp, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    gram, Matrix.of_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

theorem extend_self (v : Tangent M x) : extend x v x = v := by
  exact (isInvertible_mfderiv_extChartAt (I := M.model) (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl

theorem metric_ext {v w : Tangent M x}
    (h : ∀ i, g.g x (basis x i) v = g.g x (basis x i) w) : v = w := by
  have he : g.g x v = g.g x w := (basis x).ext fun i => by
    rw [g.symm, g.symm x w]; exact h i
  by_contra hn
  have hp := g.positive x _ (sub_ne_zero.mpr hn)
  rw [map_sub (g.g x), he, sub_self, LinearMap.zero_apply] at hp
  exact lt_irrefl _ hp

def frozen (v : Tangent M x) (p : Model M) : TangentSpace 𝓘(ℝ, Model M) p :=
  components x x v

theorem frozen_smooth (v : Tangent M x) (p : Model M) :
    ContMDiffAt 𝓘(ℝ, Model M) (𝓘(ℝ, Model M).prod 𝓘(ℝ, Model M)) ∞
      (fun q => (⟨q, frozen x v q⟩ : TangentBundle 𝓘(ℝ, Model M) (Model M))) p := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  exact contDiffAt_const

theorem extend_smooth (v : Tangent M x) :
    VectorFieldOn M (extChartAt M.model x).source (extend x v) := by
  intro y hy
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  exact ((frozen_smooth x v _).mpullback_vectorField_preimage he
    (isInvertible_mfderiv_extChartAt hy) (by simp)).contMDiffWithinAt

abbrev DiffField (X : TangentField M) : Prop :=
  MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
    (fun y => (⟨y, X y⟩ : TangentBundle M.model M)) x
variable {x}
theorem diff_of_smooth {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) : DiffField x X :=
  (hX.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

theorem directional_smooth {f : M → ℝ} (ho : IsOpen U)
    (hf : ScalarOn M U f) (hX : VectorFieldOn M U X) :
    ScalarOn M U (fun y => d f y (X y)) := by
  intro y hy
  have he := hf.contMDiffAt (ho.mem_nhds hy)
  have hu := hX.contMDiffAt (ho.mem_nhds hy)
  have ht := he.contMDiffAt_tangentMap (X := (⟨y, X y⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).contMDiffAt.comp y
    (ht.comp y hu)).contMDiffWithinAt

theorem bracket_smooth (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    VectorFieldOn M U (bracket X Y) := by
  intro y hy
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have : IsManifold M.model (∞ + 1) M := M.regular.of_le (by simp)
  exact ((hX.contMDiffAt (ho.mem_nhds hy)).mlieBracket_vectorField
    (hY.contMDiffAt (ho.mem_nhds hy)) (m := ⊤) (by simp)).contMDiffWithinAt

def act (X : TangentField M) (f : M → ℝ) (y : M) := d f y (X y)

theorem jacobi (ho : IsOpen U) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    bracket X (bracket Y Z) x =
      bracket (bracket X Y) Z x + bracket Y (bracket X Z) x := by
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have : IsManifold M.model (minSmoothness ℝ 3) M := M.regular.of_le (by simp)
  exact leibniz_identity_mlieBracket_apply
    ((hX.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hx)).of_le (by simp))

theorem bracket_product {f : M → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ScalarOn M U f) (hZ : VectorFieldOn M U Z) (X : TangentField M) :
    bracket X (f • Z) x = act X f x • Z x + f x • bracket X Z x :=
  mlieBracket_smul_right ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    (diff_of_smooth ho hx hZ)

theorem twice_bracket {f : M → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ScalarOn M U f) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (X : TangentField M) :
    bracket X (bracket Y (f • Z)) x =
      act X (act Y f) x • Z x + act Y f x • bracket X Z x +
      (act X f x • bracket Y Z x + f x • bracket X (bracket Y Z) x) := by
  have he : bracket Y (f • Z) =ᶠ[𝓝 x] act Y f • Z + f • bracket Y Z := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact bracket_product ho hy hf hZ Y
  have ha : ScalarOn M U (act Y f) := directional_smooth ho hf hY
  have hb := bracket_smooth ho hY hZ
  refine (EventuallyEq.rfl.mlieBracket_vectorField_eq he (I := M.model) (V := X)).trans ?_
  refine (mlieBracket_add_right (diff_of_smooth ho hx (ha.smul_section hZ))
    (diff_of_smooth ho hx (hf.smul_section hb)) (V := X)).trans ?_
  exact congrArg₂ (· + ·) (bracket_product ho hx ha hZ X) (bracket_product ho hx hf hb X)

theorem act_commute {f : M → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ScalarOn M U f) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    act X (act Y f) x - act Y (act X f) x = act (bracket X Y) f x := by
  by_cases hw : ∃ w : Tangent M x, w ≠ 0
  · obtain ⟨w, hw⟩ := hw
    let V := U ∩ (extChartAt M.model x).source
    have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
    have hy : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have a : VectorFieldOn M V X := hX.mono Set.inter_subset_left
    have b : VectorFieldOn M V Y := hY.mono Set.inter_subset_left
    have c : VectorFieldOn M V (extend x w) := (extend_smooth x w).mono Set.inter_subset_right
    have e : ScalarOn M V f := hf.mono Set.inter_subset_left
    have h := jacobi hv hy a b (e.smul_section c)
    rw [twice_bracket hv hy e b c, twice_bracket hv hy e a c,
      bracket_product hv hy e c, jacobi hv hy a b c, smul_add, extend_self] at h
    apply smul_left_injective ℝ hw
    dsimp only
    rw [sub_smul]
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr h)
    abel
  push Not at hw
  have hz (A : TangentField M) (k : M → ℝ) : act A k x = 0 := by
    unfold act
    rw [hw (A x)]
    exact map_zero (mvfderiv M.model k x)
  rw [hz, hz, hz, sub_zero]

end Native

abbrev Global (M : Manifold) := SmoothManifolds.TangentData.GlobalSmooth M.presentation
def liftField (A : Field M.presentation) : TangentField M := back A.val

theorem lift_smooth (A : Field M.presentation) :
    VectorFieldOn M Set.univ (liftField A) := by
  apply (smooth_iff isOpen_univ _).mpr
  intro x _
  exact ⟨A, Eventually.of_forall fun y => (congrFun (back_field A.val) y).symm⟩

theorem global_smooth (f : Global M) : ScalarOn M Set.univ f.val :=
  (scalars M Set.univ isOpen_univ _).mpr fun x _ =>
    (SmoothManifolds.mem_globalSmoothAlgebra_iff M.presentation _).mp f.property x

theorem act_eq (A : Field M.presentation) (f : Global M) :
    (act M.presentation A f).val = Native.act (liftField A) f.val := by
  funext x
  rw [← P202.Geometry.ConnectionForms.scalarDerivative_global]
  refine Eq.trans ?_ (derivative_eq isOpen_univ (global_smooth f) (Set.mem_univ x) (liftField A x))
  exact congrArg _ (congrFun (back_field A.val) x).symm

theorem bracket_global (A B : Field M.presentation) (x : M) :
    (P202.TorsionMetricData.bracket A B).val x =
      field (bracket (liftField A) (liftField B)) x := by
  apply Subtype.ext
  ext u
  obtain ⟨f,rfl⟩ := SmoothManifolds.globalToGerm_surjective M.presentation x u
  change (act M.presentation (P202.TorsionMetricData.bracket A B) f).val x = _
  rw [P202.Geometry.LeviCivita.bracket_action,
    act_eq A, act_eq B f, act_eq B, act_eq A f,
    Native.act_commute isOpen_univ (Set.mem_univ x) (global_smooth f) (lift_smooth A) (lift_smooth B)]
  refine (derivative_eq isOpen_univ (global_smooth f) (Set.mem_univ x) _).symm.trans ?_
  exact P202.Geometry.ConnectionForms.scalarDerivative_representative f.val f x EventuallyEq.rfl _

theorem germ_back {A : Field M.presentation} {x : M} (h : Germ X A x) :
    liftField A =ᶠ[𝓝 x] X := by
  filter_upwards [h] with y hy
  change (tangentEquiv M y).symm (A.val y) = X y
  rw [hy]
  exact LinearEquiv.symm_apply_apply _ _

theorem bracket_eq : Specs.IndexGeometry.GEO12.Transport.bracket_eq := by
  intro M X Y A B x ha hb
  rw [bracket_global]
  exact congrArg (tangentEquiv M x)
    ((germ_back ha).mlieBracket_vectorField_eq (germ_back hb) (I := M.model))

open P202.Geometry.LeviCivita (fieldPairing)
open P202.Geometry.ConnectionForms (pointDerivative_congr pointDerivative_global)

theorem germ_val {A : Field M.presentation} {x : M} (ha : Germ X A x) :
    A.val x = tangentEquiv M x (X x) := by
  unfold Germ at ha
  exact ha.self_of_nhds

theorem pair_deriv {g : RiemannianMetric M} {h : P202.MetricData.RiemannianMetric M.presentation}
    (hm : Matches g h) {x : M} {A B D : Field M.presentation}
    (ha : Germ X A x) (hb : Germ Y B x) (hd : Germ Z D x) :
    scalarDerivative M.presentation (fun y => P202.MetricData.pairing h y (A.val y) (B.val y)) x (D.val x) =
      d (fun y => g.g y (X y) (Y y)) x (Z x) := by
  have he : (fieldPairing h A B).val =ᶠ[𝓝 x] (fun y => g.g y (X y) (Y y)) := by
    filter_upwards [ha,hb] with y hy hz
    change P202.MetricData.pairing h y (A.val y) (B.val y) = _
    rw [hy,hz]
    exact hm _ _ _
  rw [germ_val hd]
  refine (derivative_eq isOpen_univ (global_smooth (fieldPairing h A B)) (Set.mem_univ x) (Z x)).trans ?_
  unfold d
  rw [he.mfderiv_eq]
  rfl

theorem nabla_eq : Specs.IndexGeometry.GEO12.Transport.nabla_eq := by
  intro M g h C hm hc U ho Y hy x hx v
  obtain ⟨B,hb⟩ := (smooth_iff ho Y).mp hy x hx
  have rep (w : Tangent M x) : ∃ A, Germ (extend x w) A x :=
    (smooth_iff (isOpen_extChartAt_source x) _).mp (Native.extend_smooth x w) x
      (mem_extChartAt_source x)
  obtain ⟨A,ha⟩ := rep v
  have av : A.val x = tangentEquiv M x v := by rw [germ_val ha, Native.extend_self]
  have pd : pointDerivative C (field Y) x (tangentEquiv M x v) = (C.cov A B).val x := by
    rw [← av, ← pointDerivative_global (TB M) C B x A,
      pointDerivative_congr (TB M) C B.val (field Y) x
        ⟨B,Eventually.of_forall fun _ => rfl⟩ hb]
  rw [pd]
  apply (tangentEquiv M x).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Native.metric_ext g x
  intro i
  obtain ⟨D,hd⟩ := rep (basis x i)
  have hk := Geo0701.C0103.koszul_formula h C hc A B D x
  rw [pair_deriv hm hb hd ha, pair_deriv hm hd ha hb, pair_deriv hm ha hb hd,
    bracket_eq hb hd, bracket_eq hd ha, bracket_eq ha hb, germ_val ha, germ_val hb, germ_val hd] at hk
  unfold field at hk
  rw [hm, hm, hm, Native.extend_self, Native.extend_self] at hk
  rw [← hm, LinearEquiv.apply_symm_apply, P202.MetricData.pairing, h.symmetric, leviCivita, Native.sharp_basis]
  unfold koszul
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hk)

theorem pointDerivative_eq (g : RiemannianMetric M) (ho : IsOpen U)
    (hy : VectorFieldOn M U Y) {x : M} (hx : x ∈ U) (v : Tangent M x) :
    pointDerivative (connection g) (field Y) x (tangentEquiv M x v) =
      tangentEquiv M x (leviCivita g Y x v) :=
  nabla_eq g (metric g) (connection g) (pairing_eq g) (isLeviCivita g) ho hy hx v

/-- In any preferred chart the GEO-07 symbols are exactly the components
of the native derivative of the coordinate frame, throughout the patch. -/
theorem christoffel_eq (g : RiemannianMetric M) (a : M)
    (p : (TB M).baseSet (index a)) (k i j : Fin M.dim) :
    christoffel (connection g) (index a) p k i j =
      components a p.val (leviCivita g (coordField a j) p.val (coordField a i p.val)) k := by
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame (TB M) (index a)
  have hp : p.val ∈ (chart M a).source := (base a) ▸ p.property
  have hy : VectorFieldOn M (chart M a).source (coordField a j) := by
    simpa only [coordField, extChartAt_source] using Native.extend_smooth a (basis a j)
  have ho := (chart M a).open_source
  have he : ∀ᶠ y in 𝓝 p.val, field (coordField a j) y = totalSection (b.section_ j) y := by
    filter_upwards [ho.mem_nhds hp] with y hy'
    have hmem : y ∈ (TB M).baseSet (index a) := by rw [base]; exact hy'
    rw [totalSection_of_mem _ y hmem, frame_eq a y hy']
    exact (P202.Geometry.LeviCivita.trivializationFrame_section (index a) j ⟨y,hmem⟩).symm
  have hD := pointDerivative_congr (TB M) (connection g) (field (coordField a j))
    (totalSection (b.section_ j)) p.val ((smooth_iff ho _).mp hy p.val hp) he
  change (b.basis p).equivFun (pointDerivative (connection g) (totalSection (b.section_ j))
    p.val (coordinateVector (index a) i p.val)) k = _
  change pointDerivative (connection g) (field (coordField a j)) p.val =
    pointDerivative (connection g) (totalSection (b.section_ j)) p.val at hD
  rw [← hD, ← frame_eq a p.val hp]
  unfold field
  have hd := pointDerivative_eq g ho hy hp (coordField a i p.val)
  unfold field at hd
  rw [hd]
  exact (congrFun (P202.Geometry.LeviCivita.trivializationFrame_coordinates (index a) p _) k).trans
    (congrFun (coordinates a p.val hp _) k)

end IndexGeometry.GEO12.Transport
