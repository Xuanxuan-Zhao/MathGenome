import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureExteriorYM

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.Support.CompactnessEquation
open Geometry Gauge GaugeCompact Concentration BoundaryHodge
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {c : LocalChart M} {z : X} {a : X → One r}
private theorem transformedSmooth {U : Set M} (ho : IsOpen U)
    {A : Gauge.Form M r 1} (hA : SmoothOnForm U A) {u : M → Mat r} (hu : FrameChange U u) :
    SmoothOnForm U (C601.transformed A u) := by
  intro V hv hs Y hy i j x hx
  have sy : ∀ᶠ y in 𝓝 x, C601.VF y (Y 0) :=
    (hv.eventually_mem hx).mono fun y h => (hy 0).contMDiffAt (hv.mem_nhds h)
  have su := (C601.gs ho (hs hx) hu).self_of_nhds
  have sa := C601.evS ho hA (hs hx) sy
  have ht : C601.S x (C601.ev (C601.transformed A u) (Y 0)) := by
    rw [C601.transform_eq]
    exact ((su.star.times sa).times su).plus (su.star.times (su.along sy.self_of_nhds))
  have eq (y : M) : C601.transformed A u y (fun i => Y i y) =
      C601.ev (C601.transformed A u) (Y 0) y := C601.alt1 _ _
  simp only [eq]
  exact (ht i j).contMDiffWithinAt

section GaugeChange
open C601
variable {U : Set M} {x : M} {A : Gauge.Form M r 1} {u : M → Mat r}
  {B H : Gauge.Form M r 2}

lemma canonicalCurvature (o : IsOpen U) (s : SmoothOnForm U A) :
    Curvature U A (F o s) :=
  ⟨Fs o s, fun _ hx v => (Fe o s hx v).trans (curv A _ _).symm⟩

private lemma pairRegular (o : IsOpen U) (s : SmoothOnForm U B) (hx : x ∈ U)
    (v w : Tangent M x) : S x (pair B (extend x v) (extend x w)) := by
  obtain ⟨V,hV,op,m⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) ((extVF v).and (extVF w)))
  let W : Fin 2 → TangentField M := ![extend x v,extend x w]
  have hw (i) : VectorFieldOn M V (W i) := by
    intro y hy
    fin_cases i
    · exact (hV hy).2.1.contMDiffWithinAt
    · exact (hV hy).2.2.contMDiffWithinAt
  have eq (y : M) : pair B (extend x v) (extend x w) y = B y (fun i => W i y) := by
    unfold pair
    congr 1
    funext i
    fin_cases i <;> rfl
  exact fun i j => by
    simp_rw [eq]
    exact (s V op (fun _ h => (hV h).1) W hw i j).contMDiffAt (op.mem_nhds m)

private lemma changeDerivative (o : IsOpen U) (hu : FrameChange U u) (hx : x ∈ U)
    {b h : M → Mat r} (sb : S x b) (sh : S x h)
    (e : u * h =ᶠ[𝓝 x] b * u) (X : TangentField M) :
    u x * (dir X h x + ev (transformed A u) X x * h x - h x * ev (transformed A u) X x) =
      (dir X b x + ev A X x * b x - b x * ev A X x) * u x := by
  have su := (gs o hx hu).self_of_nhds
  have k := dir_congr (X := X) e
  rw [dir_mul su sh,dir_mul sb su] at k
  have ex : u x * h x = b x * u x := e.self_of_nhds
  rw [mul_sub,mul_add,← mul_assoc,intertwine hx hu,← mul_assoc,ex,
    mul_assoc (b x),intertwine hx hu,eq_sub_of_add_eq' k]
  simp only [mul_add,add_mul,sub_mul,mul_assoc,ex]
  abel

/-- The differentiated frame terms cancel against the inhomogeneous part of the transformed potential. -/
lemma adjointChange (o : IsOpen U) (hu : FrameChange U u) (hx : x ∈ U)
    (sb : SmoothOnForm U B) (sh : SmoothOnForm U H)
    (he : ∀ y ∈ U, ∀ v w, u y * H y ![v,w] = B y ![v,w] * u y)
    (w : Tangent M x) :
    u x * adjointTwo g (transformed A u) H x w = adjointTwo g A B x w * u x := by
  unfold adjointTwo
  simp only [mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  let v := basis x j
  let X := extend x (basis x i)
  have k := changeDerivative (A := A) o hu hx (pairRegular o sb hx v w)
    (pairRegular o sh hx v w) (by
      filter_upwards [o.mem_nhds hx] with y hy
      exact he y hy _ _) X
  simp only [pair,ev,dir,X,v,ext_self] at k
  unfold C601.pair at k
  rw [mul_sub,mul_sub,sub_mul,sub_mul,k,he x hx,he x hx]

lemma changeYM (o : IsOpen U) (s : SmoothOnForm U A) (hu : FrameChange U u)
    (ym : YangMillsOn U g A) : YangMillsOn U g (transformed A u) := by
  obtain ⟨B,hB,hz⟩ := ym
  have st := transformedSmooth o s hu
  refine ⟨F o st,canonicalCurvature o st,?_⟩
  have he (y) (hy : y ∈ U) (v w : Tangent M y) :
      u y * F o st y ![v,w] = B y ![v,w] * u y := by
    rw [(canonicalCurvature o st).2 y hy, cov o s hy hu, hB.2 y hy,
      ← (canonicalCurvature o s).2 y hy ![v,w]]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,← mul_assoc,(hu.2 y hy).2,one_mul]
  intro x hx w
  have eq := adjointChange (g := g) (A := A) o hu hx hB.1 (Fs o st) he w
  rw [hz x hx, zero_mul] at eq
  simpa only [← mul_assoc,(hu.2 x hx).1,one_mul,mul_zero] using congrArg ((u x)ᴴ * ·) eq

end GaugeChange

def restrictTarget (c : LocalChart M) {U : Set M} (o : IsOpen U) : LocalChart M where
  e := (c.e.symm.restrOpen U o).symm
  smooth := c.smooth.mono inter_subset_left
  inverse := c.inverse.mono inter_subset_left

def restrictMetric (m : ChartMetric g c) {U : Set M} (o : IsOpen U) :
    ChartMetric g (restrictTarget c o) where
  T := m.T
  top := m.top
  m := m.m
  t := m.t
  sub := fun _ h => m.sub h.1
  scale := m.scale
  pos := m.pos
  gram := fun z hz => m.gram z hz.1

/-- At each point restrict to the patch through its image. Both the chart and its metric keep the same functions on the smaller domain. -/
theorem representedFluxOfLocal
    (localEq : Specs.IndexGeometry.GEO12.CompactnessEquation.localYM_iffType) :
    Specs.IndexGeometry.GEO12.CompactnessEquation.representedFluxType := by
  intro M _ dim g r G s c m u a rep z hz
  let p := c.e z
  let d := restrictTarget c (s.B.opened p)
  have hu : FrameChange d.e.target (u p) :=
    ⟨(rep.frame.1 p).1,fun y hy => G.unitary _ ((rep.frame.1 p).2 y hy)⟩
  have hA : SmoothOnForm d.e.target (s.A p) :=
    fun _ hv hs => (s.ym.1.1 p).1 _ hv (hs.trans inter_subset_right)
  have ym : YangMillsOn d.e.target g (s.A p) := by
    obtain ⟨B,b,h⟩ := s.ym.2 p
    exact ⟨B,⟨fun _ hv hs => b.1 _ hv (hs.trans inter_subset_right),
      fun y hy => b.2 y hy.2⟩,fun y hy => h y hy.2⟩
  have eq := localEq dim (restrictMetric m (s.B.opened p)) (C601.transformed (s.A p) (u p)) a
    (transformedSmooth d.e.open_target hA hu) (fun y hy => rep.formula y hy.1 p hy.2)
  exact eq.mp (changeYM d.e.open_target hA hu ym) z ⟨hz,s.B.covers p⟩

theorem wholeBall
    (onSource : Specs.IndexGeometry.GEO12.CompactnessEquation.representedFluxType) :
    Specs.IndexGeometry.GEO12.CompactnessEquation.representedYMType := by
  intro M hc dim g r G s c m dom u a rep _ x hx
  exact onSource hc dim s m rep x (dom.symm ▸ hx)

private noncomputable def chartGram (g : RiemannianMetric M) (c : LocalChart M) (z : X) :=
  let J := mfderiv 𝓘(ℝ,X) M.model c.e z
  Matrix.of (fun i j : D => g.g (c.e z) (J (vec i)) (J (vec j)))

private theorem scaledVolume (m : ChartMetric g c) (hz : z ∈ c.e.source) :
    let _ := m.top
    Real.sqrt (chartGram g c z).det = m.scale ^ 4 * m.m.density m.t z := by
  let _ := m.top
  have eq : chartGram g c z = (m.scale ^ 2) • (m.m.inv m.t z)⁻¹ := by
    ext i j
    exact m.gram z hz i j
  rw [eq,Matrix.det_smul,Matrix.det_nonsing_inv, Fintype.card_fin,
    show (m.scale ^ 2) ^ 4 = (m.scale ^ 4) ^ 2 by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity),Ring.inverse_eq_inv,Real.sqrt_inv]
  rfl

section Pullback
open VectorField

private theorem md (c : LocalChart M) : c.e.MDifferentiable 𝓘(ℝ,X) M.model :=
  ⟨c.smooth.mdifferentiableOn (by simp),c.inverse.mdifferentiableOn (by simp)⟩

private noncomputable def coordVector (c : LocalChart M) (v : X) : TangentField M :=
  mpullback M.model 𝓘(ℝ,X) c.e.symm (fun y => (v : TangentSpace 𝓘(ℝ,X) y))

private theorem coordVector_eq (c : LocalChart M) (v : X) (hz : z ∈ c.e.source) :
    coordVector c v (c.e z) = mfderiv 𝓘(ℝ,X) M.model c.e z v := by
  have hi : (mfderiv M.model 𝓘(ℝ,X) c.e.symm (c.e z)).IsInvertible :=
    ⟨(md c).symm.mfderiv (c.e.map_source hz),rfl⟩
  exact hi.inverse_apply_eq.mpr (((md c).mfderiv hz).symm_apply_apply v).symm

private theorem constantVF (v y : X) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,X) X)) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

private theorem coordVector_smooth (c : LocalChart M) (v : X) {x : M} (hx : x ∈ c.e.target) :
    C601.VF x (coordVector c v) :=
  (constantVF v (c.e.symm x)).mpullback_vectorField_preimage
    (c.inverse.contMDiffAt (c.e.open_target.mem_nhds hx)) ⟨(md c).symm.mfderiv hx,rfl⟩ (by simp)

private theorem coordVector_commute (c : LocalChart M) (v w : X) {x : M} (hx : x ∈ c.e.target) :
    Geometry.bracket (coordVector c v) (coordVector c w) x = 0 := by
  have : IsManifold M.model (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have k := mpullback_mlieBracket
    (V := fun y => (v : TangentSpace 𝓘(ℝ,X) y)) (W := fun y => (w : TangentSpace 𝓘(ℝ,X) y))
    ((constantVF v (c.e.symm x)).mdifferentiableAt (by simp))
    ((constantVF w (c.e.symm x)).mdifferentiableAt (by simp))
    (c.inverse.contMDiffAt (c.e.open_target.mem_nhds hx)) (by simp)
  refine k.symm.trans ?_
  rw [← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin]
  simp [mpullback,lieBracketWithin]

private theorem pullDerivative {A : Gauge.Form M r 1} {U : Set M}
    (ho : IsOpen U) (hA : SmoothOnForm U A) (hz : z ∈ c.e.source) (hx : c.e z ∈ U)
    (ha : ContDiffOn ℝ ∞ a c.e.source)
    (he : ∀ y ∈ c.e.source, c.e y ∈ U → ∀ v,
      a y v = part A (c.e y) (mfderiv 𝓘(ℝ,X) M.model c.e y v)) (v w : X) :
    fderiv ℝ a z v w = C601.dir (coordVector c v) (C601.ev A (coordVector c w)) (c.e z) := by
  have h := C601.evS ho hA hx
    ((c.e.open_target.eventually_mem (c.e.map_source hz)).mono fun _ hy => coordVector_smooth c w hy)
  have hd := (ha.contDiffAt (c.e.open_source.mem_nhds hz)).differentiableAt (by simp)
  ext i j
  let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  let L := (ContinuousLinearMap.apply ℝ (Mat r) w)
  have eq : E ∘ L ∘ a =ᶠ[𝓝 z] (fun y => C601.ev A (coordVector c w) y i j) ∘ c.e := by
    filter_upwards [c.e.open_source.mem_nhds hz,c.e.continuousAt hz (ho.mem_nhds hx)] with y hy hy'
    change a y w i j = part A (c.e y) (coordVector c w (c.e y)) i j
    rw [he y hy hy',coordVector_eq c w hy]
  have H := (E.hasFDerivAt.comp z (L.hasFDerivAt.comp z hd.hasFDerivAt)).fderiv
  rw [eq.fderiv_eq] at H
  have chain := mfderiv_comp_apply z (h.md i j)
    ((c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at chain
  rw [C601.dir,coordVector_eq c v hz]
  exact (congrArg (fun D : X →L[ℝ] ℂ => D v) H.symm).trans chain

private theorem pullField {A : Gauge.Form M r 1} {U : Set M}
    (ho : IsOpen U) (hA : SmoothOnForm U A) (hz : z ∈ c.e.source) (hx : c.e z ∈ U)
    (ha : ContDiffOn ℝ ∞ a c.e.source)
    (he : ∀ y ∈ c.e.source, c.e y ∈ U → ∀ v,
      a y v = part A (c.e y) (mfderiv 𝓘(ℝ,X) M.model c.e y v)) (i j : D) :
    let J := mfderiv 𝓘(ℝ,X) M.model c.e z
    field a z i j = curvatureAt A (c.e z) (J (vec i)) (J (vec j)) := by
  intro J
  have ht := c.e.map_source hz
  have hd (v) := (coordVector_smooth c v ht).mdifferentiableAt (by simp)
  have eq := C601.bil_eq ho hA hx (hd (vec i)) (hd (vec j))
  rw [coordVector_eq c _ hz,coordVector_eq c _ hz] at eq
  rw [C601.curv,← C601.bil_eq ho hA hx (C601.extDF _) (C601.extDF _),
    C601.ext_self,C601.ext_self]
  refine Eq.trans ?_ eq.symm
  rw [field,pullDerivative ho hA hz hx ha he,pullDerivative ho hA hz hx ha he,
    C601.R,C601.lev A (Geometry.bracket _ _),coordVector_commute c _ _ ht,map_zero,sub_zero]
  have ev (v) : C601.ev A (coordVector c v) (c.e z) = a z v := by
    rw [C601.ev,coordVector_eq c _ hz,he z hz hx]
  rw [ev,ev]
  abel

private theorem scaledInv (m : ChartMetric g c) (hz : z ∈ c.e.source) :
    let _ := m.top
    (chartGram g c z)⁻¹ = (m.scale ^ 2)⁻¹ • m.m.inv m.t z := by
  let _ := m.top
  have eq : chartGram g c z = (m.scale ^ 2) • (m.m.inv m.t z)⁻¹ := by
    ext i j
    exact m.gram z hz i j
  have h := (m.m.positive m.t z (Metric.ball_subset_closedBall (m.sub hz))).det_pos.ne'.isUnit
  rw [eq]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ h,
    inv_smul_smul₀ (pow_ne_zero _ m.pos.ne')]

end Pullback

variable {A : Gauge.Form M r 1} {B : Gauge.Form M r 2}

def Pulls (c : LocalChart M) (A : Gauge.Form M r 1) (a : X → One r) :=
  ∀ z ∈ c.e.source, ∀ v, a z v = part A (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v)

lemma pullSmooth (s : SmoothOnForm c.e.target A) (h : Pulls c A a) :
    ContDiffOn ℝ ∞ a c.e.source := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have ht := c.e.map_source hz
  have ev := C601.evS c.e.open_target s ht
    ((c.e.open_target.eventually_mem ht).mono fun _ hy => coordVector_smooth c v hy)
  have hs : ContDiffAt ℝ ∞ (fun x i j => C601.ev A (coordVector c v) (c.e x) i j) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((ev i j).comp z (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz))).contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply (L.contDiff.contDiffAt.comp z hs).congr_of_eventuallyEq
  filter_upwards [c.e.open_source.mem_nhds hz] with y hy
  change a y v = part A (c.e y) (coordVector c v (c.e y))
  rw [h y hy,coordVector_eq c v hy]

lemma pullCurvature (s : SmoothOnForm c.e.target A) (h : Pulls c A a)
    (b : Curvature c.e.target A B) (hz : z ∈ c.e.source) (i j : D) :
    field a z i j = B (c.e z) ![coordVector c (vec i) (c.e z),coordVector c (vec j) (c.e z)] := by
  rw [b.2 _ (c.e.map_source hz), Matrix.cons_val_zero, Matrix.cons_val_one,
    coordVector_eq c _ hz,coordVector_eq c _ hz]
  exact pullField c.e.open_target s hz (c.e.map_source hz) (pullSmooth s h)
    (fun y hy _ => h y hy) i j

open YM YM.CurvatureEstimate TensorCalculus Transport.Native
open YM.Puncture.Limit.PunctureExteriorYM (trace_basis hessian_symm)
open BoundaryHodge (D)

/-- The coordinate vector fields and their metric dual frame of gradients. -/
private def E (c : LocalChart M) (i : D) := coordVector c (vec i)
private def coord (c : LocalChart M) (i : D) (x : M) : ℝ := c.e.symm x i
private def Y (g : RiemannianMetric M) (c : LocalChart M) (i : D) :=
  Geometry.gradient g (coord c i)

private lemma Es (c : LocalChart M) (i : D) : VectorFieldOn M c.e.target (E c i) :=
  fun _ hx => (coordVector_smooth c _ hx).contMDiffWithinAt

private lemma cs (c : LocalChart M) (i : D) : ScalarOn M c.e.target (coord c i) :=
  fun x hx => (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.contDiffAt.comp_contMDiffWithinAt
    (c.inverse x hx)

private lemma Ys (g : RiemannianMetric M) (c : LocalChart M) (i : D) :
    VectorFieldOn M c.e.target (Y g c i) := gradient_smooth g c.e.open_target (cs c i)

private lemma dual (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i j : D) :
    g.g (c.e z) (E c j (c.e z)) (Y g c i (c.e z)) = if j = i then 1 else 0 := by
  rw [show E c j (c.e z) = _ from coordVector_eq c _ hz]
  refine (metricDual M g (c.e z) (mfderiv M.model 𝓘(ℝ,ℝ) (coord c i) (c.e z)).toLinearMap _).trans ?_
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := mfderiv_comp_apply z (((cs c i).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source hz))).mdifferentiableAt (by simp))
    ((c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) (vec j)
  rw [mfderiv_eq_fderiv] at h
  have e : coord c i ∘ c.e =ᶠ[𝓝 z] L := by
    filter_upwards [c.e.open_source.mem_nhds hz] with y hy
    simp [coord,c.e.left_inv hy,L]
  rw [e.fderiv_eq,L.fderiv] at h
  refine h.symm.trans ?_
  change vec j i = _
  simp [vec,eq_comm]

private def frame (hz : z ∈ c.e.source) : Module.Basis D ℝ (Tangent M (c.e z)) :=
  (EuclideanSpace.basisFun D ℝ).toBasis.map
    (LinearEquiv.ofBijective (mfderiv 𝓘(ℝ,X) M.model c.e z).toLinearMap
      ((md c).mfderiv_bijective hz))

private lemma frame_eq (hz : z ∈ c.e.source) (i : D) : frame hz i = E c i (c.e z) := by
  rw [frame,Module.Basis.map_apply,E,coordVector_eq c _ hz,
    show (EuclideanSpace.basisFun D ℝ).toBasis i = vec i by simp [vec]]
  rfl

private lemma extFrame (g : RiemannianMetric M) (hz : z ∈ c.e.source)
    {v w : Tangent M (c.e z)}
    (h : ∀ i, g.g (c.e z) (E c i (c.e z)) v = g.g (c.e z) (E c i (c.e z)) w) :
    v = w := by
  have e : g.g (c.e z) v = g.g (c.e z) w := by
    apply (frame hz).ext
    intro i
    rw [frame_eq,g.symm _ v,g.symm _ w,h]
  apply sub_eq_zero.mp
  by_contra ne
  have k := g.positive _ _ ne
  rw [map_sub (g.g (c.e z)) ,e,sub_self,LinearMap.zero_apply] at k
  exact lt_irrefl _ k

private lemma expandY (g : RiemannianMetric M) (hz : z ∈ c.e.source)
    (v : Tangent M (c.e z)) :
    v = ∑ i, g.g (c.e z) (E c i (c.e z)) v • Y g c i (c.e z) := by
  apply extFrame g hz
  intro j
  simp [map_sum,map_smul,dual g hz]

private lemma gramEntry (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i j : D) :
    g.g (c.e z) (E c i (c.e z)) (E c j (c.e z)) = chartGram g c z i j := by
  simp only [E,coordVector_eq c _ hz,chartGram,Matrix.of_apply]

private lemma gramPos (g : RiemannianMetric M) (hz : z ∈ c.e.source) :
    (chartGram g c z).PosDef := by
  have h := SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef (g.g (c.e z))
    (g.symm _) (g.positive _) (frame hz)
  simp only [frame_eq,gramEntry g hz] at h
  exact h

private lemma invSymm (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i j : D) :
    (chartGram g c z)⁻¹ i j = (chartGram g c z)⁻¹ j i := by
  simpa using ((gramPos g hz).inv.isHermitian.apply j i)

private lemma raise (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i : D) :
    Y g c i (c.e z) = ∑ k, (chartGram g c z)⁻¹ i k • E c k (c.e z) := by
  apply extFrame g hz
  intro j
  rw [dual g hz]
  simp only [map_sum,map_smul,smul_eq_mul,gramEntry g hz]
  simp_rw [invSymm g hz i]
  conv_rhs => enter [2,k]; rw [mul_comm]
  rw [← Matrix.mul_apply,Matrix.mul_nonsing_inv _ (gramPos g hz).det_pos.ne'.isUnit,
    Matrix.one_apply]

private def leftMap (B : Gauge.Form M r 2) {x : M} (w : Tangent M x) :
    Tangent M x →ₗ[ℝ] Mat r where
  toFun v := B x ![v,w]
  map_add' := fun v v' => firstMap_add B v v' w
  map_smul' := fun t v => firstMap_smul B t v w

private lemma expandLeft {x : M} (B : Gauge.Form M r 2) (v w : Tangent M x)
    (t : D → ℝ) (e : D → Tangent M x) (hv : v = ∑ i, t i • e i) :
    B x ![v,w] = ∑ i, t i • B x ![e i,w] := by
  change leftMap B w v = _
  rw [hv,map_sum]
  simp only [map_smul]
  rfl

/-- In dimension four the volume factor cancels the two inverse metric factors. -/
private lemma flux_eq (m : ChartMetric g c) (s : SmoothOnForm c.e.target A)
    (h : Pulls c A a) (b : Curvature c.e.target A B) (hz : z ∈ c.e.source) (i j : D) :
    let _ := m.top
    flux m.m m.t a i j z = Real.sqrt (chartGram g c z).det •
      C601.pair B (Y g c i) (Y g c j) (c.e z) := by
  let _ := m.top
  rw [C601.pair,expandLeft B _ _ _ _ (raise g hz i)]
  simp only [← rightMap_apply,raise g hz j,map_sum,map_smul]
  simp only [rightMap_apply,
    scaledVolume m hz,scaledInv m hz,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,flux]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [pullCurvature s h b hz]
  congr 1
  have := m.pos
  field_simp

private lemma traceFirst (dim : M.dim = 4) (s : SmoothOnForm c.e.target B)
    (hz : z ∈ c.e.source) (w : Tangent M (c.e z)) :
    (∑ i, first g A B (c.e z) (E c i (c.e z)) (Y g c i (c.e z)) w) =
      -adjointTwo g A B (c.e z) w := by
  let x := c.e z
  let T := fun u v : Tangent M x => first g A B x u v w
  have l (v) : IsLinearMap ℝ (fun u => T u v) := direction_linear g A B v w
  have k (u) : IsLinearMap ℝ (T u) := slot_linear g c.e.open_target s (c.e.map_source hz) A u w
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  rw [map_sub,sub_eq_zero]
  have tr := trace_basis g x dim (frame hz) (fun u v => φ (T u v))
    (fun v => (φ.comp ((l v).mk' _)).isLinear) (fun u => (φ.comp ((k u).mk' _)).isLinear)
  dsimp only [x] at tr
  simp only [frame_eq,gramEntry g hz] at tr
  change φ (∑ i, T (E c i x) (Y g c i x)) =
    φ (- -∑ i, ∑ j, (gram g x (basis x))⁻¹ i j • T (basis x i) (basis x j))
  rw [neg_neg]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Eq.trans ?_ tr.symm
  apply Finset.sum_congr rfl
  intro i _
  let L := φ.comp ((k (E c i x)).mk' _)
  change L (Y g c i (c.e z)) = _
  rw [raise g hz i,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

/-- The Hessian of a coordinate function is symmetric, so contracting it with curvature gives zero. -/
private lemma hessianZero (g : RiemannianMetric M) (B : Gauge.Form M r 2)
    (hz : z ∈ c.e.source) (j : D) :
    (∑ i, B (c.e z) ![Y g c i (c.e z),nabla g (E c i) (Y g c j) (c.e z)]) = 0 := by
  let x := c.e z
  let H i := nabla g (E c i) (Y g c j) x
  let T (i k : D) := g.g x (E c k x) (H i) • B x ![Y g c i x,Y g c k x]
  have sym (i k : D) : T i k = -T k i := by
    have he : g.g x (H i) (E c k x) = g.g x (H k) (E c i x) :=
      hessian_symm g c.e.open_target (cs c j) (c.e.map_source hz) _ _
    unfold T
    rw [g.symm _ _ (H i),he,g.symm _ (H k),C601.flip2 B (Y g c k x),smul_neg]
  have e (i : D) : B x ![Y g c i x,H i] = ∑ k, T i k := by
    rw [← rightMap_apply,expandY g hz (H i),map_sum]
    simp only [map_smul,rightMap_apply,T,x]
  change (∑ i, B x ![Y g c i x,H i]) = 0
  simp_rw [e]
  have h : (∑ i, ∑ k, T i k) = -∑ i, ∑ k, T i k := by
    conv_lhs => enter [2,i,2,k]; rw [sym]
    rw [Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  have k := congrArg φ h
  rw [map_neg] at k
  linarith

private def gammaTrace (g : RiemannianMetric M) (c : LocalChart M) (k : D) (x : M) :=
  ∑ i, g.g x (nabla g (E c k) (E c i) x) (Y g c i x)

private lemma dualDerivative (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i k : D) :
    g.g (c.e z) (E c k (c.e z)) (nabla g (E c i) (Y g c i) (c.e z)) =
      -g.g (c.e z) (nabla g (E c k) (E c i) (c.e z)) (Y g c i (c.e z)) := by
  have hx := c.e.map_source hz
  have h := compatible M g _ c.e.open_target _ _ _ (Es c i) (Es c k) (Ys g c i) _ hx
  have he : (fun y => g.g y (E c k y) (Y g c i y)) =ᶠ[𝓝 (c.e z)]
      fun _ => if k = i then 1 else 0 := by
    filter_upwards [c.e.open_target.mem_nhds hx] with y hy
    have e := dual g (c.e.map_target hy) i k
    rw [c.e.right_inv hy] at e
    exact e
  have t := torsionFree M g _ c.e.open_target _ _ (Es c i) (Es c k) _ hx
  rw [show Geometry.bracket (E c i) (E c k) (c.e z) = 0 from
    coordVector_commute c _ _ hx, sub_eq_zero] at t
  rw [d,he.mfderiv_eq,mfderiv_const,t] at h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma dualSum (g : RiemannianMetric M) (B : Gauge.Form M r 2)
    (hz : z ∈ c.e.source) (w : Tangent M (c.e z)) :
    (∑ i, B (c.e z) ![nabla g (E c i) (Y g c i) (c.e z),w]) =
      -∑ i, gammaTrace g c i (c.e z) • B (c.e z) ![Y g c i (c.e z),w] := by
  conv_lhs => enter [2,i]; rw [expandLeft B _ w _ _ (expandY g hz _)]
  simp_rw [dualDerivative g hz]
  rw [Finset.sum_comm]
  simp only [gammaTrace,Finset.sum_smul,neg_smul,Finset.sum_neg_distrib]

private def rho (g : RiemannianMetric M) (c : LocalChart M) (z : X) :=
  Real.sqrt (chartGram g c z).det

private def gramD (g : RiemannianMetric M) (c : LocalChart M) (z : X) (k : D) :=
  Matrix.of fun i j : D => d (fun y => g.g y (E c i y) (E c j y)) (c.e z) (E c k (c.e z))

private lemma traceD (g : RiemannianMetric M) (hz : z ∈ c.e.source) (k : D) :
    ((chartGram g c z)⁻¹ * gramD g c z k).trace = 2 * gammaTrace g c k (c.e z) := by
  let x := c.e z
  let L i j := (chartGram g c z)⁻¹ i j * g.g x (nabla g (E c k) (E c i) x) (E c j x)
  have h (i j : D) : (chartGram g c z)⁻¹ i j * gramD g c z k j i = L j i + L i j := by
    rw [gramD,Matrix.of_apply,compatible M g _ c.e.open_target _ _ _
      (Es c k) (Es c j) (Es c i) _ (c.e.map_source hz),mul_add,g.symm _ (E c j _)]
    unfold L
    rw [invSymm g hz j i]
  have e (i) : g.g x (nabla g (E c k) (E c i) x) (Y g c i x) = ∑ j, L i j := by
    rw [raise g hz i,map_sum]
    simp only [map_smul,smul_eq_mul,L,x]
  dsimp only [x] at e
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,h,Finset.sum_add_distrib,
    gammaTrace,e,two_mul]
  congr 1
  rw [Finset.sum_comm]

private lemma gramDiff (g : RiemannianMetric M) (hz : z ∈ c.e.source) (i j : D) :
    DifferentiableAt ℝ (fun y => chartGram g c y i j) z := by
  have H := g.smooth _ c.e.open_target _ _ (Es c i) (Es c j)
  have hs := (H.comp c.smooth (fun _ h => c.e.map_source h)).contDiffOn
  apply ((hs.contDiffAt (c.e.open_source.mem_nhds hz)).differentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [c.e.open_source.mem_nhds hz] with y hy
  exact (gramEntry g hy i j).symm

private lemma rhoDiff (g : RiemannianMetric M) (hz : z ∈ c.e.source) :
    DifferentiableAt ℝ (rho g c) z := by
  have hd : DifferentiableAt ℝ (fun y => (chartGram g c y).det) z := by
    simp_rw [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ => differentiableAt_const _ |>.mul
      (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y => chartGram g c y (σ i) i)
        fun i _ => (gramDiff g hz (σ i) i).hasFDerivAt).differentiableAt
  exact hd.sqrt (gramPos g hz).det_pos.ne'

/-- Differentiate the Gram determinant along a coordinate line using Jacobi’s formula. -/
private lemma rhoDeriv (g : RiemannianMetric M) (hz : z ∈ c.e.source) (k : D) :
    fderiv ℝ (rho g c) z (vec k) = rho g c z * gammaTrace g c k (c.e z) := by
  let p (t : ℝ) := z + t • vec k
  have h0 : p 0 = z := by simp [p]
  have hp : HasDerivAt p (vec k) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (vec k)).const_add z)
  have h (i j : D) : HasDerivAt (fun t => chartGram g c (p t) i j) (gramD g c z k i j) 0 := by
    have H := g.smooth _ c.e.open_target _ _ (Es c i) (Es c j)
    have chain := mfderiv_comp_apply z
      ((H.contMDiffAt (c.e.open_target.mem_nhds (c.e.map_source hz))).mdifferentiableAt (by simp))
      ((c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) (vec k)
    have eq : (fun y => g.g y (E c i y) (E c j y)) ∘ c.e =ᶠ[𝓝 z]
        fun y => chartGram g c y i j :=
      (c.e.open_source.eventually_mem hz).mono fun _ hy => gramEntry g hy i j
    rw [mfderiv_eq_fderiv,eq.fderiv_eq] at chain
    rw [gramD,Matrix.of_apply,d,show E c k (c.e z) = _ from coordVector_eq c _ hz,← chain]
    exact (gramDiff g hz i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have e := P202.Geometry.VolumeFirstVariation.sqrt_det_derivative
    (fun t => chartGram g c (p t)) (gramD g c z k) 0 h (by rw [h0]; exact (gramPos g hz).det_pos)
  have b := (rhoDiff g hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have t := b.unique e
  rw [h0,traceD g hz] at t
  rw [t,rho]
  ring

private lemma matrixChain {f : M → Mat r} (hz : z ∈ c.e.source)
    (hf : C601.S (c.e z) f) (i : D) :
    DifferentiableAt ℝ (f ∘ c.e) z ∧
    fderiv ℝ (f ∘ c.e) z (vec i) = Gauge.diff f (c.e z) (E c i (c.e z)) := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hc := c.smooth.contMDiffAt (c.e.open_source.mem_nhds hz)
  have h : ContDiffAt ℝ ∞ (fun y j k => f (c.e y) j k) z :=
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k => ((hf j k).comp z hc).contDiffAt
  have hd : DifferentiableAt ℝ (f ∘ c.e) z :=
    (L.contDiff.contDiffAt.comp z h).differentiableAt (by simp)
  refine ⟨hd,?_⟩
  rw [E,coordVector_eq c _ hz]
  ext j k
  let P := (Matrix.entryLinearMap ℝ ℂ j k).toContinuousLinearMap
  have eq := mfderiv_comp_apply z (hf.md j k) (hc.mdifferentiableAt (by simp)) (vec i)
  rw [mfderiv_eq_fderiv] at eq
  have H := congrArg (fun L : X →L[ℝ] ℂ => L (vec i))
    ((P.hasFDerivAt.comp z hd.hasFDerivAt).fderiv)
  exact H.symm.trans eq

private lemma fluxTerm (m : ChartMetric g c) (s : SmoothOnForm c.e.target A)
    (h : Pulls c A a) (b : Curvature c.e.target A B) (hz : z ∈ c.e.source) (i j : D) :
    let _ := m.top
    let x := c.e z
    fderiv ℝ (flux m.m m.t a i j) z (vec i) +
      (a z (vec i) * flux m.m m.t a i j z - flux m.m m.t a i j z * a z (vec i)) =
    rho g c z • (first g A B x (E c i x) (Y g c i x) (Y g c j x) +
      B x ![nabla g (E c i) (Y g c i) x,Y g c j x] +
      B x ![Y g c i x,nabla g (E c i) (Y g c j) x] +
      gammaTrace g c i x • B x ![Y g c i x,Y g c j x]) := by
  let _ := m.top
  let x := c.e z
  let f := C601.pair B (Y g c i) (Y g c j)
  have he : flux m.m m.t a i j =ᶠ[𝓝 z] fun y => rho g c y • (f ∘ c.e) y :=
    (c.e.open_source.eventually_mem hz).mono fun _ hy => flux_eq m s h b hy i j
  have hx := c.e.map_source hz
  have hf := matrixChain hz (pair_smooth c.e.open_target b.1 hx (Ys g c i) (Ys g c j)) i
  have t := first_fields (A := A) g c.e.open_target b.1 hx
    ((coordVector_smooth c (vec i) hx).mdifferentiableAt (by simp)) (Ys g c i) (Ys g c j)
  change first g A B x (E c i x) _ _ = adjD A (E c i) f x - _ - _ at t
  have ea : a z (vec i) = part A x (E c i x) := by
    rw [h z hz,E,coordVector_eq c _ hz]
  rw [he.fderiv_eq,he.self_of_nhds,fderiv_fun_smul (rhoDiff g hz) hf.1,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,rhoDeriv g hz,ea]
  have hd : fderiv ℝ (f ∘ c.e) z (vec i) = Gauge.diff f x (E c i x) := hf.2
  rw [hd]
  dsimp only [x] at t ⊢
  rw [t]
  simp only [adjD,C601.dir,C601.ev,C601.pair,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    Function.comp_apply,f,E,smul_add,smul_sub,mul_smul_comm,smul_mul_assoc,mul_smul]
  abel

/-- The derivative of the density cancels the derivative of the contracted dual frame. -/
private lemma fluxSum (dim : M.dim = 4) (m : ChartMetric g c)
    (s : SmoothOnForm c.e.target A) (h : Pulls c A a) (b : Curvature c.e.target A B)
    (hz : z ∈ c.e.source) (j : D) :
    let _ := m.top
    (∑ i, (fderiv ℝ (flux m.m m.t a i j) z (vec i) +
      (a z (vec i) * flux m.m m.t a i j z - flux m.m m.t a i j z * a z (vec i)))) =
      rho g c z • (-adjointTwo g A B (c.e z) (Y g c j (c.e z))) := by
  let _ := m.top
  simp only [fluxTerm m s h b hz,← Finset.smul_sum,Finset.sum_add_distrib,
    traceFirst dim b.1 hz,dualSum g B hz,hessianZero g B hz,zero_add,add_zero,add_assoc,
    neg_add_cancel]

private lemma adjointZero (dim : M.dim = 4) (s : SmoothOnForm c.e.target B)
    (hz : z ∈ c.e.source)
    (h : ∀ j, adjointTwo g A B (c.e z) (Y g c j (c.e z)) = 0)
    (w : Tangent M (c.e z)) : adjointTwo g A B (c.e z) w = 0 := by
  let x := c.e z
  let L : Tangent M x →ₗ[ℝ] Mat r := ∑ i,
    (slot_linear g c.e.open_target s (c.e.map_source hz) A (E c i x) (Y g c i x)).mk' _
  have e (v : Tangent M x) : L v = adjointTwo g A B x v := by
    rw [← neg_neg (adjointTwo _ _ _ _ _),← traceFirst dim s hz]
    simp only [L,LinearMap.sum_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => first_flip g A B _ _ _
  rw [← e,expandY g hz w,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,e,h,smul_zero]

/-- In any smooth chart, the metric volume times the twice-raised
curvature has vanishing gauge divergence exactly for Yang–Mills potentials. -/
theorem localYM_iff : Specs.IndexGeometry.GEO12.CompactnessEquation.localYM_iffType := by
  intro M dim g r c m A a s h
  let _ := m.top
  constructor
  · rintro ⟨B,b,hB⟩ z hz j
    rw [fluxSum dim m s h b hz,hB _ (c.e.map_source hz),neg_zero,smul_zero]
  · intro hf
    have b := canonicalCurvature c.e.open_target s
    refine ⟨_,b,?_⟩
    have allZ (z : X) (hz : z ∈ c.e.source) (w : Tangent M (c.e z)) :
        adjointTwo g A (C601.F c.e.open_target s) (c.e z) w = 0 := by
      apply adjointZero dim b.1 hz _ w
      intro j
      have k := hf z hz j
      rw [fluxSum dim m s h b hz] at k
      have hp : 0 < rho g c z := Real.sqrt_pos.mpr (gramPos g hz).det_pos
      exact neg_eq_zero.mp ((smul_eq_zero.mp k).resolve_left hp.ne')
    intro x hx
    have e := allZ _ (c.e.map_target hx)
    rw [c.e.right_inv hx] at e
    exact e

theorem representedFlux : Specs.IndexGeometry.GEO12.CompactnessEquation.representedFluxType :=
  representedFluxOfLocal localYM_iff

end IndexGeometry.GEO12.Support.CompactnessEquation

namespace IndexGeometry.GEO12.Concentration
open Support.CompactnessEquation

theorem representedYM : Specs.IndexGeometry.GEO12.CompactnessEquation.representedYMType :=
  wholeBall representedFlux

end IndexGeometry.GEO12.Concentration
