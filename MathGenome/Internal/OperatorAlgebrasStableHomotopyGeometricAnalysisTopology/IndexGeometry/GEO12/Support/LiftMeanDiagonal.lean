import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftMeanDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftMeanKernel

noncomputable section
open Set MeasureTheory JointExpansions.AN19 TopologicalSpace Filter
open scoped Topology ContDiff Manifold
namespace IndexGeometry.GEO12.LiftMeanDiagonal
open Psi LiftBundleGeometry LocalCalculus BundleProductKernel BundleCalculus
open LiftMeanKernel LiftMeanCoordinate
variable {M : Manifold} {D T : SmoothBundle M ℂ} {K : CompactGroup} {z : BaseAction K M}

open private Germ Germ.add Germ.sum Germ.atPoint germ_of_classical zeroGerm
  shrink shrink_eval liftGerm classicalSub classical_of_germs diagonalSmooth
  restrictRealized restrictLeft expSub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

section Local
variable {n : ℕ} {W A B : Opens (E n)} {x ξ : E n} {G : Type} [MeasurableSpace G]
  {μ ν : Measure G}

lemma subGerm (h : A ≤ W) (hx : x ∈ A) {L : Kernel W} {c : ℂ}
    (hg : Germ L 1 x ξ c) : Germ (shrink h L) 1 x ξ c := by
  obtain ⟨V,N,hv,⟨hs,he⟩,hr,a,χ,d,hl,hc,ec⟩ := hg
  have u : A ⊓ V ≤ V := inf_le_right
  refine ⟨A ⊓ V,shrink u N,⟨hx,hv⟩,⟨inf_le_left,?_⟩,restrictRealized u hr,
    a,χ,d,restrictLeft u hl,expSub u hc,ec⟩
  intro φ
  rw [shrink_eval,shrink_eval,← he]
  rfl

def Mean (μ : Measure G) (f : G → ℂ) (c : ℂ) := Integrable f μ ∧ c = ∫ g, f g ∂μ

lemma Mean.addMeasure {f : G → ℂ} {a b} (ha : Mean μ f a) (hb : Mean ν f b) :
    Mean (μ+ν) f (a+b) :=
  ⟨ha.1.add_measure hb.1, by rw [ha.2,hb.2,integral_add_measure ha.1 hb.1]⟩

lemma Mean.sum {I : Type} [Fintype I] {f : I → G → ℂ} {a : I → ℂ}
    (h : ∀ i, Mean μ (f i) (a i)) :
    Mean μ (fun g => ∑ i, f i g) (∑ i, a i) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl fun i _ => (h i).2

/- A neighborhood of the diagonal on which a kernel realizes the averaged product
tests. At a nonzero frequency we also record the mean principal value. At zero
the germ records only the local classical expansion. -/
def LocalMean (μ : Measure G) (x ξ : E n) (f : G → ℂ)
    (p : TestSpace W → TestSpace W → G → ℂ) : Prop :=
  ∃ (A : Opens (E n)) (h : A ≤ W) (N : Kernel A) (c : ℂ), x ∈ A ∧
    Germ N 1 x ξ c ∧ (ξ ≠ 0 → Mean μ f c) ∧
    ∀ v u : TestSpace A, Mean μ (p (extendTest h v) (extendTest h u)) (N (productTest v u))

variable {f : G → ℂ} {p : TestSpace W → TestSpace W → G → ℂ}

lemma LocalMean.add (ha : LocalMean μ x ξ f p) (hb : LocalMean ν x ξ f p) :
    LocalMean (μ+ν) x ξ f p := by
  obtain ⟨A,h,N,c,hx,hg,hm,he⟩ := ha
  obtain ⟨B,k,L,d,hy,hl,hn,hh⟩ := hb
  have l : A ⊓ B ≤ A := inf_le_left
  have r : A ⊓ B ≤ B := inf_le_right
  have ht : x ∈ A ⊓ B := ⟨hx,hy⟩
  refine ⟨_,l.trans h,shrink l N + shrink r L,c+d,ht,
    Germ.add (subGerm l ht hg) (subGerm r ht hl),fun hξ => (hm hξ).addMeasure (hn hξ),?_⟩
  intro v u
  erw [add_apply,shrink_eval,shrink_eval]
  exact (he (extendTest l v) (extendTest l u)).addMeasure (hh (extendTest r v) (extendTest r u))

lemma LocalMean.result {N : Kernel W} (h : LocalMean μ x ξ f p)
    (he : ∀ v u, N (productTest v u) = ∫ g, p v u g ∂μ) :
    ∃ c, Germ N 1 x ξ c ∧ (ξ ≠ 0 → Mean μ f c) := by
  obtain ⟨A,k,L,c,_,hg,hm,hh⟩ := h
  have eq : shrink k N = L := by
    apply KernelPairing.rectangle_ext
    intro v u
    erw [shrink_eval]
    exact (he (extendTest k v) (extendTest k u)).trans (hh v u).2.symm
  exact ⟨c,liftGerm k (eq.symm ▸ hg),hm⟩

lemma LocalMean.zero (hx : x ∈ W) : LocalMean 0 x ξ f p :=
  ⟨W,le_rfl,0,0,hx,zeroGerm hx 1 ξ,fun _ => ⟨integrable_zero_measure,by simp⟩,
   fun _ _ => ⟨integrable_zero_measure,by simp; rfl⟩⟩

/- Split the measure along a finite cover by closed neighborhoods. At each step
restrict the remaining measure to the next closed set and its complement.
Thus overlaps are counted once. Normalize each nonzero piece on the compact
subtype and put its mass into the integrand. -/
lemma compactPieces [TopologicalSpace G] [CompactSpace G] [T2Space G] [BorelSpace G]
    [IsFiniteMeasure μ] (hx : x ∈ W)
    (h : ∀ g : G, ∃ s : Set G, IsClosed s ∧ g ∈ interior s ∧
      ∀ (ν : Measure s) [IsProbabilityMeasure ν] (w : ℂ),
      LocalMean ν x ξ (fun r => w * f r) (fun v u r => w * p v u r)) :
    LocalMean μ x ξ f p := by
  classical
  choose s hs hg hloc using h
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun g => interior (s g))
    (fun _ => isOpen_interior) (fun g _ => mem_iUnion.mpr ⟨g,hg g⟩)
  have aux (g : G) (ρ : Measure G) [IsFiniteMeasure ρ] :
      LocalMean (ρ.restrict (s g)) x ξ f p := by
    let τ := ρ.comap (Subtype.val : s g → G)
    have hm := (hs g).measurableSet
    have ht : τ univ = ρ (s g) := by
      rw [show τ = _ from rfl, (MeasurableEmbedding.subtype_coe hm).comap_apply]
      simp
    by_cases h0 : ρ (s g) = 0
    · rw [Measure.restrict_eq_zero.mpr h0]
      exact LocalMean.zero hx
    let m := ρ (s g)
    have hf : m ≠ ⊤ := measure_ne_top _ _
    let ν := m⁻¹ • τ
    let _ : IsProbabilityMeasure ν := ⟨by
      change m⁻¹ * τ univ = 1
      rw [ht,ENNReal.inv_mul_cancel h0 hf]⟩
    have hw : (m.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨h0,hf⟩)
    have transfer (a : G → ℂ) (c : ℂ)
        (ha : Mean ν (fun r => (m.toReal : ℂ) * a r) c) : Mean (ρ.restrict (s g)) a c := by
      have hi : Integrable (fun r : s g => a r) ν := by
        simpa only [← mul_assoc,inv_mul_cancel₀ hw,one_mul] using ha.1.const_mul (m.toReal : ℂ)⁻¹
      have e : m • ν = τ := by
        unfold ν
        rw [smul_smul,ENNReal.mul_inv_cancel h0 hf,one_smul]
      refine ⟨(integrableOn_iff_comap_subtypeVal hm).mpr ?_,?_⟩
      · change Integrable (fun r : s g => a r) τ
        rw [← e]
        exact hi.smul_measure hf
      · rw [ha.2,integral_const_mul,← integral_subtype_comap hm]
        change _ = ∫ r : s g, a r ∂τ
        rw [← e,integral_smul_measure _ m, Complex.real_smul]
    obtain ⟨A,k,N,c,hy,hn,hc,he⟩ := hloc g ν m.toReal
    exact ⟨A,k,N,c,hy,hn,fun hξ => transfer _ _ (hc hξ),fun v u => transfer _ _ (he v u)⟩
  suffices ∀ (J : Finset G) (t : Set G), t ⊆ ⋃ g ∈ J, interior (s g) →
      LocalMean (μ.restrict t) x ξ f p by simpa using this I univ hI
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro t ht
    simp at ht
    rw [ht,Measure.restrict_empty]
    exact LocalMean.zero hx
  | @insert g J _ ih =>
    intro t ht
    have hm := (hs g).measurableSet
    rw [← Measure.restrict_add_restrict_compl (μ := μ.restrict t) hm]
    apply (aux g _).add
    rw [Measure.restrict_restrict hm.compl]
    apply ih
    intro r hr
    simp only [Finset.set_biUnion_insert] at ht
    exact (ht hr.2).resolve_left (fun he => hr.1 (interior_subset he))
end Local

section Blocks
open Coordinate
variable (C : Presentation D T) (z : BaseAction K M) (i k : C.atlas.Index)

lemma joint_sub {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set K.G} {A : Set X}
    {f : K.G → X → Y} (h : ∀ g ∈ s, ∀ x ∈ A, JointAt f g x) :
    Joint A (fun g : s => f g) := by
  intro l p hp
  have hd (m : List X) : JointAt (fun g => m.foldr (fun v a x => fderiv ℝ a x v) (f g))
      p.1.val p.2 := by
    induction m with
    | nil => exact h _ p.1.property _ hp.2
    | cons v l ih => exact ih.deriv.clm_apply contMDiffAt_const
  exact ((hd l).continuousAt.comp (f := fun q : s × X => (q.1.val,q.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt).continuousWithinAt

/- The determinant stays nonzero for segment averages of the spatial derivative
on a common ball. Control the whole segment by convexity and joint continuity
at the center of the parameter and coordinate neighborhoods. -/
lemma windows (hM : Closed M) {g x} (hv : Valid C z C i k g x)
    {W : Opens (E M.dim)} (hw : shift C z C i k g x ∈ W) :
    ∃ (s : Set K.G) (A : Opens (E M.dim)), IsClosed s ∧ g ∈ interior s ∧ x ∈ A ∧
      ∀ r ∈ s, Window C C z r i k A ∧ Patch A (shift C z C i k r) ∧
        MapsTo (shift C z C i k r) A W := by
  let T := shift C z C i k
  let L := fderiv ℝ (T g) x
  have hn : L.det ≠ 0 := shift_det C z C i k hM hv
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (ContinuousLinearMap.continuous_det.continuousAt (x := L)) _ (abs_pos.mpr hn)
  have hj := shift_smooth C z C i k hM hv
  obtain ⟨O,hO,P,hP,sub⟩ := mem_prod_iff.mp (show
      {p : K.G × E M.dim | Valid C z C i k p.1 p.2 ∧ T p.1 p.2 ∈ W ∧
        fderiv ℝ (T p.1) p.2 ∈ Metric.ball L (δ/2)} ∈ 𝓝 g ×ˢ 𝓝 x by
    rw [← nhds_prod_eq]
    exact inter_mem ((valid_open C z C i k hM).mem_nhds hv)
      (inter_mem (hj.continuousAt (W.isOpen.mem_nhds hw))
        (hj.deriv.continuousAt (Metric.ball_mem_nhds _ (half_pos hδ)))))
  obtain ⟨s,hs,hc,hso⟩ := exists_mem_nhds_isClosed_subset hO
  obtain ⟨r,hr,hrp⟩ := Metric.mem_nhds_iff.mp hP
  let A : Opens (E M.dim) := ⟨Metric.ball x r,Metric.isOpen_ball⟩
  refine ⟨s,A,hc,mem_interior_iff_mem_nhds.mpr hs,Metric.mem_ball_self hr,?_⟩
  intro b hb
  have good (y) (hy : y ∈ A) := sub (show (b,y) ∈ O ×ˢ P from ⟨hso hb,hrp hy⟩)
  have sm : ContDiffOn ℝ ∞ (T b) A := fun y hy =>
    (shift_smooth C z C i k hM (good y hy).1).slice.contDiffWithinAt
  have cv : Convex ℝ (A : Set (E M.dim)) := convex_ball x r
  refine ⟨⟨hM,fun y hy => (good y hy).1⟩,⟨cv,sm,?_⟩,fun y hy => (good y hy).2.1⟩
  intro q hq
  have path := df_path A.isOpen cv sm (z := q) hq
  have hb' : dist (meanDF (T b) q) L < δ := by
    rw [dist_eq_norm]
    have he := intervalIntegral.integral_sub (path.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := L))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at he
    unfold meanDF
    rw [← he]
    apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 2) ?_)
    · simpa using half_lt_self hδ
    intro t ht
    rw [← dist_eq_norm]
    exact le_of_lt (good _ (segment_mem cv (z := q) hq (Set.uIoc_subset_uIcc ht))).2.2
  have ha := hd hb'
  intro he
  change (meanDF (T b) q).det = 0 at he
  simp [he] at ha
end Blocks
open SymbolRules
open private chartEq lp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus

section Cotangent
set_option backward.isDefEq.respectTransparency false
lemma chart_diff (hM : Closed M) {a y : M} (ha : y ∈ chartDomain a) (l : Fin M.dim) :
    mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) y (chartBasis a y l) =
      (Pi.single l 1 : Model M) := by
  have hy : y ∈ chartDomain y := mem_extChartAt_source y
  have hr : Set.range M.model ∈ 𝓝 (extChartAt M.model y y) :=
    mem_of_superset (chartTarget hM hy) (extChartAt_target_subset_range y)
  have e : extChartAt M.model a ∘ (extChartAt M.model a).symm =ᶠ[𝓝 (extChartAt M.model a y)] id :=
    (eventually_mem_set.mpr (chartTarget hM ha)).mono fun _ h => (extChartAt M.model a).right_inv h
  let B := fderiv ℝ (extChartAt M.model a ∘ (extChartAt M.model y).symm) (extChartAt M.model y y)
  have e' : part a l (extChartAt M.model a) y = (Pi.single l 1 : Model M) := by
    unfold part
    rw [e.fderiv_eq,fderiv_id]
    rfl
  rw [partChange hM hy ha (chartSmooth ha)] at e'
  unfold mfderiv
  rw [ite_eq_left ((chartSmooth ha).mdifferentiableAt (by simp)), fderivWithin_of_mem_nhds hr]
  change B (chartBasis a y l) = _
  rw [basisDerivative hM ha l]
  conv => rhs; rw [← e']
  let v := part a l (extChartAt M.model y) y
  have ev : v = ∑ j, v j • (Pi.single j 1 : Model M) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change B v = _
  conv => lhs; rw [ev,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul B _ _

def actEquiv (z : BaseAction K M) (g : K.G) : Diffeomorph M.model M.model M M ∞ where
  toFun := z.act g
  invFun := z.act g⁻¹
  left_inv x := by rw [← z.mul,inv_mul_cancel,z.one]
  right_inv x := by rw [← z.mul,mul_inv_cancel,z.one]
  contMDiff_toFun := z.smooth.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  contMDiff_invFun := z.smooth.comp ((contMDiff_const (c := g⁻¹)).prodMk contMDiff_id)

variable (C : Presentation D T) (z : BaseAction K M) (i k : C.atlas.Index)
def chartMap (x : M) := C.atlas.chart i (C.base x)
lemma chart_md (hM : Closed M) {x : M} (hx : C.base x ∈ (C.atlas.chart i).source) :
    MDifferentiableAt M.model 𝓘(ℝ,E M.dim) (chartMap C i) x ∧
      ∀ l, mfderiv M.model 𝓘(ℝ,E M.dim) (chartMap C i) x (chartBasis (C.center i) x l) =
        (EuclideanSpace.single l 1 : E M.dim) := by
  have e : chartMap C i =ᶠ[𝓝 x] (lp M) ∘ extChartAt M.model (C.center i) := by
    filter_upwards [C.base.continuous.continuousAt ((C.atlas.chart i).open_source.mem_nhds hx)] with y hy
    exact chartEq C i y hy
  have h := (chartSmooth (C.domain i x hx).1.1).mdifferentiableAt (by simp)
  have d := (lp M).contDiff.contMDiff.mdifferentiableAt (n := ∞) (x := extChartAt M.model (C.center i) x) (by simp)
  refine ⟨(d.comp x h).congr_of_eventuallyEq e,fun l => ?_⟩
  rw [e.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,E M.dim)),mfderiv_comp x d h,mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply]
  change lp M (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model (C.center i)) x (chartBasis (C.center i) x l)) = _
  rw [chart_diff hM (C.domain i x hx).1.1]
  rfl


lemma shift_chart (g : K.G) {x : M} (hx : C.base x ∈ (C.atlas.chart i).source) :
    shift C z C i k g (chartMap C i x) = chartMap C k (z.act g⁻¹ x) := by
  unfold shift movedPoint chartMap
  rw [back_chart C i hx]

lemma push_eval (g : K.G) (x : M) (ξ : Cotangent M x) (v : Tangent M x) :
    pushCov (z := z) g x ξ (mfderiv M.model M.model (z.act g) x v) = ξ v := by
  have h : (mfderiv M.model M.model (z.act g) x).IsInvertible :=
    (actEquiv z g).isInvertible_mfderiv (by simp)
  exact congrArg ξ (h.inverse_apply_eq.mpr rfl)

lemma push_nonzero (g : K.G) (x : M) {ξ : Cotangent M x} (h : ξ ≠ 0) :
    pushCov (z := z) g x ξ ≠ 0 := by
  intro e
  apply h
  ext v
  rw [← push_eval z g x ξ v,e]
  rfl

/- In the presentation frames the inverse transpose of the spatial derivative
takes the coordinate vector of a covector to that of its pushforward. -/
lemma shift_dual (hM : Closed M) (g : K.G) {x : M}
    (hx : C.base x ∈ (C.atlas.chart i).source)
    (hy : C.base (z.act g⁻¹ x) ∈ (C.atlas.chart k).source) (ξ : Cotangent M x) :
    Coordinate.dualInv (fderiv ℝ (shift C z C i k g) (chartMap C i x)) (covector C i x ξ) =
      covector C k _ (pushCov (z := z) g⁻¹ x ξ) := by
  let f := z.act g⁻¹
  let y := f x
  let η := pushCov (z := z) g⁻¹ x ξ
  let A := shift C z C i k g
  let L := fderiv ℝ A (chartMap C i x)
  have hv : Valid C z C i k g (chartMap C i x) := by
    refine ⟨(C.atlas.chart i).map_source hx,?_⟩
    unfold movedPoint chartMap
    rwa [back_chart C i hx]
  have hd := (shift_smooth C z C i k hM hv).slice.contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt M.model M.model f x :=
    (actEquiv z g⁻¹).contMDiff.mdifferentiableAt (by simp)
  have e : A ∘ chartMap C i =ᶠ[𝓝 x] chartMap C k ∘ f := by
    filter_upwards [C.base.continuous.continuousAt ((C.atlas.chart i).open_source.mem_nhds hx)] with t ht
    exact shift_chart C z i k g ht
  obtain ⟨hi,ei⟩ := chart_md C i hM hx
  obtain ⟨hk,ek⟩ := chart_md C k hM hy
  have eq := e.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,E M.dim))
  rw [mfderiv_comp x hd hi,mfderiv_comp x hk hf,mfderiv_eq_fderiv] at eq
  have trans : ContinuousLinearMap.adjoint L (covector C k y η) = covector C i x ξ := by
    ext l
    let v := mfderiv M.model M.model f x (chartBasis (C.center i) x l)
    have ev := DFunLike.congr_fun eq (chartBasis (C.center i) x l)
    change L (mfderiv M.model 𝓘(ℝ,E M.dim) (chartMap C i) x (chartBasis (C.center i) x l)) = mfderiv M.model 𝓘(ℝ,E M.dim) (chartMap C k) y v at ev
    rw [ei] at ev
    have repr : v = ∑ j, L (EuclideanSpace.single l 1) j • chartBasis (C.center k) y j := by
      let J : Tangent M y →L[ℝ] E M.dim := mfderiv M.model 𝓘(ℝ,E M.dim) (chartMap C k) y
      have sur : Function.Surjective J := by
        intro t
        refine ⟨∑ j, t j • chartBasis (C.center k) y j,?_⟩
        rw [map_sum]
        simp_rw [map_smul,show ∀ j, J (chartBasis (C.center k) y j) = EuclideanSpace.single j 1 from ek]
        ext j
        simp [Pi.single_apply]
      have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := J.toLinearMap) (by change Module.finrank ℝ (Model M) = Module.finrank ℝ (E M.dim); simp [Model,E])).mpr sur
      apply inj
      change J v = J _
      rw [map_sum]
      simp_rw [map_smul,show ∀ j, J (chartBasis (C.center k) y j) = EuclideanSpace.single j 1 from ek]
      change L (EuclideanSpace.single l 1) = J v at ev
      rw [← ev]
      ext j
      simp [Pi.single_apply]
    have ha := ContinuousLinearMap.adjoint_inner_right L
      (EuclideanSpace.single l 1) (covector C k y η)
    rw [EuclideanSpace.inner_single_left,map_one,one_mul,PiLp.inner_apply] at ha
    refine ha.trans ?_
    change _ = ξ (chartBasis (C.center i) x l)
    rw [← push_eval z g⁻¹ x ξ]
    change _ = η v
    rw [repr,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,Real.inner_apply]
    rfl
  obtain ⟨u,hu⟩ := Coordinate.adjoint_equiv L (shift_det C z C i k hM hv)
  rw [← trans]
  change Coordinate.dualInv L _ = _
  unfold Coordinate.dualInv
  rw [← hu,ContinuousLinearMap.inverse_equiv]
  exact u.symm_apply_apply _
end Cotangent

section Scalar
variable {n : ℕ} {A W B : Opens (E n)}

/- Identify the moved tests on the smaller old patch by their values on the
image and their vanishing elsewhere. The scalar weight enters exactly once. -/
lemma paired (L : Kernel B) (h : W ≤ B) (w : ℂ) (F : E n → E n)
    (c b : E n → ℂ) (v u : TestSpace A) (v' u' : TestSpace W)
    (hv : Moves F (fun x => w * c x / jacC F x) v v') (hu : Moves F b u u')
    (r t : TestSpace B) (hr : tsupport r ⊆ F '' (A : Set _)) (ht : tsupport t ⊆ F '' (A : Set _))
    (er : ∀ x ∈ A, r (F x) = c x / jacC F x * v x)
    (et : ∀ x ∈ A, t (F x) = b x * u x) :
    shrink h L (productTest v' u') = w * L (productTest r t) := by
  have e (x) : v' x = w * r x := by
    by_cases hx : x ∈ F '' (A : Set _)
    · obtain ⟨y,hy,rfl⟩ := hx
      rw [hv.1 y hy,er y hy]
      ring
    rw [hv.2 x hx,image_eq_zero_of_notMem_tsupport (fun a => hx (hr a)),mul_zero]
  have d (x) : u' x = t x := by
    by_cases hx : x ∈ F '' (A : Set _)
    · obtain ⟨y,hy,rfl⟩ := hx
      rw [hu.1 y hy,et y hy]
    rw [hu.2 x hx,image_eq_zero_of_notMem_tsupport (fun a => hx (ht a))]
  have eq : extendKernelTest h (productTest v' u') = w • (productTest r t : KernelTest B) := by
    apply TestFunction.ext
    intro p
    change v' p.1 * u' p.2 = w * (r p.1 * t p.2)
    rw [e,d,mul_assoc]
  erw [shrink_eval,eq,map_smul]
  rfl

def LeftData (L : Kernel B) (W : Opens (E n)) (p : Sym n) : Prop :=
  ∃ (h : W ≤ B) (d : Sym n), HasLeftSymbol 1 (shrink h L) d ∧
    ClassicalSymbol W 1 d ∧ PrincipalHomogeneous W 1 d p

lemma local_data {L : Kernel B} (hc : IsClassicalPsi 1 L) {x} (hx : x ∈ B) :
    ∃ (W : Opens (E n)) (p : Sym n), x ∈ W ∧ LeftData L W p := by
  obtain ⟨W,hw,d,⟨N,⟨h,e⟩,hn⟩,χ,b,hb⟩ := hc.2 x hx
  have eq : shrink h L = N := by
    ext φ
    rw [shrink_eval,e]
  exact ⟨W,b 0,hw,h,d,eq.symm ▸ hn,⟨χ,b,hb⟩,χ,b,hb,fun _ _ _ _ => rfl⟩

lemma LeftData.principal {L : Kernel B} {p : Sym n} (hl : LeftData L W p)
    {x} (hx : x ∈ W) (η : E n) : Change.PrincipalAt L 1 x η (p (x,η)) := by
  obtain ⟨h,d,hd,_,hp⟩ := hl
  exact ⟨W,d,p,hx,⟨_,⟨h,fun φ => (shrink_eval h L φ).symm⟩,hd⟩,hp,rfl⟩
end Scalar

open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
section Entries
variable {C : Presentation D T} {i k : C.atlas.Index} {A W : Opens (E M.dim)}
    (U : LinearAction z D) (V : LinearAction z T)
    {s : Set K.G} [CompactSpace s] [MeasurableSpace K.G] [BorelSpace K.G]
open Coordinate
set_option maxHeartbeats 1200000

def term (C : Presentation D T) (U : LinearAction z D) (V : LinearAction z T)
    (i k : C.atlas.Index) (a b c d) (p : Sym M.dim) (x ξ : E M.dim) (g : K.G) :=
  dstEntry C C V i k a c g x * srcEntry C C U i k b d g x *
    p (shift C z C i k g x,dualInv (fderiv ℝ (shift C z C i k g) x) ξ)

/- Apply the compact parameter theorem to one pair of old frame indices.
The two test families can be chosen later, simultaneously for all entries. -/
lemma entry (win : ∀ r ∈ s, Window C C z r i k A)
    (hp : ∀ r ∈ s, Patch A (shift C z C i k r))
    (hm : ∀ r ∈ s, MapsTo (shift C z C i k r) A W)
    {L : Kernel (patch C.atlas k)} {p : Sym M.dim}
    (hc : IsClassicalPsi 1 L) (hl : LeftData L W p)
    (a b c d) {x} (hx : x ∈ A) (ξ : E M.dim) (μ : Measure s) [IsProbabilityMeasure μ] (w : ℂ) :
    ∃ (N : Kernel A) (q : ℂ), Germ N 1 x ξ q ∧
      (ξ ≠ 0 → Mean μ (fun g => w * term C U V i k a b c d p x ξ g) q) ∧
      ∀ (v u : TestSpace A) (r t : s → TestSpace (patch C.atlas k)),
        (∀ g, tsupport (r g) ⊆ shift C z C i k g '' (A : Set _)) →
        (∀ g, tsupport (t g) ⊆ shift C z C i k g '' (A : Set _)) →
        (∀ g y, y ∈ A → r g (shift C z C i k g y) =
          dstEntry C C V i k a c g y / jacC (shift C z C i k g) y * v y) →
        (∀ g y, y ∈ A → t g (shift C z C i k g y) =
          srcEntry C C U i k b d g y * u y) →
        Mean μ (fun g => w * L (productTest (r g) (t g))) (N (productTest v u)) := by
  obtain ⟨h,e,he,hs,hpr⟩ := hl
  let F := shift C z C i k
  let B := srcEntry C C U i k b d
  let H := fun g y => w * dstEntry C C V i k a c g y
  have hF (g) (hg : g ∈ s) (y) (hy : y ∈ A) : JointAt F g y :=
    shift_smooth C z C i k (win g hg).closed ((win g hg).valid y hy)
  have hB (g) (hg : g ∈ s) (y) (hy : y ∈ A) : JointAt B g y :=
    src_smooth C C U i k (win g hg).closed ((win g hg).valid y hy) b d
  have hH (g) (hg : g ∈ s) (y) (hy : y ∈ A) : JointAt H g y := by
    let _ := smoothMul ℂ
    exact contMDiffAt_const.mul (dst_smooth C C V i k (win g hg).closed ((win g hg).valid y hy) a c)
  obtain ⟨N,hN,hpair,htop⟩ := averageChange (shrink h L) e p (classicalSub h hc) he hs hpr μ
    (fun r => F r) (fun r => H r) (fun r => B r)
    (fun r => hp r r.property) (fun r => hm r r.property) (fun r => (win r r.property).inj)
    (fun r y hy => (hH r r.property y hy).slice.contDiffWithinAt)
    (fun r y hy => (hB r r.property y hy).slice.contDiffWithinAt)
    (joint_sub hF) (joint_sub hH) (joint_sub hB)
  let f := fun r : s => w * term C U V i k a b c d p x ξ r
  have top (hξ : ξ ≠ 0) : Integrable f μ ∧
      ∀ q, Change.PrincipalAt N 1 x ξ q ↔ q = ∫ g, f g ∂μ := by
    simpa only [H,B,F,f,term,mul_assoc] using htop x hx ξ hξ
  refine ⟨N,∫ g, f g ∂μ,germ_of_classical hN hx (fun hn q => ((top hn).2 q).mp),
    fun hn => ⟨(top hn).1,rfl⟩,?_⟩
  intro v u r t hr ht er et
  obtain ⟨v',u',hmv,hi,eq⟩ := hpair v u
  have ev : (fun g => shrink h L (productTest (v' g) (u' g))) =
      fun g => w * L (productTest (r g) (t g)) :=
    funext fun g => paired L h w (F g) (dstEntry C C V i k a c g) (B g) v u _ _
      (hmv g).1 (hmv g).2 _ _ (hr g) (ht g) (er g) (et g)
  exact ev ▸ (show Mean μ (fun g => shrink h L (productTest (v' g) (u' g))) _ from ⟨hi,eq⟩)
end Entries

section Identification
variable (C : Presentation D T) (U : LinearAction z D) (V : LinearAction z T)
    (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)

def orbit (σ : Symbol D T) (x : M) (ξ : Cotangent M x) (g : K.G) :=
  T.coord (C.center i) x ((V.map g⁻¹ x).symm
    (σ _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x
      ((D.coord (C.center i) x).symm (Pi.single b 1))))) a

lemma inv_frame (x : M) (g : K.G) (t : T.fiber (z.act g⁻¹ x)) :
    T.coord (C.center i) x ((V.map g⁻¹ x).symm t) =
      T.coord (C.center i) _ (V.map g _ t) := by
  have eq (y : M) (s : T.fiber y) (h : y = x) (he : HEq s ((V.map g⁻¹ x).symm t)) :
      T.coord (C.center i) x ((V.map g⁻¹ x).symm t) = T.coord (C.center i) y s := by
    subst y
    rw [eq_of_heq he]
  apply eq
  · rw [← z.mul,mul_inv_cancel,z.one]
  · obtain ⟨v,rfl⟩ := (V.map g⁻¹ x).surjective t
    rw [LinearEquiv.symm_apply_apply]
    exact (V.mul g g⁻¹ x v).symm.trans (by rw [mul_inv_cancel]; exact V.one x v)

set_option maxHeartbeats 1200000 in
lemma orbit_eq (hM : Closed M) {k : C.atlas.Index} {x : M} (hx : C.base x ∈ (C.atlas.chart i).source)
    {ξ : Cotangent M x} (hξ : ξ ≠ 0) {σ : Symbol D T}
    {L : BundleKernel C.src C.dst} {P : BundleCalculus.Field C.atlas T.rank D.rank}
    (ht : Psi.Leading 1 L P) (hr : Represents C P σ)
    {W : Fin T.rank → Fin D.rank → Opens (E M.dim)} {p : Fin T.rank → Fin D.rank → Sym M.dim}
    (hl : ∀ c d, LeftData (L.val k k c d) (W c d) (p c d))
    (g : K.G) (hv : Valid C z C i k g (chartMap C i x))
    (hw : ∀ c d, shift C z C i k g (chartMap C i x) ∈ W c d) :
    orbit C U V i a b σ x ξ g =
      ∑ c, ∑ d, term C U V i k a b c d (p c d) (chartMap C i x) (covector C i x ξ) g := by
  let y := z.act g⁻¹ x
  let η := pushCov (z := z) g⁻¹ x ξ
  have hy : C.base y ∈ (C.atlas.chart k).source := by
    have h := hv.2
    unfold movedPoint chartMap at h
    rwa [back_chart C i hx] at h
  have hn := push_nonzero z g⁻¹ x hξ
  have hh (c d) : p c d (chartMap C k y,covector C k y η) =
      P k (chartMap C k y,covector C k y η) c d := by
    have hm := hw c d
    rw [shift_chart C z i k g hx] at hm
    exact (ht.2 k _ ((C.atlas.chart k).map_source hy) _ (covector_ne C k hn) c d _).mp
      ((hl c d).principal hm _)
  let u := U.map g⁻¹ x ((D.coord (C.center i) x).symm (Pi.single b 1))
  let t := σ y η u
  let J := (T.coord (C.center i) _).toLinearMap.comp (V.map g y).toLinearMap
  have ex : t = ∑ c, T.coord (C.center k) y t c •
        (T.coord (C.center k) y).symm (Pi.single c 1) := by
    apply (T.coord (C.center k) y).injective
    ext l
    simp [map_sum,Finset.sum_apply,Pi.single_apply]
  unfold orbit
  rw [inv_frame C V i]
  change J t a = _
  conv => lhs; rw [ex,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,show T.coord (C.center k) y t =
    Matrix.toLin' (P k (chartMap C k y,covector C k y η)) (D.coord (C.center k) y u) from hr k y hy η hn u,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  unfold term
  rw [shift_dual C z i k hM g hx hy,shift_chart C z i k g hx,hh c d]
  unfold dstEntry srcEntry movedPoint chartMap
  rw [back_chart C i hx]
  change _ * _ * _ = J _ a * D.coord (C.center k) y u d * _
  ring
end Identification

section Assembly
variable (C : Presentation D T) (U : LinearAction z D) (V : LinearAction z T)
    (S : K.G → Action D D) (Y : K.G → Action T T)
    {Q : Action D T} {σ : Symbol D T} {L : BundleKernel C.src C.dst}
    {P : BundleCalculus.Field C.atlas T.rank D.rank}
    [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]
    (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)

set_option maxHeartbeats 2000000 in
lemma local_average (hM : Closed M) (hs : ∀ g f, Translates U g f (S g f))
    (hy : ∀ g t, Translates V g t (Y g t))
    (ha : Acts C L Q) (hl : ClassicalKernel 1 L) (ht : Psi.Leading 1 L P) (hr : Represents C P σ)
    {x : M} (hx : C.base x ∈ (C.atlas.chart i).source) (ξ : Cotangent M x) :
    LocalMean μ (chartMap C i x) (covector C i x ξ) (orbit C U V i a b σ x ξ)
      (fun v u g => readTest C i a v (Y g (Q (S g⁻¹ (injectTest C i b u))))) := by
  let t := chartMap C i x
  let ζ := covector C i x ξ
  have ht' : t ∈ patch C.atlas i := (C.atlas.chart i).map_source hx
  apply compactPieces ht'
  intro g
  obtain ⟨k,hk⟩ := C.atlas.cover (C.base (movedPoint C z i g t))
  let F := shift C z C i k
  have hfk : F g t ∈ patch C.atlas k := (C.atlas.chart k).map_source hk
  choose W p hw hd using fun c d => local_data (hl.2 k c d) hfk
  let B : Opens (E M.dim) :=
    ⟨⋂ c, ⋂ d, (W c d : Set (E M.dim)),by
      apply isOpen_iInter_of_finite
      intro c
      apply isOpen_iInter_of_finite
      exact fun d => (W c d).isOpen⟩
  have hb : F g t ∈ B := mem_iInter₂.mpr hw
  obtain ⟨s,A,hsc,hg,htA,hwin⟩ := windows C z i k hM (g := g) (x := t) ⟨ht',hk⟩ hb
  refine ⟨s,hsc,hg,?_⟩
  intro ν prob w
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hsc.isCompact
  have win (r : K.G) (h : r ∈ s) := (hwin r h).1
  have hp (r : K.G) (h : r ∈ s) := (hwin r h).2.1
  have maps (c d) (r : K.G) (h : r ∈ s) : MapsTo (F r) A (W c d) :=
    fun y hy => mem_iInter₂.mp ((hwin r h).2.2 hy) c d
  choose N q hn hq he using fun c d => entry U V win hp (maps c d)
    (hl.2 k c d) (hd c d) a b c d htA ζ ν w
  have sub : A ≤ patch C.atlas i := fun y hy => ((win g (interior_subset hg)).valid y hy).1
  refine ⟨A,sub,∑ c, ∑ d, N c d,∑ c, ∑ d, q c d,htA,
    Germ.sum htA (fun c => Germ.sum htA (hn c) Finset.univ) Finset.univ,?_,?_⟩
  · intro hζ
    have hξ : ξ ≠ 0 := by
      intro h0
      apply hζ
      rw [h0]
      rfl
    have eq (r : s) := orbit_eq C U V i a b hM hx hξ ht hr hd r
      ((win r r.property).valid t htA) (fun c d => maps c d r r.property htA)
    simp_rw [eq,Finset.mul_sum]
    exact Mean.sum fun c => Mean.sum fun d => hq c d hζ
  intro v u
  choose r hr' er ev using fun j : s => output_change V (win j j.property) (Y j) (hy j)
    a (extendTest sub v) v.tsupport_subset
  choose l hl' el eu using fun j : s => input_change U (win j j.property) (S j.val⁻¹) (hs _)
    b (extendTest sub u) u.tsupport_subset
  have eq (j : s) : readTest C i a (extendTest sub v)
      (Y j (Q (S j.val⁻¹ (injectTest C i b (extendTest sub u))))) =
      ∑ c, ∑ d, L.val k k c d (productTest (r j c) (l j d)) := by
    rw [ev,← eu,map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => read_entry ha c d _ _
  simp_rw [eq,Finset.mul_sum]
  erw [sum_apply]
  simp_rw [show ∀ c, (∑ d, N c d) (productTest v u) = ∑ d, N c d (productTest v u)
    from fun c => sum_apply _ _ _]
  exact Mean.sum fun c => Mean.sum fun d => he c d v u (fun j => r j c) (fun j => l j d)
    (fun j => hr' j c) (fun j => hl' j d) (fun j => er j c) (fun j => el j d)

omit [BorelSpace K.G] [IsProbabilityMeasure μ] in
lemma frame_integral {x : M} (y : M) (f : K.G → T.fiber x) (v : T.fiber x)
    (hv : T.coord x x v = ∫ g, T.coord x x (f g) ∂μ)
    (r : Fin T.rank → ℂ) (h : ∀ j, Mean μ (fun g => T.coord y x (f g) j) (r j)) :
    T.coord y x v = r := by
  let F := fun g => T.coord y x (f g)
  have hi : Integrable F μ := integrable_pi_iff.mpr fun j => (h j).1
  let A := ((T.coord x x).toLinearMap.comp (T.coord y x).symm.toLinearMap).toContinuousLinearMap
  have e (u : T.fiber x) : T.coord x x u = A (T.coord y x u) := by simp [A]
  have eq : v = (T.coord y x).symm (∫ g, F g ∂μ) := by
    apply (T.coord x x).injective
    rw [hv]
    simp_rw [show ∀ g, T.coord x x (f g) = A (F g) from fun g => e _]
    exact A.integral_comp_comm hi
  rw [eq,LinearEquiv.apply_symm_apply]
  funext j
  exact (eval_integral (f := F) (integrable_pi_iff.mp hi) j).trans (h j).2.symm


omit [BorelSpace K.G] [IsProbabilityMeasure μ] in
lemma represents_mean {B : BundleCalculus.Field C.atlas T.rank D.rank}
    {τ : Symbol D T}
    (hτ : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ w, T.coord x x (τ x ξ w) =
      ∫ g, T.coord x x ((V.map g⁻¹ x).symm
        (σ _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x w))) ∂μ)
    (hm : ∀ i x, C.base x ∈ (C.atlas.chart i).source →
      ∀ ξ : Cotangent M x, ξ ≠ 0 → ∀ a b, Mean μ (orbit C U V i a b σ x ξ)
        (B i (chartMap C i x,covector C i x ξ) a b)) : Represents C B τ := by
  intro j x hx ξ hξ v
  let H := B j (chartMap C j x,covector C j x ξ)
  let e := D.coord (C.center j) x
  let A := (T.coord (C.center j) x).toLinearMap.comp (τ x ξ)
  have col (l : Fin D.rank) : A (e.symm (Pi.single l 1)) =
      Matrix.toLin' H (Pi.single l 1) := by
    rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
    exact frame_integral μ (C.center j)
      (fun g => (V.map g⁻¹ x).symm
        (σ _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x (e.symm (Pi.single l 1)))))
      _ (hτ x ξ hξ _) _ (fun a => hm j x hx ξ hξ a l)
  have ex : v = ∑ l, e v l • e.symm (Pi.single l 1) := by
    apply e.injective
    ext d
    simp [map_sum,Finset.sum_apply,Pi.single_apply]
  change A v = Matrix.toLin' H (e v)
  rw [ex,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,map_smul,map_smul,col,LinearEquiv.apply_symm_apply]
end Assembly

/- Normalized Haar averaging preserves the order-one classical calculus and
has the prescribed principal symbol on the punctured cotangent bundle. -/
set_option maxHeartbeats 1500000 in
theorem principalMean : Spec.principalMean := by
  intro K M hM z D T U V S Y hs hy Q σ hQ mK bK μ prob inv R hR hj τ hτ
  obtain ⟨C,L,P,ha,hl,ht,hr⟩ := hQ
  obtain ⟨N,hn,ho⟩ := kernelOffDiagonal hM U V S Y hs hy Q σ ⟨C,L,P,ha,hl,ht,hr⟩ μ R hR hj C
  have hg (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank) (x : M)
      (hx : C.base x ∈ (C.atlas.chart i).source) (ξ : Cotangent M x) :
      ∃ c, Germ (N.val i i a b) 1 (chartMap C i x) (covector C i x ξ) c ∧
        (covector C i x ξ ≠ 0 → Mean μ (orbit C U V i a b σ x ξ) c) := by
    apply (local_average C U V S Y μ i a b hM hs hy ha hl ht hr hx ξ).result
    intro v u
    exact (read_entry hn a b v u).symm.trans
      (read_mean C μ (H := conjugated S Y Q) hR hj (injectTest C i b u) i a v)
  have hc : ClassicalKernel 1 N := by
    refine ⟨ho,fun i a b => classical_of_germs (diagonalSmooth ho i a b) ?_⟩
    intro y hy'
    obtain ⟨c,hc,_⟩ := hg i a b (backPoint C i y) (back_mem C i hy') 0
    unfold chartMap at hc
    rw [chart_back C i hy'] at hc
    exact ⟨c,hc⟩
  obtain ⟨B,hB⟩ := BundleCalculus.principal hc
  refine ⟨C,N,B,hn,hc,hB,represents_mean C U V μ hτ ?_⟩
  intro i x hx ξ hξ a b
  obtain ⟨c,hc',hm⟩ := hg i a b x hx ξ
  have hz := covector_ne C i hξ
  have eq := (hB.2 i _ ((C.atlas.chart i).map_source hx) _ hz a b c).mp (Germ.atPoint hc' hz)
  exact eq ▸ hm hz

end IndexGeometry.GEO12.LiftMeanDiagonal
