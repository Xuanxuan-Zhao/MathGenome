import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CornerMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02

noncomputable section
namespace IndexGeometry.GEO12.ProductCorners
open LiftBundleGeometry LiftAveraging LiftAveraging.Parameter Sobolev.Scale Set MeasureTheory
open scoped _root_.Manifold ContDiff Topology
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
variable {K : CompactGroup} {M : Manifold} {D : SmoothBundle M ℂ}
  {r : BaseAction K M} (L : LinearAction r D) (h : D.Metric)
set_option maxHeartbeats 1000000

namespace CornerMetric

def pull (x : M) (v w : D.fiber x) (g : K.G) :=
  h.h (r.act g⁻¹ x) (L.map g⁻¹ x v) (L.map g⁻¹ x w)

lemma expandFirst (a x : M) (v w : D.fiber x) :
    h.h x v w = ∑ i, D.coord a x v i * h.h x (basisField D a i x) w := by
  let f : (Fin D.rank → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun u => h.h x ((D.coord a x).symm u) w
      map_add' := by intros; rw [map_add, h.add]
      map_smul' := by intros; rw [map_smul, h.linear]; rfl }
  calc
    _ = f (D.coord a x v) := by simp [f]
    _ = _ := by
      conv_lhs => rw [pi_eq_sum_univ' (D.coord a x v)]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl

lemma movedCoord {U : Set M} (ho : IsOpen U) {s : ∀ x, D.fiber x}
    (hs : D.SectionOn U s) (g : K.G) (x : M) (hx : x ∈ U) (b : M)
    (hb : r.act g⁻¹ x ∈ D.patch b) (i : Fin D.rank) :
    ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × M => D.coord b _ (L.map p.1⁻¹ p.2 (s p.2)) i) (g,x) := by
  let _ := smoothMul ℂ
  have eq (p : K.G × M) : D.coord b _ (L.map p.1⁻¹ p.2 (s p.2)) i =
      ∑ j, D.coord x p.2 (s p.2) j *
        LiftMeanOrbit.entry L x b i (Pi.single j 1) p.1⁻¹ p.2 := by
    have he : D.coord b _ (L.map p.1⁻¹ p.2 (s p.2)) i =
        LiftMeanOrbit.entry L x b i (D.coord x p.2 (s p.2)) p.1⁻¹ p.2 := by
      simp [LiftMeanOrbit.entry]
    rw [he]
    conv_lhs => arg 5; rw [pi_eq_sum_univ' (D.coord x p.2 (s p.2))]
    simp only [LiftMeanOrbit.entry,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [eq]
  apply ContMDiffAt.sum
  intro j _
  exact (((hs x j).contMDiffAt ((ho.inter (D.opened x)).mem_nhds ⟨hx,D.covers x⟩)).comp
    (g,x) contMDiffAt_snd).mul ((LiftMeanOrbit.entry_smooth L x b i _ (D.covers x) hb).comp
      (g,x) ((K.inv.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))

lemma expandBoth (a x : M) (v w : D.fiber x) :
    h.h x v w = ∑ i, D.coord a x v i * star
      (∑ j, D.coord a x w j * h.h x (basisField D a j x) (basisField D a i x)) := by
  rw [expandFirst h a x v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.hermitian x w (basisField D a i x), expandFirst h a x w]

lemma joint {U : Set M} (ho : IsOpen U) {s t : ∀ x, D.fiber x}
    (hs : D.SectionOn U s) (ht : D.SectionOn U t) (g : K.G) (x : M) (hx : x ∈ U) :
    ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × M => pull L h p.2 (s p.2) (t p.2) p.1) (g,x) := by
  let _ := smoothMul ℂ
  let b := r.act g⁻¹ x
  have hb : r.act g⁻¹ x ∈ D.patch b := D.covers b
  have ha : ContMDiffAt (K.G.model.prod M.model) M.model ∞
      (fun p : K.G × M => r.act p.1⁻¹ p.2) (g,x) :=
    r.smooth.contMDiffAt.comp _ ((K.inv.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hf (i) : D.SectionOn (D.patch b) (basisField D b i) := by
    intro a j
    exact (ContMDiffOn.mono (D.transition a b _ j) fun _ hy => ⟨hy.2,hy.1⟩)
  unfold pull
  simp_rw [expandBoth h b (r.act _ _) (L.map _ _ _) (L.map _ _ _)]
  apply ContMDiffAt.sum
  intro i _
  apply (movedCoord L ho hs g x hx b hb i).mul
  apply Complex.conjCLE.toContinuousLinearMap.contMDiff.contMDiffAt.comp (g,x)
  apply ContMDiffAt.sum
  intro j _
  exact (movedCoord L ho ht g x hx b hb j).mul
    (((h.smooth _ (D.opened b) _ _ (hf j) (hf i)).contMDiffAt
      ((D.opened b).mem_nhds hb)).comp (f := fun p : K.G × M => r.act p.1⁻¹ p.2) (g,x) ha)

variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

lemma integrable (x : M) (v w : D.fiber x) : Integrable (pull L h x v w) μ := by
  let s (u : D.fiber x) (y : M) := (D.coord x y).symm (D.coord x x u)
  have hs (u) : D.SectionOn (D.patch x) (s u) :=
    fun a i => ContMDiffOn.mono (D.transition a x (D.coord x x u) i) fun _ hy => ⟨hy.2,hy.1⟩
  have hc : Continuous (fun g => pull L h x (s v x) (s w x) g) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    exact (joint L h (D.opened x) (hs v) (hs w) g x (D.covers x)).continuousAt.comp
      (f := fun k => (k,x)) ((continuous_id.prodMk (continuous_const (y := x))).continuousAt)
  simp only [s,LinearEquiv.symm_apply_apply] at hc
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma smooth (hm : Closed M) {U : Set M} (ho : IsOpen U) {s t : ∀ x, D.fiber x}
    (hs : D.SectionOn U s) (ht : D.SectionOn U t) :
    ScalarOn M U (fun x => ∫ g, pull L h x (s x) (t x) g ∂μ) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro x _
  let e := bundleChart D hm x
  refine ⟨e.source,e.open_source,(bundleSource D hm _ _).mpr
    ⟨mem_extChartAt_source _,D.covers _⟩,?_⟩
  let W := e.target ∩ e.symm ⁻¹' U
  have hw : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target ho
  let f := fun (g : K.G) y => pull L h (e.symm y) (s _) (t _) g
  have hf : SmoothFamily W f := by
    apply LiftMeanKernel.JointAt.toFamily hw
    intro g y hy
    exact (joint L h ho hs ht g (e.symm y) hy.2).comp (f := fun p : K.G × Eucl M => (p.1,e.symm p.2)) (g,y)
      (contMDiffAt_fst.prodMk (((invSmooth D hm x).contMDiffAt
        (e.open_target.mem_nhds hy.1)).comp (g,y) contMDiffAt_snd))
  have he : MapsTo e (U ∩ e.source) W := by
    intro y hy
    refine ⟨e.map_source hy.2,?_⟩
    change e.symm (e y) ∈ U
    rw [e.left_inv hy.2]
    exact hy.1
  apply ((mean_smooth μ hf).contMDiffOn.comp
    ((chartSmooth D hm x).mono inter_subset_right) he).congr
  intro y hy
  change _ = ∫ g, f g (e y) ∂μ
  unfold f
  rw [e.left_inv hy.2]

def average (hm : Closed M) : D.Metric where
  h x v w := ∫ g, pull L h x v w g ∂μ
  add x u v w := by
    rw [← integral_add (integrable L h μ x u w) (integrable L h μ x v w)]
    simp only [pull,map_add,h.add]
  linear x a v w := by
    simp only [pull,map_smul,h.linear,integral_const_mul]
  hermitian x v w := by
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => h.hermitian _ _ _
  positive x v hv := by
    have hi := integrable L h μ x v v
    have hp (g : K.G) : 0 < RCLike.re (pull L h x v v g) :=
      h.positive _ _ ((map_ne_zero_iff (L.map g⁻¹ x) (L.map g⁻¹ x).injective).mpr hv)
    rw [← integral_re hi, integral_pos_iff_support_of_nonneg (fun g => (hp g).le) hi.re]
    have he : Function.support (fun g => RCLike.re (pull L h x v v g)) = univ :=
      eq_univ_of_forall fun g => (hp g).ne'
    rw [he, measure_univ]
    exact zero_lt_one
  smooth _ ho _ _ hs ht := smooth L h μ hm ho hs ht

lemma pair_eq {x y : M} (he : x = y) {u v : D.fiber x} {s t : D.fiber y}
    (hu : HEq u s) (hv : HEq v t) : h.h x u v = h.h y s t := by
  subst y
  rw [eq_of_heq hu,eq_of_heq hv]

lemma invariant [Measure.IsMulLeftInvariant μ] (hm : Closed M) :
    MetricInvariant L (average L h μ hm) := by
  intro k x v w
  change (∫ g, pull L h (r.act k x) (L.map k x v) (L.map k x w) g ∂μ) =
    ∫ g, pull L h x v w g ∂μ
  rw [← integral_mul_left_eq_self (μ := μ) (pull L h x v w) k⁻¹]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  have he : (k⁻¹ * g)⁻¹ = g⁻¹ * k := by rw [mul_inv_rev, inv_inv]
  exact (pair_eq h (r.mul g⁻¹ k x).symm (L.mul g⁻¹ k x v).symm
    (L.mul g⁻¹ k x w).symm).trans (congrArg
      (fun a => h.h (r.act a x) (L.map a x v) (L.map a x w)) he.symm)

end CornerMetric

theorem invariantMetric {K : CompactGroup} {M : Manifold} {D : SmoothBundle M ℂ}
    {r : BaseAction K M} (hm : Closed M) (L : LinearAction r D) :
    ∃ h : D.Metric, MetricInvariant L h := by
  let _ := borel K.G
  let _ : BorelSpace K.G := ⟨rfl⟩
  obtain ⟨U⟩ := partition_exists hm D
  exact ⟨_, CornerMetric.invariant L (D01_01.partitionMetric U) (probability K) hm⟩

example : Spec.invariantMetric := @invariantMetric

end IndexGeometry.GEO12.ProductCorners
