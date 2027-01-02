import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureAdjoints
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.SignatureTrace
open scoped _root_.Manifold ContDiff ComplexConjugate ENNReal
open Geometry Forms Operators DeRhamBundle Support.HodgeSquare Support.HodgeAdjoint
open Filter Topology MeasureTheory Set
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace ScalarAdjoint
variable {M : Manifold} {p q : ℕ} {U : Set M}
open private globalAdj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05

lemma scalarOn {s : M → ℂ} (hs : (scalarLine M).SectionOn U s) : ScalarOn M U s := by
  intro x hx
  exact (hs x (0 : Fin 1) x ⟨hx,mem_univ _⟩).mono (fun _ h => ⟨h,mem_univ _⟩)

lemma lineOn {s : M → ℂ} (hs : ScalarOn M U s) : (scalarLine M).SectionOn U s :=
  fun _ _ => hs.mono inter_subset_left

lemma prodSmooth {f a : M → ℂ} (hf : ScalarOn M U f) (ha : ScalarOn M U a) :
    ScalarOn M U (f * a) :=
  ContMDiffOn.clm_apply ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hf) ha

def pairC (u v : ℂ) := u * conj v

def lineMetric (M : Manifold) : (scalarLine M).Metric where
  h _ u v := pairC u v
  add _ u v w := add_mul _ _ _
  linear _ a v w := mul_assoc _ _ _
  hermitian _ v w := by
    change pairC w v = conj (pairC v w)
    unfold pairC
    simp [mul_comm]
  positive _ v hv := by
    change 0 < (pairC v v).re
    unfold pairC
    rw [Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hv
  smooth _ _ _ _ hs ht := prodSmooth (scalarOn hs)
    (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (scalarOn ht))

def lineD (M : Manifold) : (scalarLine M).Connection where
  D s x := (mvfderiv M.model (show M → ℂ from s) x).toLinearMap
  smooth _ ho _ _ hs hX := lineOn (DeRhamSquare.dir_smooth ho (scalarOn hs) hX)
  locality _ ho _ _ hs ht he := (DeRhamSquare.scalarCalc M ℂ).localEq _ ho _ _
    (scalarOn hs) (scalarOn ht) he
  add _ ho _ _ hs ht x hx := by
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun (mvfderiv_add
      (((scalarOn hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      (((scalarOn ht).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))) v
  leibniz _ ho f s hf hs x hx v := by
    have H := ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
      (((scalarOn hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (DFunLike.congr_fun H.mfderiv v).trans (add_comm _ _)

lemma compatible (M : Manifold) : Integration.Compatible (lineD M) (lineMetric M) := by
  intro s t L x v
  let f : M → ℂ := s.val
  let a : M → ℂ := t.val
  let C := Complex.conjCLE.toContinuousLinearMap
  have hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x :=
    (scalarOn s.property).contMDiffAt (by simp)
  have ha : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ a x :=
    (scalarOn t.property).contMDiffAt (by simp)
  have hc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ C (a x) := C.contMDiff _
  have hb := hc.comp x ha
  have he := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    (hb.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  change mvfderiv M.model (L ∘ (f * (C ∘ a))) x v = _
  have hp : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (f * (C ∘ a)) x :=
    ContMDiffAt.clm_apply (((ContinuousLinearMap.mul ℝ ℂ).contMDiff _).comp x hf) hb
  rw [← DeRhamSquare.dir_post L hp]
  unfold mvfderiv
  rw [he]
  change L (f x * mvfderiv M.model (C ∘ a) x v + mvfderiv M.model f x v * C (a x)) = _
  have e : mvfderiv M.model (C ∘ a) x v = C (mvfderiv M.model a x v) := by
    unfold mvfderiv
    rw [mfderiv_comp x (hc.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl
  rw [e,map_add,add_comm]
  rfl

lemma toLine {u : ScalarForm M ℂ p} (hu : SmoothScalar u) :
    SmoothForm (E := scalarLine M) u := fun V ho X hX => lineOn (hu V ho X hX)

lemma fromLine {u : BundleForm (scalarLine M) p} (hu : SmoothForm u) :
    SmoothScalar (M := M) (K := ℂ) (q := p) u :=
  fun V ho X hX => scalarOn (hu V ho X hX)

lemma cov {u : ScalarForm M ℂ p} {v : ScalarForm M ℂ (p+1)} (h : DeRham u v) :
    CovariantExterior (lineD M) u v := ⟨toLine h.1,toLine h.2.1,h.2.2⟩


variable (g : RiemannianMetric M) (b : ∀ x : M, Frame M x)
  (hb : ∀ x, orthonormal g x (b x))

def sumPair (x : M) (c : Frame M x) (u v : FormAt x ℂ p) :=
  ∑ t : Fin p → Fin M.dim, u (c ∘ t) * conj (v (c ∘ t))

include hb in
lemma smoothSum {u v : ScalarForm M ℂ p} (ho : IsOpen U)
    (hu : (bundle M p).SectionOn U u) (hv : (bundle M p).SectionOn U v) :
    ScalarOn M U (fun x => sumPair x (b x) (u x) (v x)) := by
  intro x hx
  obtain ⟨V,hV,hxV,c,hs,hc⟩ := localFrameON g x
  have hn := (ho.inter hV).mem_nhds (show x ∈ U ∩ V from ⟨hx,hxV⟩)
  apply ContMDiffAt.contMDiffWithinAt
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => sumPair y (c y) (u y) (v y)) x := by
    unfold sumPair
    apply ContMDiffAt.sum
    intro t _
    let X : Fin p → TangentField M := fun j y => c y (t j)
    have hX : ∀ i, VectorFieldOn M (U ∩ V) (X i) :=
      fun i => (hs (t i)).mono inter_subset_right
    exact ((lineMetric M).smooth _ (ho.inter hV) _ _
      (lineOn ((sectionOn_iff ho u).mp hu _ (ho.inter hV) inter_subset_left X hX))
      (lineOn ((sectionOn_iff ho v).mp hv _ (ho.inter hV) inter_subset_left X hX))).contMDiffAt hn
  apply H.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact frameInvariant (q := p) (lineMetric M) u v (hb y) (hc y hy.2)

lemma sumPos (x : M) (c : Frame M x) (u : FormAt x ℂ p) (hu : u ≠ 0) :
    0 < (sumPair x c u u).re := by
  unfold sumPair
  rw [Complex.re_sum]
  simp only [Complex.mul_conj,Complex.ofReal_re]
  apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
  by_contra! h
  apply hu
  apply c.ext_alternating
  intro t _
  exact Classical.byContradiction fun hn => (h t (Finset.mem_univ t)).not_gt (Complex.normSq_pos.mpr hn)

def metric (hb : ∀ x, orthonormal g x (b x)) (p : ℕ) : (bundle M p).Metric where
  h x u v := (p.factorial : ℂ)⁻¹ * sumPair x (b x) u v
  add x u v w := by
    change _ * sumPair x (b x) ((u : FormAt x ℂ p) + v) w = _
    simp [sumPair,add_mul,Finset.sum_add_distrib,mul_add]
  linear x a v w := by
    change _ * sumPair x (b x) (a • (v : FormAt x ℂ p)) w = _
    simp only [sumPair,AlternatingMap.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
  hermitian x v w := by
    simp only [sumPair,← starRingEnd_apply,map_mul,map_inv₀,map_natCast,map_sum,
      starRingEnd_self_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  positive x v hv := by
    change 0 < ((p.factorial : ℂ)⁻¹ * sumPair x (b x) v v).re
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]
    exact mul_pos (by positivity) (sumPos _ _ _ hv)
  smooth _ ho _ _ hu hv := prodSmooth (f := fun _ => (p.factorial : ℂ)⁻¹) contMDiffOn_const (smoothSum g b hb ho hu hv)

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩
open Sobolev.Scale

lemma partition (hc : Closed M) : Nonempty (ChartPartition M) := by
  classical
  letI : CompactSpace M := hc.1
  let U (x : M) := (openChart hc x).source
  have ho (x) : IsOpen (U x) := (openChart hc x).open_source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  let I := Iio s.card
  let a (i : I) := (s.equivFin.symm ⟨i.val,i.property⟩).val
  let V (i : I) := U (a i)
  have cover : (⋃ i, V i) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    let j := s.equivFin ⟨z,hz⟩
    refine mem_iUnion.mpr ⟨⟨j.val,j.isLt⟩,?_⟩
    change y ∈ U (s.equivFin.symm j).val
    simpa [j] using (show y ∈ U z from hy)
  refine ⟨⟨I,a,disjointed V,?_,fun i => disjointed_subset V i,disjoint_disjointed V,
    iUnion_disjointed.trans cover⟩⟩
  intro i
  rw [disjointed_eq_inter_compl]
  exact (ho _).measurableSet.inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (ho _).measurableSet.compl)

variable {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)

lemma finiteVol (hc : Closed M) : IsFiniteMeasure ν.μ := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨by rw [Set.univ_eq_empty_iff.mpr h,measure_empty]; exact ENNReal.zero_lt_top⟩
  | inr h =>
    let s : (scalarLine M).sections := ⟨fun _ => (1 : ℂ),lineOn contMDiffOn_const⟩
    obtain ⟨P⟩ := partition_exists hc (scalarLine M)
    have H := (C01_04.positivePair hc ν (lineMetric M) P s).2
    apply (integrable_const_iff_isFiniteMeasure (μ := ν.μ) (one_ne_zero : (1 : ℂ) ≠ 0)).mp
    by_contra hn
    have he : s = 0 := by
      apply H
      change (∫ _ in univ, (1 : ℂ) * conj 1 ∂ν.μ) = 0
      simpa using integral_undef hn
    exact one_ne_zero (α := ℂ) (congrArg (fun t : (scalarLine M).sections =>
      t.val h.some) he)

lemma chartPiece (hc : Closed M) (a : M) (S : Set M) (hm : MeasurableSet S)
    (hs : S ⊆ chartDomain a) (f : M → ℂ) (hf : Continuous f) :
    (∫ x in S, f x ∂ν.μ) =
    ∫ y in (Sobolev.chart a) '' S, Sobolev.rho d a ((Sobolev.chart a).symm y) •
      f ((Sobolev.chart a).symm y) := by
  let c := openChart hc a
  let r := fun y => ENNReal.ofReal (Sobolev.rho d a (c.symm y))
  let F := f ∘ c.symm
  have hS : S ⊆ c.source := hs
  have ht : c '' S ⊆ c.target := image_subset_iff.mpr (fun _ hx => c.map_source (hS hx))
  have hT : MeasurableSet (c '' S) := by
    have h := (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
      (c.continuousOn_symm.domRestrict.measurable hm)
    erw [c.toPartialEquiv.image_eq_target_inter_inv_preimage hS]
    convert h using 1
    ext y
    exact ⟨fun hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩⟩
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (((rho_smooth d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  have eq : Measure.map c (ν.μ.restrict c.source) = (volume.restrict c.target).withDensity r :=
    ν.formula a
  have hg : AEStronglyMeasurable F (Measure.map c (ν.μ.restrict c.source)) := by
    rw [eq]
    exact ((hf.comp_continuousOn c.continuousOn_symm).aestronglyMeasurable
      c.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hpre : c ⁻¹' (c '' S) ∩ c.source = S := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,he⟩,hx⟩
      rwa [← c.injOn (hS hz) hx he]
    · exact fun hx => ⟨mem_image_of_mem c hx,hS hx⟩
  have hh := setIntegral_map hT hg (c.continuousOn.aemeasurable c.open_source.measurableSet)
  rw [Measure.restrict_restrict' c.open_source.measurableSet] at hh
  rw [hpre,eq,restrict_withDensity hT,Measure.restrict_restrict hT,inter_eq_self_of_subset_left ht,
    integral_withDensity_eq_integral_toReal_smul₀ (hr.mono_measure (Measure.restrict_mono ht le_rfl))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  refine Eq.trans ?_ (hh.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    exact congrArg f (c.left_inv (hS hx)).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hT] with y hy
    dsimp only [r]
    rw [ENNReal.toReal_ofReal (rho_pos d a (c.map_target (ht hy))).le]
    rfl

variable (hw : ∀ a x : M, x ∈ chartDomain a → Sobolev.rho d a x = Integration.weight g a x)
include hw in
lemma pairEq (hc : Closed M) (P : ChartPartition M)
    (u v : (bundle M p).sections) :
    Sobolev.l2Pair ν (metric g b hb p) univ u.val v.val =
      Exterior.L2 (E := scalarLine M) (q := p) g (lineMetric M) P b u.val v.val := by
  letI : CompactSpace M := hc.1
  letI : IsFiniteMeasure ν.μ := finiteVol ν hc
  let f := fun x => (metric g b hb p).h x (u.val x) (v.val x)
  have hf : Continuous f := continuousOn_univ.mp
    ((metric g b hb p).smooth univ isOpen_univ _ _ u.property v.property).continuousOn
  have hi := hf.integrable_of_hasCompactSupport (μ := ν.μ) (HasCompactSupport.of_compactSpace f)
  change (∫ x in univ, f x ∂ν.μ) = _
  rw [← P.covers,integral_iUnion P.borel P.disjoint hi.integrableOn]
  unfold Exterior.L2
  apply tsum_congr
  intro i
  let a := P.center i
  let c := openChart hc a
  rw [chartPiece ν hc a _ (P.borel i) (P.subordinate i) f hf]
  apply integral_congr_ae
  have he : c '' P.piece i ⊆ c.target := image_subset_iff.mpr
    (fun _ hx => c.map_source (P.subordinate i hx))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset he (ae_restrict_mem c.open_target.measurableSet)] with y hy
  change Sobolev.rho d a (c.symm y) • f (c.symm y) = _
  rw [hw _ _ (c.map_target hy),Complex.real_smul]
  exact (mul_assoc _ _ _).symm

variable (o : Orientation M)

include hw in
lemma closedStar (hc : Closed M) (e : q+1+p=M.dim)
    (R : Realization M) (s : (bundle M (q+1)).sections)
    (ht : ∀ u, Sobolev.l2Pair ν (metric g b hb (q+1)) univ
      ((R.D q).act u).val s.val = 0) :
    ∃ v, StarPair g o e (J M (q+1) s) v ∧ DeRham v 0 := by
  obtain ⟨P⟩ := partition hc
  obtain ⟨β,hβ⟩ := existsStarGraph (E := scalarLine M) g o e s.val
    (toLine ((section_iff _).mp s.property))
  obtain ⟨γ,⟨hγ,_⟩,_⟩ := DeRhamSquare.scalarSquare hc _ (fromLine hβ.1)
  have ed : p+1+q=M.dim := by omega
  obtain ⟨δ,hδ⟩ := existsStarGraph (E := scalarLine M) g o ed γ (toLine hγ.2.1)
  let u : (bundle M q).sections := ⟨δ,(section_iff _).mpr (fromLine hδ.1)⟩
  have hu := cov (R.graph q u)
  have hg := cov hγ
  have H := stokesComplex hc o (show q+p+1=M.dim by omega)
    (wedgeRegular (lineMetric M) rfl hu.1 hg.1)
    (wedgeRegular (lineMetric M) e hu.2.1 hg.1)
    (wedgeRegular (lineMetric M) (show q+(p+1)=M.dim by omega) hu.1 hg.2.1)
    ((-1:ℝ)^q) (fun _ z => wedgeLeibniz (compatible M) hu hg e (by omega) z) P
  rw [integralWedge (lineMetric M) o e _ s.val hβ P b hb,
    integralSecond (lineMetric M) o ed _ γ hδ hg.2.1 P b hb] at H
  have hz := ht u
  rw [pairEq g b hb ν hw hc P] at hz
  rw [hz,zero_add] at H
  have hzero : Sobolev.l2Pair ν (metric g b hb q) univ u.val u.val = 0 := by
    rw [pairEq g b hb ν hw hc P]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by simp))).resolve_left (by simp)
  obtain ⟨T⟩ := partition_exists hc (bundle M q)
  have hδ0 := (C01_04.positivePair hc ν (metric g b hb q) T u).2 hzero
  have hγ0 : γ = 0 := by
    funext x
    have hx : StarPair g o ed γ δ := hδ.2
    have h := square o ed (γ x) (hx x)
    have dz : (δ x : FormAt x ℂ q) = 0 :=
      congrArg (fun z : (bundle M q).sections => z.val x) hδ0
    rw [dz] at h
    have hz' := uniqueStar o _ _ h (show hodgeStar g o x ((Nat.add_comm q (p+1)).trans ed)
      (0 : FormAt x ℂ q) 0 from by intro c hc'; simp)
    exact (smul_eq_zero.mp hz').resolve_left (by simp)
  exact ⟨β,hβ.2,hγ0 ▸ hγ⟩

include hw in
lemma orthogonal (hc : Closed M) (R : Realization M)
    (i j : Fin (M.dim+1)) (h : i.val+1=j.val)
    (e : j.val+j.val=M.dim) (s : (bundle M j.val).sections)
    (ht : ∀ u, Sobolev.l2Pair ν (metric g b hb j.val) univ
      ((arrows R.D i j h).act u).val s.val = 0) :
    ∃ v, StarPair g o e (J M j.val s) v ∧ DeRham v 0 := by
  revert e s
  apply adjacent R.D i j h (fun n D =>
    ∀ (e : n+n=M.dim) (s : (bundle M n).sections),
      (∀ u, Sobolev.l2Pair ν (metric g b hb n) univ (D.act u).val s.val = 0) →
      ∃ v, StarPair g o e (J M n s) v ∧ DeRham v 0)
  intro e s ht
  exact closedStar g b hb ν hw o hc e R s ht
end ScalarAdjoint

open ScalarAdjoint
open private globalAdj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
theorem scalar_adjoints : Expected.scalar_adjoints := by
  intro M hc k hk hd g o e R
  obtain ⟨d,_,⟨ν⟩,hw⟩ := riemannian_density M hc g
  choose b hb using existsON g
  let m : ∀ i, (R.complex.B i).Metric := fun i => metric g b hb i.val
  choose Q hQ using fun i j h =>
    (SymbolRules.adjoints hc d (m i) (m j) (R.complex.d i j h)).1
  let A : R.complex.Adjoints := ⟨d,m,Q,hQ⟩
  refine ⟨A,⟨ν⟩,?_⟩
  intro i hi s hs
  have h : (prev i).val+1=i.val := by simp only [prev]; omega
  apply ScalarAdjoint.orthogonal g b hb ν (fun a x hx => (hw a x hx).1) o hc R (prev i) i h
  intro u
  have H := globalAdj hc ν (hQ _ _ h) u s
  have hz : (Q _ _ h).act s = 0 := by
    unfold FirstOrderComplex.adjointBlock at hs
    rw [dif_pos h] at hs
    exact hs
  rw [hz] at H
  refine H.trans ?_
  unfold Sobolev.l2Pair
  change (∫ x in univ, (m (prev i)).h x (u.val x) 0 ∂ν.μ) = 0
  simp [SymbolRules.metricZero]
end IndexGeometry.GEO12.SignatureTrace
