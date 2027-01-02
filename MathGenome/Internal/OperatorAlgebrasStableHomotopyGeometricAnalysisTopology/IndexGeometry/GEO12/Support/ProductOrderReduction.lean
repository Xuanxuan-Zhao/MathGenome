import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductOrderReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantQuantization
import Batteries.Tactic.OpenPrivate

noncomputable section

/-! Scalar elliptic order reduction on a closed manifold. The analytic correction
is made on smooth sections. We then use the smooth index theorem for each
Sobolev realization. In the equivariant case we construct the two invariant
metrics and average a quantization of half the required order. -/
namespace IndexGeometry.GEO12.ProductOrderReduction
open Psi OrderChange OrderChange.KernelProof CompactProduct LiftBundleGeometry
open JointExpansions.AN19
set_option maxHeartbeats 1200000
variable {M : Manifold} {D T : SmoothBundle M ℂ} {m r : ℝ}
  {P : Action D T} {σ : Symbol D T} {Q J : Action D D}

open LocalCalculus

lemma smoothingSymbol (hs : Smoothing J) (r : ℝ) : PrincipalSymbol r J 0 := by
  obtain ⟨C,K,hk,hs⟩ := hs
  have hc : ClassicalKernel r K :=
    ⟨hs.1,fun i a b => (Bolker.smooth_classical (hs.2 i a b) r).1⟩
  obtain ⟨f,hf⟩ := BundleCalculus.principal hc
  refine ⟨C,K,f,hk,hc,hf,?_⟩
  intro i x hx ξ hn w
  let y := C.atlas.chart i (C.base x)
  have hy : y ∈ patch C.atlas i := (C.atlas.chart i).map_source hx
  let z := covector C i x ξ
  have he : f i (y,z) = 0 := by
    ext u v
    exact ((hf.2 i y hy z (covector_ne C i hn) u v 0).mp
      ((Bolker.smooth_classical (hs.2 i u v) r).2 (y,z) hy)).symm
  change _ = Matrix.toLin' (f i (y,z)) _
  simp [he]

variable {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d} {h : D.Metric}

lemma projectionSmoothing (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    (hs : Symmetric ν h Q) {n : ℕ} {b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)}
    (hj : Projects ν h b J) {G : Action D D} (hg : Smoothing (Q.comp G - LinearMap.id)) :
    Smoothing J := by
  obtain ⟨C,K,hk,sk⟩ := hg
  have sj : Adjoints ν h J J := projectionSymm hM A hj
  obtain ⟨L,hl⟩ := actionKernel C hM sj
  have loc := postLocal C hM sj (toLocal hk sk)
  have eq : J.comp (Q.comp G - LinearMap.id) = -J := by
    apply LinearMap.ext
    intro u
    have hz : J (Q (G u)) = 0 := by
      rw [hj]
      apply Finset.sum_eq_zero
      intro i _
      rw [(nullEq hM A hs (b i).val).mpr (b i).property (G u),zero_smul]
    change J (Q (G u) - u) = -J u
    rw [map_sub,hz,zero_sub]
  rw [eq] at loc
  refine ⟨C,L,hl,fromLocal hl ?_⟩
  have e : -J - -J - -J = J := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.sub_apply,LinearMap.neg_apply]
    abel
  exact e ▸ (subLocal C (subLocal C loc loc) loc)

lemma correct (hM : Closed M) (A : Sobolev.Partition D Set.univ)
    {τ : Symbol D D} (hp : PrincipalSymbol r Q τ) (he : Elliptic r Q)
    (hs : Symmetric ν h Q) :
    ∃ J : Action D D, PrincipalSymbol r (Q+J) τ ∧ Function.Bijective (Q+J) ∧
      (∀ u, J (Q u) = 0) ∧ (∀ u, Q (J u) = 0) ∧ (∀ u, J (J u) = J u) := by
  obtain ⟨_,_,J,R,G,⟨n,b,hb,hj⟩,_,_,hg,_,_,_⟩ := correction hM ν h A he hs
  have hz := smoothingSymbol (projectionSmoothing hM A hs hj hg) r
  have iso := fun s => correctedIso (A := A) (s := s) hM he hs hb hj
  refine ⟨J,?_,smoothBijective hM h iso,?_,?_,?_⟩
  · have e : Q - (J - J - J) = Q + J := by
      apply LinearMap.ext
      intro u
      simp only [LinearMap.sub_apply,LinearMap.add_apply]
      abel
    rw [← e]
    simpa only [sub_self,zero_sub,sub_zero] using
      CalkinSymbol.principalSub hM hp
        (CalkinSymbol.principalSub hM (CalkinSymbol.principalSub hM hz hz) hz)
  · intro u
    rw [hj]
    apply Finset.sum_eq_zero
    intro i _
    rw [(nullEq hM A hs (b i).val).mpr (b i).property u,zero_smul]
  · intro u
    rw [hj,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show Q (b i).val = 0 from (b i).property,smul_zero]

  · intro u
    have fix (i : Fin n) : J (b i).val = (b i).val := by
      rw [hj]
      simp only [hb i,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [hj u,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,fix]

lemma smoothIndexComp (hq : Function.Bijective Q) : (P.comp Q).index = P.index := by
  have hr := LinearMap.range_eq_top.mpr hq.2
  have e := Submodule.comap_equiv_self_of_inj_of_le hq.1
    (show LinearMap.ker P ≤ LinearMap.range Q by rw [hr]; exact le_top)
  rw [LinearMap.index_eq_finrank_sub,LinearMap.index_eq_finrank_sub,LinearMap.ker_comp,
    e.finrank_eq,LinearMap.range_comp,hr,Submodule.map_top]

lemma radialElliptic (g : RiemannianMetric M) (hq : PrincipalSymbol r Q (radial g D r)) :
    Elliptic r Q := by
  refine ⟨_,hq,fun x ξ hn => ?_⟩
  have nz : ((Real.sqrt (ξ (Geometry.sharp g x ξ)) ^ r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (dualPos g hn)) _).ne'
  exact (LinearEquiv.smulOfNeZero ℂ (D.fiber x) _ nz).bijective

lemma reducesOfBijective (hM : Closed M) (ep : Elliptic m P) (hp : PrincipalSymbol m P σ)
    (g : RiemannianMetric M) (hq : PrincipalSymbol (1-m) Q (radial g D (1-m)))
    (hb : Function.Bijective Q) : Reduces m P σ Q := by
  have hr : m + (1-m) = 1 := by ring
  have hc := LocalCalculus.composition hM hq hp
  rw [hr] at hc
  have ec : Elliptic 1 (P.comp Q) := by
    obtain ⟨a,ha,ia⟩ := ep
    obtain ⟨b,hb,ib⟩ := radialElliptic g hq
    have ht := LocalCalculus.composition hM hb ha
    rw [hr] at ht
    exact ⟨_,ht,fun x ξ hn => (ia x ξ hn).comp (ib x ξ hn)⟩
  refine ⟨g,P.index,hq,hb,ec,hc,D01_01.smoothIndex hM ep,?_⟩
  rw [← smoothIndexComp (P := P) hb]
  exact D01_01.smoothIndex hM ec

theorem reduction : Spec.reduction := by
  intro M hM D T m P σ ep hp
  let _ := hM.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hM
  let δ := D01_02.Density.ofMetric g
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure δ (Sobolev.Scale.openTarget hM)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  obtain ⟨A⟩ := Sobolev.Scale.partition_exists hM D
  obtain ⟨Q,hq,eq,hs⟩ := quantization hM D g μ (D01_01.partitionMetric A) (1-m)
  obtain ⟨J,hj,hb,_⟩ := correct hM A hq eq hs
  exact ⟨_,reducesOfBijective hM ep hp g hj hb⟩

open LiftAveraging
variable {K : CompactGroup} {z : BaseAction K M}

/-- The projection is determined by the decomposition into image and kernel.
Commutation requires no extra unitarity assumption on the action. -/
lemma equivariantCorrection (a : LinearAction z D) (hc : Intertwines a a Q)
    (hb : Function.Bijective (Q+J)) (jq : ∀ u, J (Q u) = 0)
    (qj : ∀ u, Q (J u) = 0) (jj : ∀ u, J (J u) = J u) :
    Intertwines a a (Q+J) := by
  have fix (u) (hu : Q u = 0) : J u = u := by
    apply hb.1
    simp only [LinearMap.add_apply,qj,jj,hu]
  have comm := (intertwines_iff a a Q).mp hc
  apply (intertwines_iff a a _).mpr
  intro g s
  simp only [LinearMap.add_apply,map_add,comm]
  congr 1
  obtain ⟨v,rfl⟩ := hb.2 s
  have h := fix (translate a g (J v)) (by rw [comm,qj,map_zero])
  simp only [LinearMap.add_apply,map_add,← comm,jq,jj,map_zero,h]

def InvariantPair (a : LinearAction z D) (ν : Sobolev.DensityMeasure d) (h : D.Metric) :=
  ∀ (k : K.G) (u v : D.sections),
    Sobolev.l2Pair ν h Set.univ (translate a k u).val (translate a k v).val =
      Sobolev.l2Pair ν h Set.univ u.val v.val

lemma pairExt (hM : Closed M) {u v : D.sections}
    (he : ∀ w : D.sections, Sobolev.l2Pair ν h Set.univ w.val u.val =
      Sobolev.l2Pair ν h Set.univ w.val v.val) : u = v := by
  obtain ⟨A⟩ := Sobolev.Scale.partition_exists hM D
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := d) hM A 0
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := d) hM A (-0)
  obtain ⟨p⟩ := C01_04.dualData hM ν h X Z
  apply sub_eq_zero.mp
  apply (C01_04.positivePair hM ν h A _).2
  rw [← p.pair,map_sub,map_sub,inner_sub_left,p.pair,p.pair,he,sub_self]

lemma adjointIntertwines (hM : Closed M) {a : LinearAction z D}
    (hi : InvariantPair a ν h) (hq : Intertwines a a Q) (ha : Adjoints ν h Q J) :
    Intertwines a a J := by
  apply (intertwines_iff a a J).mpr
  intro g v
  apply pairExt (ν := ν) (h := h) hM
  intro w
  have ew : translate a g (translate a g⁻¹ w) = w := by
    rw [← translate_mul,mul_inv_cancel,translate_one]
  generalize hu : translate a g⁻¹ w = u at ew
  rw [← ew,← ha,(intertwines_iff a a Q).mp hq,hi,hi,ha]

lemma radialAdjoint (hM : Closed M) (g : RiemannianMetric M)
    (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (hq : PrincipalSymbol r Q (radial g D r)) :
    ∃ J, PrincipalSymbol r J (radial g D r) ∧ Adjoints ν h Q J := by
  obtain ⟨J,τ,⟨C,L,f,hL,hc,hf,ht⟩,hm,had⟩ :=
    LocalCalculus.adjointIndependentCharts hM d h h hq
  refine ⟨J,⟨C,L,f,hL,hc,hf,?_⟩,globalPair hM ν h Q J had⟩
  intro i x hx ξ hn v
  rw [← ht i x hx ξ hn v]
  apply congrArg
  apply SymbolRules.metric_ext d h x x
  intro j
  rw [← hm x ξ hn]
  simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,h.linear]
  rw [h.hermitian x (_ • v) (SymbolRules.frameVector D x j x),h.linear,star_mul,
    ← h.hermitian,Complex.star_def,Complex.conj_ofReal,mul_comm]

lemma equivariantSquare (hM : Closed M) (g : RiemannianMetric M)
    {a : LinearAction z D} (hi : InvariantPair a ν h)
    (hq : PrincipalSymbol (r/2) Q (radial g D (r/2))) (he : Intertwines a a Q) :
    ∃ R, PrincipalSymbol r R (radial g D r) ∧ Symmetric ν h R ∧ Intertwines a a R := by
  obtain ⟨J,hj,ha⟩ := radialAdjoint hM g ν h hq
  have ej := adjointIntertwines hM hi he ha
  refine ⟨J.comp Q,?_,?_,fun k u v huv => ej k _ _ (he k u v huv)⟩
  · have hc := LocalCalculus.composition hM hq hj
    rw [add_halves] at hc
    obtain ⟨C,L,f,hL,hc,hf,ht⟩ := hc
    refine ⟨C,L,f,hL,hc,hf,?_⟩
    intro i x hx ξ hn v
    rw [← ht i x hx ξ hn v]
    simp only [radial,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
      smul_smul,← Complex.ofReal_mul,← Real.rpow_add (Real.sqrt_pos.mpr (dualPos g hn)),add_halves]
  · intro u v
    change Sobolev.l2Pair ν h Set.univ (J (Q u)).val v.val =
      Sobolev.l2Pair ν h Set.univ u.val (J (Q v)).val
    rw [← ha u (Q v),← conjugatePair ν h v (J (Q u)),← ha v (Q u),conjugatePair]

lemma reduceFromHalf (hM : Closed M) (ep : Elliptic m P) (hp : PrincipalSymbol m P σ)
    {a : LinearAction z D} {b : LinearAction z T} (ei : Intertwines a b P)
    (g : RiemannianMetric M) (hi : InvariantPair a ν h)
    (hq : PrincipalSymbol ((1-m)/2) Q (radial g D ((1-m)/2))) (he : Intertwines a a Q) :
    ∃ R, Reduces m P σ R ∧ Intertwines a a R ∧ Intertwines a b (P.comp R) := by
  obtain ⟨R,hr,hs,er⟩ := equivariantSquare hM g hi hq he
  obtain ⟨A⟩ := Sobolev.Scale.partition_exists hM D
  obtain ⟨J,hj,hb,jq,qj,jj⟩ := correct hM A hr (radialElliptic g hr) hs
  have e := equivariantCorrection a er hb jq qj jj
  exact ⟨_,reducesOfBijective hM ep hp g hj hb,e,fun k u v huv => ei k _ _ (e k u v huv)⟩

section Average
open MeasureTheory Set LiftMeanOrbit LiftMeanKernel LiftAveraging.Parameter Sobolev.Scale
open BundleProductKernel
open P102.U4 (stageInclusion)
variable (a : LinearAction z D)

/-- Smoothness of the section average needs only the existence of a distribution
kernel acting on smooth sections, independently of its order. -/
lemma orbitSmooth (hM : Closed M) {C : Presentation D D}
    {L : BundleKernel C.src C.dst} (ha : Acts C L Q) (s : D.sections) :
    SmoothOrbit hM (conjugate a a Q s) := by
  intro c b i
  let e := bundleChart D hM b
  let W := e.target ∩ e.symm ⁻¹' D.patch c
  have ho : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target (D.opened c)
  refine ⟨ho,?_,?_⟩
  · intro g t ht
    exact ((SymbolRules.coordSmooth (conjugate a a Q s g) ht.2 i).comp t
      ((invSmooth D hM b).contMDiffAt (e.open_target.mem_nhds ht.1))).contDiffAt.contDiffWithinAt
  · exact moving_output hM C a (translate a) (translates a)
      (fun k => Q (translate a k⁻¹ s))
      (fun χ j => output_continuous hM C Q ha (fun k => translate a k⁻¹ s)
        (fun η l => input_continuous hM C a (translate a) (translates a) s η l) χ j)
      c i W ho e.symm ((invSmooth D hM b).mono inter_subset_left) (fun _ ht => ht.2)

variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

lemma averageAction (hM : Closed M) {C : Presentation D D}
    {L : BundleKernel C.src C.dst} (ha : Acts C L Q) :
    ∃ R, Intertwines a a R ∧ IsMean μ (conjugated (translate a) (translate a) Q) R ∧
      JointOutput (conjugated (translate a) (translate a) Q) := by
  have hs := orbitSmooth a hM ha
  have he := averagedAction_apply hM μ a a Q hs
  exact ⟨_,integral_intertwines a a μ Q _ he,he,fun f => (hs f).jointSection hM _⟩

omit [μ.IsMulLeftInvariant] in
lemma averageKernel (hM : Closed M) {C : Presentation D D}
    {L : BundleKernel C.src C.dst} (ha : Acts C L Q) (hc : ClassicalKernel r L)
    {R : Action D D} (he : IsMean μ (conjugated (translate a) (translate a) Q) R)
    (hj : JointOutput (conjugated (translate a) (translate a) Q)) :
    ∃ N : BundleKernel C.src C.dst, Acts C N R ∧ BundleSmoothOffDiagonal N := by
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  have hd := Local.dual_regular W (K := L) (m := r)
    ⟨proper hM C L,hc.1,fun i u v => (hc.2 i u v).1⟩
  let H := conjugated (translate a) (translate a) Q
  have kernel : ∃ N : BundleKernel C.src C.dst, Acts C N R := by
    apply patch_forms C hM
    intro i j u v t
    refine (TestFunction.continuous_iff_continuous_comp _).mpr fun B hB => ?_
    let E := (injectTest C j v).comp (stageInclusion ℂ (K := B) hB).toLinearMap
    have cont (g : K.G) : Pointwise ((H g).comp E) :=
      point_translate a g _ (translates a g) _ (point_kernel C hM ha hd _
        (point_translate a g⁻¹ _ (translates a _) E (point_input C j v hB)))
    apply weak_of_point C hM (R.comp E) _ i u t
    apply point_mean μ (fun k => (H k).comp E) cont _ (fun f => he (E f))
    intro f x l
    exact (hj (E f) x l).comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨trivial,D.covers x⟩)
  obtain ⟨N,hn⟩ := kernel
  refine ⟨N,hn,off_of_density C μ he hj hn ?_⟩
  rintro i j u v ⟨x,y⟩ hp
  apply density_of_blocks
  exact block_exists a a hM _ _ (translates a) (translates a) ha hc.1 u v x y hp
end Average

section Metric
open MeasureTheory Set Bundle LiftMeanKernel LiftAveraging.Parameter Sobolev.Scale
open scoped _root_.Manifold ContDiff Topology

lemma meanSmooth (hM : Closed M) [MeasurableSpace K.G] [BorelSpace K.G]
    (μ : Measure K.G) [IsProbabilityMeasure μ] {U : Set M} (ho : IsOpen U)
    {f : K.G → M → ℂ} (hf : ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (Function.uncurry f) (univ ×ˢ U)) :
    ScalarOn M U (fun x => ∫ k, f k x ∂μ) := by
  intro x hx
  let e := openChart hM x
  let W := e.target ∩ e.symm ⁻¹' U
  have hw : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target ho
  have hi : ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm x
  have h : SmoothFamily W (fun k t => f k (e.symm t)) := by
    apply JointAt.toFamily hw
    intro k t ht
    have H := hf.contMDiffAt ((isOpen_univ.prod ho).mem_nhds
      (show (k,e.symm t) ∈ _ from ⟨trivial,ht.2⟩))
    exact H.comp (k,t) (contMDiffAt_fst.prodMk
      ((hi.contMDiffAt (e.open_target.mem_nhds ht.1)).comp _ contMDiffAt_snd))
  have hx' : x ∈ e.source := mem_extChartAt_source _
  have hw' : e x ∈ W := ⟨e.map_source hx',by change e.symm (e x) ∈ U; rwa [e.left_inv hx']⟩
  have hs : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ e x := contMDiffAt_extChartAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (((mean_smooth μ h).contDiffAt (hw.mem_nhds hw')).contMDiffAt.comp x hs).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx'] with y hy
  simp only [Function.comp_apply,e.left_inv hy]

def pushed (z : BaseAction K M) (X : ∀ x, Tangent M x) (p : K.G × M) :
    Tangent M (z.act p.1 p.2) := mfderiv M.model M.model (z.act p.1) p.2 (X p.2)

lemma pushedSmooth (z : BaseAction K M) {X : ∀ x, Tangent M x} {U : Set M}
    (hX : VectorFieldOn M U X) :
    ContMDiffOn (K.G.model.prod M.model) (M.model.prod 𝓘(ℝ,Model M)) ∞
      (fun p : K.G × M => (⟨z.act p.1 p.2,pushed z X p⟩ : TangentBundle M.model M))
      (univ ×ˢ U) := by
  have h₁ : ContMDiff K.G.model (K.G.model.prod 𝓘(ℝ,Model K.G)) ∞
      (fun k : K.G => (⟨k,0⟩ : TangentBundle K.G.model K.G)) :=
    contMDiff_zeroSection (n := ∞) (IB := K.G.model) ℝ (TangentSpace K.G.model)
  have h₃ := contMDiff_equivTangentBundleProd_symm (I := K.G.model) (I' := M.model)
    (M := K.G.carrier) (M' := M.carrier) (n := ∞)
  apply ((z.smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
    (h₃.comp_contMDiffOn (h₁.contMDiffOn.prodMap hX))).congr
  intro p _
  have H := mfderiv_prod_eq_add_apply (p := p) (v := ((0 : Model K.G),
    (show Model M from X p.2))) (z.smooth.mdifferentiableAt (by simp))
  apply congrArg (fun w : Tangent M (z.act p.1 p.2) => (⟨z.act p.1 p.2,w⟩ : TangentBundle M.model M))
  have e : mfderiv K.G.model M.model (fun k => z.act k p.2) p.1 0 = 0 := map_zero _
  exact ((H.trans (congrArg (· + _) e)).trans (zero_add _)).symm

def pullMetric (z : BaseAction K M) (g : RiemannianMetric M) (k : K.G) (x : M)
    (v w : Tangent M x) := g.g (z.act k x) (mfderiv M.model M.model (z.act k) x v)
      (mfderiv M.model M.model (z.act k) x w)

lemma pullSmooth (z : BaseAction K M) (g : RiemannianMetric M)
    {X Y : ∀ x, Tangent M x} {U : Set M} (ho : IsOpen U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℝ) ∞
      (fun p : K.G × M => pullMetric z g p.1 p.2 (X p.2) (Y p.2)) (univ ×ˢ U) := by
  intro p hp
  let y := Function.uncurry z.act
  let b := y p
  let c := fun (V : ∀ x, Tangent M x) (q : K.G × M) =>
    (chartBasis b (y q)).equivFun (pushed z V q)
  have hc (V) (hv : VectorFieldOn M U V) (i : Fin M.dim) :
      ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℝ) ∞ (fun q => c V q i) p := by
    have H := (contMDiffAt_totalSpace.mp ((pushedSmooth z hv).contMDiffAt
      ((isOpen_univ.prod ho).mem_nhds hp))).2
    apply (contMDiffAt_pi_module_iff.mp H i).congr_of_eventuallyEq
    filter_upwards [z.smooth.continuous.continuousAt (x := p)
      (extChartAt_source_mem_nhds (I := M.model) b)] with q hq
    exact congrFun (coord_apply b (y q) hq (pushed z V q)) i
  have eq (q : K.G × M) : pullMetric z g q.1 q.2 (X q.2) (Y q.2) =
      ∑ i, ∑ j, c X q i * (c Y q j * g.g (y q) (chartBasis b (y q) i) (chartBasis b (y q) j)) := by
    let B := chartBasis b (y q)
    have ev (V) : pushed z V q = ∑ i, c V q i • B i :=
      (B.sum_repr (pushed z V q)).symm
    change g.g (y q) (pushed z X q) (pushed z Y q) = _
    rw [ev X,ev Y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,B]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [eq]
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.sum
  intro i _
  apply ContMDiffAt.sum
  intro j _
  exact (hc X hX i).mul ((hc Y hY j).mul
    (((g.smooth _ (isOpen_extChartAt_source b) _ _ (SymbolRules.chartFrame b i)
      (SymbolRules.chartFrame b j)).contMDiffAt (extChartAt_source_mem_nhds b)).comp p
        z.smooth.contMDiffAt))

def IsInvariant (z : BaseAction K M) (g : RiemannianMetric M) :=
  ∀ k x v w, pullMetric z g k x v w = g.g x v w

lemma pullMul (z : BaseAction K M) (g : RiemannianMetric M) (l k : K.G)
    (x : M) (v w : Tangent M x) :
    pullMetric z g l (z.act k x) (mfderiv M.model M.model (z.act k) x v)
      (mfderiv M.model M.model (z.act k) x w) = pullMetric z g (l*k) x v w := by
  have h : z.act (l*k) = z.act l ∘ z.act k := funext (z.mul l k)
  unfold pullMetric
  have hl : MDifferentiableAt M.model M.model (z.act l) (z.act k x) :=
    (baseEquiv z l).contMDiff.mdifferentiableAt (by simp)
  have hk : MDifferentiableAt M.model M.model (z.act k) x :=
    (baseEquiv z k).contMDiff.mdifferentiableAt (by simp)
  rw [h,mfderiv_comp x hl hk]
  rfl

lemma invariantMetric (hM : Closed M) (z : BaseAction K M) :
    ∃ g, IsInvariant z g := by
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hM
  let : MeasurableSpace K.G := borel K.G
  let : BorelSpace K.G := ⟨rfl⟩
  let μ := probability K
  let f := fun x (v w : Tangent M x) (k : K.G) => pullMetric z g k⁻¹ x v w
  have hi (x : M) (v w : Tangent M x) : Integrable (f x v w) μ := by
    have h := (pullSmooth z g (isOpen_extChartAt_source x)
      (Transport.Native.extend_smooth x v) (Transport.Native.extend_smooth x w)).continuousOn
    have hc := h.comp_continuous (continuous_inv.prodMk (continuous_const (y := x)))
      (fun _ => ⟨trivial,mem_extChartAt_source x⟩)
    simp only [Function.comp_def,Transport.Native.extend_self] at hc
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B (x : M) : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => ∫ k, f x v w k ∂μ)
      (fun v u w => by
        rw [← integral_add (hi x v w) (hi x u w)]
        simp [f,pullMetric])
      (fun c v w => by simp [f,pullMetric,integral_const_mul])
      (fun v w u => by
        rw [← integral_add (hi x v w) (hi x v u)]
        simp [f,pullMetric])
      (fun c v w => by simp [f,pullMetric,integral_const_mul])
  have ev (x : M) (v w : Tangent M x) : B x v w = ∫ k, f x v w k ∂μ := rfl
  refine ⟨⟨B,?_,?_,?_⟩,?_⟩
  · intro x v w
    rw [ev,ev]
    exact integral_congr_ae (.of_forall fun k => g.symm _ _ _)
  · intro x v hv
    have hp (k : K.G) : 0 < f x v v k := by
      apply g.positive
      let e := (baseEquiv z k⁻¹).mfderivToContinuousLinearEquiv (by simp) x
      exact fun he => hv (e.injective (he.trans (map_zero e).symm))
    rw [ev,integral_pos_iff_support_of_nonneg (fun k => (hp k).le) (hi x v v)]
    have he : Function.support (f x v v) = univ := Set.eq_univ_of_forall fun k => (hp k).ne'
    simp [he]
  · intro U ho X Y hX hY
    have hs := pullSmooth z g ho hX hY
    have hs' := hs.comp (K.inv.prodMap (contMDiff_id (I := M.model) (M := M.carrier))).contMDiffOn
      (show MapsTo (Prod.map Inv.inv id) (univ ×ˢ U) (univ ×ˢ U) from fun _ hx => ⟨trivial,hx.2⟩)
    have hh := meanSmooth hM μ ho (f := fun k x => (f x (X x) (Y x) k : ℂ))
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hs')
    have hr := Complex.reCLM.contMDiff.comp_contMDiffOn hh
    simp only [Function.comp_def,Complex.reCLM_apply,integral_complex_ofReal,Complex.ofReal_re] at hr
    exact hr
  · intro k x v w
    unfold pullMetric
    change B _ _ _ = B _ _ _
    rw [ev,ev,← integral_mul_left_eq_self (μ := μ) (f x v w) k⁻¹]
    apply integral_congr_ae
    filter_upwards with l
    simp only [f,mul_inv_rev,inv_inv]
    exact pullMul z g l⁻¹ k x v w

lemma radialInvariant {g : RiemannianMetric M} (hg : IsInvariant z g)
    (a : LinearAction z D) (r : ℝ) : SymbolIntertwines a a (radial g D r) := by
  intro k x ξ _ w
  let η := pushCov (z := z) k x ξ
  let e := (baseEquiv z k).mfderivToContinuousLinearEquiv (by simp) x
  have he : g.g (z.act k x) (e (Geometry.sharp g x ξ)) = η := by
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    exact (hg k x (Geometry.sharp g x ξ) u).trans
      ((LinearMap.congr_fun (dual g (Geometry.basis x) ξ) u).trans (push_apply k x ξ u).symm)
  have eq : Geometry.sharp g (z.act k x) η = e (Geometry.sharp g x ξ) := by
    apply Transport.Native.metric_ext
    intro i
    rw [g.symm]
    exact (LinearMap.congr_fun ((dual g (Geometry.basis _) η).trans he.symm) _).trans
      (g.symm (z.act k x) _ _)
  simp only [radial,LinearMap.smul_apply,LinearMap.id_apply,map_smul]
  rw [eq,show η (e (Geometry.sharp g x ξ)) = ξ (Geometry.sharp g x ξ) from push_apply k x ξ _]

end Metric

section Fiber
open MeasureTheory Set
open scoped _root_.Manifold ContDiff Topology ComplexConjugate
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules

def movedPair (a : LinearAction z D) (h : D.Metric) (x : M) (v w : D.fiber x) (k : K.G) :=
  h.h (z.act k x) (a.map k x v) (a.map k x w)

lemma movedPairSmooth (a : LinearAction z D) (A : Sobolev.Partition D univ)
    {U : Set M} (ho : IsOpen U) {s t : ∀ x, D.fiber x}
    (hs : D.SectionOn U s) (ht : D.SectionOn U t) :
    ContMDiffOn (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × M => movedPair a (D01_01.partitionMetric A) p.2 (s p.2) (t p.2) p.1)
        (univ ×ˢ U) := by
  let _ := smoothMul ℂ
  rintro ⟨k,x⟩ hx
  have hc {w : ∀ x, D.fiber x} (hw : D.SectionOn U w) (b : M)
      (hb : z.act k x ∈ D.patch b) (i : Fin D.rank) :
      ContMDiffAt (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞
        (fun p : K.G × M => D.coord b _ (a.map p.1 p.2 (w p.2)) i) (k,x) := by
    simp_rw [fun (p : K.G × M) => Translation.expand p.1 x b a i p.2 (w p.2)]
    apply ContMDiffAt.sum
    intro j _
    exact (LiftMeanOrbit.entry_smooth a x b i _ (D.covers x) hb).mul
      (((hw x j).contMDiffAt ((ho.inter (D.opened x)).mem_nhds
        ⟨hx.2,D.covers x⟩)).comp _ contMDiffAt_snd)
  apply ContMDiffAt.contMDiffWithinAt
  simp only [movedPair,D01_01.partitionMetric]
  apply ContMDiffAt.sum
  intro j _
  by_cases hj : z.act k x ∈ D.patch (A.center j)
  · apply ContMDiffAt.mul
    · exact Complex.ofRealCLM.contMDiff.contMDiffAt.comp _
        (((A.smooth j).contMDiffAt Filter.univ_mem).comp _ z.smooth.contMDiffAt)
    apply ContMDiffAt.sum
    intro i _
    exact (hc hs _ hj i).mul
      (Complex.conjCLE.toContinuousLinearMap.contMDiff.contMDiffAt.comp _ (hc ht _ hj i))
  · have hn : z.act k x ∉ tsupport (A.cut j) := fun h => hj (A.subordinate j h).2
    apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [z.smooth.continuous.continuousAt (x := (k,x))
      (notMem_tsupport_iff_eventuallyEq.mp hn)] with q hq
    simp [show A.cut j (z.act q.1 q.2) = 0 from hq]

def FiberInvariant (a : LinearAction z D) (h : D.Metric) :=
  ∀ k x v w, movedPair a h x v w k = h.h x v w

lemma movedPairMul (a : LinearAction z D) (h : D.Metric) (k l : K.G) (x : M) (v w : D.fiber x) :
    movedPair a h _ (a.map k x v) (a.map k x w) l = movedPair a h x v w (l*k) := by
  unfold movedPair
  rw [← map_mul,← map_mul]
  exact (show ∀ (x y : M) (e : x = y) (u t : D.fiber x),
      h.h y (reindex D e u) (reindex D e t) = h.h x u t from
    fun x y e u t => by subst y; rfl) _ _ _ _ _

lemma invariantFiberMetric (hM : Closed M) (a : LinearAction z D) :
    ∃ h, FiberInvariant a h := by
  let : MeasurableSpace K.G := borel K.G
  let : BorelSpace K.G := ⟨rfl⟩
  let μ := probability K
  obtain ⟨A⟩ := Sobolev.Scale.partition_exists hM D
  let h := D01_01.partitionMetric A
  let f := fun x (v w : D.fiber x) (k : K.G) => movedPair a h x v w k⁻¹
  have hi (x : M) (v w : D.fiber x) : Integrable (f x v w) μ := by
    let s := fun (v : D.fiber x) y => (D.coord x y).symm (D.coord x x v)
    have hs (v) : D.SectionOn (D.patch x) (s v) := by
      intro b i
      rw [inter_comm]
      exact D.transition b x _ i
    have hh := (movedPairSmooth a A (D.opened x) (hs v) (hs w)).continuousOn
    have hc := hh.comp_continuous (continuous_inv.prodMk (continuous_const (y := x)))
      (fun _ => ⟨trivial,D.covers x⟩)
    simp only [Function.comp_def,s,LinearEquiv.symm_apply_apply] at hc
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨fun x v w => ∫ k, f x v w k ∂μ,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x v u w
    rw [← integral_add (hi x v w) (hi x u w)]
    simp only [f,movedPair,map_add,h.add]
  · intro x c v w
    simp only [f,movedPair,map_smul,h.linear,integral_const_mul]
  · intro x v w
    rw [Complex.star_def,← integral_conj]
    exact integral_congr_ae (.of_forall fun k => h.hermitian _ _ _)
  · intro x v hv
    change 0 < (∫ k, f x v v k ∂μ).re
    have hp (k : K.G) : 0 < (f x v v k).re :=
      h.positive _ _ (fun he => hv ((a.map k⁻¹ x).injective (he.trans (map_zero _).symm)))
    have e : (∫ k, f x v v k ∂μ).re = ∫ k, (f x v v k).re ∂μ := (integral_re (hi x v v)).symm
    rw [e,integral_pos_iff_support_of_nonneg (fun k => (hp k).le) (hi x v v).re]
    have he : Function.support (fun k => (f x v v k).re) = univ :=
      Set.eq_univ_of_forall fun k => (hp k).ne'
    simp [he]
  · intro U ho s t hs ht
    apply meanSmooth hM μ ho (f := fun k x => f x (s x) (t x) k)
    exact (movedPairSmooth a A ho hs ht).comp
      (K.inv.prodMap (contMDiff_id (I := M.model) (M := M.carrier))).contMDiffOn
      (fun _ hx => ⟨trivial,hx.2⟩)
  · intro k x v w
    change (∫ l, f _ (a.map k x v) (a.map k x w) l ∂μ) = ∫ l, f x v w l ∂μ
    rw [← integral_mul_left_eq_self (μ := μ) (f x v w) k⁻¹]
    apply integral_congr_ae
    filter_upwards with l
    simp only [f,mul_inv_rev,inv_inv]
    exact movedPairMul a h k l⁻¹ x v w
end Fiber

section Volume
open MeasureTheory Set Sobolev.Scale D01_02.Density
open scoped _root_.Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

lemma rhoChart (d : PositiveDensity M) {a x : M} (ha : x ∈ chartDomain a) :
    Sobolev.rho d a x = d.value x (chartBasis a x) := by
  rw [rho_adapted d a ha]
  have h : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact ha
  unfold adaptedBasis chartBasis
  rw [dite_eq_left h,dite_eq_left h]
  rfl

def localAction (z : BaseAction K M) (k : K.G) (a b : M) : Model M → Model M :=
  Sobolev.chart b ∘ z.act k ∘ (Sobolev.chart a).symm

lemma localDiff (hM : Closed M) (k : K.G) {a b x : M}
    (ha : x ∈ chartDomain a) (hb : z.act k x ∈ chartDomain b) :
    MDifferentiableAt 𝓘(ℝ,Model M) 𝓘(ℝ,Model M) (localAction z k a b) (Sobolev.chart a x) := by
  have h : MDifferentiableAt M.model 𝓘(ℝ,Model M) (Sobolev.chart b ∘ z.act k) x :=
    ((SymbolRules.chartSmooth hb).mdifferentiableAt (by simp)).comp x
      ((baseEquiv z k).contMDiff.mdifferentiableAt (by simp))
  have he : MDifferentiableAt M.model 𝓘(ℝ,Model M) (Sobolev.chart b ∘ z.act k)
      ((Sobolev.chart a).symm (Sobolev.chart a x)) := by rwa [(Sobolev.chart a).left_inv ha]
  exact he.comp _ ((SymbolRules.inverseSmooth hM ha).mdifferentiableAt (by simp))

lemma jacobianMetric (hM : Closed M) {g : RiemannianMetric M} (hg : IsInvariant z g)
    (k : K.G) {a b x : M} (ha : x ∈ chartDomain a) (hb : z.act k x ∈ chartDomain b) :
    |(fderiv ℝ (localAction z k a b) (Sobolev.chart a x)).det| *
      Sobolev.rho (ofMetric g) b (z.act k x) = Sobolev.rho (ofMetric g) a x := by
  let e := (baseEquiv z k).mfderivToContinuousLinearEquiv (by simp) x
  let B : Frame M (z.act k x) := (chartBasis a x).map e.toLinearEquiv
  let L := fderiv ℝ (localAction z k a b) (Sobolev.chart a x)
  have hs : localAction z k a b ∘ Sobolev.chart a =ᶠ[𝓝 x] Sobolev.chart b ∘ z.act k := by
    filter_upwards [extChartAt_source_mem_nhds' ha] with y hy
    simp only [localAction,Function.comp_apply,(Sobolev.chart a).left_inv hy]
  have h := hs.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,Model M))
  have hk : MDifferentiableAt M.model M.model (z.act k) x :=
    (baseEquiv z k).contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_comp x (localDiff hM k ha hb) ((SymbolRules.chartSmooth ha).mdifferentiableAt (by simp)),
      mfderiv_comp x ((SymbolRules.chartSmooth hb).mdifferentiableAt (by simp)) hk,
      mfderiv_eq_fderiv] at h
  have idc (v : Tangent M (z.act k x)) :
      (chartBasis b (z.act k x)).equivFun v =
        mfderiv M.model 𝓘(ℝ,Model M) (Sobolev.chart b) (z.act k x) v := by
    suffices (chartBasis b (z.act k x)).equivFun.toLinearMap =
        (mfderiv M.model 𝓘(ℝ,Model M) (Sobolev.chart b) (z.act k x)).toLinearMap from
      LinearMap.congr_fun this v
    apply (chartBasis b _).ext
    intro i
    apply Eq.trans _ (LiftMeanDiagonal.chart_diff hM hb i).symm
    funext j
    change (chartBasis b _).equivFun (chartBasis b _ i) j = (Pi.single i 1 : Model M) j
    simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  have eq : (chartBasis b _).toMatrix B =
      LinearMap.toMatrix (stdBasis M) (stdBasis M) L.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    simp only [stdBasis,Pi.basisFun_repr,Pi.basisFun_apply,← Module.Basis.equivFun_apply]
    change (chartBasis b _).equivFun (B j) i = L (Pi.single j 1) i
    rw [idc]
    have he := DFunLike.congr_fun h (chartBasis a x j)
    change L (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model a) x (chartBasis a x j)) =
      mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model b) (z.act k x) (B j) at he
    rw [LiftMeanDiagonal.chart_diff hM ha j] at he
    exact congrFun he.symm i
  have hv := (ofMetric g).change _ (chartBasis b _) B
  rw [eq,LinearMap.det_toMatrix] at hv
  have hm : Geometry.gram g _ B = Geometry.gram g x (chartBasis a x) := by
    ext i j
    exact hg k x _ _
  rw [rhoChart _ ha,rhoChart _ hb,← hv]
  exact congrArg (fun A => Real.sqrt (Matrix.det A)) hm

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma metricImage (hM : Closed M) {g : RiemannianMetric M} (hg : IsInvariant z g)
    (ν : Sobolev.DensityMeasure (ofMetric g)) (k : K.G) (a b : M)
    (s : Set M) (hs : MeasurableSet s) (ha : s ⊆ chartDomain a)
    (hb : MapsTo (z.act k) s (chartDomain b)) : ν.μ (z.act k '' s) = ν.μ s := by
  let F := localAction z k a b
  let e := (baseEquiv z k).toHomeomorph
  have hm : MeasurableSet (z.act k '' s) := e.measurableEmbedding.measurableSet_image' hs
  have eq (x) (hx : x ∈ s) : F (Sobolev.chart a x) = Sobolev.chart b (z.act k x) := by
    simp only [F,localAction,Function.comp_apply,(Sobolev.chart a).left_inv (ha hx)]
  have im : Sobolev.chart b '' (z.act k '' s) = F '' (Sobolev.chart a '' s) := by
    rw [image_image,image_image]
    exact Set.EqOn.image_eq fun x hx => (eq x hx).symm
  have inj : InjOn F (Sobolev.chart a '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [eq x hx,eq y hy] at h
    exact congrArg _ (e.injective ((Sobolev.chart b).injOn (hb hx) (hb hy) h))
  have der : ∀ u ∈ Sobolev.chart a '' s, HasFDerivWithinAt F
      (fderiv ℝ F u) (Sobolev.chart a '' s) u := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (localDiff hM k (ha hx) (hb hx))).hasFDerivAt.hasFDerivWithinAt
  have me := measurableImage (openTarget hM) a s hs ha
  rw [Equivariant.Energy.chart_measure hM ν b _ hm hb.image_subset,
    Equivariant.Energy.chart_measure hM ν a s hs ha,im,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me der inj]
  apply setLIntegral_congr_fun me
  rintro _ ⟨x,hx,rfl⟩
  unfold D01_02.Density.weight
  dsimp only
  rw [eq x hx,(Sobolev.chart b).left_inv (hb hx),(Sobolev.chart a).left_inv (ha hx),
    ← ENNReal.ofReal_mul (abs_nonneg _),jacobianMetric hM hg k (ha hx) (hb hx)]

lemma volumePreserved (hM : Closed M) {g : RiemannianMetric M} (hg : IsInvariant z g)
    (ν : Sobolev.DensityMeasure (ofMetric g)) (k : K.G) :
    MeasurePreserving (z.act k) ν.μ ν.μ := by
  let _ := hM.1
  let e := (baseEquiv z k).toHomeomorph
  let W := fun b : M => chartDomain b ∩ e.symm ⁻¹' chartDomain (e.symm b)
  have ho (b) : IsOpen (W b) := (isOpen_extChartAt_source b).inter
    ((isOpen_extChartAt_source _).preimage e.symm.continuous)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x,mem_extChartAt_source _⟩)
  refine ⟨e.continuous.measurable,Measure.ext_of_biUnion_eq_univ t.countable_toSet
    (Set.eq_univ_of_forall fun x => ht (mem_univ x)) ?_⟩
  intro b _
  ext s hs
  have hm := hs.inter (ho b).measurableSet
  have em : Measurable (z.act k) := e.continuous.measurable
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,Measure.map_apply em hm]
  have h := metricImage hM hg ν k (e.symm b) b (e ⁻¹' (s ∩ W b)) (hm.preimage e.continuous.measurable)
    (fun x hx => by simpa using (show e.symm (e x) ∈ chartDomain (e.symm b) from hx.2.2))
    (fun _ hx => hx.2.1)
  change ν.μ (e '' (e ⁻¹' (s ∩ W b))) = _ at h
  rw [Set.image_preimage_eq _ e.surjective] at h
  exact h.symm

lemma invariantPairExists (hM : Closed M) (a : LinearAction z D)
    {g : RiemannianMetric M} (hg : IsInvariant z g) :
    ∃ (ν : Sobolev.DensityMeasure (ofMetric g)) (h : D.Metric), InvariantPair a ν h := by
  let _ := hM.1
  obtain ⟨ν⟩ := existsMeasure (ofMetric g) (openTarget hM)
    (fun ha hb => rho_change _ ha hb)
  obtain ⟨h,hh⟩ := invariantFiberMetric hM a
  refine ⟨ν,h,fun k u v => ?_⟩
  unfold Sobolev.l2Pair
  rw [Measure.restrict_univ,← (volumePreserved hM hg ν k).integral_comp
    (baseEquiv z k).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [translates a k u x,translates a k v x]
  exact hh k x _ _
end Volume

end IndexGeometry.GEO12.ProductOrderReduction
end

noncomputable section
namespace IndexGeometry.GEO12.ProductOrderReduction
open JointExpansions.AN19 MeasureTheory Set TopologicalSpace Filter Topology
open Psi LiftBundleGeometry LiftAveraging LiftAveraging.Parameter LocalCalculus
open LiftMeanCoordinate LiftMeanKernel LiftMeanDiagonal
open Coordinate CompactSymbolTransform AmplitudeReduction Change
open private Germ Germ.add Germ.sum Germ.atPoint germ_of_classical zeroGerm
  shrink shrink_eval liftGerm classical_of_germs diagonalSmooth
  restrictRealized restrictLeft expSub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
/-! The existing principal mean theorem has order one. For real orders we
use uniform estimates for the transformed amplitudes, and identify the
top homogeneous term by the order drop in the first remainder. -/
section Scalar
variable {n : ℕ} {U V : Opens (E n)} {r : ℝ}

lemma diagonalGerm {p b : Amplitude n} {χ : E n → ℂ} {N : Kernel V}
    (hp : ClassicalAmplitude V r p) (hn : IsAmplitudeKernel p N)
    (hh : HomogeneousOn V r (Equivariant.LocalAverage.diagonal b))
    (hχ : SymbolCutoff χ) (he : IsAmplitude V (r-1) (fun w => p w - χ w.2.2 * b w))
    {x} (hx : x ∈ V) (ξ : E n) : Germ N r x ξ (b (x,x,ξ)) := by
  obtain ⟨B,hB,hxB,hsub⟩ := exists_compact_between (isCompact_singleton (x := x)) V.isOpen
    (singleton_subset_iff.mpr hx)
  let W : Opens (E n) := ⟨interior B,isOpen_interior⟩
  have hw : closure (W : Set _) ⊆ B := closure_minimal interior_subset hB.isClosed
  obtain ⟨a,⟨L,⟨h,eq⟩,hl⟩,hd,hc⟩ := local_left_of_amplitude (tensorDetermines n) hp.1 hn
    (W := W) (hB.of_isClosed_subset isClosed_closure hw) (hw.trans hsub)
    (Equivariant.LocalAverage.diagonal p) (fun _ _ _ => rfl)
  have hl' : shrink h N = L := by ext φ; rw [shrink_eval,eq]
  have hg : PrincipalHomogeneous W r a (Equivariant.LocalAverage.diagonal b) := by
    refine Equivariant.LocalAverage.identify (fun y hy => hh y (h hy)) ?_ hd (hc hp)
    intro y hy
    have hy' := singleton_subset_iff.mpr (show y ∈ (V : Set _) from h hy)
    obtain ⟨C,_,e⟩ := he.2.2 _ hy' isCompact_singleton _ hy' isCompact_singleton 0 0 0
    obtain ⟨R,hR⟩ := hχ.2.2
    refine ⟨C,R,fun ζ hζ => ?_⟩
    have h0 : coords (0 : MI n) = [] := by simp [coords]
    simpa [Equivariant.LocalAverage.diagonal,h0,partials,hR ζ hζ] using e y rfl y rfl ζ
  obtain ⟨ψ,c,hex,ec⟩ := hg
  exact ⟨W,L,hxB rfl,⟨h,eq⟩,hl' ▸ restrictRealized h ⟨p,hp.1,hn⟩,
    a,ψ,c,hl,hex,fun _ => (ec x (hxB rfl) ξ ‹ξ ≠ 0›).symm⟩

lemma kernelTransport {F : E n → E n} {c b : E n → ℂ} (hf : Patch V F) (hi : InjOn F V)
    {v u : TestSpace V} {v' u' : TestSpace U}
    (hv : Moves F (fun y => c y / jacC F y) v v') (hu : Moves F b u u')
    {d : Sym n} {A : Kernel U} {B : Kernel V}
    (ha : IsAmplitudeKernel (KernelLimit.left d) A)
    (hb : IsAmplitudeKernel (movedAmp F c b d) B)
    (hd : IsAmplitude V r (movedAmp F c b d)) :
    A (productTest v' u') = B (productTest v u) := by
  rw [movedAmp_eq] at hb hd
  obtain ⟨Y,hY,lim⟩ := controlled_limit hf hd
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  rw [(KernelLimit.distributionLimit hd).unique hb hY]
  refine tendsto_nhds_unique (ha χ hχ _) ((lim χ hχ _).1.congr' ?_)
  apply Eventually.of_forall
  intro ε
  dsimp only
  rw [move_pair hf hi hv hu]
  apply congrArg (fun f => kernelPairing f (productTest v u))
  funext z
  simp only [original,movedSmooth,cutoffKernel,KernelLimit.left,inverseFourier]
  rw [mul_left_comm (factor F c b z)]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

open scoped ContDiff
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [SecondCountableTopology G] in
lemma averageAmplitude {P Q : G → Amplitude n} {χ : E n → ℂ}
    (hp : UniformAmplitude V r P) (hcl : ClassicalAmplitude V r (fun w => ∫ g, P g w ∂μ))
    (hχ : SymbolCutoff χ) (hs : SmoothFamily (punctured V) Q)
    (hh : ∀ g, HomogeneousOn V r (Equivariant.LocalAverage.diagonal (Q g)))
    (hr : UniformAmplitude V (r-1) (fun g w => P g w - χ w.2.2 * Q g w))
    {N : Kernel V} (hn : IsAmplitudeKernel (fun w => ∫ g, P g w ∂μ) N)
    {x} (hx : x ∈ V) (ξ : E n) : Germ N r x ξ (∫ g, Q g (x,x,ξ) ∂μ) := by
  refine diagonalGerm (b := fun w => ∫ g, Q g w ∂μ) hcl hn ?_ hχ ?_ hx ξ
  · intro y hy η hη t ht
    have H := fun g => hh g y hy η hη t ht
    unfold Equivariant.LocalAverage.diagonal at *
    simp_rw [H,integral_smul]
  · apply amplitude_congr (mean_amplitude μ V.isOpen hr)
    intro w hw
    have hq : Integrable (fun g => χ w.2.2 * Q g w) μ := by
      by_cases he : w.2.2 = 0
      · simp [he,show χ 0 = 0 from hχ.2.1.self_of_nhds]
      exact (hs.integrable μ (x := w) ⟨hw.1,hw.2.1,he⟩).const_mul _
    dsimp only
    rw [integral_sub (hp.1.integrable μ hw) hq,integral_const_mul]

lemma scalarMean {F : G → E n → E n} {c b : G → E n → ℂ}
    (hf : ∀ g, Patch V (F g)) (hm : ∀ g, MapsTo (F g) V U)
    (hi : ∀ g, InjOn (F g) V) (jf : Joint V F)
    (hc : Reg (V : Set _) c) (hb : Reg (V : Set _) b)
    {L : Kernel U} {d : Sym n} (hl : HasLeftSymbol r L d)
    {χ : E n → ℂ} {q : ℕ → Sym n} (hq : ClassicalExpansion U r d χ q)
    {x} (hx : x ∈ V) (ξ : E n) :
    ∃ (N : Kernel V) (l : ℂ), Germ N r x ξ l ∧
      (ξ ≠ 0 → Mean μ (fun g => c g x * b g x * q 0 (F g x,dualInv (fderiv ℝ (F g) x) ξ)) l) ∧
      ∀ v u : TestSpace V, ∃ v' u' : G → TestSpace U,
        (∀ g, Moves (F g) (fun y => c g y / jacC (F g) y) v (v' g) ∧
          Moves (F g) (b g) u (u' g)) ∧
        Mean μ (fun g => L (productTest (v' g) (u' g))) (N (productTest v u)) := by
  obtain ⟨_,A,ha,k,hk,ek⟩ := hl
  let _ := nonempty_of_isProbabilityMeasure μ
  have geom := geometry_of hf jf
  have hw := geom.weight hc hb
  let P := fun g => movedAmp (F g) (c g) (b g) d
  let Q := fun j g => movedAmp (F g) (c g) (b g) (q j)
  have hp : UniformAmplitude V r P := uniform_weighted geom hw hm hq.1
  have hs (j) : SmoothFamily (punctured V) (Q j) := (reg_hom geom hw hm (hq.2.2.1 j).2).family
  have hom (j : ℕ) (g : G) (y) (hy : y ∈ V) (z) (hz : z ∈ V) (η : E n) (he : η ≠ 0)
      (t : ℝ) (ht : 0 < t) : Q j g (y,z,t • η) = (t ^ (r - j) : ℝ) • Q j g (y,z,η) :=
    pull_homogeneous (hf g) (hm g) (hq.2.2.1 j).1 (LiftMeanCoordinate.weight F c b g)
      (z := (y,z)) ⟨hy,hz⟩ he ht
  have rem := uniform_remainder geom hw hm hq
  have cl := mean_classical μ V.isOpen hp hq.2.1 Q hs hom rem
  obtain ⟨N,hn,_⟩ := KernelLimit.distributionLimit cl.1
  have hr := rem 1 Nat.one_pos
  simp only [Nat.cast_one,Finset.sum_range_one] at hr
  have gn := averageAmplitude μ hp cl hq.2.1 (hs 0)
    (fun g y hy η he t ht => by simpa [Equivariant.LocalAverage.diagonal] using hom 0 g y hy y hy η he t ht) hr hn hx ξ
  let R := fun g => movedSmooth (F g) (c g) (b g) k
  have hj : SmoothFamily (kernelDomain V) R := geom.smooth hc hb hm hk
  let S := ProperCalculus.smoothKernel V (fun z => ∫ g, R g z ∂μ)
  have sk : IsSmoothingKernel S :=
    ⟨_,mean_smooth μ hj,ProperCalculus.smoothKernel_apply (mean_smooth μ hj)⟩
  obtain ⟨cs,ps⟩ := Bolker.smooth_classical sk r
  have gs : Germ S r x ξ 0 := germ_of_classical cs hx
    (fun he _ hv => hv.unique (ps (x,ξ) hx) he)
  have hsum := Germ.add gn gs
  rw [add_zero] at hsum
  refine ⟨_,_,hsum,?_,?_⟩
  · intro hξ
    have eq (g) : Q 0 g (x,x,ξ) = c g x * b g x * q 0 (F g x,dualInv (fderiv ℝ (F g) x) ξ) := by
      have nz := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (diag_ne (hf g) hx))
      simp [Q,movedAmp,weighted,coord,base,density,jac,meanDF_diag,nz]
    simp_rw [← eq]
    exact ⟨(hs 0).integrable μ (x := (x,x,ξ)) ⟨hx,hx,hξ⟩,rfl⟩
  intro v u
  choose v' hv using fun g => moves_output (hf g) (hm g) (hi g) (hc.smooth g) v
  choose u' hu using fun g => moves_exists (hf g) (hm g) (hi g) (hb.smooth g) u
  choose Y hy using fun g => (KernelLimit.distributionLimit (component_amp hp g)).exists
  refine ⟨v',u',fun g => ⟨hv g,hu g⟩,?_⟩
  let φ : KernelTest V := productTest v u
  have ev (g) : L (productTest (v' g) (u' g)) = Y g φ + kernelPairing (R g) φ := by
    have e : L (productTest (v' g) (u' g)) - A (productTest (v' g) (u' g)) = _ := ek _
    rw [kernelTransport (hf g) (hi g) (hv g) (hu g) ha (hy g) (component_amp hp g),
      move_pair (hf g) (hi g) (hv g) (hu g)] at e
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  obtain ⟨ia,ea⟩ := kernel_mean μ hp hy hn φ
  obtain ⟨ib,eb⟩ := pairing_mean μ (f := R) (V := V) (hj.joint []) φ
  simp_rw [ev]
  refine ⟨ia.add ib,?_⟩
  rw [integral_add ia ib,ea,eb]
  exact congrArg (N φ + ·) (ProperCalculus.smoothKernel_apply (mean_smooth μ hj) φ)
end Scalar

/-! Split the Haar integral into integrals supported on compact sets
of parameters admitting common coordinate neighborhoods. -/
section Cover
open BundleCalculus
variable {G : Type} [MeasurableSpace G] {n : ℕ} {W : Opens (E n)} {x ξ : E n}
    {r : ℝ} {μ ν : Measure G} {p : TestSpace W → TestSpace W → G → ℂ} {f : G → ℂ}

/-- Local kernel pairings, stable under further restriction of the test domain. -/
def AverageAt (r : ℝ) (x ξ : E n) (μ : Measure G) (f : G → ℂ)
    (p : TestSpace W → TestSpace W → G → ℂ) : Prop :=
  ∃ (A : Opens (E n)) (_ : x ∈ A) (h : A ≤ W) (N : Kernel A) (l : ℂ),
    Germ N r x ξ l ∧ (ξ ≠ 0 → Mean μ f l) ∧
    ∀ u v : TestSpace A, Mean μ (p (extendTest h u) (extendTest h v)) (N (productTest u v))

lemma restrictGerm {A : Opens (E n)} (ha : A ≤ W) (hx : x ∈ A)
    {N : Kernel W} {l : ℂ} (hg : Germ N r x ξ l) : Germ (shrink ha N) r x ξ l := by
  obtain ⟨U,L,hu,⟨hs,e⟩,hr,d,χ,q,hd,hq,hv⟩ := hg
  have i : U ⊓ A ≤ U := inf_le_left
  have j : U ⊓ A ≤ A := inf_le_right
  refine ⟨U ⊓ A,shrink i L,⟨hu,hx⟩,⟨j,?_⟩,restrictRealized i hr,d,χ,q,restrictLeft i hd,expSub i hq,hv⟩
  intro φ
  rw [shrink_eval,shrink_eval]
  exact e (extendKernelTest i φ)

lemma AverageAt.plus (hu : AverageAt r x ξ μ f p) (hv : AverageAt r x ξ ν f p) :
    AverageAt r x ξ (μ+ν) f p := by
  obtain ⟨U,hx,i,L,c,h,g,l⟩ := hu
  obtain ⟨V,hy,j,N,d,k,m,n⟩ := hv
  have he : x ∈ U ⊓ V := ⟨hx,hy⟩
  have a : U ⊓ V ≤ U := inf_le_left
  have b : U ⊓ V ≤ V := inf_le_right
  refine ⟨_,he,a.trans i,_,_,Germ.add (restrictGerm a he h) (restrictGerm b he k),
    fun t => (g t).addMeasure (m t),?_⟩
  intro u v
  erw [add_apply,shrink_eval,shrink_eval]
  exact (l (extendTest a u) (extendTest a v)).addMeasure (n (extendTest b u) (extendTest b v))

lemma averageZero (hx : x ∈ W) : AverageAt r x ξ 0 f p := by
  refine ⟨W,hx,le_rfl,_,_,zeroGerm hx r ξ,fun _ => ⟨integrable_zero_measure,by simp⟩,?_⟩
  exact fun u v => ⟨integrable_zero_measure,by simp; rfl⟩

lemma averageSubset (hx : x ∈ W) [IsFiniteMeasure μ] {s : Set G} (hs : MeasurableSet s)
    (h : ∀ (τ : Measure s) [IsProbabilityMeasure τ] (w : ℂ),
      AverageAt r x ξ τ (fun t => w * f t) (fun u v t => w * p u v t)) :
    AverageAt r x ξ (μ.restrict s) f p := by
  by_cases he : μ s = 0
  · rw [Measure.restrict_eq_zero.mpr he]; exact averageZero hx
  let ρ := μ.comap (Subtype.val : s → G)
  let τ := (μ s)⁻¹ • ρ
  have hfin := measure_ne_top μ s
  have eq : μ s • τ = ρ := by rw [show τ = _ from rfl,smul_smul,ENNReal.mul_inv_cancel he hfin,one_smul]
  let _ : IsProbabilityMeasure τ := by
    constructor
    change (μ s)⁻¹ * μ.comap (Subtype.val : s → G) univ = 1
    rw [(MeasurableEmbedding.subtype_coe hs).comap_apply]
    simpa using ENNReal.inv_mul_cancel he hfin
  let w := ((μ s).toReal : ℂ)
  have hn : w ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨he,hfin⟩)
  have tr {a : G → ℂ} {c : ℂ} (ha : Mean τ (fun y => w * a y) c) :
      Mean (μ.restrict s) a c := by
    constructor
    · apply (integrableOn_iff_comap_subtypeVal hs).mpr
      change Integrable _ ρ
      rw [← eq]
      apply Integrable.smul_measure _ hfin
      simpa [← mul_assoc,hn,Function.comp_def] using ha.1.const_mul w⁻¹
    · rw [ha.2,integral_const_mul,← integral_subtype_comap hs]
      change _ = ∫ y : s, a y ∂ρ
      rw [← eq,integral_smul_measure _ (μ s),Complex.real_smul]
  obtain ⟨A,hA,i,L,c,hl,hc,hp⟩ := h τ w
  exact ⟨A,hA,i,L,c,hl,fun hy => tr (hc hy),fun u v => tr (hp u v)⟩

lemma averageCover [TopologicalSpace G] [CompactSpace G] [T2Space G] [BorelSpace G]
    [IsFiniteMeasure μ] (hx : x ∈ W)
    (h : ∀ g : G, ∃ s : Set G, IsClosed s ∧ g ∈ interior s ∧
      ∀ (τ : Measure s) [IsProbabilityMeasure τ] (w : ℂ),
        AverageAt r x ξ τ (fun t => w * f t) (fun u v t => w * p u v t)) :
    AverageAt r x ξ μ f p := by
  classical
  choose s hs ho hp using h
  obtain ⟨I,hi⟩ := isCompact_univ.elim_finite_subcover _ (fun g => isOpen_interior (s := s g))
    (fun g _ => mem_iUnion.mpr ⟨g,ho g⟩)
  have aux (J : Finset G) (ρ : Measure G) [IsFiniteMeasure ρ]
      (hρ : ∀ᵐ g ∂ρ, ∃ i ∈ J, g ∈ s i) : AverageAt r x ξ ρ f p := by
    induction J using Finset.induction_on generalizing ρ with
    | empty =>
      have h0 : ρ = 0 := by simpa using hρ
      rw [h0]; exact averageZero hx
    | @insert i J _ ih =>
      rw [← Measure.restrict_add_restrict_compl (μ := ρ) (hs i).measurableSet]
      apply (averageSubset hx (hs i).measurableSet (hp i)).plus
      apply ih
      filter_upwards [ae_restrict_of_ae hρ,ae_restrict_mem (hs i).measurableSet.compl] with g hg hn
      obtain ⟨j,hj,hg⟩ := hg
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun e => hn (e ▸ hg)),hg⟩
  apply aux I
  exact .of_forall fun g => (mem_iUnion₂.mp (hi (mem_univ g))).imp fun _ e =>
    ⟨e.1,interior_subset e.2⟩
end Cover

open BundleProductKernel BundleCalculus
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
variable {M : Manifold} {D : SmoothBundle M ℂ} {K : CompactGroup} {z : BaseAction K M}
    {r : ℝ} {C : Presentation D D} {i k : C.atlas.Index}

structure ExpansionAt {n : ℕ} {B : Opens (E n)} (r : ℝ) (L : Kernel B) (y : E n) where
  U : Opens (E n)
  sub : U ≤ B
  inside : y ∈ U
  d : Sym n
  χ : E n → ℂ
  q : ℕ → Sym n
  left : HasLeftSymbol r (shrink sub L) d
  classical : ClassicalExpansion U r d χ q

lemma expansionAt {n : ℕ} {B : Opens (E n)} {y : E n} {L : Kernel B}
    (hc : IsClassicalPsi r L) (hy : y ∈ B) : Nonempty (ExpansionAt r L y) := by
  obtain ⟨W,hw,d,⟨N,⟨h,e⟩,hn⟩,χ,q,hq⟩ := hc.2 y hy
  have he : shrink h L = N := by ext φ; rw [shrink_eval,e]
  exact ⟨W,h,hw,d,χ,q,he.symm ▸ hn,hq⟩

lemma ExpansionAt.principal {n : ℕ} {B : Opens (E n)} {y : E n} {L : Kernel B}
    (t : ExpansionAt r L y) {x : E n} (hx : x ∈ t.U) (η : E n) :
    PrincipalAt L r x η (t.q 0 (x,η)) :=
  ⟨t.U,t.d,t.q 0,hx,⟨_,⟨t.sub,fun φ => (shrink_eval t.sub L φ).symm⟩,t.left⟩,
    ⟨t.χ,t.q,t.classical,fun _ _ _ _ => rfl⟩,rfl⟩

section Entries
variable {s : Set K.G} [CompactSpace s] [MeasurableSpace K.G] [BorelSpace K.G]
    {A : Opens (E M.dim)} (a : LinearAction z D)

lemma entryMean (hw : ∀ g ∈ s, Window C C z g i k A)
    (hp : ∀ g ∈ s, Patch A (shift C z C i k g))
    {y} {L : Kernel (patch C.atlas k)} (t : ExpansionAt r L y)
    (hm : ∀ g ∈ s, MapsTo (shift C z C i k g) A t.U)
    (u v c d : Fin D.rank) {x} (hx : x ∈ A) (ξ : E M.dim) (μ : Measure s)
    [IsProbabilityMeasure μ] (w : ℂ) :
    ∃ (N : Kernel A) (l : ℂ), Germ N r x ξ l ∧
      (ξ ≠ 0 → Mean μ (fun g => w * term C a a i k u v c d (t.q 0) x ξ g) l) ∧
      ∀ (p q : TestSpace A) (P Q : s → TestSpace (patch C.atlas k)),
        (∀ g, tsupport (P g) ⊆ shift C z C i k g '' (A : Set _)) →
        (∀ g, tsupport (Q g) ⊆ shift C z C i k g '' (A : Set _)) →
        (∀ g y, y ∈ A → P g (shift C z C i k g y) =
          dstEntry C C a i k u c g y / jacC (shift C z C i k g) y * p y) →
        (∀ g y, y ∈ A → Q g (shift C z C i k g y) = srcEntry C C a i k v d g y * q y) →
        Mean μ (fun g => w * L (productTest (P g) (Q g))) (N (productTest p q)) := by
  let _ := smoothMul ℂ
  let F := shift C z C i k
  let B := srcEntry C C a i k v d
  let H := fun g y => w * dstEntry C C a i k u c g y
  have jf : Joint A (fun g : s => F g) := joint_sub (f := F) fun g hg x hx =>
    shift_smooth C z C i k (hw g hg).closed ((hw g hg).valid x hx)
  have rb : Reg (A : Set _) (fun g : s => B g) := by
    have h : ∀ g ∈ s, ∀ y ∈ A, JointAt B g y := fun g hg y hy =>
      src_smooth C C a i k (hw g hg).closed ((hw g hg).valid y hy) v d
    exact ⟨A.isOpen,fun g y hy => (h g g.property y hy).slice.contDiffWithinAt,joint_sub h⟩
  have rh : Reg (A : Set _) (fun g : s => H g) := by
    have h : ∀ g ∈ s, ∀ y ∈ A, JointAt H g y := fun g hg y hy =>
      contMDiffAt_const.mul (dst_smooth C C a i k (hw g hg).closed ((hw g hg).valid y hy) u c)
    exact ⟨A.isOpen,fun g y hy => (h g g.property y hy).slice.contDiffWithinAt,joint_sub h⟩
  obtain ⟨N,l,gn,top,tests⟩ := scalarMean μ (F := fun g : s => F g)
    (fun g => hp g g.property) (fun g => hm g g.property) (fun g => (hw g g.property).inj)
    jf rh rb t.left t.classical hx ξ
  refine ⟨N,l,gn,fun hn => ?_,?_⟩
  · simpa only [LiftMeanDiagonal.term,H,B,F,mul_assoc] using top hn
  intro p q P Q hP hQ eP eQ
  obtain ⟨p',q',e,h⟩ := tests p q
  have eq (g : s) := paired L t.sub w (F g) (dstEntry C C a i k u c g) (B g)
    p q _ _ (e g).1 (e g).2 _ _ (hP g) (hQ g) (eP g) (eQ g)
  simp_rw [eq] at h
  exact h
end Entries

/-! Convert the scalar calculation back to bundle frames. -/
section Diagonal
variable (a : LinearAction z D) {Q : Action D D} {σ : Symbol D D}
    {L : BundleKernel C.src C.dst} {P : BundleCalculus.Field C.atlas D.rank D.rank}
    (u v : Fin D.rank)

lemma frameSum (hM : Closed M) (ht : Psi.Leading r L P) (hr : Represents C P σ)
    {x : M} (hx : C.base x ∈ (C.atlas.chart i).source) {ξ : Cotangent M x} (hn : ξ ≠ 0)
    {y} (t : ∀ c d, ExpansionAt r (L.val k k c d) y)
    (g : K.G) (hv : Valid C z C i k g (chartMap C i x))
    (hw : ∀ c d, shift C z C i k g (chartMap C i x) ∈ (t c d).U) :
    orbit C a a i u v σ x ξ g =
      ∑ c, ∑ d, term C a a i k u v c d ((t c d).q 0) (chartMap C i x) (covector C i x ξ) g := by
  let p := z.act g⁻¹ x
  let η := pushCov (z := z) g⁻¹ x ξ
  have hy : C.base p ∈ (C.atlas.chart k).source := by
    have h := hv.2
    unfold movedPoint chartMap at h
    rwa [back_chart C i hx] at h
  have he : η ≠ 0 := push_ne _ _ hn
  let w := a.map g⁻¹ x ((D.coord (C.center i) x).symm (Pi.single v 1))
  have eq (c d) : (t c d).q 0 (chartMap C k p,covector C k p η) =
      P k (chartMap C k p,covector C k p η) c d := by
    have h := hw c d
    rw [shift_chart C z i k g hx] at h
    exact (ht.2 k _ ((C.atlas.chart k).map_source hy) _ (covector_ne C k he) c d _).mp
      ((t c d).principal h _)
  unfold orbit
  rw [inv_frame C a i,Translation.expand g (C.center k)]
  apply Finset.sum_congr rfl
  intro c _
  have H : D.coord (C.center k) p (σ p η w) =
      Matrix.toLin' (P k (chartMap C k p,covector C k p η)) (D.coord (C.center k) p w) :=
    hr k p hy η he w
  change Translation.matrix _ _ _ _ _ _ _ * D.coord (C.center k) p (σ p η w) c = _
  rw [H,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold LiftMeanDiagonal.term
  rw [shift_dual C z i k hM g hx hy,shift_chart C z i k g hx,eq c d]
  unfold dstEntry srcEntry movedPoint chartMap
  rw [back_chart C i hx]
  unfold Translation.matrix w p η
  ring

lemma testedSum {A : Opens (E M.dim)} (ha : Acts C L Q) (g : K.G)
    (hw : Window C C z g i k A) (h : A ≤ patch C.atlas i) (p q : TestSpace A) :
    ∃ R S : Tests C.atlas k D.rank,
      (∀ c, tsupport (R c) ⊆ shift C z C i k g '' (A : Set _)) ∧
      (∀ d, tsupport (S d) ⊆ shift C z C i k g '' (A : Set _)) ∧
      (∀ c y, y ∈ A → R c (shift C z C i k g y) = dstEntry C C a i k u c g y /
        jacC (shift C z C i k g) y * p y) ∧
      (∀ d y, y ∈ A → S d (shift C z C i k g y) = srcEntry C C a i k v d g y * q y) ∧
      readTest C i u (extendTest h p) (conjugate a a Q (injectTest C i v (extendTest h q)) g) =
        ∑ c, ∑ d, L.val k k c d (productTest (R c) (S d)) := by
  obtain ⟨R,hR,er,ev⟩ := output_change a hw _ (translates a g) u (extendTest h p) p.tsupport_subset
  obtain ⟨S,hS,es,eu⟩ := input_change a hw _ (translates a g⁻¹) v (extendTest h q) q.tsupport_subset
  refine ⟨R,S,hR,hS,er,es,?_⟩
  unfold conjugate
  rw [ev,← eu,map_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => read_entry ha c d _ _

variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

lemma diagonalMean (hM : Closed M) (ha : Acts C L Q) (hl : ClassicalKernel r L)
    (ht : Psi.Leading r L P) (hr : Represents C P σ)
    {x : M} (hx : C.base x ∈ (C.atlas.chart i).source) (ξ : Cotangent M x) :
    AverageAt r (chartMap C i x) (covector C i x ξ) μ (orbit C a a i u v σ x ξ)
      (fun p q g => readTest C i u p (conjugate a a Q (injectTest C i v q) g)) := by
  let X := chartMap C i x
  have hx' : X ∈ patch C.atlas i := (C.atlas.chart i).map_source hx
  apply averageCover hx'
  intro g
  obtain ⟨k,hk⟩ := C.atlas.cover (C.base (movedPoint C z i g X))
  let F := shift C z C i k
  have hy : F g X ∈ patch C.atlas k := (C.atlas.chart k).map_source hk
  let t := fun c d => Classical.choice (expansionAt (hl.2 k c d) hy)
  let W : Opens (E M.dim) := ⟨⋂ c, ⋂ d, ((t c d).U : Set _),
    by apply isOpen_iInter_of_finite; intro c; apply isOpen_iInter_of_finite; exact fun d => (t c d).U.isOpen⟩
  have hW : F g X ∈ W := mem_iInter₂.mpr fun c d => (t c d).inside
  obtain ⟨s,A,hs,hg,hy',hw⟩ := windows C z i k hM (g := g) (x := X) ⟨hx',hk⟩ hW
  refine ⟨s,hs,hg,?_⟩
  intro τ prob w
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  have win (l) (h : l ∈ s) := (hw l h).1
  have sub : A ≤ patch C.atlas i := fun y h => ((win g (interior_subset hg)).valid y h).1
  have maps (c d) (l) (h : l ∈ s) : MapsTo (F l) A (t c d).U :=
    fun _ e => mem_iInter₂.mp ((hw l h).2.2 e) c d
  choose N l gn mn pair using fun c d => entryMean a win (fun j h => (hw j h).2.1)
    (t c d) (maps c d) u v c d hy' (covector C i x ξ) τ w
  refine ⟨A,hy',sub,_,_,Germ.sum hy' (fun c => Germ.sum hy' (gn c) Finset.univ) Finset.univ,?_,?_⟩
  · intro hn
    have he : ξ ≠ 0 := fun e => hn (by rw [e]; rfl)
    have e (j : s) := frameSum a u v hM ht hr hx he t j
      ((win j j.property).valid X hy') (fun c d => maps c d j j.property hy')
    simp_rw [e,Finset.mul_sum]
    exact Mean.sum fun c => Mean.sum fun d => mn c d hn
  intro p q
  choose R S hR hS eR eS eq using fun j : s => testedSum a u v ha j (win j j.property) sub p q
  have H := Mean.sum fun c => Mean.sum fun d => pair c d p q (fun j => R j c) (fun j => S j d)
    (fun j => hR j c) (fun j => hS j d) (fun j => eR j c) (fun j => eS j d)
  simp_rw [eq,Finset.mul_sum]
  erw [sum_apply]
  simp_rw [show ∀ c, (∑ d, N c d) (productTest p q) = ∑ d, N c d (productTest p q)
    from fun c => sum_apply _ _ _]
  exact H
end Diagonal

/-! Assemble the diagonal germs and the smooth off-diagonal kernel. -/
section Global
variable (a : LinearAction z D) [MeasurableSpace K.G] [BorelSpace K.G]
    (μ : Measure K.G) [IsProbabilityMeasure μ]
    {Q R : Action D D} {σ : Symbol D D} {L N : BundleKernel C.src C.dst}
    {P : BundleCalculus.Field C.atlas D.rank D.rank}

lemma averagedGerm (hM : Closed M) (ha : Acts C L Q) (hl : ClassicalKernel r L)
    (ht : Psi.Leading r L P) (hr : Represents C P σ)
    (he : IsMean μ (conjugated (translate a) (translate a) Q) R)
    (hj : JointOutput (conjugated (translate a) (translate a) Q)) (hn : Acts C N R)
    (u v : Fin D.rank) {x : M} (hx : C.base x ∈ (C.atlas.chart i).source)
    (ξ : Cotangent M x) :
    ∃ c, Germ (N.val i i u v) r (chartMap C i x) (covector C i x ξ) c ∧
      (ξ ≠ 0 → Mean μ (orbit C a a i u v σ x ξ) c) := by
  obtain ⟨A,_,sub,B,l,hb,hm,eval⟩ := diagonalMean a u v μ hM ha hl ht hr hx ξ
  have eq : shrink sub (N.val i i u v) = B := by
    apply KernelPairing.rectangle_ext
    intro p q
    erw [shrink_eval]
    refine Eq.trans ?_ (eval p q).2.symm
    exact (read_entry hn u v (extendTest sub p) (extendTest sub q)).symm.trans
      (read_mean C μ he hj (injectTest C i v (extendTest sub q)) i u (extendTest sub p))
  exact ⟨l,liftGerm sub (eq.symm ▸ hb),fun h => hm (covector_ne C i h)⟩

lemma averageInvariantSymbol (hM : Closed M) (hs : SymbolIntertwines a a σ)
    (hq : PrincipalSymbol r Q σ)
    (he : IsMean μ (conjugated (translate a) (translate a) Q) R)
    (hj : JointOutput (conjugated (translate a) (translate a) Q)) :
    PrincipalSymbol r R σ := by
  obtain ⟨C,L,P,ha,hl,ht,hr⟩ := hq
  obtain ⟨N,hn,ho⟩ := averageKernel a μ hM ha hl he hj
  have hc : ClassicalKernel r N := by
    refine ⟨ho,fun i u v => classical_of_germs (diagonalSmooth ho i u v) ?_⟩
    intro y hy
    obtain ⟨c,hc,_⟩ := averagedGerm a μ hM ha hl ht hr he hj hn u v (back_mem C i hy) 0
    unfold chartMap at hc
    rw [chart_back C i hy] at hc
    exact ⟨c,hc⟩
  obtain ⟨B,hB⟩ := BundleCalculus.principal hc
  refine ⟨C,N,B,hn,hc,hB,represents_mean C a a μ (σ := σ) ?_ ?_⟩
  · intro x ξ hξ w
    simp only [hs _ x ξ hξ w,LinearEquiv.symm_apply_apply]
    simp
  · intro i x hx ξ hξ u v
    obtain ⟨c,hc',hm⟩ := averagedGerm a μ hM ha hl ht hr he hj hn u v hx ξ
    have hz := covector_ne C i hξ
    have eq := (hB.2 i _ ((C.atlas.chart i).map_source hx) _ hz u v c).mp (Germ.atPoint hc' hz)
    exact eq ▸ hm hξ
end Global

lemma invariantQuantization (hM : Closed M) (a : LinearAction z D)
    {g : RiemannianMetric M} (hg : IsInvariant z g) (r : ℝ) :
    ∃ Q, PrincipalSymbol r Q (OrderChange.radial g D r) ∧ Intertwines a a Q := by
  let : MeasurableSpace K.G := borel K.G
  let : BorelSpace K.G := ⟨rfl⟩
  obtain ⟨Q,hq⟩ := Quantize.quantize hM (OrderChange.scalarSymbol g hM D r)
  obtain ⟨C,L,_,ha,_⟩ := id hq
  obtain ⟨R,er,hr,hj⟩ := averageAction a (probability K) hM ha
  exact ⟨R,averageInvariantSymbol a (probability K) hM (radialInvariant hg a r) hq hr hj,er⟩

theorem equivariantReduction : Spec.equivariantReduction := by
  intro M hM D T m P σ ep hp K z a b ei
  obtain ⟨g,hg⟩ := invariantMetric hM z
  obtain ⟨ν,h,hi⟩ := invariantPairExists hM a hg
  obtain ⟨Q,hq,he⟩ := invariantQuantization hM a hg ((1-m)/2)
  exact reduceFromHalf hM ep hp ei g hi hq he

end IndexGeometry.GEO12.ProductOrderReduction
end
