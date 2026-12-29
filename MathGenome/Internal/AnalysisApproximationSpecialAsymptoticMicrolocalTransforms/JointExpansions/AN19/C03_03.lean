import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartFourierSum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartRegularity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartOrder
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import Mathlib.MeasureTheory.Function.Jacobian

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ChartFourierSum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ChartOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ChartRegularity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ChartTransport
noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Parametrix
open BundleCalculus MicrolocalInverse
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}
  {x : A.Base} {i j k : A.Index}

private lemma trans_at (hx : x ∈ (A.chart j).source) :
    transition A i j (A.chart j x) = A.chart i x := by
  simp [transition, (A.chart j).left_inv hx]

private lemma in_overlap (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    overlap A i j ∈ 𝓝 (A.chart j x) := by
  have h := (A.chart j).map_source hj
  exact inter_mem ((A.chart j).open_target.mem_nhds h)
    (((A.chart j).symm.continuousAt h) ((A.chart i).open_source.mem_nhds
      (by rwa [(A.chart j).left_inv hj])))

private lemma diff_trans (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    DifferentiableAt ℝ (transition A i j) (A.chart j x) :=
  ((A.smooth i j).contDiffAt (in_overlap hi hj)).differentiableAt (by simp)

private lemma cot_unit (hi : x ∈ (A.chart i).source) (ξ : E n) :
    cotangentTransition A i i (A.chart i x) ξ = ξ := by
  have he : transition A i i =ᶠ[𝓝 (A.chart i x)] id := by
    filter_upwards [(A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)] with t ht
    exact (A.chart i).right_inv ht
  unfold cotangentTransition
  rw [trans_at hi, he.fderiv_eq, fderiv_id, ContinuousLinearMap.adjoint_id]
  rfl

private lemma cot_chain (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (hk : x ∈ (A.chart k).source) (ξ : E n) :
    cotangentTransition A i j (A.chart j x) (cotangentTransition A j k (A.chart k x) ξ) =
      cotangentTransition A i k (A.chart k x) ξ := by
  have he : transition A k j ∘ transition A j i =ᶠ[𝓝 (A.chart i x)] transition A k i := by
    filter_upwards [in_overlap hj hi] with t ht
    simp only [Function.comp_apply, transition, (A.chart j).left_inv
      (show (A.chart i).symm t ∈ (A.chart j).source from ht.2)]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [trans_at hi]; exact diff_trans hk hj) (diff_trans hj hi),
    trans_at hi] at hd
  unfold cotangentTransition
  rw [trans_at hj, trans_at hk, trans_at hk, ← hd, ContinuousLinearMap.adjoint_comp]
  rfl

theorem covectorOfChart (hi : x ∈ (A.chart i).source) {ξ : E n} (hξ : ξ ≠ 0) :
    ∃ p : PuncturedCotangent A, ∃ h : p.val.1 ∈ (A.chart i).source,
      p.val.1 = x ∧ p.val.2.coord i h = ξ := by
  let v : AtlasCovector A x :=
    { coord := fun j _ => cotangentTransition A j i (A.chart i x) ξ
      glue := fun j k hj hk => (cot_chain hj hk hi ξ).symm }
  have hv : ∀ j h, v.coord j h ≠ 0 := by
    intro j hj hz
    have hc := cot_chain hi hj hi ξ
    rw [cot_unit hi, show cotangentTransition A j i (A.chart i x) ξ = 0 from hz] at hc
    exact hξ (hc.symm.trans (map_zero _))
  exact ⟨⟨⟨x,v⟩,hv⟩, hi, rfl, cot_unit hi ξ⟩

theorem coneChart_reflect {G : Set (PuncturedCotangent A)} (p : PuncturedCotangent A)
    (hp : p.val.1 ∈ (A.chart i).source)
    (h : (A.chart i p.val.1, p.val.2.coord i hp) ∈ coneChart A G i) : p ∈ G := by
  obtain ⟨⟨⟨y,w⟩,hw⟩, hg, hy, he⟩ := h
  obtain ⟨⟨x,v⟩,hv⟩ := p
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  have hxy : x = y := (A.chart i).injOn hp hy he₁
  subst y
  have hvw : v = w := by
    cases v with | mk f hf =>
      cases w with | mk g hg' =>
        change f i hp = g i hp at he₂
        have hfg : f = g := by
          funext j hj
          rw [hf j i hj hp, hg' j i hj hp, he₂]
        subst g
        rfl
  subst w
  exact hg

/-- A finite selection of cones suffices in every direction over a whole
base neighborhood. This also allows an empty unit sphere. -/
theorem finiteDirections {ι : Type} (G : ι → Set (PuncturedCotangent A))
    (ho : ∀ a, BundleOpenCone A (G a))
    (hc : ∀ p : PuncturedCotangent A, p.val.1 = x → ∃ a, p ∈ G a) :
    ∃ U : Set A.Base, IsOpen U ∧ x ∈ U ∧ ∃ s : Finset ι,
      ∀ p : PuncturedCotangent A, p.val.1 ∈ U → ∃ a ∈ s, p ∈ G a := by
  obtain ⟨i,hi⟩ := A.cover x
  let T := ({A.chart i x} : Set (E n)) ×ˢ Metric.sphere (0 : E n) 1
  have hT : IsCompact T := isCompact_singleton.prod (isCompact_sphere _ _)
  let W := fun a => coneChart A (G a) i
  have hW : T ⊆ ⋃ a, W a := by
    rintro ⟨t,ξ⟩ ⟨ht,hξ⟩
    change t = A.chart i x at ht
    have hn : ξ ≠ 0 := by
      intro hz
      simp [hz] at hξ
    obtain ⟨p,hp,hx,he⟩ := covectorOfChart hi hn
    obtain ⟨a,ha⟩ := hc p hx
    exact Set.mem_iUnion.mpr ⟨a,p,ha,hp,Prod.ext (ht.trans (congrArg _ hx.symm)) he.symm⟩
  obtain ⟨s,hs⟩ := hT.elim_finite_subcover W (fun a => (ho a i).1) hW
  obtain ⟨u,v,hu,_,hxu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : E n) 1) (isOpen_biUnion fun a _ => (ho a i).1) hs
  refine ⟨(A.chart i).source ∩ (A.chart i) ⁻¹' u, (A.chart i).isOpen_inter_preimage hu,
    ⟨hi,hxu rfl⟩,s,?_⟩
  intro p hp
  let ξ := p.val.2.coord i hp.1
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr (p.property i hp.1)
  have hξ : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : E n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hw := huv (show (A.chart i p.val.1, ‖ξ‖⁻¹ • ξ) ∈ u ×ˢ v from ⟨hp.2,hv hξ⟩)
  obtain ⟨a,ha,hw'⟩ := Set.mem_iUnion₂.mp hw
  have hd := ((ho a i).2 _ hw').2.2 ‖ξ‖ hn
  dsimp only at hd
  rw [smul_inv_smul₀ hn.ne'] at hd
  exact ⟨a,ha,coneChart_reflect p hp.1 hd⟩

/-- Each index retains both errors and their smoothing product laws. -/
structure InversePatch (m : ℝ) (P : BundleKernel D R) where
  G : Set (PuncturedCotangent A)
  cone : BundleOpenCone A G
  B : BundleKernel R D
  proper : Proper (-m) B
  left : BundleKernel D D
  right : BundleKernel R R
  errL : Error B P left
  errR : Error P B right
  rapid : ∀ w ∈ G, BundleRapidAt left w ∧ BundleRapidAt right w
  productsL : SmoothingProducts G left
  productsR : SmoothingProducts G right

variable {m : ℝ} {P : BundleKernel D R}

theorem neighborhoodInverses (micro : MicrolocalInverse.Expected.twoSided)
    (hP : Proper m P) (h : ∀ p : PuncturedCotangent A, p.val.1 = x → BundleEllipticAt m P p) :
    ∃ U : Set A.Base, IsOpen U ∧ x ∈ U ∧ ∃ s : Finset (InversePatch m P),
      ∀ p : PuncturedCotangent A, p.val.1 ∈ U → ∃ a ∈ s, p ∈ a.G := by
  apply finiteDirections (fun a : InversePatch m P => a.G) (fun a => a.cone)
  intro p hp
  obtain ⟨G,ho,hg,B,hb,_,L,F,hl,hf,hr,hs,ht⟩ := micro hP (h p hp)
  exact ⟨⟨G,ho,B,hb,L,F,hl,hf,hr,hs,ht⟩,hg⟩

/-- For a compact cutoff, one finite collection works on a neighborhood
of its entire support, including directions over the boundary. -/
theorem compactInverses (micro : MicrolocalInverse.Expected.twoSided)
    (hP : Proper m P) {K : Set A.Base} (hK : IsCompact K)
    (h : ∀ p : PuncturedCotangent A, p.val.1 ∈ K → BundleEllipticAt m P p) :
    ∃ U : Set A.Base, IsOpen U ∧ K ⊆ U ∧ ∃ s : Finset (InversePatch m P),
      ∀ p : PuncturedCotangent A, p.val.1 ∈ U → ∃ a ∈ s, p ∈ a.G := by
  classical
  choose U ho hx s hs using fun x : K => neighborhoodInverses (x := x.val) micro hP
    (fun p hp => h p (hp.symm ▸ x.property))
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U ho
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
  refine ⟨_,isOpen_biUnion (fun x _ => ho x),ht,t.biUnion s,?_⟩
  intro p hp
  obtain ⟨x,hx',hu⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨a,ha,hg⟩ := hs x p hu
  exact ⟨a,Finset.mem_biUnion.mpr ⟨x,hx',ha⟩,hg⟩

private theorem chartShrink (U : Set A.Base) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set A.Base, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∃ i, closure V ⊆ (A.chart i).source := by
  obtain ⟨i,hi⟩ := A.cover x
  let e := A.chart i
  have ht := e.map_source hi
  have hu : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) (e.symm.continuousAt ht
      (ho.mem_nhds (by rwa [e.left_inv hi])))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let V := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hc := (isCompact_closedBall (e x) r).image_of_continuousOn
    (e.continuousOn_symm.mono (fun y hy => (hs hy).1))
  have hsub : closure V ⊆ e.symm '' Metric.closedBall (e x) r := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    exact ⟨e y,Metric.ball_subset_closedBall hy.2,e.left_inv hy.1⟩
  refine ⟨V,e.isOpen_inter_preimage Metric.isOpen_ball,⟨hi,Metric.mem_ball_self hr⟩,
    hc.of_isClosed_subset isClosed_closure hsub, hsub.trans ?_,i,hsub.trans ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).2
  · rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hs hy).1

theorem globalCover (micro : MicrolocalInverse.Expected.twoSided)
    (hP : Proper m P) (h : ∀ p, BundleEllipticAt m P p) :
    ∃ V : A.Base → Set A.Base, (∀ x, IsOpen (V x)) ∧ (⋃ x, V x) = Set.univ ∧
      LocallyFinite (fun x => closure (V x)) ∧
      ∀ x, IsCompact (closure (V x)) ∧ (∃ i, closure (V x) ⊆ (A.chart i).source) ∧
        ∃ s : Finset (InversePatch m P), ∀ p : PuncturedCotangent A,
          p.val.1 ∈ closure (V x) → ∃ a ∈ s, p ∈ a.G := by
  choose U ho hx s hs using fun x : A.Base => neighborhoodInverses (x := x) micro hP
    (fun p _ => h p)
  choose W hw hy hc hsub hj using fun x => chartShrink (U x) (ho x) (hx x)
  obtain ⟨V,hv,hu,hf,hle⟩ := precise_refinement W hw
    (Set.iUnion_eq_univ_iff.mpr (fun x => ⟨x,hy x⟩))
  refine ⟨V,hv,hu,hf.closure,fun x => ?_⟩
  have he := closure_mono (hle x)
  obtain ⟨i,hi⟩ := hj x
  exact ⟨(hc x).of_isClosed_subset isClosed_closure he,⟨i,he.trans hi⟩,
    s x,fun p hp => hs x p (hsub x (he hp))⟩

theorem closedSupport (K : BundleKernel D R) : IsClosed (bundleKernelSupport K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ ¬ _ at hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,hv⟩ := not_not.mp hz
  have hc : ContinuousAt (fun y : A.Base × A.Base => (A.chart i y.1,A.chart j y.2)) z :=
    ((A.chart i).continuousAt hi |>.comp continuousAt_fst).prodMk_nhds
      ((A.chart j).continuousAt hj |>.comp continuousAt_snd)
  filter_upwards [continuousAt_fst ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd ((A.chart j).open_source.mem_nhds hj), hc (ho.mem_nhds hw)]
    with y hyi hyj hy
  exact fun hn => hn ⟨i,j,W,hyi,hyj,ho,hy,hs,hv⟩

/-- Properness criterion for patching with cutoffs on both variables. -/
theorem properOfSquares {ι : Type} (V : ι → Set A.Base) (hf : LocallyFinite V)
    (hc : ∀ i, IsCompact (V i)) (K : BundleKernel D R)
    (hs : bundleKernelSupport K ⊆ ⋃ i, V i ×ˢ V i) : BundleProperlySupported K := by
  have aux : ∀ f : A.Base × A.Base → A.Base, Continuous f →
      (∀ z : A.Base × A.Base, f z = z.1 ∨ f z = z.2) →
      ∀ C : Set A.Base, IsCompact C → IsCompact (bundleKernelSupport K ∩ f ⁻¹' C) := by
    intro f hcont hproj C hC
    have ht := hf.finite_nonempty_inter_compact hC
    apply (ht.isCompact_biUnion (fun i _ => (hc i).prod (hc i))).of_isClosed_subset
      ((closedSupport K).inter (hC.isClosed.preimage hcont))
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hz.1)
    refine Set.mem_iUnion₂.mpr ⟨i,⟨f z,?_,hz.2⟩,hi⟩
    rcases hproj z with he | he
    · rw [he]; exact hi.1
    · rw [he]; exact hi.2
  exact ⟨aux Prod.fst continuous_fst (fun _ => Or.inl rfl),
    aux Prod.snd continuous_snd (fun _ => Or.inr rfl)⟩


theorem liftSupport (A : SmoothAtlas n) (i : A.Index) (f : TestSpace (patch A i)) :
    IsCompact (tsupport (liftCut A i f)) ∧ tsupport (liftCut A i f) ⊆ (A.chart i).source := by
  let e := A.chart i
  have hc := (show IsCompact (tsupport f) from f.hasCompactSupport).image_of_continuousOn
    (e.continuousOn_symm.mono f.tsupport_subset)
  have hs : tsupport (liftCut A i f) ⊆ e.symm '' tsupport f := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    change liftCut A i f y ≠ 0 at hy
    by_cases h : y ∈ e.source
    · exact ⟨e y,subset_tsupport f (by simpa [liftCut,e,Set.indicator_of_mem h] using hy),
        e.left_inv h⟩
    · exact False.elim (hy (Set.indicator_of_notMem h _))
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact e.map_target (f.tsupport_subset ht)

theorem smoothLift (A : SmoothAtlas n) (i : A.Index) (f : TestSpace (patch A i)) (j : A.Index) :
    ContDiffOn ℝ ∞ (fun t => liftCut A i f ((A.chart j).symm t)) (patch A j : Set _) := by
  intro t ht
  apply ContDiffAt.contDiffWithinAt
  let y := (A.chart j).symm t
  have hj := (A.chart j).map_target ht
  have hcont := (A.chart j).symm.continuousAt ht
  by_cases hi : y ∈ (A.chart i).source
  · have hn : overlap A i j ∈ 𝓝 t := inter_mem ((A.chart j).open_target.mem_nhds ht)
      (hcont ((A.chart i).open_source.mem_nhds hi))
    apply (f.contDiff.contDiffAt.comp t ((A.smooth i j).contDiffAt hn)).congr_of_eventuallyEq
    filter_upwards [hn] with s hs
    exact Set.indicator_of_mem (show (A.chart j).symm s ∈ (A.chart i).source from hs.2) (fun x => f (A.chart i x))
  · have hn : y ∈ (tsupport (liftCut A i f))ᶜ :=
      fun h => hi ((liftSupport A i f).2 h)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hcont ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs

/-- Refine a base cover before invoking the frozen partition theorem. -/
def refinedAtlas (A : SmoothAtlas n) (V : A.Base → Set A.Base)
    (ho : ∀ x, IsOpen (V x)) (hu : ⋃ x, V x = Set.univ) : SmoothAtlas n where
  Base := A.Base
  Index := A.Index × A.Base
  chart k := (A.chart k.1).restrOpen (V k.2) (ho k.2)
  cover y := by
    obtain ⟨i,hi⟩ := A.cover y
    obtain ⟨x,hx⟩ := Set.iUnion_eq_univ_iff.mp hu y
    exact ⟨(i,x),hi,hx⟩
  smooth i j := (A.smooth i.1 j.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)

theorem globalPartition (micro : MicrolocalInverse.Expected.twoSided)
    (cuts : BundleCalculus.Expected.cutoffs)
    (hP : Proper m P) (h : ∀ p, BundleEllipticAt m P p) :
    ∃ (I : Type) (ρ χ : I → A.Base → ℂ),
      (∀ y, HasSum (fun k => ρ k y) 1) ∧ LocallyFinite (fun k => tsupport (χ k)) ∧
      ∀ k, IsCompact (tsupport (χ k)) ∧
        (∀ y ∈ tsupport (ρ k), ∀ᶠ z in 𝓝 y, χ k z = 1) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun t => ρ k ((A.chart i).symm t)) (patch A i : Set _) ∧
          ContDiffOn ℝ ∞ (fun t => χ k ((A.chart i).symm t)) (patch A i : Set _)) ∧
        ∃ s : Finset (InversePatch m P), ∀ p : PuncturedCotangent A,
          p.val.1 ∈ tsupport (χ k) → ∃ a ∈ s, p ∈ a.G := by
  obtain ⟨V,ho,hu,_,hv⟩ := globalCover micro hP h
  let T := refinedAtlas A V ho hu
  obtain ⟨c⟩ := cuts T
  refine ⟨c.I,fun k => liftCut T (c.idx k) (c.outCut k),
    fun k => liftCut T (c.idx k) (c.inCut k),c.unity,c.finite,fun k =>
    ⟨(liftSupport T (c.idx k) (c.inCut k)).1,?_,?_,?_⟩⟩
  · intro y hy
    let e := T.chart (c.idx k)
    have he : y ∈ e.source := (liftSupport T _ _).2 hy
    have hn := e.open_source.mem_nhds he
    have ht : e y ∈ tsupport (c.outCut k) := by
      by_contra hh
      have hf := mem_closure_iff_frequently.mp (show y ∈ closure (Function.support (liftCut T (c.idx k) (c.outCut k))) from hy)
      apply hf
      filter_upwards [hn,e.continuousAt he ((isClosed_tsupport (c.outCut k)).isOpen_compl.mem_nhds hh)] with z hz ht
      exact fun hne => hne ((Set.indicator_of_mem hz (fun x => c.outCut k (e x))).trans (image_eq_zero_of_notMem_tsupport ht))
    filter_upwards [hn,e.continuousAt he (c.around k _ ht)] with z hz ht'
    exact (Set.indicator_of_mem hz (fun x => c.inCut k (e x))).trans ht'
  · intro i
    constructor <;> intro t ht
    all_goals
      obtain ⟨x,hx⟩ := Set.iUnion_eq_univ_iff.mp hu ((A.chart i).symm t)
      have hn : (patch T (i,x) : Set _) ∈ 𝓝 t :=
        (patch T (i,x)).isOpen.mem_nhds ⟨ht,hx⟩
    · exact ((smoothLift T _ (c.outCut k) (i,x)).contDiffAt hn).contDiffWithinAt
    · exact ((smoothLift T _ (c.inCut k) (i,x)).contDiffAt hn).contDiffWithinAt
  · obtain ⟨s,hs⟩ := (hv (c.idx k).2).2.2
    exact ⟨s,fun p hp => hs p (subset_closure ((liftSupport T _ _).2 hp).2)⟩

open TopologicalSpace

section TestMultiplication
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Opens X} {g : X → ℂ}

private theorem extendWeight (hg : ContDiffOn ℝ ∞ g (U : Set X))
    (C : Compacts X) (hC : (C : Set X) ⊆ U) :
    ∃ b : X → ℂ, ContDiff ℝ ∞ b ∧ Set.EqOn b g C := by
  obtain ⟨V,hV,hCV,hVU⟩ := C.isCompact.exists_isOpen_closure_subset
    (U.isOpen.mem_nhdsSet.mpr hC)
  obtain ⟨c,hc,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV C.isCompact.isClosed hCV
  refine ⟨fun x => (c x : ℂ) * g x, ?_,fun x hx => by simp [(he x).mp hx]⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closure V
  · exact (Complex.ofRealCLM.contDiff.comp hc).contDiffAt.mul
      (hg.contDiffAt (U.isOpen.mem_nhds (hVU hx)))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  have h : c y = 0 := by
    by_contra hn
    exact hy (subset_closure (hs ▸ (show y ∈ Function.support c from hn)))
  simp [h]

def weightTest (hg : ContDiffOn ℝ ∞ g (U : Set X)) :
    TestFunction U ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤ := by
  let F (φ : TestFunction U ℂ ⊤) : TestFunction U ℂ ⊤ := by
    have hs : tsupport (⇑φ * g) ⊆ tsupport φ := tsupport_mul_subset_left
    refine ⟨⇑φ * g,?_,IsCompact.of_isClosed_subset φ.hasCompactSupport
      (isClosed_tsupport _) hs,hs.trans φ.tsupport_subset⟩
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hg.contDiffAt (U.isOpen.mem_nhds (φ.tsupport_subset hx)))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  choose b hb he using extendWeight hg
  refine TestFunction.limitCLM ℂ F (fun C hC =>
    (TestFunction.ofSupportedInCLM ℂ hC).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hb C hC))) ?_
  intro C hC φ
  ext x
  change φ x * g x = φ x * b C hC x
  by_cases hx : x ∈ C
  · rw [he C hC hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),zero_mul,zero_mul]

@[simp] theorem weightTest_apply (hg : ContDiffOn ℝ ∞ g (U : Set X))
    (φ : TestFunction U ℂ ⊤) (x : X) : weightTest hg φ x = φ x * g x := rfl

end TestMultiplication

def ChartSmooth (A : SmoothAtlas n) (f : A.Base → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun t => f ((A.chart i).symm t)) (patch A i : Set _)

variable {f g : A.Base → ℂ}

def pairWeight (A : SmoothAtlas n) (f g : A.Base → ℂ) (i j : A.Index)
    (z : E n × E n) : ℂ :=
  f ((A.chart i).symm z.1) * g ((A.chart j).symm z.2)

theorem pairSmooth (hf : ChartSmooth A f) (hg : ChartSmooth A g) (i j : A.Index) :
    ContDiffOn ℝ ∞ (pairWeight A f g i j) (rectangle (patch A i) (patch A j) : Set _) :=
  ((hf i).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((hg j).comp contDiffOn_snd (fun _ h => h.2))

/-- Multiply a bundle kernel on both sides without choosing a density. -/
def cutKernel (hf : ChartSmooth A f) (hg : ChartSmooth A g) (K : BundleKernel D R) :
    BundleKernel D R where
  val i j a b := (K.val i j a b).comp (weightTest (pairSmooth hf hg i j))
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,_⟩ := K.glue i j k l a b φ hφ
    have hs : tsupport (weightTest (pairSmooth hf hg i j) φ) ⊆ tsupport φ :=
      tsupport_mul_subset_left
    obtain ⟨η,hη,he⟩ := K.glue i j k l a b _ (hs.trans hφ)
    refine ⟨ψ,hψ,he.trans ?_⟩
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (K.val k l c d)
    ext z
    change η c d z = ψ c d z * pairWeight A f g k l z
    rw [hη, hψ]
    by_cases hz : z ∈ overlap A i k ×ˢ overlap A j l
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,weightTest_apply]
      simp only [pairWeight,transition,(A.chart i).left_inv
        (show (A.chart k).symm z.1 ∈ (A.chart i).source from hz.1.2),
        (A.chart j).left_inv (show (A.chart l).symm z.2 ∈ (A.chart j).source from hz.2.2)]
      ring
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,zero_mul]

def weightTests (hf : ChartSmooth A f) (i : A.Index) (u : Tests A i q) : Tests A i q :=
  fun a => weightTest (hf i) (u a)

theorem weightedTests (hf : ChartSmooth A f) (i : A.Index) (u : Tests A i q) :
    Weighted (A := A) f i u (weightTests hf i u) :=
  fun _ _ _ => mul_comm _ _

theorem cutAction (hf : ChartSmooth A f) (hg : ChartSmooth A g) (K : BundleKernel D R)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (cutKernel hf hg K) i j u v =
      bundleKernelAction K i j (weightTests hg j u) (weightTests hf i v) := by
  unfold bundleKernelAction
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (K.val i j a b)
  ext z
  change v a z.1 * u b z.2 * (f ((A.chart i).symm z.1) * g ((A.chart j).symm z.2)) =
    v a z.1 * f ((A.chart i).symm z.1) * (u b z.2 * g ((A.chart j).symm z.2))
  ring

theorem cutVanish (hf : ChartSmooth A f) (hg : ChartSmooth A g) (K : BundleKernel D R)
    (i j : A.Index) (a b : Fin q) (φ : RectangleTest (patch A i) (patch A j))
    (hz : ∀ z ∈ tsupport φ, ((A.chart i).symm z.1,(A.chart j).symm z.2) ∉
      tsupport f ×ˢ tsupport g) : (cutKernel hf hg K).val i j a b φ = 0 := by
  have he : weightTest (pairSmooth hf hg i j) φ = 0 := by
    ext z
    change φ z * (f ((A.chart i).symm z.1) * g ((A.chart j).symm z.2)) = 0
    by_contra h
    exact hz z (subset_tsupport φ (left_ne_zero_of_mul h))
      ⟨subset_tsupport f (left_ne_zero_of_mul (right_ne_zero_of_mul h)),
       subset_tsupport g (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩
  exact (congrArg (K.val i j a b) he).trans (map_zero _)

section Sum
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Opens X}

/-- Uniform finiteness on compact stages of the test function space. -/
def StageFinite (T : ι → TestFunction U ℂ ⊤ →L[ℂ] ℂ) : Prop :=
  ∀ C : Compacts X, (C : Set X) ⊆ U → ∃ s : Finset ι,
    ∀ k ∉ s, ∀ φ : TestFunction U ℂ ⊤, tsupport φ ⊆ C → T k φ = 0

def sumDistribution {T : ι → TestFunction U ℂ ⊤ →L[ℂ] ℂ} (ht : StageFinite T) :
    TestFunction U ℂ ⊤ →L[ℂ] ℂ := by
  choose s hs using ht
  refine TestFunction.limitCLM ℂ (fun φ => ∑' k, T k φ) (fun C hC =>
    (∑ k ∈ s C hC, T k).comp (TestFunction.ofSupportedInCLM ℂ hC)) ?_
  intro C hC φ
  rw [ContinuousLinearMap.comp_apply,sum_apply]
  exact tsum_eq_sum (fun k hk => hs C hC k hk _ φ.tsupport_subset)

theorem sumDistribution_hasSum {T : ι → TestFunction U ℂ ⊤ →L[ℂ] ℂ} (ht : StageFinite T)
    (φ : TestFunction U ℂ ⊤) : HasSum (fun k => T k φ) (sumDistribution ht φ) := by
  obtain ⟨s,hs⟩ := ht ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset
  exact (summable_of_ne_finset_zero (s := s) (fun k hk => hs k hk φ (Set.Subset.refl _))).hasSum

end Sum

variable {ι : Type} {L : ι → BundleKernel D R}

def KernelFinite (L : ι → BundleKernel D R) : Prop :=
  ∀ i j a b, StageFinite (fun k => (L k).val i j a b)

/-- The reference kernel only provides the transformed tests, even for an
empty index type. Their values are fixed by the frame changes. -/
def sumKernel (ref : BundleKernel D R) (hl : KernelFinite L) : BundleKernel D R where
  val i j a b := sumDistribution (hl i j a b)
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,_⟩ := ref.glue i j k l a b φ hφ
    refine ⟨ψ,hψ,?_⟩
    have he (r : ι) : (L r).val i j a b φ =
        ∑ c, ∑ d, (L r).val k l c d (ψ c d) := by
      obtain ⟨η,hη,hr⟩ := (L r).glue i j k l a b φ hφ
      have : η = ψ := by
        funext c d
        exact DFunLike.coe_injective ((hη c d).trans (hψ c d).symm)
      rwa [← this]
    have hs := sumDistribution_hasSum (hl i j a b) φ
    simp only [he] at hs
    exact hs.unique (hasSum_sum fun c _ => hasSum_sum fun d _ =>
      sumDistribution_hasSum (hl k l c d) (ψ c d))

theorem sumAction (ref : BundleKernel D R) (hl : KernelFinite L)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    HasSum (fun k => bundleKernelAction (L k) i j u v)
      (bundleKernelAction (sumKernel ref hl) i j u v) :=
  hasSum_sum fun a _ => hasSum_sum fun b _ =>
    sumDistribution_hasSum (hl i j a b) (productTest (v a) (u b))

variable {ρ χ : ι → A.Base → ℂ}

theorem cutFinite (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (L : ι → BundleKernel D R) :
    KernelFinite (fun r => cutKernel (hρ r) (hχ r) (L r)) := by
  classical
  intro i j a b C hC
  rcases lf with hf | hf
  · have hc := C.isCompact.image_of_continuousOn ((A.chart i).continuousOn_symm.comp
      continuousOn_fst (fun _ h => (hC h).1))
    have ht := hf.finite_nonempty_inter_compact hc
    refine ⟨ht.toFinset,fun r hr φ hφ => cutVanish _ _ _ _ _ _ _ _ ?_⟩
    intro z hz h
    exact hr (ht.mem_toFinset.mpr ⟨_,h.1,z,hφ hz,rfl⟩)
  · have hc := C.isCompact.image_of_continuousOn ((A.chart j).continuousOn_symm.comp
      continuousOn_snd (fun _ h => (hC h).2))
    have ht := hf.finite_nonempty_inter_compact hc
    refine ⟨ht.toFinset,fun r hr φ hφ => cutVanish _ _ _ _ _ _ _ _ ?_⟩
    intro z hz h
    exact hr (ht.mem_toFinset.mpr ⟨_,h.2,z,hφ hz,rfl⟩)


theorem patchedProper (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (L : ι → BundleKernel D R)
    (hl : KernelFinite (fun r => cutKernel (hρ r) (hχ r) (L r)))
    (V : ι → Set A.Base) (hf : LocallyFinite V) (hc : ∀ r, IsCompact (V r))
    (hr : ∀ r, tsupport (ρ r) ⊆ V r) (hs : ∀ r, tsupport (χ r) ⊆ V r) :
    BundleProperlySupported (sumKernel ref hl) := by
  apply properOfSquares V hf hc
  intro z hz
  by_contra h
  obtain ⟨i,hi⟩ := A.cover z.1
  obtain ⟨j,hj⟩ := A.cover z.2
  let t := (A.chart i z.1,A.chart j z.2)
  let F := fun w : E n × E n => ((A.chart i).symm w.1,(A.chart j).symm w.2)
  have ht : t ∈ rectangle (patch A i) (patch A j) :=
    ⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩
  have hF : ContinuousAt F t :=
    ((A.chart i).symm.continuousAt ht.1 |>.comp continuousAt_fst).prodMk_nhds
      ((A.chart j).symm.continuousAt ht.2 |>.comp continuousAt_snd)
  have he : F t = z := Prod.ext ((A.chart i).left_inv hi) ((A.chart j).left_inv hj)
  have hu := (hf.prod_right V).isClosed_iUnion
    (fun r => (hc r).isClosed.prod (hc r).isClosed)
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (inter_mem
    ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds ht)
    (hF (hu.isOpen_compl.mem_nhds (he.symm ▸ h))))
  refine hz ⟨i,j,W,hi,hj,ho,hw,fun _ h' => (hW h').1,?_⟩
  intro a b φ hφ
  apply (sumDistribution_hasSum (hl i j a b) φ).unique
  have eq : (fun r => (cutKernel (hρ r) (hχ r) (L r)).val i j a b φ) = fun _ => 0 := by
    funext r
    apply cutVanish
    intro w hw' hm
    exact (hW (hφ hw')).2 (Set.mem_iUnion.mpr ⟨r,hr r hm.1,hs r hm.2⟩)
  rw [eq]
  exact hasSum_zero

theorem smoothCut (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    {K : BundleKernel D R} (hk : Smooth K) : Smooth (cutKernel hf hg K) := by
  constructor
  · intro i j a b
    obtain ⟨k,hd,he⟩ := hk.1 i j a b
    refine ⟨k * pairWeight A f g i j,hd.mul ((pairSmooth hf hg i j).mono
      (fun _ h => h.1)),?_⟩
    intro φ hφ
    change K.val i j a b (weightTest _ φ) = _
    rw [he _ (Set.Subset.trans tsupport_mul_subset_left hφ)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    rw [weightTest_apply,Pi.mul_apply,mul_assoc,mul_comm (pairWeight A f g i j z)]
  · intro i a b
    obtain ⟨k,hd,he⟩ := hk.2 i a b
    refine ⟨k * pairWeight A f g i i,hd.mul (pairSmooth hf hg i i),?_⟩
    intro φ
    change diagonalKernel K i a b (weightTest (pairSmooth hf hg i i) φ) = _
    refine (he (weightTest (pairSmooth hf hg i i) φ)).trans ?_
    unfold kernelPairing
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    change k z * (φ z * pairWeight A f g i i z) = k z * pairWeight A f g i i z * φ z
    ring

theorem chartOne (A : SmoothAtlas n) : ChartSmooth A 1 :=
  fun _ => contDiffOn_const

theorem weightOne (i : A.Index) (u : Tests A i q) :
    weightTests (chartOne A) i u = u := by
  funext a
  ext t
  exact mul_one _

theorem localizedOfSmooth (hf : ChartSmooth A f) {K : BundleKernel D D} (hk : Smooth K) :
    LeftLocalized f K ∧ RightLocalized f K := by
  constructor
  · refine ⟨_,smoothCut hf (chartOne A) hk,fun i j u v =>
      ⟨_,weightedTests hf i v,?_⟩⟩
    rw [cutAction,weightOne]
  · refine ⟨_,smoothCut (chartOne A) hf hk,fun i j u v =>
      ⟨_,weightedTests hf j u,?_⟩⟩
    rw [cutAction,weightOne]


open MeasureTheory

private theorem finiteWeights (i j : A.Index)
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (C : Set (E n × E n)) (hc : IsCompact C)
    (hs : C ⊆ rectangle (patch A i) (patch A j)) :
    ∃ s : Finset ι, ∀ r ∉ s, ∀ z ∈ C, pairWeight A (ρ r) (χ r) i j z = 0 := by
  classical
  rcases lf with hf | hf
  · have ht := hf.finite_nonempty_inter_compact (hc.image_of_continuousOn
      ((A.chart i).continuousOn_symm.comp continuousOn_fst (fun _ h => (hs h).1)))
    refine ⟨ht.toFinset,fun r hr z hz => ?_⟩
    by_contra hn
    exact hr (ht.mem_toFinset.mpr ⟨_,subset_tsupport _ (left_ne_zero_of_mul hn),z,hz,rfl⟩)
  · have ht := hf.finite_nonempty_inter_compact (hc.image_of_continuousOn
      ((A.chart j).continuousOn_symm.comp continuousOn_snd (fun _ h => (hs h).2)))
    refine ⟨ht.toFinset,fun r hr z hz => ?_⟩
    by_contra hn
    exact hr (ht.mem_toFinset.mpr ⟨_,subset_tsupport _ (right_ne_zero_of_mul hn),z,hz,rfl⟩)

private theorem patchedDensity (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (L : ι → BundleKernel D R) (i j : A.Index) (a b : Fin q)
    (W : Set (E n × E n)) (ho : IsOpen W) (hw : W ⊆ rectangle (patch A i) (patch A j))
    (hd : ∀ r, ∃ k : E n × E n → ℂ, ContDiffOn ℝ ∞ k W ∧
      ∀ φ : RectangleTest (patch A i) (patch A j), tsupport φ ⊆ W →
        (L r).val i j a b φ = ∫ z, k z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)) :
    ∃ k : E n × E n → ℂ, ContDiffOn ℝ ∞ k W ∧
      ∀ φ : RectangleTest (patch A i) (patch A j), tsupport φ ⊆ W →
        (sumKernel ref (cutFinite hρ hχ lf L)).val i j a b φ =
          ∫ z, k z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
  choose k hk he using hd
  let d := fun r => k r * pairWeight A (ρ r) (χ r) i j
  have hdiff (r : ι) : ContDiffOn ℝ ∞ (d r) W :=
    (hk r).mul ((pairSmooth (hρ r) (hχ r) i j).mono hw)
  refine ⟨fun z => ∑' r, d r z,?_,?_⟩
  · intro z hz
    obtain ⟨C,hc,hi,hs⟩ := exists_compact_subset ho hz
    obtain ⟨s,ht⟩ := finiteWeights i j lf C hc (hs.trans hw)
    apply ContDiffAt.contDiffWithinAt
    have hsum : ContDiffAt ℝ ∞ (fun y => ∑ r ∈ s, d r y) z :=
      ContDiffAt.sum fun r _ => (hdiff r).contDiffAt (ho.mem_nhds hz)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact tsum_eq_sum (fun r hr => by simp [d,ht r hr y hy])
  intro φ hφ
  let μ := (euclideanVolume n).prod (euclideanVolume n)
  let F := fun r z => d r z * φ z
  have hint (r : ι) : Integrable (F r) μ := by
    unfold μ euclideanVolume
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro z
      by_cases h : z ∈ tsupport φ
      · exact ((hdiff r).continuousOn.continuousAt (ho.mem_nhds (hφ h))).mul
          φ.contDiff.continuous.continuousAt
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with y hy
      simp [F,image_eq_zero_of_notMem_tsupport hy]
    · exact IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) tsupport_mul_subset_right
  have eq (r : ι) : (cutKernel (hρ r) (hχ r) (L r)).val i j a b φ = ∫ z, F r z ∂μ := by
    refine (he r (weightTest (pairSmooth (hρ r) (hχ r) i j) φ)
      (Set.Subset.trans tsupport_mul_subset_left hφ)).trans ?_
    apply integral_congr_ae
    filter_upwards with z
    simp only [F,d,Pi.mul_apply,weightTest_apply]
    ring
  obtain ⟨s,ht⟩ := finiteWeights i j lf (tsupport φ) φ.hasCompactSupport φ.tsupport_subset
  have zero (r : ι) (hr : r ∉ s) (z : E n × E n) : F r z = 0 := by
    by_cases h : z ∈ tsupport φ
    · simp [F,d,ht r hr z h]
    simp [F,image_eq_zero_of_notMem_tsupport h]
  apply (sumDistribution_hasSum (cutFinite hρ hχ lf L i j a b) φ).unique
  simp only [eq]
  have hsum : HasSum (fun r => ∫ z, F r z ∂μ) (∑ r ∈ s, ∫ z, F r z ∂μ) := hasSum_sum_of_ne_finset_zero (f := fun r => ∫ z, F r z ∂μ) (s := s)
    (fun r hr => by simp [zero r hr])
  rw [← integral_finsetSum s (fun r _ => hint r)] at hsum
  suffices hh : (∫ z, ∑ r ∈ s, F r z ∂μ) = (∫ z, (∑' r, d r z) * φ z ∂μ) by rwa [hh] at hsum
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ tsupport φ
  · rw [tsum_eq_sum (s := s) (fun r hr => by simp [d,ht r hr z h]),Finset.sum_mul]
  · simp [F,image_eq_zero_of_notMem_tsupport h]

theorem patchedOffDiagonal (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (L : ι → BundleKernel D R) (hL : ∀ r, BundleSmoothOffDiagonal (L r)) :
    BundleSmoothOffDiagonal (sumKernel ref (cutFinite hρ hχ lf L)) := by
  intro i j a b
  apply patchedDensity ref hρ hχ lf L i j a b _ _ (fun _ h => h.1) (fun r => hL r i j a b)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hi := ((A.chart i).symm.continuousAt hz.1.1).comp
    (continuousAt_fst (p := z))
  have hj := ((A.chart j).symm.continuousAt hz.1.2).comp
    (continuousAt_snd (p := z))
  exact inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1)
    (hi.prodMk_nhds hj (isClosed_diagonal.isOpen_compl.mem_nhds hz.2))

theorem patchedSmooth (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (L : ι → BundleKernel D R) (hL : ∀ r, Smooth (L r)) :
    Smooth (sumKernel ref (cutFinite hρ hχ lf L)) := by
  refine ⟨patchedOffDiagonal ref hρ hχ lf L (fun r => (hL r).1),?_⟩
  intro i a b
  obtain ⟨k,hd,he⟩ := patchedDensity ref hρ hχ lf L i i a b _
    (rectangle (patch A i) (patch A i)).isOpen (Set.Subset.refl _) (by
      intro r
      obtain ⟨k,hk,hr⟩ := (hL r).2 i a b
      exact ⟨k,hk,fun φ _ => hr φ⟩)
  exact ⟨k,hd,fun φ => he φ φ.tsupport_subset⟩

open KernelLimit ProperAction
open private Realized realized_zero realized_add Patch weightedTest weighted_patch
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

private theorem cutRepresentation {U : Opens (E n)} {K : Kernel U} (hk : IsPsi m K)
    {w : E n × E n → ℂ} (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (C : Compacts (E n × E n)) (hC : (C : Set (E n × E n)) ⊆ kernelDomain U) :
    ∃ Q : Kernel U, Realized m Q ∧ ∀ φ : KernelTest U, tsupport φ ⊆ C →
      K (weightTest hw φ) = Q φ := by
  obtain ⟨p,M,hp,hm,he⟩ := compact_representation hk C.isCompact hC
  obtain ⟨b,hb,heq⟩ := extendWeight hw C hC
  have ht : Patch m M Set.univ := ⟨isOpen_univ,M,⟨p,hp,hm⟩,fun _ _ => rfl⟩
  obtain ⟨Q,hq,eq⟩ := weighted_patch ht b hb (Set.subset_univ _)
  refine ⟨Q,hq,fun φ hφ => ?_⟩
  refine (he (weightTest hw φ) (Set.Subset.trans tsupport_mul_subset_left hφ)).trans ?_
  rw [eq]
  apply congrArg M
  ext z
  change φ z * w z = b z * φ z
  by_cases hz : z ∈ tsupport φ
  · rw [heq (hφ hz),mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem realizedSum {U : Opens (E n)} (Q : ι → Kernel U)
    (hq : ∀ r, Realized m (Q r)) (s : Finset ι) : Realized m (∑ r ∈ s, Q r) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact realized_zero _ _
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr]
    exact realized_add (hq r) ih

private theorem localPsi {U : Opens (E n)} {K : Kernel U} (hoff : SmoothOffDiagonal K)
    (h : ∀ C : Compacts (E n × E n), (C : Set (E n × E n)) ⊆ kernelDomain U →
      ∃ Q : Kernel U, Realized m Q ∧ ∀ φ : KernelTest U, tsupport φ ⊆ C → K φ = Q φ) :
    IsPsi m K := by
  refine ⟨hoff,?_⟩
  intro x hx
  obtain ⟨S,hc,hi,hs⟩ := exists_compact_subset U.isOpen hx
  obtain ⟨Q,⟨p,hp,hq⟩,he⟩ := h ⟨S ×ˢ S,hc.prod hc⟩ (Set.prod_mono hs hs)
  let V : Opens (E n) := ⟨interior S,isOpen_interior⟩
  have hv : V ≤ U := interior_subset.trans hs
  have ha : IsAmplitude V m p :=
    ⟨V.isOpen,hp.2.1.mono (Set.prod_mono hv (Set.prod_mono hv Set.Subset.rfl)),
      fun X hx cx Y hy cy => hp.2.2 X (hx.trans hv) cx Y (hy.trans hv) cy⟩
  obtain ⟨M,hm,_⟩ := distributionLimit ha
  refine ⟨V,hi,M,⟨hv,?_⟩,p,ha,hm⟩
  intro φ
  refine (he _ (φ.tsupport_subset.trans (Set.prod_mono interior_subset interior_subset))).trans ?_
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  exact tendsto_nhds_unique (hq χ hχ (extendKernelTest hv φ)) (hm χ hχ φ)

private theorem diagonalOff {K : BundleKernel D R} (ho : BundleSmoothOffDiagonal K)
    (i : A.Index) (a b : Fin q) : SmoothOffDiagonal (diagonalKernel K i a b) := by
  obtain ⟨k,hd,he⟩ := ho i i a b
  have hs : {z : E n × E n | z ∈ kernelDomain (patch A i) ∧ z.1 ≠ z.2} ⊆
      {z : E n × E n | z ∈ rectangle (patch A i) (patch A i) ∧
        (A.chart i).symm z.1 ≠ (A.chart i).symm z.2} :=
    fun _ h => ⟨h.1,fun e => h.2 ((A.chart i).symm.injOn h.1.1 h.1.2 e)⟩
  exact ⟨k,hd.mono hs,fun φ hφ => he φ (hφ.trans hs)⟩

/-- Two-sided weighted patching preserves the order. Only one family of
weights has to be locally finite for this assertion. -/
theorem patchedPsi (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (L : ι → BundleKernel D R) (hL : ∀ r, IsBundlePsi m (L r)) :
    IsBundlePsi m (sumKernel ref (cutFinite hρ hχ lf L)) := by
  classical
  have ho := patchedOffDiagonal ref hρ hχ lf L (fun r => (hL r).1)
  refine ⟨ho,fun i a b => localPsi (diagonalOff ho i a b) ?_⟩
  intro C hC
  obtain ⟨s,hs⟩ := cutFinite hρ hχ lf L i i a b C hC
  choose Q hq he using fun r => cutRepresentation ((hL r).2 i a b)
    (pairSmooth (hρ r) (hχ r) i i) C hC
  refine ⟨_,realizedSum Q hq s,fun φ hφ => ?_⟩
  rw [sum_apply]
  refine (sumDistribution_hasSum (cutFinite hρ hχ lf L i i a b) φ).unique ?_
  have eq := Finset.sum_congr (s₁ := s) rfl (fun r _ => he r φ hφ)
  rw [← eq]
  exact hasSum_sum_of_ne_finset_zero (fun r hr => hs r hr φ hφ)

theorem patchPair (ref : BundleKernel D R)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (χ r)))
    (hc : ∀ r, IsCompact (tsupport (χ r)))
    (ha : ∀ r, ∀ y ∈ tsupport (ρ r), ∀ᶠ z in 𝓝 y, χ r z = 1)
    (B C : ι → BundleKernel D R) (hb : ∀ r, IsBundlePsi m (B r))
    (hc' : ∀ r, IsBundlePsi m (C r)) :
    Proper m (sumKernel ref (cutFinite hρ hχ (.inr lf) B)) ∧
    Proper m (sumKernel ref (cutFinite hχ hρ (.inl lf) C)) := by
  have hs : ∀ r, tsupport (ρ r) ⊆ tsupport (χ r) := by
    intro r y hy
    exact subset_tsupport _ (show χ r y ≠ 0 by rw [(ha r y hy).self_of_nhds]; exact one_ne_zero)
  exact ⟨⟨patchedProper ref hρ hχ B (cutFinite hρ hχ (.inr lf) B) _ lf hc hs (fun _ => Set.Subset.rfl),
      patchedPsi ref hρ hχ (.inr lf) B hb⟩,
    ⟨patchedProper ref hχ hρ C (cutFinite hχ hρ (.inl lf) C) _ lf hc (fun _ => Set.Subset.rfl) hs,
      patchedPsi ref hχ hρ (.inl lf) C hc'⟩⟩

theorem weightedUnique (hf : ChartSmooth A f) {i : A.Index} {v w : Tests A i q}
    (h : Weighted (A := A) f i v w) : w = weightTests hf i v := by
  funext a
  ext t
  by_cases ht : t ∈ patch A i
  · exact (h a t ht).trans ((weightedTests hf i v a t ht).symm)
  · have hzero (u : Tests A i q) : u a t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h' => ht ((u a).tsupport_subset h'))
    exact (hzero w).trans (hzero _).symm

theorem partitionAction (hρ : ∀ r, ChartSmooth A (ρ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)))
    (hu : ∀ x, HasSum (fun r => ρ r x) 1)
    (K : BundleKernel D R) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    HasSum (fun r => bundleKernelAction K i j u (weightTests (hρ r) i v))
      (bundleKernelAction K i j u v) := by
  unfold bundleKernelAction
  apply hasSum_sum
  intro a _
  apply hasSum_sum
  intro b _
  classical
  have ht := lf.finite_nonempty_inter_compact
    ((show IsCompact (tsupport (v a)) from (v a).hasCompactSupport).image_of_continuousOn
      ((A.chart i).continuousOn_symm.mono (v a).tsupport_subset))
  let s := ht.toFinset
  let T := fun r => productTest (weightTests (hρ r) i v a) (u b)
  have hz (r : ι) (hr : r ∉ s) (x : E n) (hx : x ∈ tsupport (v a)) :
      ρ r ((A.chart i).symm x) = 0 := by
    by_contra hn
    exact hr (ht.mem_toFinset.mpr ⟨_,subset_tsupport _ hn,x,hx,rfl⟩)
  have he : (∑ r ∈ s, T r) = productTest (v a) (u b) := by
    ext z
    change (FunLike.coeAddMonoidHom (RectangleTest (patch A i) (patch A j))
      (E n × E n) ℂ (∑ r ∈ s, T r)) z = v a z.1 * u b z.2
    rw [map_sum,Finset.sum_apply]
    change ∑ r ∈ s, v a z.1 * ρ r ((A.chart i).symm z.1) * u b z.2 = _
    rw [← Finset.sum_mul,← Finset.mul_sum]
    by_cases h : z.1 ∈ tsupport (v a)
    · rw [← (hu _).unique (hasSum_sum_of_ne_finset_zero (s := s) (fun r hr => hz r hr _ h)),mul_one]
    simp [image_eq_zero_of_notMem_tsupport h]
  have eq : K.val i j a b (productTest (v a) (u b)) = ∑ r ∈ s, K.val i j a b (T r) := by
    rw [← he,map_sum]
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  have hT : T r = 0 := by
    ext z
    change v a z.1 * ρ r ((A.chart i).symm z.1) * u b z.2 = 0
    by_cases h : z.1 ∈ tsupport (v a)
    · simp [hz r hr _ h]
    simp [image_eq_zero_of_notMem_tsupport h]
  exact (congrArg (K.val i j a b) hT).trans (map_zero _)

/-- Left multiplication by a locally finite sum distributes over a fixed
right factor, using its finite output decomposition. -/
theorem productSum {H : FrameBundle A q} {T : BundleKernel H D}
    {N : ι → BundleKernel H R} {M : BundleKernel H R}
    (ref : BundleKernel D R) (hl : KernelFinite L)
    (hn : ∀ r, Product (L r) T (N r)) (hm : Product (sumKernel ref hl) T M)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    HasSum (fun r => bundleKernelAction (N r) i j u v) (bundleKernelAction M i j u v) := by
  obtain ⟨d,s,w,hw⟩ := (hm j u).1
  rw [(hm j u).2 d s w hw i v]
  simp only [fun r => (hn r j u).2 d s w hw i v]
  exact hasSum_sum fun k _ => sumAction ref hl i (s k) (w k) v

private theorem partitionIdentity (hρ : ∀ r, ChartSmooth A (ρ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)))
    (hu : ∀ x, HasSum (fun r => ρ r x) 1)
    {K : BundleKernel R D} {F : BundleKernel D D} (he : Error K P F)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    HasSum (fun r => ∑ a, testPairing (fun x => components D i j u x a)
      (weightTests (hρ r) i v a))
      (∑ a, testPairing (fun x => components D i j u x a) (v a)) := by
  obtain ⟨M,_,hm⟩ := he
  have h := (partitionAction hρ lf hu M i j u v).sub (partitionAction hρ lf hu F i j u v)
  simp only [hm,sub_sub_cancel] at h
  exact h

/-- Assemble left identities when each input-truncated inverse has a
smoothing error after multiplication by its output partition function. -/
theorem assembleLeft [Nonempty ι] (comp : BundleCalculus.Expected.composition)
    (hP : Proper m P)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (χ r)))
    (hc : ∀ r, IsCompact (tsupport (χ r)))
    (ha : ∀ r, ∀ y ∈ tsupport (ρ r), ∀ᶠ z in 𝓝 y, χ r z = 1)
    (hu : ∀ x, HasSum (fun r => ρ r x) 1)
    (B : ι → BundleKernel R D) (hb : ∀ r, IsBundlePsi (-m) (B r))
    (he : ∀ r, ∃ F, Error (cutKernel (chartOne A) (hχ r) (B r)) P F ∧ LeftLocalized (ρ r) F) :
    ∃ Q : BundleKernel R D, Proper (-m) Q ∧ ∃ F, Error Q P F ∧ Smooth F := by
  classical
  let r₀ : ι := Classical.arbitrary ι
  choose F hF hloc using he
  unfold LeftLocalized at hloc
  choose S hs hS using hloc
  have hsub : ∀ r, tsupport (ρ r) ⊆ tsupport (χ r) := by
    intro r y hy
    exact subset_tsupport _ (show χ r y ≠ 0 by rw [(ha r y hy).self_of_nhds]; exact one_ne_zero)
  have hf := lf.subset hsub
  let Q := sumKernel (B r₀) (cutFinite hρ hχ (.inr lf) B)
  have hQ : Proper (-m) Q := (patchPair (B r₀) hρ hχ lf hc ha B B hb hb).1
  obtain ⟨M,hm⟩ := (comp hQ hP).1
  let one := fun _ : ι => chartOne A
  let T := sumKernel (S r₀) (cutFinite hχ one (.inl lf) S)
  have ht : Smooth T := patchedSmooth (S r₀) hχ one (.inl lf) S hs
  refine ⟨Q,hQ,T,⟨M,hm,?_⟩,ht⟩
  intro i j u v
  obtain ⟨d,s,w,hw⟩ := (hm j u).1
  rw [(hm j u).2 d s w hw i v]
  have hsum := hasSum_sum (s := Finset.univ) (fun k _ =>
    sumAction (B r₀) (cutFinite hρ hχ (.inr lf) B) i (s k) (w k) v)
  have hid := partitionIdentity hρ hf hu (hF r₀) i j u v
  apply (sumAction (S r₀) (cutFinite hχ one (.inl lf) S) i j u v).unique
  refine (hsum.sub hid).congr_fun ?_
  intro r
  obtain ⟨N,hn,en⟩ := hF r
  obtain ⟨v',hv',ev⟩ := hS r i j u (weightTests (hχ r) i v)
  have hv : v' = weightTests (hρ r) i v := by
    rw [weightedUnique (hρ r) hv']
    funext a
    ext t
    change v a t * χ r ((A.chart i).symm t) * ρ r ((A.chart i).symm t) =
      v a t * ρ r ((A.chart i).symm t)
    by_cases h : (A.chart i).symm t ∈ tsupport (ρ r)
    · rw [(ha r _ h).self_of_nhds,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]
  rw [hv,en,(hn j u).2 d s w hw] at ev
  simp only [cutAction,weightOne] at ev ⊢
  exact ev

private theorem componentsContinuous (D : FrameBundle A q) (i j : A.Index)
    (u : Tests A j q) (a : Fin q) :
    ContinuousOn (fun x => components D i j u x a) (patch A i : Set _) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hi := (A.chart i).symm.continuousAt hx
  by_cases h : (A.chart i).symm x ∈ (A.chart j).source
  · have hn : overlap A j i ∈ 𝓝 x := inter_mem ((A.chart i).open_target.mem_nhds hx)
      (hi ((A.chart j).open_source.mem_nhds h))
    have ht : ContinuousAt (transition A j i) x := (A.smooth j i).continuousOn.continuousAt hn
    have hm : transition A j i x ∈ overlap A i j := by
      refine ⟨(A.chart j).map_source h,?_⟩
      change (A.chart j).symm (A.chart j ((A.chart i).symm x)) ∈ (A.chart i).source
      rw [(A.chart j).left_inv h]
      exact (A.chart i).map_target hx
    have ho : IsOpen (overlap A i j) :=
      (A.chart j).symm.isOpen_inter_preimage (A.chart i).open_source
    have hc : ContinuousAt (fun t => ∑ b, D.S i j (transition A j i t) a b *
        u b (transition A j i t)) x :=
      tendsto_finsetSum _ fun b _ =>
        (((D.smooth i j a b).continuousOn.continuousAt (ho.mem_nhds hm)).comp ht).mul
          ((u b).contDiff.continuous.continuousAt.comp ht)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with t ht'
    rw [components, Set.indicator_of_mem ht']
    rfl
  · have hv (b : Fin q) : ∀ᶠ t in 𝓝 x, liftCut A j (u b) ((A.chart i).symm t) = 0 := by
      have hn : (A.chart i).symm x ∉ tsupport (liftCut A j (u b)) :=
        fun hh => h ((liftSupport A j (u b)).2 hh)
      filter_upwards [hi ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_all.mpr hv] with t ht
    by_cases ht' : t ∈ overlap A j i
    · have he : (fun b => u b (transition A j i t)) = 0 := by
        funext b
        specialize ht b
        rw [liftCut,Set.indicator_of_mem (show (A.chart i).symm t ∈ (A.chart j).source from ht'.2)] at ht
        exact ht
      rw [components,Set.indicator_of_mem ht',he,Matrix.mulVec_zero]
      rfl
    rw [components,Set.indicator_of_notMem ht']
    rfl

def identityAction (D : FrameBundle A q) (i j : A.Index) (u : Tests A j q)
    (v : Tests A i q) : ℂ :=
  ∑ a, testPairing (fun x => components D i j u x a) (v a)

private theorem outputIff {K : BundleKernel D R} {j : A.Index} {u : Tests A j q}
    {d : ℕ} {s : Fin d → A.Index} {w : (k : Fin d) → Tests A (s k) q} :
    Output K j u d s w ↔ ∀ i v, bundleKernelAction K i j u v =
      ∑ k, identityAction R i (s k) (w k) v := by
  unfold Output identityAction
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  apply iff_of_eq
  apply congrArg (fun z => bundleKernelAction K i j u v = z)
  rw [Finset.sum_comm (f := fun k a => testPairing
    (fun x => components R i (s k) (w k) x a) (v a))]
  apply Finset.sum_congr rfl
  intro a _
  unfold testPairing
  simp only [Finset.sum_mul]
  apply integral_finsetSum
  intro k _
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ tsupport (v a)
    · exact ((componentsContinuous R i (s k) (w k) a).continuousAt
        ((patch A i).isOpen.mem_nhds ((v a).tsupport_subset h))).mul
        (v a).contDiff.continuous.continuousAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  exact IsCompact.of_isClosed_subset (v a).hasCompactSupport (isClosed_tsupport _)
    tsupport_mul_subset_right

theorem productFiniteOutput {H : FrameBundle A q} {T : BundleKernel R H}
    {M : BundleKernel D H} {K : BundleKernel D R}
    (hm : Product T K M) (j : A.Index) (u : Tests A j q)
    [Fintype ι] (s : ι → A.Index) (w : (k : ι) → Tests A (s k) q)
    (hw : ∀ i v, bundleKernelAction K i j u v = ∑ k, identityAction R i (s k) (w k) v)
    (i : A.Index) (v : Tests A i q) :
    bundleKernelAction M i j u v = ∑ k, bundleKernelAction T i (s k) (w k) v := by
  let e := (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp e (fun k => bundleKernelAction T i (s k) (w k) v)]
  apply (hm j u).2 _ (s ∘ e) (fun k => w (e k))
  apply outputIff.mpr
  intro l z
  rw [hw l z]
  exact (Equiv.sum_comp e (fun k => identityAction R l (s k) (w k) z)).symm

theorem productRightFinite {H : FrameBundle A q} {T : BundleKernel R H}
    {M : BundleKernel D H} {K : BundleKernel D R}
    (hm : Product T K M) (j : A.Index) (u : Tests A j q)
    [Fintype ι] (B : ι → BundleKernel D R) (N : ι → BundleKernel D H)
    (hn : ∀ r, Product T (B r) (N r)) (z : ι → Tests A j q)
    (hz : ∀ i v, bundleKernelAction K i j u v = ∑ r, bundleKernelAction (B r) i j (z r) v)
    (i : A.Index) (v : Tests A i q) :
    bundleKernelAction M i j u v = ∑ r, bundleKernelAction (N r) i j (z r) v := by
  choose d s w hw using fun r => (hn r j (z r)).1
  rw [productFiniteOutput hm j u (fun p : Σ r, Fin (d r) => s p.1 p.2)
    (fun p => w p.1 p.2) _ i v]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => ((hn r j (z r)).2 _ _ _ (hw r) i v).symm
  · intro l y
    rw [hz,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => outputIff.mp (hw r) l y

theorem weightIdentity (D : FrameBundle A q) (hf : ChartSmooth A f) (i j : A.Index)
    (u : Tests A j q) (v : Tests A i q) :
    identityAction D i j (weightTests hf j u) v =
      identityAction D i j u (weightTests hf i v) := by
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ overlap A j i
  · simp only [components,Set.indicator_of_mem h,Matrix.mulVec,dotProduct,weightTests,
      weightTest_apply,transition,(A.chart j).left_inv
        (show (A.chart i).symm x ∈ (A.chart j).source from h.2),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp [components,Set.indicator_of_notMem h]

theorem finiteInput (hρ : ∀ r, ChartSmooth A (ρ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r))) (j : A.Index) (u : Tests A j q) :
    ∃ t : Finset ι, ∀ r ∉ t, weightTests (hρ r) j u = 0 := by
  classical
  have ht (a : Fin q) := lf.finite_nonempty_inter_compact
    ((show IsCompact (tsupport (u a)) from (u a).hasCompactSupport).image_of_continuousOn
      ((A.chart j).continuousOn_symm.mono (u a).tsupport_subset))
  refine ⟨Finset.univ.biUnion (fun a => (ht a).toFinset),fun r hr => ?_⟩
  funext a
  ext x
  change u a x * ρ r ((A.chart j).symm x) = 0
  by_contra h
  exact hr (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,(ht a).mem_toFinset.mpr
    ⟨_,subset_tsupport _ (right_ne_zero_of_mul h),x,subset_tsupport _ (left_ne_zero_of_mul h),rfl⟩⟩)

theorem actionZero (K : BundleKernel D R) (i j : A.Index) (v : Tests A i q) :
    bundleKernelAction K i j 0 v = 0 := by
  have he (a : Fin q) : productTest (v a) (0 : TestSpace (patch A j)) = 0 := by
    ext z
    exact mul_zero _
  simp [bundleKernelAction,he]

private theorem rightSumAction
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (ρ r)) ∨ LocallyFinite (fun r => tsupport (χ r)))
    (ref : BundleKernel D R) (B : ι → BundleKernel D R)
    (j : A.Index) (u : Tests A j q) (t : Finset ι)
    (ht : ∀ r ∉ t, weightTests (hχ r) j u = 0) (i : A.Index) (v : Tests A i q) :
    bundleKernelAction (sumKernel ref (cutFinite hρ hχ lf B)) i j u v =
      ∑ r : t, bundleKernelAction (B r) i j (weightTests (hχ r) j u) (weightTests (hρ r) i v) := by
  have h := sumAction ref (cutFinite hρ hχ lf B) i j u v
  simp only [cutAction] at h
  refine (h.unique (hasSum_sum_of_ne_finset_zero (s := t)
    (fun r hr => by rw [ht r hr,actionZero]))).trans ?_
  exact (Finset.sum_attach t (fun r =>
    bundleKernelAction (B r) i j (weightTests (hχ r) j u) (weightTests (hρ r) i v))).symm

private theorem absorb (hρ : ChartSmooth A f) (hχ : ChartSmooth A g)
    (ha : ∀ y ∈ tsupport f, ∀ᶠ z in 𝓝 y, g z = 1)
    (j : A.Index) (u : Tests A j q) :
    weightTests hρ j (weightTests hχ j u) = weightTests hρ j u := by
  funext a
  ext t
  change u a t * g ((A.chart j).symm t) * f ((A.chart j).symm t) =
    u a t * f ((A.chart j).symm t)
  by_cases h : (A.chart j).symm t ∈ tsupport f
  · rw [(ha _ h).self_of_nhds,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]

theorem assembleRight [Nonempty ι] (comp : BundleCalculus.Expected.composition)
    (hP : Proper m P)
    (hρ : ∀ r, ChartSmooth A (ρ r)) (hχ : ∀ r, ChartSmooth A (χ r))
    (lf : LocallyFinite (fun r => tsupport (χ r)))
    (hc : ∀ r, IsCompact (tsupport (χ r)))
    (ha : ∀ r, ∀ y ∈ tsupport (ρ r), ∀ᶠ z in 𝓝 y, χ r z = 1)
    (hu : ∀ x, HasSum (fun r => ρ r x) 1)
    (B : ι → BundleKernel R D) (hb : ∀ r, IsBundlePsi (-m) (B r))
    (he : ∀ r, ∃ F, Error P (cutKernel (hχ r) (chartOne A) (B r)) F ∧ RightLocalized (ρ r) F) :
    ∃ Q : BundleKernel R D, Proper (-m) Q ∧ ∃ F, Error P Q F ∧ Smooth F := by
  classical
  let r₀ : ι := Classical.arbitrary ι
  choose F hF hloc using he
  unfold RightLocalized at hloc
  choose S hs hS using hloc
  have hsub : ∀ r, tsupport (ρ r) ⊆ tsupport (χ r) := by
    intro r y hy
    exact subset_tsupport _ (show χ r y ≠ 0 by rw [(ha r y hy).self_of_nhds]; exact one_ne_zero)
  have hf := lf.subset hsub
  let Q := sumKernel (B r₀) (cutFinite hχ hρ (.inl lf) B)
  have hQ : Proper (-m) Q := (patchPair (B r₀) hρ hχ lf hc ha B B hb hb).2
  obtain ⟨M,hm⟩ := (comp hP hQ).1
  let one := fun _ : ι => chartOne A
  let T := sumKernel (S r₀) (cutFinite one hχ (.inr lf) S)
  have ht : Smooth T := patchedSmooth (S r₀) one hχ (.inr lf) S hs
  refine ⟨Q,hQ,T,⟨M,hm,?_⟩,ht⟩
  intro i j u v
  obtain ⟨t,htχ⟩ := finiteInput hχ lf j u
  have htρ (r : ι) (hr : r ∉ t) : weightTests (hρ r) j u = 0 := by
    rw [← absorb (hρ r) (hχ r) (ha r),htχ r hr]
    funext a
    exact map_zero _
  have hid := partitionIdentity hρ hf hu (hF r₀) i j u v
  change HasSum (fun r => identityAction R i j u (weightTests (hρ r) i v))
    (identityAction R i j u v) at hid
  simp only [← weightIdentity] at hid
  have hi : identityAction R i j u v =
      ∑ r : t, identityAction R i j (weightTests (hρ r) j u) v := by
    refine (hid.unique (hasSum_sum_of_ne_finset_zero (s := t) ?_)).trans
      (Finset.sum_attach t (fun r => identityAction R i j (weightTests (hρ r) j u) v)).symm
    intro r hr
    rw [htρ r hr]
    have hz (x : E n) : components R i j 0 x = 0 := by
      by_cases hh : x ∈ overlap A j i
      · rw [components, Set.indicator_of_mem hh]
        exact Matrix.mulVec_zero _
      rw [components, Set.indicator_of_notMem hh]
    simp [identityAction,hz,testPairing]
  have he' := hF
  unfold Error at he'
  choose N hn en using he'
  have hp := productRightFinite hm j u
    (fun r : t => cutKernel (hχ r) (chartOne A) (B r)) (fun r => N r)
    (fun r => hn r) (fun r => weightTests (hρ r) j u) (by
      intro l y
      simp only [cutAction,weightOne]
      exact rightSumAction hχ hρ (.inl lf) (B r₀) B j u t htρ l y) i v
  change bundleKernelAction T i j u v = bundleKernelAction M i j u v - identityAction R i j u v
  rw [hp,hi,← Finset.sum_sub_distrib]
  refine (rightSumAction one hχ (.inr lf) (S r₀) S j u t htχ i v).trans ?_
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨w,hw,ew⟩ := hS r i j (weightTests (hχ r) j u) v
  rw [weightedUnique (hρ r) hw,absorb _ _ (ha r),en] at ew
  rw [weightOne]
  exact ew


/-- Product associativity on chart tests, even if the chosen representatives
for the two bracketings have different construction histories. -/
theorem assocAction {H J : FrameBundle A q} {K : BundleKernel H J}
    {U : BundleKernel R H} {V : BundleKernel D R}
    {KU : BundleKernel R J} {UV : BundleKernel D H} {X Y : BundleKernel D J}
    (hku : Product K U KU) (huv : Product U V UV)
    (hx : Product KU V X) (hy : Product K UV Y)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction X i j u v = bundleKernelAction Y i j u v := by
  obtain ⟨d,s,w,hw⟩ := (huv j u).1
  rw [(hx j u).2 d s w hw]
  choose e t z hz using fun r => (hku (s r) (w r)).1
  symm
  rw [productFiniteOutput hy j u (fun p : Σ r, Fin (e r) => t p.1 p.2)
    (fun p => z p.1 p.2) _ i v]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => ((hku (s r) (w r)).2 _ _ _ (hz r) i v).symm
  · intro l y
    rw [(huv j u).2 d s w hw,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => outputIff.mp (hz r) l y

theorem multiplyErrorRight {K : BundleKernel D R}
    {U : BundleKernel D D} {F : BundleKernel D D}
    {M N : BundleKernel D R}
    (hu : ∀ i j u v, bundleKernelAction U i j u v =
      bundleKernelAction F i j u v + identityAction D i j u v)
    (hm : Product K U M) (hn : Product K F N)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction M i j u v =
      bundleKernelAction N i j u v + bundleKernelAction K i j u v := by
  obtain ⟨d,s,w,hw⟩ := (hn j u).1
  let t : Fin d ⊕ Unit → A.Index := Sum.elim s (fun _ => j)
  let z : (r : Fin d ⊕ Unit) → Tests A (t r) q
    | .inl k => w k
    | .inr _ => u
  rw [productFiniteOutput hm j u t z _ i v]
  · rw [(hn j u).2 d s w hw,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    rfl
  · intro l y
    rw [hu,outputIff.mp hw,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    rfl

/-- Compare a left and a right inverse using actual products of the two
error kernels. The equality holds in every pair of frames. -/
theorem compareInverses (comp : BundleCalculus.Expected.composition)
    {B C : BundleKernel R D} {E : BundleKernel D D} {F : BundleKernel R R}
    {X Y : BundleKernel R D} (hp : Proper m P)
    (hb : Proper (-m) B) (hc : Proper (-m) C)
    (he : Error B P E) (hf : Error P C F) (hx : Product E C X) (hy : Product B F Y)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction B i j u v - bundleKernelAction C i j u v =
      bundleKernelAction X i j u v - bundleKernelAction Y i j u v := by
  obtain ⟨BP,hbp,e⟩ := he
  obtain ⟨PC,hpc,f⟩ := hf
  obtain ⟨L,hl⟩ := (comp ((comp hb hp).2 BP hbp).1 hc).1
  obtain ⟨M,hm⟩ := (comp hb ((comp hp hc).2 PC hpc).1).1
  have h := assocAction hbp hpc hl hm i j u v
  have hpc' : ∀ i j u v, bundleKernelAction PC i j u v =
      bundleKernelAction F i j u v + identityAction R i j u v :=
    fun i j u v => (sub_add_cancel _ _).symm.trans
      (congrArg (· + identityAction R i j u v) (f i j u v).symm)
  rw [multiplyErrorRight hpc' hm hy] at h
  obtain ⟨d,s,w,hw⟩ := (hl j u).1
  have h' : bundleKernelAction X i j u v =
      bundleKernelAction L i j u v - bundleKernelAction C i j u v := by
    rw [(hx j u).2 d s w hw,(hl j u).2 d s w hw,outputIff.mp hw,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => e i _ _ v
  rw [h',h]
  abel


open JointAnalysis.AN07 (splitCoords productOpen)
open private splitCompact splitStage from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03

/-- Local separated-test uniqueness on two possibly different chart domains. -/
theorem rectangleZero {U V W Z : Opens (E n)} (hw : W ≤ U) (hz : Z ≤ V)
    (T : RectangleTest U V →L[ℂ] ℂ)
    (h : ∀ (v : TestSpace U) (u : TestSpace V), tsupport v ⊆ W → tsupport u ⊆ Z →
      T (productTest v u) = 0)
    (φ : RectangleTest U V) (hφ : tsupport φ ⊆ rectangle W Z) : T φ = 0 := by
  let e := splitCoords n n
  have sub : (rectangle W Z : Set (E n × E n)) ⊆ (rectangle U V : Set (E n × E n)) := Set.prod_mono hw hz
  let F (t : TestFunction (productOpen W Z) ℂ ⊤) : RectangleTest U V := by
    have hs : tsupport (t ∘ e.symm) ⊆ e '' tsupport t :=
      closure_minimal (fun y hy => ⟨e.symm y,subset_tsupport t hy,e.apply_symm_apply y⟩)
        (t.hasCompactSupport.image e.continuous).isClosed
    exact ⟨t ∘ e.symm,t.contDiff.comp e.symm.contDiff,
      (t.hasCompactSupport.image e.continuous).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (by rintro _ ⟨x,hx,rfl⟩; exact sub (t.tsupport_subset hx))⟩
  let G : TestFunction (productOpen W Z) ℂ ⊤ →L[ℂ] RectangleTest U V :=
    TestFunction.limitCLM ℂ F (fun C hC =>
      (TestFunction.ofSupportedInCLM ℂ (K := splitCompact C)
        (by rintro _ ⟨y,hy,rfl⟩; exact sub (hC hy))).comp (splitStage C))
      (fun _ _ _ => by ext; rfl)
  have eq : T.comp G = 0 := by
    apply JointAnalysis.AN07.kernelUniqueness n n W Z
    intro v u t ht
    let v' : TestSpace U := ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans hw⟩
    let u' : TestSpace V := ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans hz⟩
    have he : G t = productTest v' u' := by
      ext z
      change t (e.symm z) = v z.1 * u z.2
      rw [ht,show splitCoords n n (e.symm z) = z from e.apply_symm_apply z]
    change T (G t) = 0
    rw [he]
    exact h v' u' v.tsupport_subset u.tsupport_subset
  have hs : tsupport (φ ∘ e) ⊆ e ⁻¹' tsupport φ :=
    closure_minimal (fun _ h => subset_tsupport φ h) ((isClosed_tsupport _).preimage e.continuous)
  let t : TestFunction (productOpen W Z) ℂ ⊤ :=
    ⟨φ ∘ e,φ.contDiff.comp e.contDiff,
      (e.toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) hs,fun _ h => hφ (hs h)⟩
  have he : G t = φ := TestFunction.ext fun z => congrArg φ (e.apply_symm_apply z)
  rw [← he]
  exact DFunLike.congr_fun eq t

private def singleTest (i : A.Index) (a : Fin q) (v : TestSpace (patch A i)) : Tests A i q :=
  fun c => if c = a then v else 0

private theorem singleAction (K : BundleKernel D R) (i j : A.Index) (a b : Fin q)
    (v : TestSpace (patch A i)) (u : TestSpace (patch A j)) :
    bundleKernelAction K i j (singleTest j b u) (singleTest i a v) =
      K.val i j a b (productTest v u) := by
  have hz (w : TestSpace (patch A j)) :
      productTest (0 : TestSpace (patch A i)) w = 0 := by ext; exact zero_mul _
  have hz' (w : TestSpace (patch A i)) :
      productTest w (0 : TestSpace (patch A j)) = 0 := by ext; exact mul_zero _
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [singleTest]
    · intro c _ h
      simp [singleTest,h,hz']
    · simp
  · intro c _ h
    exact Finset.sum_eq_zero fun d _ => by simp [singleTest,h,hz]
  · simp

private theorem singleIdentity (D : FrameBundle A q) (i j : A.Index) (a b : Fin q)
    (v : TestSpace (patch A i)) (u : TestSpace (patch A j))
    (h : ∀ x ∈ tsupport v, ∀ y ∈ tsupport u, (A.chart i).symm x ≠ (A.chart j).symm y) :
    identityAction D i j (singleTest j b u) (singleTest i a v) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  unfold testPairing
  suffices he : (fun x => components D i j (singleTest j b u) x c *
      singleTest i a v c x) = fun _ => (0 : ℂ) by rw [he,integral_zero]
  funext x
  by_cases hx : x ∈ tsupport v
  · by_cases hy : x ∈ overlap A j i
    · have hn : transition A j i x ∉ tsupport u := fun hu =>
        h x hx _ hu ((A.chart j).left_inv hy.2).symm
      have he : (fun d => singleTest j b u d (transition A j i x)) = 0 := by
        funext d
        by_cases hd : d = b <;> simp [singleTest,hd,image_eq_zero_of_notMem_tsupport hn]
      rw [components,Set.indicator_of_mem hy,he,Matrix.mulVec_zero]
      exact zero_mul _
    · rw [components,Set.indicator_of_notMem hy]
      exact zero_mul _
  · by_cases hc : c = a <;> simp [singleTest,hc,image_eq_zero_of_notMem_tsupport hx]

theorem errorSupport {K : BundleKernel D D} {F : BundleKernel D D}
    (he : ∀ i j u v, bundleKernelAction F i j u v =
      bundleKernelAction K i j u v - identityAction D i j u v) :
    bundleKernelSupport F ⊆ bundleKernelSupport K ∪ Set.diagonal A.Base := by
  intro z hz
  by_contra hn
  obtain ⟨hk,hd⟩ := not_or.mp hn
  change ¬ ¬ _ at hk
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,hv⟩ := not_not.mp hk
  let t := (A.chart i z.1,A.chart j z.2)
  let G := fun w : E n × E n => ((A.chart i).symm w.1,(A.chart j).symm w.2)
  have hG : ContinuousAt G t :=
    ((A.chart i).symm.continuousAt (show t.1 ∈ (A.chart i).target from (A.chart i).map_source hi) |>.comp (continuousAt_fst (p := t))).prodMk_nhds
      ((A.chart j).symm.continuousAt (show t.2 ∈ (A.chart j).target from (A.chart j).map_source hj) |>.comp (continuousAt_snd (p := t)))
  have ht : G t = z := Prod.ext ((A.chart i).left_inv hi) ((A.chart j).left_inv hj)
  obtain ⟨U,V,hu,hx,hv',hy,sub⟩ := mem_nhds_prod_iff'.mp (inter_mem (ho.mem_nhds hw)
    (hG (isClosed_diagonal.isOpen_compl.mem_nhds (ht.symm ▸ hd))))
  have su : (⟨U,hu⟩ : Opens (E n)) ≤ patch A i :=
    fun x h => (hs (sub (show (x,A.chart j z.2) ∈ U ×ˢ V from ⟨h,hy⟩)).1).1
  have sv : (⟨V,hv'⟩ : Opens (E n)) ≤ patch A j :=
    fun y h => (hs (sub (show (A.chart i z.1,y) ∈ U ×ˢ V from ⟨hx,h⟩)).1).2
  refine hz ⟨i,j,U ×ˢ V,hi,hj,hu.prod hv',⟨hx,hy⟩,Set.prod_mono su sv,?_⟩
  intro a b φ hφ
  refine rectangleZero su sv _ ?_ φ hφ
  intro v u hvu huv
  rw [← singleAction,he,singleAction,singleIdentity D i j a b v u
    (fun x h y k => (sub (show (x,y) ∈ U ×ˢ V from ⟨hvu h,huv k⟩)).2),sub_zero]
  apply hv
  have hsub : tsupport (productTest v u) ⊆ tsupport v ×ˢ tsupport u :=
    closure_minimal (fun z hz => ⟨subset_tsupport v (left_ne_zero_of_mul
      (show v z.1 * u z.2 ≠ 0 from hz)),subset_tsupport u (right_ne_zero_of_mul
      (show v z.1 * u z.2 ≠ 0 from hz))⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))
  exact fun w h => (sub (Set.prod_mono hvu huv (hsub h))).1

theorem errorProper (comp : BundleCalculus.Expected.composition)
    {l : ℝ} {B : BundleKernel R D} {F : BundleKernel D D}
    (hb : Proper l B) (hp : Proper m P) (he : Error B P F) : BundleProperlySupported F := by
  obtain ⟨K,hk,he⟩ := he
  have hs := errorSupport (K := K) (F := F) he
  have hd := ((comp hb hp).2 K hk).1.1
  have aux (f : A.Base × A.Base → A.Base) (hf : Continuous f)
      (heq : ∀ x, f (x,x) = x)
      (C : Set A.Base) (hc : IsCompact C)
      (hk' : IsCompact (bundleKernelSupport K ∩ f ⁻¹' C)) :
      IsCompact (bundleKernelSupport F ∩ f ⁻¹' C) := by
    apply (hk'.union (hc.image (continuous_id.prodMk continuous_id))).of_isClosed_subset
      ((closedSupport F).inter (hc.isClosed.preimage hf))
    rintro ⟨x,y⟩ ⟨h,hc'⟩
    rcases hs h with hm | hm
    · exact Or.inl ⟨hm,hc'⟩
    · change x = y at hm
      subst y
      exact Or.inr ⟨x,by rwa [← heq x],rfl⟩
  exact ⟨fun C hc => aux _ continuous_fst (fun _ => rfl) C hc (hd.1 C hc),
    fun C hc => aux _ continuous_snd (fun _ => rfl) C hc (hd.2 C hc)⟩

theorem actionNeg (K : BundleKernel D R) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction K i j (-u) v = -bundleKernelAction K i j u v := by
  have h (a b : Fin q) : productTest (v a) ((-u) b) = -productTest (v a) (u b) := by
    ext z
    exact mul_neg _ _
  simp only [bundleKernelAction,h,map_neg,Finset.sum_neg_distrib]

private theorem smoothCombination {U V W : BundleKernel D R}
    (hu : Smooth U) (hv : Smooth V) (hw : Smooth W) :
    ∃ M : BundleKernel D R, Smooth M ∧ ∀ i j u v, bundleKernelAction M i j u v =
      bundleKernelAction U i j u v + bundleKernelAction V i j u v -
        bundleKernelAction W i j u v := by
  let L : Fin 3 → BundleKernel D R := ![U,V,W]
  let χ : Fin 3 → A.Base → ℂ := ![1,1,-1]
  have hl : ∀ r, Smooth (L r) := by
    intro r
    fin_cases r
    · exact hu
    · exact hv
    · exact hw
  have neg : ChartSmooth A (-1) := fun _ => contDiffOn_const (c := (-1 : ℂ))
  have hχ : ∀ r, ChartSmooth A (χ r) := by
    intro r
    fin_cases r
    · exact chartOne A
    · exact chartOne A
    · exact neg
  let one := fun _ : Fin 3 => chartOne A
  have lf := locallyFinite_of_finite (fun r => tsupport (χ r))
  refine ⟨_,patchedSmooth U one hχ (.inr lf) L hl,fun i j u v => ?_⟩
  have hn : weightTests neg j u = -u := by
    funext b
    ext y
    exact mul_neg_one _
  have h := sumAction U (cutFinite one hχ (.inr lf) L) i j u v
  refine (h.unique (hasSum_fintype _)).trans ?_
  rw [Fin.sum_univ_three]
  change bundleKernelAction (cutKernel (chartOne A) (chartOne A) U) i j u v +
    bundleKernelAction (cutKernel (chartOne A) (chartOne A) V) i j u v +
    bundleKernelAction (cutKernel (chartOne A) neg W) i j u v = _
  simp only [cutAction,weightOne,hn,actionNeg,sub_eq_add_neg]

theorem productCombination {H : FrameBundle A q} {T : BundleKernel R H}
    {B C X Y : BundleKernel D R} {M N U V : BundleKernel D H}
    (hm : Product T B M) (hn : Product T C N) (hu : Product T X U) (hv : Product T Y V)
    (h : ∀ i j u v, bundleKernelAction B i j u v - bundleKernelAction C i j u v =
      bundleKernelAction X i j u v - bundleKernelAction Y i j u v)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction M i j u v = bundleKernelAction N i j u v +
      bundleKernelAction U i j u v - bundleKernelAction V i j u v := by
  have hr : ∀ r : Fin 3, Product T (![C,X,Y] r) (![N,U,V] r) := by
    intro r
    fin_cases r
    · exact hn
    · exact hu
    · exact hv
  refine (productRightFinite hm j u _ _ hr ![u,u,-u] ?_ i v).trans ?_
  · intro l w
    simp [Fin.sum_univ_three,actionNeg]
    rw [← sub_eq_add_neg,add_sub_assoc,← h l j u w]
    abel
  · simp [Fin.sum_univ_three,actionNeg,sub_eq_add_neg]

/-- A global left parametrix is also a right parametrix once an independent
right parametrix is known. Both products are taken in the given bundle calculus. -/
theorem rightOfLeft (comp : BundleCalculus.Expected.composition)
    (smooth : BundleCalculus.Expected.smoothing) (ideal : BundleCalculus.Expected.ideal)
    {B C : BundleKernel R D} {E : BundleKernel D D} {F : BundleKernel R R}
    (hp : Proper m P) (hb : Proper (-m) B) (hc : Proper (-m) C)
    (he : Error B P E) (se : Smooth E) (hf : Error P C F) (sf : Smooth F) :
    ∃ G, Error P B G ∧ Smooth G := by
  have pe : Proper 0 E := ⟨errorProper comp hb hp he,(smooth E).mpr se 0⟩
  have pf : Proper 0 F := ⟨errorProper comp hp hc hf,(smooth F).mpr sf 0⟩
  obtain ⟨X,hx,px,sx⟩ := ideal pe hc (.inl se)
  obtain ⟨Y,hy,py,sy⟩ := ideal hb pf (.inr sf)
  have h := compareInverses comp hp hb hc he hf hx hy
  obtain ⟨U,hu,_,su⟩ := ideal hp (show Proper 0 X from ⟨px,(smooth X).mpr sx 0⟩) (.inr sx)
  obtain ⟨V,hv,_,sv⟩ := ideal hp (show Proper 0 Y from ⟨py,(smooth Y).mpr sy 0⟩) (.inr sy)
  obtain ⟨G,sg,eg⟩ := smoothCombination sf su sv
  obtain ⟨M,hm⟩ := (comp hp hb).1
  obtain ⟨N,hn,en⟩ := hf
  refine ⟨G,⟨M,hm,fun i j u v => ?_⟩,sg⟩
  rw [eg,en,productCombination hm hn hu hv h]
  abel

theorem actionExt {K L : BundleKernel D R}
    (h : ∀ i j u v, bundleKernelAction K i j u v = bundleKernelAction L i j u v) :
    K = L := by
  have he : K.val = L.val := by
    funext i j a b
    apply ContinuousLinearMap.ext
    intro φ
    apply sub_eq_zero.mp
    apply rectangleZero (le_refl (patch A i)) (le_refl (patch A j))
      (K.val i j a b - L.val i j a b) _ φ φ.tsupport_subset
    intro v u _ _
    change K.val i j a b (productTest v u) - L.val i j a b (productTest v u) = 0
    rw [← singleAction,← singleAction,h,sub_self]
  cases K
  cases L
  congr

theorem cutPsi (hf : ChartSmooth A f) (hg : ChartSmooth A g) {K : BundleKernel D R}
    (hk : IsBundlePsi m K) : IsBundlePsi m (cutKernel hf hg K) := by
  let h := cutFinite (fun _ : Unit => hf) (fun _ => hg)
    (.inl (locallyFinite_of_finite _)) (fun _ => K)
  have he : sumKernel K h = cutKernel hf hg K := by
    apply actionExt
    intro i j u v
    exact ((sumAction K h i j u v).unique (hasSum_fintype _)).trans (Fintype.sum_unique _)
  rw [← he]
  exact patchedPsi K (fun _ : Unit => hf) (fun _ => hg)
    (.inl (locallyFinite_of_finite _)) (fun _ => K) (fun _ => hk)

theorem cutSupport (hf : ChartSmooth A f) (hg : ChartSmooth A g) (K : BundleKernel D R) :
    bundleKernelSupport (cutKernel hf hg K) ⊆ bundleKernelSupport K := by
  intro z h
  rintro ⟨i,j,W,hi,hj,ho,hw,hs,hv⟩
  exact h ⟨i,j,W,hi,hj,ho,hw,hs,fun a b φ hφ =>
    hv a b (weightTest (pairSmooth hf hg i j) φ)
      (Set.Subset.trans tsupport_mul_subset_left hφ)⟩

theorem cutProper (hf : ChartSmooth A f) (hg : ChartSmooth A g) {K : BundleKernel D R}
    (hk : Proper m K) : Proper m (cutKernel hf hg K) := by
  have hs := cutSupport hf hg K
  have hc := closedSupport (cutKernel hf hg K)
  refine ⟨⟨fun C h => (hk.1.1 C h).of_isClosed_subset
    (hc.inter (h.isClosed.preimage continuous_fst)) (Set.inter_subset_inter hs Set.Subset.rfl),
    fun C h => (hk.1.2 C h).of_isClosed_subset
    (hc.inter (h.isClosed.preimage continuous_snd)) (Set.inter_subset_inter hs Set.Subset.rfl)⟩,
    cutPsi hf hg hk.2⟩

theorem disjointSmooth (hf : ChartSmooth A f) (hg : ChartSmooth A g) {K : BundleKernel D R}
    (hk : IsBundlePsi m K) (hs : Disjoint (tsupport f) (tsupport g)) :
    Smooth (cutKernel hf hg K) := by
  refine ⟨(cutPsi hf hg hk).1,fun i a b => ?_⟩
  obtain ⟨k,hd,he⟩ := hk.2 i a b |>.1
  let w := pairWeight A f g i i
  have hw : ContDiffOn ℝ ∞ w (kernelDomain (patch A i) : Set _) := pairSmooth hf hg i i
  have hz (x : E n) (hx : x ∈ patch A i) : (x,x) ∉ tsupport w := by
    let y := (A.chart i).symm x
    have h : y ∉ tsupport f ∨ y ∉ tsupport g :=
      or_iff_not_imp_left.mpr (fun hh => Set.disjoint_left.mp hs (not_not.mp hh))
    have ht := (A.chart i).symm.continuousAt hx
    rw [tsupport,mem_closure_iff_frequently]
    apply not_frequently.mpr
    rcases h with h | h
    · filter_upwards [(ht.comp (continuousAt_fst (p := (x,x))))
        ((isClosed_tsupport f).isOpen_compl.mem_nhds h)] with z hz
      exact fun hn => (left_ne_zero_of_mul hn) (image_eq_zero_of_notMem_tsupport hz)
    · filter_upwards [(ht.comp (continuousAt_snd (p := (x,x))))
        ((isClosed_tsupport g).isOpen_compl.mem_nhds h)] with z hz
      exact fun hn => (right_ne_zero_of_mul hn) (image_eq_zero_of_notMem_tsupport hz)
  refine ⟨k * w,?_,?_⟩
  · rintro ⟨x,y⟩ h
    by_cases hxy : x = y
    · subst y
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds (hz x h.1)] with z he'
      simp [image_eq_zero_of_notMem_tsupport he']
    have hn := inter_mem ((kernelDomain (patch A i)).isOpen.mem_nhds h)
      (isClosed_diagonal.isOpen_compl.mem_nhds (show (x,y) ∉ Set.diagonal (E n) from hxy))
    exact ((hd.contDiffAt hn).mul (hw.contDiffAt
      ((kernelDomain (patch A i)).isOpen.mem_nhds h))).contDiffWithinAt
  · intro φ
    refine (he (weightTest hw φ) ?_).trans ?_
    · rintro ⟨x,y⟩ h
      have hxy := φ.tsupport_subset (tsupport_mul_subset_left h)
      refine ⟨hxy,fun e => ?_⟩
      change x = y at e
      subst y
      exact hz x hxy.1 (tsupport_mul_subset_right h)
    · unfold kernelPairing
      apply integral_congr_ae
      filter_upwards with z
      change k z * (φ z * w z) = k z * w z * φ z
      ring

def addKernel (U V : BundleKernel D R) : BundleKernel D R :=
  sumKernel U (cutFinite (fun _ : Bool => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) (fun r => if r then U else V))

theorem addAction (U V : BundleKernel D R) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (addKernel U V) i j u v =
      bundleKernelAction U i j u v + bundleKernelAction V i j u v := by
  have h := sumAction U (cutFinite (fun _ : Bool => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) (fun r => if r then U else V)) i j u v
  refine (h.unique (hasSum_fintype _)).trans ?_
  simp [cutAction,weightOne]

theorem addSmooth {U V : BundleKernel D R} (hu : Smooth U) (hv : Smooth V) :
    Smooth (addKernel U V) :=
  patchedSmooth U (fun _ : Bool => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) (fun r => if r then U else V)
    (fun r => by split <;> assumption)

theorem chartNegOne (A : SmoothAtlas n) : ChartSmooth A (-1) :=
  fun _ => contDiffOn_const (c := (-1 : ℂ))

def negKernel (U : BundleKernel D R) := cutKernel (chartOne A) (chartNegOne A) U

theorem negAction (U : BundleKernel D R) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (negKernel U) i j u v = -bundleKernelAction U i j u v := by
  have hn : weightTests (chartNegOne A) j u = -u := by
    funext b
    ext y
    exact mul_neg_one _
  rw [negKernel,cutAction,weightOne,hn,actionNeg]

theorem changeError {B C : BundleKernel R D} {Q : BundleKernel D R} {F : BundleKernel D D}
    (he : Error B P F) {M : BundleKernel D D} (hm : Product C Q M) :
    ∃ G, Error C Q G := by
  obtain ⟨N,hn,en⟩ := he
  refine ⟨addKernel (addKernel F M) (negKernel N),M,hm,fun i j u v => ?_⟩
  rw [addAction,addAction,negAction,en]
  abel

private theorem disjointRemainder (ha : ∀ y ∈ tsupport f, ∀ᶠ z in 𝓝 y, g z = 1) :
    Disjoint (tsupport f) (tsupport (g - 1)) := by
  apply Set.disjoint_left.mpr
  intro y hy
  rw [tsupport,mem_closure_iff_frequently]
  apply not_frequently.mpr
  filter_upwards [ha y hy] with z hz
  exact fun hn => hn (sub_eq_zero.mpr hz)

private theorem remainderSmooth (hg : ChartSmooth A g) : ChartSmooth A (g - 1) :=
  fun i => (hg i).sub (chartOne A i)

private theorem remainderTests (hg : ChartSmooth A g) (j : A.Index) (u : Tests A j q) :
    weightTests (remainderSmooth hg) j u = weightTests hg j u - u := by
  funext a
  ext t
  change u a t * (g ((A.chart j).symm t) - 1) = u a t * g ((A.chart j).symm t) - u a t
  ring

theorem actionSubInput (K : BundleKernel D R) (i j : A.Index)
    (u w : Tests A j q) (v : Tests A i q) :
    bundleKernelAction K i j (u - w) v =
      bundleKernelAction K i j u v - bundleKernelAction K i j w v := by
  have h (a b : Fin q) : productTest (v a) ((u - w) b) =
      productTest (v a) (u b) - productTest (v a) (w b) := by
    ext z
    exact mul_sub _ _ _
  simp only [bundleKernelAction,h,map_sub,Finset.sum_sub_distrib]

theorem actionSubOutput (K : BundleKernel D R) (i j : A.Index)
    (u : Tests A j q) (v w : Tests A i q) :
    bundleKernelAction K i j u (v - w) =
      bundleKernelAction K i j u v - bundleKernelAction K i j u w := by
  have h (a b : Fin q) : productTest ((v - w) a) (u b) =
      productTest (v a) (u b) - productTest (w a) (u b) := by
    ext z
    exact sub_mul _ _ _
  simp only [bundleKernelAction,h,map_sub,Finset.sum_sub_distrib]

theorem truncateLeft (comp : BundleCalculus.Expected.composition)
    (ideal : BundleCalculus.Expected.ideal)
    {B : BundleKernel R D} {F : BundleKernel D D} (hp : Proper m P) (hb : Proper (-m) B)
    (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    (ha : ∀ y ∈ tsupport f, ∀ᶠ z in 𝓝 y, g z = 1)
    (he : Error B P F) (hl : LeftLocalized f F) :
    ∃ G, Error (cutKernel (chartOne A) hg B) P G ∧ LeftLocalized f G := by
  obtain ⟨M,hm⟩ := (comp (cutProper (chartOne A) hg hb) hp).1
  obtain ⟨G,hg'⟩ := changeError he hm
  obtain ⟨X,hx,_,sx⟩ := ideal (cutProper hf (remainderSmooth hg) hb) hp
    (.inl (disjointSmooth hf _ hb.2 (disjointRemainder ha)))
  obtain ⟨S,hs,es⟩ := hl
  refine ⟨G,hg',addKernel S X,addSmooth hs sx,fun i j u v => ?_⟩
  obtain ⟨w,hw,ew⟩ := es i j u v
  refine ⟨w,hw,?_⟩
  obtain ⟨N,hn,en⟩ := he
  obtain ⟨M',hm',em⟩ := hg'
  obtain ⟨d,s,t,ht⟩ := (hn j u).1
  rw [addAction,ew,en,em,(hn j u).2 d s t ht,(hm' j u).2 d s t ht,(hx j u).2 d s t ht,
    weightedUnique hf hw]
  simp only [cutAction,weightOne,remainderTests hg,actionSubInput,Finset.sum_sub_distrib]
  abel

theorem truncateRight (comp : BundleCalculus.Expected.composition)
    (ideal : BundleCalculus.Expected.ideal)
    {B : BundleKernel R D} {F : BundleKernel R R} (hp : Proper m P) (hb : Proper (-m) B)
    (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    (ha : ∀ y ∈ tsupport f, ∀ᶠ z in 𝓝 y, g z = 1)
    (he : Error P B F) (hl : RightLocalized f F) :
    ∃ G, Error P (cutKernel hg (chartOne A) B) G ∧ RightLocalized f G := by
  obtain ⟨M,hm⟩ := (comp hp (cutProper hg (chartOne A) hb)).1
  obtain ⟨G,hg'⟩ := changeError he hm
  obtain ⟨X,hx,_,sx⟩ := ideal hp (cutProper (remainderSmooth hg) hf hb)
    (.inr (disjointSmooth _ hf hb.2 (disjointRemainder ha).symm))
  obtain ⟨S,hs,es⟩ := hl
  refine ⟨G,hg',addKernel S X,addSmooth hs sx,fun i j u v => ?_⟩
  obtain ⟨w,hw,ew⟩ := es i j u v
  refine ⟨w,hw,?_⟩
  obtain ⟨N,hn,en⟩ := he
  obtain ⟨M',hm',em⟩ := hg'
  have hprod := productRightFinite hm' j w
    ![B,cutKernel (remainderSmooth hg) hf B] ![N,X] (by
      intro r
      fin_cases r
      · exact hn
      · exact hx) ![w,u] (by
      intro l y
      simp [Fin.sum_univ_two,cutAction,weightOne,remainderTests hg,actionSubOutput,
        weightedUnique hf hw]) i v
  rw [addAction,ew,en,em,hprod]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  abel

theorem existsProper (quant : BundleCalculus.Expected.quantize)
    (D R : FrameBundle A q) (l : ℝ) : ∃ K : BundleKernel D R, Proper l K := by
  have hz : Symbol D R l (fun _ _ => 0) := by
    constructor
    · intro i
      constructor
      · intro a b x hx ξ hξ r hr
        simp
      · intro a b
        exact contDiffOn_const
    · intro i j t ht ξ hξ
      simp
  obtain ⟨K,hk,ho,_⟩ := quant D R l _ hz
  exact ⟨K,hk,ho.1,fun i a b => (ho.2 i a b).1⟩

theorem emptyGlobal [IsEmpty A.Base] (quant : BundleCalculus.Expected.quantize)
    (ideal : BundleCalculus.Expected.ideal) (hp : Proper m P) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧
      ∃ E F, Error B P E ∧ Smooth E ∧ Error P B F ∧ Smooth F := by
  obtain ⟨K,hk⟩ := existsProper quant R D (-m)
  have hd : Disjoint (tsupport (1 : A.Base → ℂ)) (tsupport (1 : A.Base → ℂ)) :=
    Set.disjoint_left.mpr fun x => isEmptyElim x
  have hb := cutProper (chartOne A) (chartOne A) hk
  have hs := disjointSmooth (chartOne A) (chartOne A) hk.2 hd
  obtain ⟨E,he,_,se⟩ := ideal hb hp (.inl hs)
  obtain ⟨F,hf,_,sf⟩ := ideal hp hb (.inr hs)
  refine ⟨_,hb,E,F,⟨E,he,?_⟩,se,⟨F,hf,?_⟩,sf⟩
  · intro i
    exact isEmptyElim ((A.chart i).symm 0)
  · intro i
    exact isEmptyElim ((A.chart i).symm 0)

/-- Patch localized parametrices for compactly supported smooth functions
and obtain a common inverse by the two-sided smoothing ideal. -/
theorem globalFromLocalized (micro : MicrolocalInverse.Expected.twoSided)
    (cuts : BundleCalculus.Expected.cutoffs) (quant : BundleCalculus.Expected.quantize)
    (comp : BundleCalculus.Expected.composition) (smooth : BundleCalculus.Expected.smoothing)
    (ideal : BundleCalculus.Expected.ideal) (loc : Expected.localized) :
    Expected.globalInverse := by
  intro n q A D R m P hp hell
  cases isEmpty_or_nonempty A.Base with
  | inl h =>
    let _ := h
    exact emptyGlobal quant ideal hp
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨I,ρ,χ,hu,lf,h⟩ := globalPartition micro cuts hp hell
    have : Nonempty I := by
      by_contra! hempty
      have eq : (1 : ℂ) = 0 := (hu x).unique (by simp)
      exact one_ne_zero eq
    have hc := fun r => (h r).1
    have ha := fun r => (h r).2.1
    have hr : ∀ r, ChartSmooth A (ρ r) := fun r i => ((h r).2.2.1 i).1
    have ht : ∀ r, ChartSmooth A (χ r) := fun r i => ((h r).2.2.1 i).2
    have hρ (r : I) : HasCompactSupport (ρ r) :=
      (hc r).of_isClosed_subset (isClosed_tsupport _) (fun y hy =>
        subset_tsupport _ (show χ r y ≠ 0 by rw [(ha r y hy).self_of_nhds]; exact one_ne_zero))
    have hloc := fun r => loc hp Set.univ isOpen_univ (fun z _ => hell z)
      (ρ r) (hρ r) (Set.subset_univ _) (hr r)
    choose B hb eb using fun r => (hloc r).1
    choose C hc' ec using fun r => (hloc r).2
    obtain ⟨Q,hq,E,he,se⟩ := assembleLeft comp hp hr ht lf hc ha hu B (fun r => (hb r).2)
      (fun r => by
        obtain ⟨F,hf,hl⟩ := eb r
        exact truncateLeft comp ideal hp (hb r) (hr r) (ht r) (ha r) hf hl)
    obtain ⟨T,hT,F,hf,sf⟩ := assembleRight comp hp hr ht lf hc ha hu C (fun r => (hc' r).2)
      (fun r => by
        obtain ⟨G,hg,hl⟩ := ec r
        exact truncateRight comp ideal hp (hc' r) (hr r) (ht r) (ha r) hg hl)
    obtain ⟨G,hg,sg⟩ := rightOfLeft comp smooth ideal hp hq hT he se hf sf
    exact ⟨Q,hq,E,G,he,se,hg,sg⟩

/-- A point outside the support admits a vanishing neighborhood in any
chosen pair of charts through it. -/
theorem vanishingChart {K : BundleKernel D R} {z : A.Base × A.Base}
    (h : z ∉ bundleKernelSupport K) (hi : z.1 ∈ (A.chart i).source)
    (hj : z.2 ∈ (A.chart j).source) :
    ∃ W ∈ 𝓝 (A.chart i z.1,A.chart j z.2),
      ∀ a b (φ : RectangleTest (patch A i) (patch A j)), tsupport φ ⊆ W →
        K.val i j a b φ = 0 := by
  change ¬ ¬ _ at h
  obtain ⟨k,l,V,hk,hl,ho,hv,_,he⟩ := not_not.mp h
  let T := fun p : E n × E n => (transition A k i p.1,transition A l j p.2)
  let t := (A.chart i z.1,A.chart j z.2)
  have ht : ContinuousAt T t :=
    (((diff_trans hk hi).continuousAt).comp (f := Prod.fst) (x := t) (continuousAt_fst (p := t))).prodMk_nhds
      (((diff_trans hl hj).continuousAt).comp (f := Prod.snd) (x := t) (continuousAt_snd (p := t)))
  have ht' : T t ∈ V := by
    simpa only [T,t,trans_at hi,trans_at hj] using hv
  refine ⟨_,inter_mem (prod_mem_nhds (in_overlap hk hi) (in_overlap hl hj))
    (ht (ho.mem_nhds ht')),?_⟩
  intro a b φ hφ
  obtain ⟨ψ,hψ,eq⟩ := K.glue i j k l a b φ (fun _ hm => (hφ hm).1)
  rw [eq]
  have hc : IsCompact (T '' tsupport φ) := by
    apply IsCompact.image_of_continuousOn φ.hasCompactSupport
    exact (((A.smooth k i).continuousOn.comp continuousOn_fst
      (fun _ hp => (hφ hp).1.1))).prodMk ((A.smooth l j).continuousOn.comp continuousOn_snd
        (fun _ hp => (hφ hp).1.2))
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  apply he
  apply Set.Subset.trans _ (show T '' tsupport φ ⊆ V from
    by rintro _ ⟨p,hp,rfl⟩; exact (hφ hp).2)
  apply closure_minimal _ hc.isClosed
  intro p hp
  change ψ c d p ≠ 0 at hp
  rw [hψ] at hp
  by_cases hm : p ∈ overlap A i k ×ˢ overlap A j l
  · rw [Set.indicator_of_mem hm] at hp
    refine ⟨_,subset_tsupport φ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),?_⟩
    exact Prod.ext (by
      change transition A k i (A.chart i ((A.chart k).symm p.1)) = p.1
      rw [trans_at (show (A.chart k).symm p.1 ∈ (A.chart i).source from hm.1.2)]
      exact (A.chart k).right_inv hm.1.1)
      (by
      change transition A l j (A.chart j ((A.chart l).symm p.2)) = p.2
      rw [trans_at (show (A.chart l).symm p.2 ∈ (A.chart j).source from hm.2.2)]
      exact (A.chart l).right_inv hm.2.1)
  exact False.elim (hp (Set.indicator_of_notMem hm _))

section Finite
variable [Fintype ι]

def finiteKernel (ref : BundleKernel D R) (L : ι → BundleKernel D R) : BundleKernel D R :=
  sumKernel ref (L := L) (fun _ _ _ _ _ _ => ⟨Finset.univ,fun r h => (h (Finset.mem_univ r)).elim⟩)

theorem finiteAction (ref : BundleKernel D R) (L : ι → BundleKernel D R)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (finiteKernel ref L) i j u v =
      ∑ r, bundleKernelAction (L r) i j u v :=
  (sumAction ref (L := L) (fun _ _ _ _ _ _ =>
    ⟨Finset.univ,fun r h => (h (Finset.mem_univ r)).elim⟩) i j u v).unique (hasSum_fintype _)

private theorem finiteEq (ref : BundleKernel D R) (L : ι → BundleKernel D R) :
    finiteKernel ref L = sumKernel ref (cutFinite (fun _ => chartOne A) (fun _ => chartOne A)
      (.inl (locallyFinite_of_finite _)) L) := by
  apply actionExt
  intro i j u v
  rw [finiteAction]
  have h := sumAction ref (cutFinite (fun _ => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) L) i j u v
  exact (h.unique (by simpa only [cutAction,weightOne] using
    (hasSum_fintype (fun r => bundleKernelAction (L r) i j u v)))).symm

theorem finiteSmooth (ref : BundleKernel D R) (hl : ∀ r, Smooth (L r)) :
    Smooth (finiteKernel ref L) := by
  rw [finiteEq]
  exact patchedSmooth ref (fun _ => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) L hl

theorem finiteProper (ref : BundleKernel D R) (hl : ∀ r, Proper m (L r)) :
    Proper m (finiteKernel ref L) := by
  have hs : bundleKernelSupport (finiteKernel ref L) ⊆ ⋃ r, bundleKernelSupport (L r) := by
    intro z hz
    by_contra hn
    obtain ⟨i,hi⟩ := A.cover z.1
    obtain ⟨j,hj⟩ := A.cover z.2
    choose W hw he using fun r => vanishingChart (K := L r) (z := z)
      (fun h => hn (Set.mem_iUnion.mpr ⟨r,h⟩)) hi hj
    have ht : (A.chart i z.1,A.chart j z.2) ∈ rectangle (patch A i) (patch A j) :=
      ⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩
    obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (inter_mem
      ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds ht) (iInter_mem.mpr hw))
    refine hz ⟨i,j,V,hi,hj,ho,hx,fun _ h => (hv h).1,?_⟩
    intro a b φ hφ
    change (∑' r, (L r).val i j a b φ) = 0
    rw [tsum_fintype]
    exact Finset.sum_eq_zero fun r _ => he r a b φ (fun _ h => Set.mem_iInter.mp (hv (hφ h)).2 r)
  have aux (p : A.Base × A.Base → A.Base) (hp : Continuous p)
      (C : Set A.Base) (hc : IsCompact C)
      (ht : ∀ r, IsCompact (bundleKernelSupport (L r) ∩ p ⁻¹' C)) :
      IsCompact (bundleKernelSupport (finiteKernel ref L) ∩ p ⁻¹' C) := by
    have h := isCompact_iUnion ht
    rw [← Set.iUnion_inter] at h
    exact h.of_isClosed_subset ((closedSupport _).inter (hc.isClosed.preimage hp))
      (Set.inter_subset_inter hs Set.Subset.rfl)
  refine ⟨⟨fun C hc => aux _ continuous_fst C hc (fun r => (hl r).1.1 C hc),
    fun C hc => aux _ continuous_snd C hc (fun r => (hl r).1.2 C hc)⟩,?_⟩
  rw [finiteEq]
  exact patchedPsi ref (fun _ => chartOne A) (fun _ => chartOne A)
    (.inl (locallyFinite_of_finite _)) L (fun r => (hl r).2)
end Finite

/-- A conic partition of the identity modulo a smooth kernel over the
specified test support. Each term is an order zero bundle operator. -/
def AngularPartition (D : FrameBundle A q) (φ : A.Base → ℂ) (G : ι → Set (PuncturedCotangent A))
    [Fintype ι] : Prop :=
  ∃ (T : ι → BundleKernel D D) (S : BundleKernel D D),
    (∀ r, Proper 0 (T r) ∧ bundleMicrosupport (T r) ⊆ G r) ∧ Smooth S ∧
    ∀ i j u v, ((∀ a, ∀ x ∈ tsupport (v a), (A.chart i).symm x ∈ tsupport φ) ∨
      (∀ b, ∀ y ∈ tsupport (u b), (A.chart j).symm y ∈ tsupport φ)) →
      ∑ r, bundleKernelAction (T r) i j u v =
        bundleKernelAction S i j u v + identityAction D i j u v

theorem weightedSupport (hf : ChartSmooth A f) (i : A.Index) (u : Tests A i q)
    (a : Fin q) (x : E n) (hx : x ∈ tsupport (weightTests hf i u a)) :
    (A.chart i).symm x ∈ tsupport f := by
  have ht : x ∈ patch A i := (weightTests hf i u a).tsupport_subset hx
  by_contra hn
  have hi := (A.chart i).symm.continuousAt ht
  apply (mem_closure_iff_frequently.mp hx)
  filter_upwards [hi ((isClosed_tsupport f).isOpen_compl.mem_nhds hn)] with y hy
  exact fun h => (right_ne_zero_of_mul (show u a y * f ((A.chart i).symm y) ≠ 0 from h))
    (image_eq_zero_of_notMem_tsupport hy)

section Angular
variable [Fintype ι] [Nonempty ι]

theorem angularLeft (comp : BundleCalculus.Expected.composition)
    (hp : Proper m P) (hf : ChartSmooth A f)
    (p : ι → InversePatch m P) (ha : AngularPartition D f (fun r => (p r).G)) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧ ∃ E, Error B P E ∧ LeftLocalized f E := by
  classical
  let r₀ := Classical.arbitrary ι
  obtain ⟨T,S,ht,hs,es⟩ := ha
  choose B hb using fun r => (comp (ht r).1 (p r).proper).1
  have pb (r : ι) : Proper (-m) (B r) := by
    simpa only [zero_add] using ((comp (ht r).1 (p r).proper).2 _ (hb r)).1
  choose X hx sx using fun r =>
    ((p r).productsL (F := D) (l := 0)).1 (T r) (ht r).1 (ht r).2
  choose M hm using fun r => (comp (pb r) hp).1
  have hlocal (r : ι) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
      bundleKernelAction (M r) i j u v = bundleKernelAction (X r) i j u v +
        bundleKernelAction (T r) i j u v := by
    obtain ⟨N,hn,en⟩ := (p r).errL
    obtain ⟨Y,hy⟩ := (comp (ht r).1 ((comp (p r).proper hp).2 N hn).1).1
    rw [assocAction (hb r) hn (hm r) hy]
    apply multiplyErrorRight _ hy (hx r)
    intro i j u v
    rw [en]
    exact (sub_add_cancel _ _).symm
  have pq := finiteProper (B r₀) pb
  obtain ⟨Q,hq⟩ := (comp pq hp).1
  obtain ⟨E,hE⟩ := changeError (p r₀).errL hq
  refine ⟨_,pq,E,hE,_,smoothCut hf (chartOne A) (addSmooth (finiteSmooth S sx) hs),?_⟩
  intro i j u v
  let w := weightTests hf i v
  refine ⟨w,weightedTests hf i v,?_⟩
  obtain ⟨N,hn,en⟩ := hE
  have hsum : bundleKernelAction N i j u w = ∑ r, bundleKernelAction (M r) i j u w := by
    obtain ⟨d,s,t,hw⟩ := (hn j u).1
    rw [(hn j u).2 d s t hw]
    simp only [finiteAction,fun r => (hm r j u).2 d s t hw i w]
    rw [Finset.sum_comm]
  rw [cutAction,weightOne,addAction,finiteAction,en,hsum]
  simp only [hlocal,Finset.sum_add_distrib]
  rw [es i j u w (.inl (weightedSupport hf i v))]
  change _ = _ + (_ + identityAction D i j u w) - identityAction D i j u w
  abel

theorem angularRight (comp : BundleCalculus.Expected.composition)
    (hp : Proper m P) (hf : ChartSmooth A f)
    (p : ι → InversePatch m P) (ha : AngularPartition R f (fun r => (p r).G)) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧ ∃ E, Error P B E ∧ RightLocalized f E := by
  classical
  let r₀ := Classical.arbitrary ι
  obtain ⟨T,S,ht,hs,es⟩ := ha
  choose B hb using fun r => (comp (p r).proper (ht r).1).1
  have pb (r : ι) : Proper (-m) (B r) := by
    simpa only [add_zero] using ((comp (p r).proper (ht r).1).2 _ (hb r)).1
  choose X hx sx using fun r =>
    ((p r).productsR (F := R) (l := 0)).2 (T r) (ht r).1 (ht r).2
  choose M hm using fun r => (comp hp (pb r)).1
  have hlocal (r : ι) (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
      bundleKernelAction (M r) i j u v = bundleKernelAction (X r) i j u v +
        bundleKernelAction (T r) i j u v := by
    obtain ⟨N,hn,en⟩ := (p r).errR
    obtain ⟨Y,hy⟩ := (comp ((comp hp (p r).proper).2 N hn).1 (ht r).1).1
    rw [← assocAction hn (hb r) hy (hm r)]
    obtain ⟨d,s,t,hw⟩ := (hy j u).1
    rw [(hy j u).2 d s t hw,(hx r j u).2 d s t hw,outputIff.mp hw]
    simp only [en,Finset.sum_sub_distrib,identityAction]
    exact (sub_add_cancel _ _).symm
  have pq := finiteProper (B r₀) pb
  obtain ⟨Q,hq⟩ := (comp hp pq).1
  obtain ⟨E,hE⟩ := changeError (p r₀).errR hq
  refine ⟨_,pq,E,hE,_,smoothCut (chartOne A) hf (addSmooth (finiteSmooth S sx) hs),?_⟩
  intro i j u v
  let w := weightTests hf j u
  refine ⟨w,weightedTests hf j u,?_⟩
  obtain ⟨N,hn,en⟩ := hE
  have hsum := productRightFinite hn j w B M hm (fun _ => w)
    (fun l y => finiteAction _ _ _ _ _ _) i v
  rw [cutAction,weightOne,addAction,finiteAction,en,hsum]
  simp only [hlocal,Finset.sum_add_distrib]
  rw [es i j w v (.inr (weightedSupport hf j u))]
  change _ = _ + (_ + identityAction R i j w v) - identityAction R i j w v
  abel

end Angular

section Identity

private def diagValue (D : FrameBundle A q) (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) (x : E n) :=
  (overlap A j i).indicator (fun t => D.S i j (transition A j i t) a b *
    φ (t,transition A j i t)) x

private theorem diagCompact (A : SmoothAtlas n) (i j : A.Index)
    (C : Set (E n × E n)) (hc : IsCompact C) (hs : C ⊆ rectangle (patch A i) (patch A j)) :
    ∃ T : Set (E n), IsCompact T ∧ T ⊆ overlap A j i ∧
      ∀ x ∈ overlap A j i, (x,transition A j i x) ∈ C → x ∈ T := by
  let S := {z ∈ C | (A.chart i).symm z.1 = (A.chart j).symm z.2}
  have hS : IsClosed S := hc.isClosed.isClosed_eq
    ((A.chart i).continuousOn_symm.comp continuousOn_fst (fun _ h => (hs h).1))
    ((A.chart j).continuousOn_symm.comp continuousOn_snd (fun _ h => (hs h).2))
  refine ⟨Prod.fst '' S,(hc.of_isClosed_subset hS (fun _ h => h.1)).image continuous_fst,?_,?_⟩
  · rintro _ ⟨z,⟨hz,he⟩,rfl⟩
    exact ⟨(hs hz).1,show (A.chart i).symm z.1 ∈ (A.chart j).source from
      he.symm ▸ (A.chart j).map_target (hs hz).2⟩
  · intro x hx h
    exact ⟨(x,transition A j i x),⟨h,((A.chart j).left_inv hx.2).symm⟩,rfl⟩

private theorem diagFamily {Y : Type} [TopologicalSpace Y] (D : FrameBundle A q)
    (i j : A.Index) (a b : Fin q) (φ : Y → RectangleTest (patch A i) (patch A j))
    (hφ : Continuous (fun p : Y × (E n × E n) => φ p.1 p.2))
    (C : Set (E n × E n)) (hc : IsCompact C) (hs : C ⊆ rectangle (patch A i) (patch A j))
    (ht : ∀ y, tsupport (φ y) ⊆ C) :
    Continuous (fun p : Y × E n => diagValue D i j a b (φ p.1) p.2) ∧
    ∃ T : Set (E n), IsCompact T ∧ ∀ y x, x ∉ T → diagValue D i j a b (φ y) x = 0 := by
  obtain ⟨T,htc,htu,he⟩ := diagCompact A i j C hc hs
  have hz (y : Y) (x : E n) (hx : x ∉ T) : diagValue D i j a b (φ y) x = 0 := by
    by_cases h : x ∈ overlap A j i
    · rw [diagValue,Set.indicator_of_mem h]
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hm => hx (he x h (ht y hm))))
    exact Set.indicator_of_notMem h _
  refine ⟨continuous_iff_continuousAt.mpr ?_,T,htc,hz⟩
  intro p
  by_cases hp : p.2 ∈ T
  · have h := htu hp
    have ho : IsOpen (overlap A j i) :=
      (A.chart i).symm.isOpen_inter_preimage (A.chart j).open_source
    have ho' : IsOpen (overlap A i j) :=
      (A.chart j).symm.isOpen_inter_preimage (A.chart i).open_source
    have hm : transition A j i p.2 ∈ overlap A i j := by
      refine ⟨(A.chart j).map_source h.2,?_⟩
      change (A.chart j).symm (A.chart j ((A.chart i).symm p.2)) ∈ (A.chart i).source
      rw [(A.chart j).left_inv h.2]
      exact (A.chart i).map_target h.1
    have hd : ContinuousAt (fun z : Y × E n => transition A j i z.2) p :=
      ((A.smooth j i).continuousOn.continuousAt (ho.mem_nhds h)).comp continuousAt_snd
    have hv : ContinuousAt (fun z : Y × E n => φ z.1 (z.2,transition A j i z.2)) p :=
      hφ.continuousAt.comp (continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds hd))
    apply ((((D.smooth i j a b).continuousOn.continuousAt
      (ho'.mem_nhds hm)).comp (x := p) (f := fun z : Y × E n => transition A j i z.2) hd).mul hv).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd (ho.mem_nhds h)] with z h'
    exact Set.indicator_of_mem (show z.2 ∈ overlap A j i from h') (fun t => D.S i j (transition A j i t) a b * φ z.1 (t,transition A j i t))
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (htc.isClosed.isOpen_compl.mem_nhds hp)] with z h'
  exact hz _ _ h'

private theorem diagIntegrable (D : FrameBundle A q) (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) :
    Integrable (diagValue D i j a b φ) (euclideanVolume n) := by
  obtain ⟨h,T,ht,hz⟩ := diagFamily D i j a b (fun _ : Unit => φ)
    (φ.contDiff.continuous.comp continuous_snd) _ φ.hasCompactSupport φ.tsupport_subset
    (fun _ => Set.Subset.rfl)
  have hd : Continuous (diagValue D i j a b φ) :=
    h.comp (continuous_const (y := ()) |>.prodMk continuous_id)
  unfold euclideanVolume
  exact hd.integrable_of_hasCompactSupport (ht.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hz () x h)) ht.isClosed))

private def diagFunctional (D : FrameBundle A q) (i j : A.Index) (a b : Fin q) :
    RectangleTest (patch A i) (patch A j) →L[ℂ] ℂ := by
  refine TestFunction.mkCLM ℂ (fun φ => ∫ x, diagValue D i j a b φ x ∂euclideanVolume n)
    ?_ ?_ ?_
  · intro φ ψ
    rw [← integral_add (diagIntegrable D i j a b φ) (diagIntegrable D i j a b ψ)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ overlap A j i <;> simp [diagValue,h,mul_add]
  · intro c φ
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ overlap A j i <;> simp [diagValue,h,mul_left_comm]
  · intro C hs
    obtain ⟨h,T,ht,hz⟩ := diagFamily D i j a b (TestFunction.ofSupportedIn hs)
      (by
        have hv := (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ
          (K := C) (F := ℂ) (n := ⊤)).continuous
        exact (hv.comp continuous_fst).eval continuous_snd)
      _ C.isCompact hs (fun φ => φ.tsupport_subset)
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (μ := volume)
      (f := fun φ x => diagValue D i j a b (TestFunction.ofSupportedIn hs φ) x)
      ht h.continuousOn (fun φ x _ => hz φ x)

private theorem coordOverlap {x : A.Base} (hj : x ∈ (A.chart j).source) :
    A.chart j x ∈ overlap A i j ↔ x ∈ (A.chart i).source := by
  simp only [overlap,Set.mem_inter_iff,Set.mem_preimage,(A.chart j).left_inv hj,
    (A.chart j).map_source hj,true_and]

private theorem diagAt (D : FrameBundle A q) (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) {x : A.Base}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    diagValue D i j a b φ (A.chart i x) = D.S i j (A.chart j x) a b *
      φ (A.chart i x,A.chart j x) := by
  rw [diagValue,Set.indicator_of_mem ((coordOverlap hi).mpr hj),trans_at hi]

private theorem diagChange (D : FrameBundle A q) (i j k l : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j))
    (hs : tsupport φ ⊆ overlap A k i ×ˢ overlap A l j)
    (ψ : Fin q → Fin q → RectangleTest (patch A k) (patch A l))
    (hψ : ∀ c d, ⇑(ψ c d) = (overlap A i k ×ˢ overlap A j l).indicator (fun z =>
      D.S i k z.1 a c * D.S l j (transition A j l z.2) d b *
        φ (transition A i k z.1,transition A j l z.2) *
        (absJacobian (transition A i k) z.1 : ℂ)))
    {x : A.Base} (hk : x ∈ (A.chart k).source) (hi : x ∈ (A.chart i).source) :
    absJacobian (transition A i k) (A.chart k x) • diagValue D i j a b φ (A.chart i x) =
      ∑ c, ∑ d, diagValue D k l c d (ψ c d) (A.chart k x) := by
  by_cases hl : x ∈ (A.chart l).source
  · by_cases hj : x ∈ (A.chart j).source
    · have he : D.S i j (A.chart j x) =
          D.S i k (A.chart k x) * (D.S k l (A.chart l x) * D.S l j (A.chart j x)) := by
        have h1 := D.cocycle i k j (A.chart j x) ((coordOverlap hj).mpr hk) ((coordOverlap hj).mpr hi)
        have h2 := D.cocycle k l j (A.chart j x) ((coordOverlap hj).mpr hl) ((coordOverlap hj).mpr hk)
        rw [trans_at hj] at h1 h2
        rw [h2,h1]
      have hm : (A.chart k x,A.chart l x) ∈ overlap A i k ×ˢ overlap A j l :=
        ⟨(coordOverlap hk).mpr hi,(coordOverlap hl).mpr hj⟩
      simp only [diagAt D i j a b φ hi hj,fun c d => diagAt D k l c d (ψ c d) hk hl,
        hψ,Set.indicator_of_mem hm,trans_at hl,trans_at hk,he,Matrix.mul_apply,Complex.real_smul,
        Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    · have hm : (A.chart k x,A.chart l x) ∉ overlap A i k ×ˢ overlap A j l :=
        fun h => hj ((coordOverlap hl).mp h.2)
      have hn : A.chart i x ∉ overlap A j i := fun h => hj ((coordOverlap hi).mp h)
      rw [diagValue,Set.indicator_of_notMem hn,smul_zero]
      simp only [fun c d => diagAt D k l c d (ψ c d) hk hl,hψ,
        Set.indicator_of_notMem hm,mul_zero,Finset.sum_const_zero]
  · have hn : A.chart k x ∉ overlap A l k := fun h => hl ((coordOverlap hk).mp h)
    have hz : diagValue D i j a b φ (A.chart i x) = 0 := by
      by_cases hj : x ∈ (A.chart j).source
      · rw [diagAt D i j a b φ hi hj]
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
          (fun h => hl ((coordOverlap hj).mp (hs h).2)))
      exact Set.indicator_of_notMem (show A.chart i x ∉ overlap A j i from
        fun h => hj ((coordOverlap hi).mp h)) _
    rw [hz,smul_zero]
    simp only [diagValue,Set.indicator_of_notMem hn,Finset.sum_const_zero]

private def identityKernel (ref : BundleKernel D D) : BundleKernel D D where
  val := diagFunctional D
  glue := by
    intro i j k l a b φ hs
    obtain ⟨ψ,hψ,_⟩ := ref.glue i j k l a b φ hs
    refine ⟨ψ,hψ,?_⟩
    let e := (A.chart k).symm.trans (A.chart i)
    have hd : ∀ x ∈ e.source, HasFDerivAt e (fderiv ℝ (transition A i k) x) x := by
      intro x hx
      exact ((A.smooth i k).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
        (by simp) |>.hasFDerivAt
    let L := diagValue D i j a b φ
    let T := fun x => ∑ c, ∑ d, diagValue D k l c d (ψ c d) x
    have hv : ∀ x ∉ e.target, L x = 0 := by
      intro x hx
      by_cases h : x ∈ overlap A j i
      · unfold L diagValue
        rw [Set.indicator_of_mem h]
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht).1))
      exact Set.indicator_of_notMem h _
    have hw : ∀ x ∉ e.source, T x = 0 := by
      intro x hx
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro d _
      by_cases h : x ∈ overlap A l k
      · rw [diagValue,Set.indicator_of_mem h,hψ,Set.indicator_of_notMem
          (show (x,transition A l k x) ∉ overlap A i k ×ˢ overlap A j l from fun h => hx h.1),
          mul_zero]
      exact Set.indicator_of_notMem h _
    change (∫ x, L x ∂euclideanVolume n) = ∑ c, ∑ d,
      ∫ x, diagValue D k l c d (ψ c d) x ∂euclideanVolume n
    have hi (c d : Fin q) := diagIntegrable D k l c d (ψ c d)
    have ht : (∫ x, T x ∂euclideanVolume n) = ∑ c, ∑ d,
        ∫ x, diagValue D k l c d (ψ c d) x ∂euclideanVolume n := by
      unfold T
      rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hi c d))]
      exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ (fun d _ => hi c d)
    rw [← ht,← setIntegral_eq_integral_of_forall_compl_eq_zero hv,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hw]
    unfold euclideanVolume
    rw [integral_target_eq_integral_abs_det_fderiv_smul volume hd L]
    apply setIntegral_congr_fun e.open_source.measurableSet
    intro x hx
    have h : x ∈ overlap A i k := hx
    have he := diagChange D i j k l a b φ hs ψ hψ ((A.chart k).map_target h.1) h.2
    rw [(A.chart k).right_inv h.1] at he
    exact he

private theorem identityKernelAction (ref : BundleKernel D D)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (identityKernel ref) i j u v = identityAction D i j u v := by
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b, ∫ x, diagValue D i j a b (productTest (v a) (u b)) x ∂euclideanVolume n) = _
  rw [← integral_finsetSum _ (fun b _ => diagIntegrable D i j a b (productTest (v a) (u b)))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ overlap A j i
  · simp only [diagValue,components,Set.indicator_of_mem h,Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ * (v a x * u b (transition A j i x)) = _
    ring
  simp [diagValue,components,h]

theorem errorExists {B : BundleKernel R D} {M : BundleKernel D D} (hm : Product B P M) :
    ∃ F, Error B P F := by
  refine ⟨addKernel M (negKernel (identityKernel M)),M,hm,fun i j u v => ?_⟩
  rw [addAction,negAction,identityKernelAction,sub_eq_add_neg]
  rfl

end Identity

theorem emptyCutoff (comp : BundleCalculus.Expected.composition)
    (quant : BundleCalculus.Expected.quantize) (hp : Proper m P)
    (hf : ChartSmooth A f) (he : tsupport f = ∅) :
    (∃ B : BundleKernel R D, Proper (-m) B ∧ ∃ E, Error B P E ∧ LeftLocalized f E) ∧
    (∃ C : BundleKernel R D, Proper (-m) C ∧ ∃ F, Error P C F ∧ RightLocalized f F) := by
  obtain ⟨B,hb⟩ := existsProper quant R D (-m)
  obtain ⟨M,hm⟩ := (comp hb hp).1
  obtain ⟨N,hn⟩ := (comp hp hb).1
  obtain ⟨E,hE⟩ := errorExists hm
  obtain ⟨F,hF⟩ := errorExists hn
  have he' : Disjoint (tsupport f) (tsupport (1 : A.Base → ℂ)) := by simp [he]
  have se := disjointSmooth hf (chartOne A) ((comp hb hp).2 M hm).1.2 he'
  have sf := disjointSmooth (chartOne A) hf ((comp hp hb).2 N hn).1.2 he'.symm
  have hz (i : A.Index) (v : Tests A i q) : weightTests hf i v = 0 := by
    funext a
    ext x
    exact image_eq_zero_of_notMem_tsupport (fun h => by
      have hs := weightedSupport hf i v a x h
      simp [he] at hs)
  have ho {J : FrameBundle A q} (K : BundleKernel J J) (i j : A.Index) (u : Tests A j q) :
      bundleKernelAction K i j u 0 = 0 := by
    have h (w : TestSpace (patch A j)) :
        productTest (0 : TestSpace (patch A i)) w = 0 := by ext; exact zero_mul _
    simp [bundleKernelAction,h]
  constructor
  · refine ⟨B,hb,E,hE,_,se,fun i j u v => ⟨_,weightedTests hf i v,?_⟩⟩
    rw [cutAction,hz,ho,ho]
  · refine ⟨B,hb,F,hF,_,sf,fun i j u v => ⟨_,weightedTests hf j u,?_⟩⟩
    rw [cutAction,hz,actionZero,actionZero]

private theorem zeroDimDensity {U V : Opens (E 0)}
    (T : RectangleTest U V →L[ℂ] ℂ) :
    ∃ c : ℂ, ∀ φ : RectangleTest U V,
      T φ = ∫ z, c * φ z ∂(euclideanVolume 0).prod (euclideanVolume 0) := by
  let μ := (euclideanVolume 0).prod (euclideanVolume 0)
  have : CompactSpace (E 0 × E 0) := ⟨by
    rw [show (Set.univ : Set (E 0 × E 0)) = {0} from
      Set.ext fun x => iff_of_true (Set.mem_univ x) (Subsingleton.elim x 0)]
    exact isCompact_singleton⟩
  have hm : μ.real Set.univ ≠ 0 := by
    unfold μ euclideanVolume
    exact measureReal_univ_pos.ne'
  by_cases h : ∃ t : RectangleTest U V, t 0 ≠ 0
  · obtain ⟨t,ht⟩ := h
    refine ⟨T t / ((μ.real Set.univ : ℂ) * t 0),fun φ => ?_⟩
    have he : φ = (φ 0 / t 0) • t := by
      ext z
      change φ z = φ 0 / t 0 * t z
      rw [Subsingleton.elim z 0,div_mul_cancel₀ _ ht]
    have hc (c : ℂ) : (∫ z, c * φ z ∂μ) = (μ.real Set.univ : ℂ) * (c * φ 0) := by
      rw [show (fun z => c * φ z) = fun _ => c * φ 0 from
        funext fun z => by rw [Subsingleton.elim z 0],integral_const,Complex.real_smul]
    rw [hc]
    conv_lhs => rw [he,map_smul,smul_eq_mul]
    have hn : (μ.real Set.univ : ℂ) ≠ 0 := by exact_mod_cast hm
    field_simp
  · push Not at h
    refine ⟨0,fun φ => ?_⟩
    have he : φ = 0 := by
      ext z
      rw [Subsingleton.elim z 0,h]
      rfl
    simp [he]

theorem zeroDimSmooth {A : SmoothAtlas 0} {D R : FrameBundle A q}
    (K : BundleKernel D R) : Smooth K := by
  constructor
  · intro i j a b
    obtain ⟨c,hc⟩ := zeroDimDensity (K.val i j a b)
    exact ⟨fun _ => c,contDiffOn_const,fun φ _ => hc φ⟩
  · intro i a b
    obtain ⟨c,hc⟩ := zeroDimDensity (K.val i i a b)
    exact ⟨fun _ => c,contDiffOn_const,fun φ => hc φ⟩

theorem zeroDimGlobal (comp : BundleCalculus.Expected.composition)
    (quant : BundleCalculus.Expected.quantize) {A : SmoothAtlas 0} {D R : FrameBundle A q}
    {P : BundleKernel D R} (hp : Proper m P) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧
      ∃ E F, Error B P E ∧ Smooth E ∧ Error P B F ∧ Smooth F := by
  obtain ⟨B,hb⟩ := existsProper quant R D (-m)
  obtain ⟨M,hm⟩ := (comp hb hp).1
  obtain ⟨N,hn⟩ := (comp hp hb).1
  obtain ⟨E,hE⟩ := errorExists hm
  obtain ⟨F,hF⟩ := errorExists hn
  exact ⟨B,hb,E,F,hE,zeroDimSmooth E,hF,zeroDimSmooth F⟩

/-- Finite angular localization on a compact base support. This auxiliary
statement concerns only cutoffs, with no operator to invert. -/
def AngularLocalization : Prop :=
  ∀ {n q : ℕ} [NeZero n] {A : SmoothAtlas n} (D : FrameBundle A q)
    (φ : A.Base → ℂ), ChartSmooth A φ → HasCompactSupport φ →
    ∀ {ι : Type} [Fintype ι] (G : ι → Set (PuncturedCotangent A)),
    (∀ r, BundleOpenCone A (G r)) →
    (∀ z : PuncturedCotangent A, z.val.1 ∈ tsupport φ → ∃ r, z ∈ G r) →
    (tsupport φ).Nonempty →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (idx : J → ι),
      AngularPartition D φ (G ∘ idx)

theorem localizedFromAngular (micro : MicrolocalInverse.Expected.twoSided)
    (comp : BundleCalculus.Expected.composition) (quant : BundleCalculus.Expected.quantize)
    (angular : AngularLocalization) : Expected.localized := by
  intro n q A D R m P hp V _ hell φ hc hs hf
  by_cases he : tsupport φ = ∅
  · exact emptyCutoff comp quant hp hf he
  cases n with
  | zero =>
    obtain ⟨B,hb,E,F,hE,se,hF,sf⟩ := zeroDimGlobal comp quant hp
    exact ⟨⟨B,hb,E,hE,(localizedOfSmooth hf se).1⟩,
      ⟨B,hb,F,hF,(localizedOfSmooth hf sf).2⟩⟩
  | succ n =>
    obtain ⟨U,_,hu,t,ht⟩ := compactInverses micro hp (K := tsupport φ) hc
      (fun p h => hell p (hs h))
    let G := fun r : t => r.val.G
    have hG : ∀ p : PuncturedCotangent A, p.val.1 ∈ tsupport φ → ∃ r, p ∈ G r := by
      intro p h
      obtain ⟨r,hr,hp⟩ := ht p (hu h)
      exact ⟨⟨r,hr⟩,hp⟩
    have hφ := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨J,hJ,hj,d,hd⟩ := angular D φ hf hc G (fun r => r.val.cone) hG hφ
    obtain ⟨K,hK,hk,e,he⟩ := angular R φ hf hc G (fun r => r.val.cone) hG hφ
    exact ⟨angularLeft comp hp hf (fun r : J => (d r).val) hd,
      angularRight comp hp hf (fun r : K => (e r).val) he⟩

/-- Splitting one compact chart multiplier into order zero pieces supported
microlocally in the given cones. -/
def ChartAngularLocalization : Prop :=
  ∀ {n q : ℕ} [NeZero n] {A : SmoothAtlas n} (D : FrameBundle A q)
    (i : A.Index) (f : A.Base → ℂ) (hf : ChartSmooth A f),
    HasCompactSupport f → tsupport f ⊆ (A.chart i).source →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Set (PuncturedCotangent A)),
    (∀ r, BundleOpenCone A (G r)) →
    (∀ z : PuncturedCotangent A, z.val.1 ∈ tsupport f → ∃ r, z ∈ G r) →
    ∃ (T : ι → BundleKernel D D) (S : BundleKernel D D),
      (∀ r, Proper 0 (T r) ∧ bundleMicrosupport (T r) ⊆ G r) ∧ Smooth S ∧
      ∀ l j u v, ∑ r, bundleKernelAction (T r) l j u v =
        bundleKernelAction S l j u v + identityAction D l j u (weightTests hf l v)

private theorem localBaseCover (cuts : BundleCalculus.Expected.cutoffs)
    {K U : Set A.Base} (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ (I : Type) (ρ : I → A.Base → ℂ),
      (∀ y, HasSum (fun k => ρ k y) 1) ∧ LocallyFinite (fun k => tsupport (ρ k)) ∧
      ∀ k, ChartSmooth A (ρ k) ∧ HasCompactSupport (ρ k) ∧
        ((tsupport (ρ k) ∩ K).Nonempty → tsupport (ρ k) ⊆ U ∧
          ∃ i, tsupport (ρ k) ⊆ (A.chart i).source) := by
  classical
  let V := fun x : A.Base => if x ∈ K then U else Kᶜ
  have hv (x) : IsOpen (V x) := by
    unfold V
    split
    · exact ho
    · exact hc.isClosed.isOpen_compl
  have hx (x) : x ∈ V x := by
    unfold V
    split
    · exact hs (by assumption)
    · assumption
  have hu := Set.iUnion_eq_univ_iff.mpr (show ∀ y, ∃ x, y ∈ V x from fun y => ⟨y,hx y⟩)
  let T := refinedAtlas A V hv hu
  obtain ⟨c⟩ := cuts T
  let ρ := fun k => liftCut T (c.idx k) (c.outCut k)
  refine ⟨c.I,ρ,c.unity,c.finite.subset ?_,fun k => ⟨?_,(liftSupport T _ _).1,?_⟩⟩
  · intro k
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    have ht : y ∈ (T.chart (c.idx k)).source :=
      (liftSupport T _ _).2 (subset_tsupport (ρ k) hy)
    have hn : T.chart (c.idx k) y ∈ tsupport (c.outCut k) := by
      apply subset_tsupport
      change liftCut T (c.idx k) (c.outCut k) y ≠ 0 at hy
      exact fun hz => hy ((Set.indicator_of_mem ht (fun x => c.outCut k (T.chart (c.idx k) x))).trans hz)
    apply subset_tsupport
    change liftCut T (c.idx k) (c.inCut k) y ≠ 0
    exact fun hz => one_ne_zero (((Set.indicator_of_mem ht (fun x => c.inCut k (T.chart (c.idx k) x))).trans (c.around k _ hn).self_of_nhds).symm.trans hz)
  · intro i t ht
    let y := (A.chart i).symm t
    have hn : (patch T (i,y) : Set _) ∈ 𝓝 t :=
      (patch T (i,y)).isOpen.mem_nhds ⟨ht,hx y⟩
    exact ((smoothLift T _ (c.outCut k) (i,y)).contDiffAt hn).contDiffWithinAt
  · rintro ⟨y,hy,hyk⟩
    have hsub : tsupport (ρ k) ⊆
        (A.chart (c.idx k).1).source ∩ V (c.idx k).2 := (liftSupport T _ _).2
    refine ⟨?_,(c.idx k).1,fun _ h => (hsub h).1⟩
    have hvy := (hsub hy).2
    have hh : V (c.idx k).2 = U := by
      unfold V at hvy ⊢
      split
      · rfl
      · rename_i hn
        rw [ite_eq_right hn] at hvy
        exact (hvy hyk).elim
    rw [← hh]
    exact fun _ h => (hsub h).2

theorem angularFromChart (cuts : BundleCalculus.Expected.cutoffs)
    (quant : BundleCalculus.Expected.quantize) (chart : ChartAngularLocalization) :
    AngularLocalization := by
  classical
  intro n q hn A D φ _ hc I hI G ho hG hne
  choose W hw hx hs using fun x : tsupport φ =>
    finiteDirections (x := x.val) G ho (fun p hp => hG p (hp.symm ▸ x.property))
  obtain ⟨L,ρ,hu,lf,h⟩ := localBaseCover (A := A) cuts (K := tsupport φ) hc
    (isOpen_iUnion hw) (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  have ht := lf.finite_nonempty_inter_compact (show IsCompact (tsupport φ) from hc)
  let t := ht.toFinset
  obtain ⟨x,hx'⟩ := hne
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨ξ,hξ⟩ := exists_ne (0 : E n)
  obtain ⟨p,_,heq,_⟩ := covectorOfChart hi hξ
  obtain ⟨r,_⟩ := hG p (heq.symm ▸ hx')
  have : Nonempty I := ⟨r⟩
  have : Nonempty ↥t := by
    by_contra he
    have hz (k : L) : ρ k x = 0 := by
      by_contra hk
      exact he ⟨⟨k,ht.mem_toFinset.mpr ⟨x,subset_tsupport _ hk,hx'⟩⟩⟩
    exact one_ne_zero ((hu x).unique (by simp [hz]))
  have data (k : t) := (h k).2.2 (ht.mem_toFinset.mp k.property)
  choose j hj using fun k : t => (data k).2
  have cover (k : t) (p : PuncturedCotangent A) (hp : p.val.1 ∈ tsupport (ρ k)) :
      ∃ r, p ∈ G r := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp ((data k).1 hp)
    obtain ⟨s,hs'⟩ := hs y
    obtain ⟨r,_,hr⟩ := hs' p hy
    exact ⟨r,hr⟩
  choose T S hT hS es using fun k : t =>
    chart D (j k) (ρ k) (h k).1 (h k).2.1 (hj k) G ho (cover k)
  obtain ⟨ref,_⟩ := existsProper quant D D 0
  refine ⟨↥t × I,inferInstance,inferInstance,Prod.snd,fun r => T r.1 r.2,
    finiteKernel ref S,fun r => hT r.1 r.2,finiteSmooth ref hS,?_⟩
  intro l j u v hv
  rw [Fintype.sum_prod_type,finiteAction]
  simp only [es,Finset.sum_add_distrib]
  congr 1
  have hsum := partitionAction (ρ := ρ) (fun k => (h k).1) lf hu (identityKernel ref) l j u v
  simp only [identityKernelAction] at hsum
  refine (Finset.sum_attach t (fun k => identityAction D l j u (weightTests (h k).1 l v))).trans
    (hsum.unique (hasSum_sum_of_ne_finset_zero (s := t) ?_)).symm
  intro k hk
  have hz (d : A.Index) (w : Tests A d q)
      (hw : ∀ a, ∀ y ∈ tsupport (w a), (A.chart d).symm y ∈ tsupport φ) :
      weightTests (h k).1 d w = 0 := by
    funext a
    ext y
    change w a y * ρ k ((A.chart d).symm y) = 0
    by_contra hy
    exact hk (ht.mem_toFinset.mpr ⟨_,subset_tsupport _ (right_ne_zero_of_mul hy),
      hw a y (subset_tsupport _ (left_ne_zero_of_mul hy))⟩)
  rcases hv with hv | hu'
  · rw [hz l v hv]
    simp [identityAction,testPairing]
  · rw [← weightIdentity,hz j u hu',← identityKernelAction ref,actionZero]

open scoped Manifold

private def unitDirection (z : E n × E n) := (z.1, ‖z.2‖⁻¹ • z.2)

private theorem smoothDirection {z : E n × E n} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ unitDirection z :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_snd)

/-- The homogeneous weights are subordinate even on their closed supports
away from the zero section. -/
theorem angularWeights {ι : Type} [Fintype ι] {K : Set A.Base}
    (hc : IsCompact K) (hi : K ⊆ (A.chart i).source)
    (G : ι → Set (PuncturedCotangent A)) (ho : ∀ r, BundleOpenCone A (G r))
    (hg : ∀ p : PuncturedCotangent A, p.val.1 ∈ K → ∃ r, p ∈ G r) :
    ∃ a : ι → Sym n,
      (∀ r, HomogeneousOn Set.univ 0 (a r) ∧
        (∀ z, z.2 ≠ 0 → ContDiffAt ℝ ∞ (a r) z) ∧
        ∀ z ∈ tsupport (a r), z.2 ≠ 0 → z ∈ coneChart A (G r) i) ∧
      ∀ x ∈ K, ∀ ξ : E n, ξ ≠ 0 → ∑ r, a r (A.chart i x,ξ) = 1 := by
  let C := (A.chart i '' K) ×ˢ Metric.sphere (0 : E n) 1
  have hC : IsCompact C := (hc.image_of_continuousOn
    ((A.chart i).continuousOn.mono hi)).prod (isCompact_sphere _ _)
  have hcov : C ⊆ ⋃ r, coneChart A (G r) i := by
    rintro ⟨t,ξ⟩ ⟨⟨x,hx,rfl⟩,hξ⟩
    have hn : ξ ≠ 0 := by
      intro h
      simp [h] at hξ
    obtain ⟨p,hp,he,he'⟩ := covectorOfChart (hi hx) hn
    obtain ⟨r,hr⟩ := hg p (he.symm ▸ hx)
    exact Set.mem_iUnion.mpr ⟨r,p,hr,hp,Prod.ext (congrArg (A.chart i) he.symm) he'.symm⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E n × E n)
    hC.isClosed (fun r => coneChart A (G r) i) (fun r => (ho r i).1) hcov
  refine ⟨fun r z => (w r (unitDirection z) : ℂ),fun r => ⟨?_,?_,?_⟩,?_⟩
  · intro t _ ξ _ s hs
    simp only [unitDirection,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_inv_rev,
      mul_smul,inv_smul_smul₀ hs.ne',Real.rpow_zero,one_smul]
  · intro z hz
    have hd : ContDiff ℝ ∞ (w r) := contMDiff_iff_contDiff.mp (w r).contMDiff
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (hd.contDiffAt.comp z (smoothDirection hz))
  · intro z hz hn
    have h : unitDirection z ∈ tsupport (w r) := by
      by_contra he
      apply mem_closure_iff_frequently.mp hz
      filter_upwards [(smoothDirection hn).continuousAt
        ((isClosed_tsupport (w r)).isOpen_compl.mem_nhds he)] with y hy
      exact fun hne => hne (by simp [image_eq_zero_of_notMem_tsupport hy])
    have hp := ((ho r i).2 _ (hw r h)).2.2 ‖z.2‖ (norm_pos_iff.mpr hn)
    simpa only [unitDirection,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] using hp
  · intro x hx ξ hn
    have hm : unitDirection (A.chart i x,ξ) ∈ C := by
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      simp [unitDirection,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    rw [← Complex.ofReal_sum]
    simpa [finsum_eq_sum_of_fintype] using congrArg Complex.ofReal (w.sum_eq_one hm)

open private cutoffSymbol cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private peq pc from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

private theorem rapidOutside {a : Sym n} (ha : HomogeneousOn Set.univ 0 a)
    {U : Set (E n)} {b : Sym n} (hb : IsSymbol U 0 b) (hz : ∀ y, a y = 0 → b y = 0)
    {z : E n × E n} (hx : z.1 ∈ U)
    (hn : z.2 ≠ 0) (he : z ∉ tsupport a) :
    ∃ G, z ∈ G ∧ RapidOnCone U G b := by
  let G := (U ×ˢ {ξ : E n | ξ ≠ 0}) ∩ (tsupport a)ᶜ
  have ho : IsOpen G := (hb.1.prod isOpen_ne).inter (isClosed_tsupport a).isOpen_compl
  have hd (w : E n × E n) (hw : w ∈ G) (t : ℝ) (ht : 0 < t) : (w.1,t • w.2) ∈ G := by
    have ht' := smul_ne_zero ht.ne' hw.1.2
    refine ⟨⟨hw.1.1,ht'⟩,?_⟩
    intro h
    let g := fun y : E n × E n => (y.1,t⁻¹ • y.2)
    have hg : Continuous g := by unfold g; fun_prop
    have hm : g (w.1,t • w.2) ∈ G := by simpa [g,inv_smul_smul₀ ht.ne'] using hw
    apply mem_closure_iff_frequently.mp h
    filter_upwards [hg.continuousAt (ho.mem_nhds hm)] with y hy
    have hz := ha (g y).1 trivial (g y).2 hy.1.2 t ht
    have ha' := image_eq_zero_of_notMem_tsupport hy.2
    rw [ha',smul_zero] at hz
    exact fun hne => hne (by simpa [g,smul_inv_smul₀ ht.ne'] using hz)
  refine ⟨G,⟨⟨hx,hn⟩,he⟩,⟨0,hb⟩,
    ⟨ho,fun w hw => ⟨hw.1.1,hw.1.2,hd w hw⟩⟩,?_⟩
  intro s _ K D _ _ _ hKD α β
  refine ⟨0,le_rfl,?_⟩
  intro x hx' η hη t ht
  have eq : b =ᶠ[𝓝 (x,t • η)] fun _ => 0 := by
    filter_upwards [ho.mem_nhds (hd (x,η) (hKD ⟨hx',hη⟩) t ht)] with y hy
    exact hz _ (image_eq_zero_of_notMem_tsupport hy.2)
  rw [mixed,(peq eq _).eq_of_nhds,pc]
  simp

/-- Quantize the finite family with a common input cutoff equal to one near
the multiplier's support. -/
def ChartRealization : Prop :=
  ∀ {n q : ℕ} [NeZero n] {A : SmoothAtlas n} (D : FrameBundle A q)
    (i : A.Index) (f : A.Base → ℂ) (hf : ChartSmooth A f),
    HasCompactSupport f → tsupport f ⊆ (A.chart i).source →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (b : ι → Sym n),
    (∀ r, IsSymbol Set.univ 0 (b r)) →
    ∀ χ : E n → ℂ, SymbolCutoff χ →
    (∀ x ∈ tsupport f, ∀ ξ, ∑ r, b r (A.chart i x,ξ) = χ ξ) →
    ∃ (T : ι → BundleKernel D D) (S : BundleKernel D D),
      (∀ r, Proper 0 (T r) ∧
        (∀ p : PuncturedCotangent A, p.val.1 ∉ tsupport f → BundleRapidAt (T r) p) ∧
        ∀ x ∈ tsupport f, ∀ j k, ∃ V : Opens (E n), A.chart i x ∈ V ∧
          HasLocalLeftSymbol V 0 (diagonalKernel (T r) i j k)
            (fun z => if j = k then f ((A.chart i).symm z.1) * b r z else 0)) ∧
      Smooth S ∧ ∀ l j u v, ∑ r, bundleKernelAction (T r) l j u v =
        bundleKernelAction S l j u v + identityAction D l j u (weightTests hf l v)

theorem chartFromRealization (realize : ChartRealization) : ChartAngularLocalization := by
  intro n q hn A D i f hf hc hi I hI hne G ho hg
  obtain ⟨a,ha,hs⟩ := angularWeights (A := A) (K := tsupport f) hc hi G ho hg
  obtain ⟨χ,hχ,hzero,_⟩ := cutoff n
  let b : I → Sym n := fun r z => χ z.2 * a r z
  have hb (r : I) : IsSymbol Set.univ 0 (b r) :=
    cutoffSymbol isOpen_univ (ha r).1 (fun z h => ((ha r).2.1 z h.2).contDiffWithinAt) hχ
  have he (x) (hx : x ∈ tsupport f) (ξ) : ∑ r, b r (A.chart i x,ξ) = χ ξ := by
    simp only [b,← Finset.mul_sum]
    by_cases hz : ξ = 0
    · simp [hz,hzero 0 (by simp)]
    rw [hs x hx ξ hz,mul_one]
  obtain ⟨T,S,hT,hS,hact⟩ := realize D i f hf hc hi b hb χ hχ he
  refine ⟨T,S,fun r => ⟨(hT r).1,?_⟩,hS,hact⟩
  intro p hp
  by_contra h
  apply hp
  by_cases hx : p.val.1 ∈ tsupport f
  · have hi' := hi hx
    refine ⟨i,hi',?_⟩
    intro j k
    obtain ⟨V,hv,hl⟩ := (hT r).2.2 _ hx j k
    have hl' := hl.choose_spec.2
    have hs' : (A.chart i p.val.1,p.val.2.coord i hi') ∉ tsupport (a r) :=
      fun hm => h (coneChart_reflect p hi' ((ha r).2.2 _ hm (p.property i hi')))
    obtain ⟨W,hw,hr⟩ := rapidOutside (ha r).1 hl'.1 (fun y hy => by simp [b,hy])
      hv (p.property i hi') hs'
    exact ⟨V,0,_,W,hl,hw,hr⟩
  exact (hT r).2.1 p hx

section ChartAssembly
open ChartTransport

/-- In a single frame the identity kernel is the diagonal distribution
times the identity matrix, including on tests that are not simple tensors. -/
private theorem identityDiagonal (ref : BundleKernel D D) (i : A.Index)
    (a b : Fin q) (φ : RectangleTest (patch A i) (patch A i)) :
    (identityKernel ref).val i i a b φ =
      if a = b then ∫ x, φ (x,x) ∂euclideanVolume n else 0 := by
  have he : diagValue D i i a b φ = fun x => if a = b then φ (x,x) else 0 := by
    funext x
    by_cases hx : x ∈ (A.chart i).target
    · have hh : x ∈ overlap A i i := ⟨hx,(A.chart i).map_target hx⟩
      rw [diagValue,Set.indicator_of_mem hh,transition,(A.chart i).right_inv hx,D.unit i x hx]
      simp [Matrix.one_apply,ite_mul]
    · have hh : x ∉ overlap A i i := fun h => hx h.1
      have hz : φ (x,x) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (φ.tsupport_subset h).1)
      simp [diagValue,hh,hz]
  change (∫ x, diagValue D i i a b φ x ∂euclideanVolume n) = _
  rw [he]
  by_cases h : a = b <;> simp [h]

/-- The two base weights put the whole test inside the change of charts. -/
private theorem weightedOverlap (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    (hw : Weights A i f g) (j l : A.Index)
    (φ : RectangleTest (patch A j) (patch A l)) :
    tsupport (weightTest (pairSmooth hf hg j l) φ) ⊆
      overlap A i j ×ˢ overlap A i l := by
  let θ := weightTest (pairSmooth hf hg j l) φ
  intro z hz
  have ht := θ.tsupport_subset hz
  let F := fun w : E n × E n => ((A.chart j).symm w.1,(A.chart l).symm w.2)
  have hF : ContinuousAt F z :=
    ((A.chart j).symm.continuousAt ht.1 |>.comp continuousAt_fst).prodMk_nhds
      ((A.chart l).symm.continuousAt ht.2 |>.comp continuousAt_snd)
  have h : F z ∈ tsupport f ×ˢ tsupport g := by
    by_contra hn
    apply mem_closure_iff_frequently.mp hz
    filter_upwards [hF (((isClosed_tsupport f).prod (isClosed_tsupport g)).isOpen_compl.mem_nhds hn)]
      with w hw'
    intro hne
    change φ w * (f (F w).1 * g (F w).2) ≠ 0 at hne
    exact hw' ⟨subset_tsupport f (left_ne_zero_of_mul (right_ne_zero_of_mul hne)),
      subset_tsupport g (right_ne_zero_of_mul (right_ne_zero_of_mul hne))⟩
  exact ⟨⟨ht.1,hw.2.1 h.1⟩,⟨ht.2,hw.2.2.2.1 h.2⟩⟩

variable [Fintype ι] {K : ι → Kernel (patch A i)} {H : Kernel (patch A i)}
  {T : ι → BundleKernel D D} {S : BundleKernel D D}

/-- Use the identity kernel's gluing law to choose a common array of tests.
Only diagonal entries survive in the common frame. -/
private theorem liftedSumValue (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    (hw : Weights A i f g) (ht : ∀ r, Lifted D i f g (K r) (T r))
    (hs : Lifted D i f g H S)
    (hsum : ∀ ψ : KernelTest (patch A i),
      (∀ z : E n × E n, z.1 ∉ A.chart i '' tsupport f → ψ z = 0) →
      ∑ r, K r ψ = H ψ + ∫ x, ψ (x,x) ∂euclideanVolume n)
    (j l : A.Index) (a b : Fin q) (φ : RectangleTest (patch A j) (patch A l)) :
    ∑ r, (T r).val j l a b φ =
      S.val j l a b φ + (cutKernel hf hg (identityKernel S)).val j l a b φ := by
  obtain ⟨ψ,hψ,eψ⟩ := (identityKernel S).glue j l i i a b
    (weightTest (pairSmooth hf hg j l) φ) (weightedOverlap hf hg hw j l φ)
  have value (L : Kernel (patch A i)) (U : BundleKernel D D) (hu : Lifted D i f g L U) :
      U.val j l a b φ = ∑ c, L (ψ c c) := by
    obtain ⟨η,hη,eη⟩ := hu j l a b φ
    rw [eη]
    apply Finset.sum_congr rfl
    intro c _
    apply congrArg L
    ext z
    change η c c z = ψ c c z
    rw [hη,hψ]
    simp only [weightTest_apply,pairWeight,mul_assoc]
  have vanishes (c : Fin q) (z : E n × E n) (hz : z.1 ∉ A.chart i '' tsupport f) :
      ψ c c z = 0 := by
    rw [hψ]
    by_cases h : z ∈ overlap A j i ×ˢ overlap A l i
    · have hx : (A.chart i).symm z.1 ∈ (A.chart j).source := h.1.2
      have hzero : f ((A.chart i).symm z.1) = 0 := image_eq_zero_of_notMem_tsupport
        (fun hy => hz ⟨_,hy,(A.chart i).right_inv h.1.1⟩)
      simp [Set.indicator_of_mem h,weightTest_apply,pairWeight,transition,
        (A.chart j).left_inv hx,hzero]
    exact Set.indicator_of_notMem h _
  change _ = _ + (identityKernel S).val j l a b (weightTest (pairSmooth hf hg j l) φ)
  rw [eψ,value _ _ hs]
  simp only [fun r => value _ _ (ht r),identityDiagonal,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [fun c => hsum (ψ c c) (vanishes c),Finset.sum_add_distrib]
  rfl

/-- The lifted scalar sum acts by the output weight modulo the lifted
smooth kernel. The input weight drops out on the diagonal. -/
private theorem liftedSumAction (hf : ChartSmooth A f) (hg : ChartSmooth A g)
    (hw : Weights A i f g) (ha : ∀ x ∈ tsupport f, ∀ᶠ y in 𝓝 x, g y = 1)
    (ht : ∀ r, Lifted D i f g (K r) (T r)) (hs : Lifted D i f g H S)
    (hsum : ∀ ψ : KernelTest (patch A i),
      (∀ z : E n × E n, z.1 ∉ A.chart i '' tsupport f → ψ z = 0) →
      ∑ r, K r ψ = H ψ + ∫ x, ψ (x,x) ∂euclideanVolume n)
    (j l : A.Index) (u : Tests A l q) (v : Tests A j q) :
    ∑ r, bundleKernelAction (T r) j l u v =
      bundleKernelAction S j l u v + identityAction D j l u (weightTests hf j v) := by
  have hid : bundleKernelAction (cutKernel hf hg (identityKernel S)) j l u v =
      identityAction D j l u (weightTests hf j v) := by
    rw [cutAction,identityKernelAction,← weightIdentity D hf,absorb hf hg ha,weightIdentity]
  rw [← hid]
  unfold bundleKernelAction
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ =>
    liftedSumValue hf hg hw ht hs hsum j l a b (productTest (v a) (u b))

end ChartAssembly

/-- Realize a finite family in one frame with common compact weights.
The full symbol controls rapidity in the individual angular sectors. -/
theorem chartRealizationOfLifts (quant : BundleCalculus.Expected.quantize)
    (transport : ChartTransport.Expected.exists_lift)
    (regularity : ChartRegularity.Expected.regularity) (order : ChartOrder.Expected.order)
    (fourier : ChartFourierSum.Expected.realize) : ChartRealization := by
  intro n q hn A D i f hf hc hi I hI hne b hb χ hχ he
  let C := A.chart i '' tsupport f
  have hC : IsCompact C := (show IsCompact (tsupport f) from hc).image_of_continuousOn
    ((A.chart i).continuousOn.mono hi)
  have hU : C ⊆ patch A i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (A.chart i).map_source (hi hx)
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff hC hU
  let g := liftCut A i η
  have hg : ChartSmooth A g := smoothLift A i η
  have hw : ChartTransport.Weights A i f g :=
    ⟨hc,hi,(liftSupport A i η).1,(liftSupport A i η).2,hf,hg⟩
  have ha (x) (hx : x ∈ tsupport f) : ∀ᶠ y in 𝓝 x, g y = 1 := by
    filter_upwards [(A.chart i).open_source.mem_nhds (hi hx),
      (A.chart i).continuousAt (hi hx) (hη _ ⟨x,hx,rfl⟩)] with y hy hy'
    exact (Set.indicator_of_mem hy (fun t => η (A.chart i t))).trans hy'
  obtain ⟨K,H,hK,hH,hsum⟩ := fourier hC hU b hb χ hχ (by
    rintro _ ⟨x,hx,rfl⟩
    exact he x hx)
  obtain ⟨ref,_⟩ := existsProper quant D D 0
  choose T hT using fun r => transport D i f g hw ref (K r)
  obtain ⟨S,hS⟩ := transport D i f g hw ref H
  refine ⟨T,S,fun r => ?_,(regularity D i f g H S hw hS).2.2.2.1 hH,
    liftedSumAction hf hg hw ha hT hS hsum⟩
  obtain ⟨hp,_,hoff,_,hr⟩ := regularity D i f g (K r) (T r) hw (hT r)
  obtain ⟨ho,hl⟩ := order D i f g (K r) (T r) hw (hT r) (hoff (hK r).2) ha
    (b r) (hb r) (hK r).1
  exact ⟨⟨hp,ho⟩,hr,hl⟩

/-- Sum just the partition functions meeting the given compact set.
Local finiteness makes this sum one on a neighborhood of that set. -/
theorem compactBaseCutoff (cuts : BundleCalculus.Expected.cutoffs)
    {K V : Set A.Base} (hc : IsCompact K) (ho : IsOpen V) (hs : K ⊆ V) :
    ∃ g : A.Base → ℂ, ChartSmooth A g ∧ HasCompactSupport g ∧ tsupport g ⊆ V ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g y = 1 := by
  classical
  obtain ⟨I,ρ,hu,lf,h⟩ := localBaseCover (A := A) cuts hc ho hs
  have ht := lf.finite_nonempty_inter_compact hc
  let t := ht.toFinset
  let g := fun y => ∑ k ∈ t, ρ k y
  have hU : IsCompact (⋃ k ∈ t, tsupport (ρ k)) :=
    t.finite_toSet.isCompact_biUnion (fun k _ => (h k).2.1)
  have hsub : tsupport g ⊆ ⋃ k ∈ t, tsupport (ρ k) := by
    apply closure_minimal _ hU.isClosed
    intro y hy
    by_contra hn
    apply hy
    exact Finset.sum_eq_zero fun k hk =>
      image_eq_zero_of_notMem_tsupport (fun hm => hn (Set.mem_iUnion₂.mpr ⟨k,hk,hm⟩))
  refine ⟨g,?_,hU.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans ?_,?_⟩
  · intro j
    exact ContDiffOn.sum (s := t) (f := fun k x => ρ k ((A.chart j).symm x))
      (fun k _ => (h k).1 j)
  · intro y hy
    obtain ⟨k,hk,hyk⟩ := Set.mem_iUnion₂.mp hy
    exact ((h k).2.2 (ht.mem_toFinset.mp hk)).1 hyk
  · intro x hx
    filter_upwards [lf.eventually_subset (fun k => isClosed_tsupport (ρ k)) x] with y hy
    refine ((hu y).unique (hasSum_sum_of_ne_finset_zero (s := t) ?_)).symm
    intro k hk
    exact image_eq_zero_of_notMem_tsupport fun hm =>
      hk (ht.mem_toFinset.mpr ⟨x,hy (show y ∈ tsupport (ρ k) from hm),hx⟩)

theorem cutInputSupport (hf : ChartSmooth A f) (hg : ChartSmooth A g) (K : BundleKernel D R) :
    Prod.snd '' bundleKernelSupport (cutKernel hf hg K) ⊆ tsupport g := by
  rintro _ ⟨z,hz,rfl⟩
  by_contra hn
  obtain ⟨i,hi⟩ := A.cover z.1
  obtain ⟨j,hj⟩ := A.cover z.2
  have hw := (A.chart j).symm.isOpen_inter_preimage (isClosed_tsupport g).isOpen_compl
  refine hz ⟨i,j,_,hi,hj,(A.chart i).open_target.prod hw,
    ⟨(A.chart i).map_source hi,(A.chart j).map_source hj,?_⟩,fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  · change (A.chart j).symm (A.chart j z.2) ∉ tsupport g
    rwa [(A.chart j).left_inv hj]
  · intro a b φ hφ
    exact cutVanish hf hg K i j a b φ fun w hw' hm => (hφ hw').2.2 hm.2

/-- The left inverse may be chosen with input projection in the elliptic
open set, as needed in the localized regularity estimate. -/
theorem localizeInput (comp : BundleCalculus.Expected.composition)
    (cuts : BundleCalculus.Expected.cutoffs) (ideal : BundleCalculus.Expected.ideal)
    (hp : Proper m P) {V : Set A.Base} (ho : IsOpen V)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) (hf : ChartSmooth A f)
    {B : BundleKernel R D} {E : BundleKernel D D} (hb : Proper (-m) B) (he : Error B P E)
    (hl : LeftLocalized f E) :
    ∃ Q : BundleKernel R D, Proper (-m) Q ∧ Prod.snd '' bundleKernelSupport Q ⊆ V ∧
      ∃ G, Error Q P G ∧ LeftLocalized f G := by
  obtain ⟨g,hg,_,hsub,ha⟩ := compactBaseCutoff (A := A) cuts hc ho hs
  exact ⟨_,cutProper (chartOne A) hg hb,(cutInputSupport (chartOne A) hg B).trans hsub,
    truncateLeft comp ideal hp hb hf hg ha he hl⟩

/-- Localized left and right parametrices, conditional on the bundle
calculus, microlocal inverses and the four chart results. -/
theorem localized_conditional (comp : BundleCalculus.Expected.composition)
    (cuts : BundleCalculus.Expected.cutoffs) (ideal : BundleCalculus.Expected.ideal)
    (quant : BundleCalculus.Expected.quantize) (micro : MicrolocalInverse.Expected.twoSided)
    (fourier : ChartFourierSum.Expected.realize) (order : ChartOrder.Expected.order)
    (regularity : ChartRegularity.Expected.regularity)
    (transport : ChartTransport.Expected.exists_lift) : Expected.localized := by
  have chart : ChartAngularLocalization :=
    chartFromRealization (chartRealizationOfLifts quant transport regularity order fourier)
  have loc : Expected.localized :=
    localizedFromAngular micro comp quant (angularFromChart cuts quant chart)
  intro n q A D R m P hp V ho hell f hc hs hf
  obtain ⟨⟨B,hb,E,he,hl⟩,hr⟩ := loc hp V ho hell f hc hs hf
  obtain ⟨Q,hq,_,h⟩ := localizeInput comp cuts ideal hp ho hc hs hf hb he hl
  exact ⟨⟨Q,hq,h⟩,hr⟩

/-- A common proper inverse modulo smooth kernels on both sides, obtained
by locally finite patching and comparison in the smoothing ideal. -/
theorem globalInverse_conditional (comp : BundleCalculus.Expected.composition)
    (cuts : BundleCalculus.Expected.cutoffs) (ideal : BundleCalculus.Expected.ideal)
    (quant : BundleCalculus.Expected.quantize) (smooth : BundleCalculus.Expected.smoothing)
    (micro : MicrolocalInverse.Expected.twoSided) (fourier : ChartFourierSum.Expected.realize)
    (order : ChartOrder.Expected.order) (regularity : ChartRegularity.Expected.regularity)
    (transport : ChartTransport.Expected.exists_lift) : Expected.globalInverse :=
  globalFromLocalized micro cuts quant comp smooth ideal
    (localized_conditional comp cuts ideal quant micro fourier order regularity transport)

end JointExpansions.AN19.Parametrix

theorem _root_.«JointExpansions».«AN19».«Parametrix».«globalInverse» : _root_.«JointExpansions».«AN19».«Parametrix».«Expected».«globalInverse» :=
  @_root_.«JointExpansions».«AN19».«Parametrix».«globalInverse_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«composition») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«cutoffs») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«ideal») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«quantize») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing») (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided») (@_root_.«JointExpansions».«AN19».«ChartFourierSum».«realize») (@_root_.«JointExpansions».«AN19».«ChartOrder».«order») (@_root_.«JointExpansions».«AN19».«ChartRegularity».«regularity») (@_root_.«JointExpansions».«AN19».«ChartTransport».«exists_lift»)
theorem _root_.«JointExpansions».«AN19».«Parametrix».«localized» : _root_.«JointExpansions».«AN19».«Parametrix».«Expected».«localized» :=
  @_root_.«JointExpansions».«AN19».«Parametrix».«localized_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«composition») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«cutoffs») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«ideal») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«quantize») (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided») (@_root_.«JointExpansions».«AN19».«ChartFourierSum».«realize») (@_root_.«JointExpansions».«AN19».«ChartOrder».«order») (@_root_.«JointExpansions».«AN19».«ChartRegularity».«regularity») (@_root_.«JointExpansions».«AN19».«ChartTransport».«exists_lift»)
