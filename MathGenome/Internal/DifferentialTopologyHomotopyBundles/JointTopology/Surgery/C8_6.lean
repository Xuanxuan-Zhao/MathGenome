import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SKernelLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Whitney
open SmoothManifolds hiding ModelChart Euclidean
open SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology ContDiff Module
open private allCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
universe u v

theorem regularFibers : regularFibersType.{u,v} := by
  intro n m k l M N _ _ S T A B P g r s hS hg er es hr hs sr ss a c hc ha
  obtain ⟨d,hd,hdx⟩ := T.smoothStructure.property.1.1 (g a.val)
  have extract (hA : ConditionA c A B a) (b : ℕ → B.carrier) (K : Plane n)
      (hb : Tendsto (fun i => (b i).val) atTop (𝓝 a.val))
      (hk : PlaneLimit (fun i => fiberPlane c B P s (b i)) K) :
      fiberPlane c A P r a ≤ K ∧
      ∃ (t : ℕ → ℕ) (τ : Plane n), Tendsto t atTop atTop ∧ TangentLimit c B a.val (b ∘ t) τ ∧
        K = τ ⊓ LinearMap.ker ((chartDerivative c d g a.val).toLinearMap.comp
          (WithLp.linearEquiv 2 ℝ (Euclidean n)).toLinearMap) := by
    obtain ⟨U,hU,t,ht,hu⟩ := (allCompact n).tendsto_subseq
      (x := fun i => (tangentPlane c B (b i)).starProjection)
      (fun _ => isStarProjection_starProjection)
    obtain ⟨τ,_,rfl⟩ := isStarProjection_iff_eq_starProjection.mp hU
    have ht' := ht.tendsto_atTop
    have htau : TangentLimit c B a.val (b ∘ t) τ := ⟨hb.comp ht',hu⟩
    unfold PlaneLimit at hk
    have H := kernelLimit A B P g r s hg er es hr hs sr ss a c d hc hd ha hdx hA
      (b ∘ t) τ K htau (hk.comp ht')
    exact ⟨H.2,t,τ,ht',htau,H.1⟩
  refine ⟨fun hA b K hb hk => (extract hA b K hb hk).1, ?_⟩
  intro hB y _ _ b K eb hb hk
  obtain ⟨hle,t,τ,ht,htau,heq⟩ := extract (secantTest hS A B a c hc ha hB) b K hb hk
  refine ⟨hle, ?_⟩
  intro p ep hp L hL
  rw [heq]
  unfold PlaneLimit at hL
  refine le_inf (hB (b ∘ t) τ htau (p ∘ t) (hp.comp ht) L (hL.comp ht)) ?_
  obtain ⟨U,hU,hx,F,hF,he⟩ := (hg a.val).2 c hc d hd ha hdx
  let I := EuclideanSpace.equiv (Fin n) ℝ
  let J := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let G := J ∘ F ∘ I
  have hf : ContDiffAt ℝ ∞ F (c a.val).val := hF.contDiffAt (hU.mem_nhds hx)
  have hG : ContDiffAt ℝ ∞ G (coords c a.val) :=
    J.contDiff.contDiffAt.comp _ (hf.comp (f := ⇑I) (coords c a.val) I.contDiff.contDiffAt)
  have same : ∀ᶠ i in atTop, G (coords c (b i).val) = G (coords c (p i).val) := by
    filter_upwards [hb.eventually he, hp.eventually he] with i hi hj
    have eg : g (b i).val = g (p i).val := by rw [← es, ← er, eb, ep]
    apply congrArg J
    exact hi.trans ((congrArg (fun z => (d z).val) eg).trans hj.symm)
  have hker := secantKernel hG ((coords_continuousAt ha).tendsto.comp hb)
    ((coords_continuousAt ha).tendsto.comp hp) (L := L) hL same
  have hF' := (hf.differentiableAt (by simp)).hasFDerivAt
  have eq : chartDerivative c d g a.val = fderiv ℝ F (c a.val).val :=
    FiniteRegularity.coordinateDerivative_eq c _ a.val ha _ ⟨F,hF',he⟩
  have deriv : fderiv ℝ G (coords c a.val) =
      J.toContinuousLinearMap.comp ((chartDerivative c d g a.val).comp I.toContinuousLinearMap) := by
    rw [eq]
    exact (J.hasFDerivAt.comp (coords c a.val)
      (hF'.comp (f := ⇑I) (coords c a.val) I.hasFDerivAt)).fderiv
  rw [deriv] at hker
  intro z hz
  apply J.injective
  rw [map_zero]
  exact hker hz

theorem regularSlice : regularSliceType.{u,v} := by
  intro n m k l M N _ _ S T A P r hr sr y
  obtain ⟨R,hR,hbd,_,_⟩ := RegularLevels.regular_fiber_structure A.smooth P.smooth r
    A.noBoundary P.noBoundary hr y (fun x _ => sr x)
  refine ⟨R,hR,hbd,?_⟩
  intro p c hc hp e he hpe
  let d := Classical.choose (A.smooth.smoothStructure.property.1.1 p.val)
  let f := Classical.choose (P.smooth.smoothStructure.property.1.1 (r p.val))
  obtain ⟨hd,hpd⟩ : d ∈ A.smooth.smoothStructure.val ∧ p.val ∈ d.source :=
    Classical.choose_spec (A.smooth.smoothStructure.property.1.1 p.val)
  obtain ⟨hf,hpf⟩ : f ∈ P.smooth.smoothStructure.val ∧ r p.val ∈ f.source :=
    Classical.choose_spec (P.smooth.smoothStructure.property.1.1 (r p.val))
  let K := chartDerivative e d Subtype.val p
  let L := chartDerivative d f r p.val
  have hi : Function.Injective K := (MapClasses.chart_invariants R A.smooth Subtype.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hR.1) p e d he hd hpe hpd).2.1.mp (hR.2.2.1 p)
  have hs : Function.Surjective L := (MapClasses.chart_invariants A.smooth P.smooth r
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hr) p.val d f hd hf hpd hpf).2.2.mp (sr p.val)
  have hcst : chartDerivative e f (r ∘ Subtype.val) p = 0 := by
    refine FiniteRegularity.coordinateDerivative_eq e (fun z => (f (r z.val)).val) p hpe 0
      ⟨fun _ => (f y).val, hasFDerivAt_const _ _, Eventually.of_forall ?_⟩
    intro z
    exact congrArg (fun q => (f q).val) (show r z.val = y from z.property).symm
  have hz : L.comp K = 0 :=
    (FiniteRegularity.chartDerivative_comp ⊤ le_top e d f Subtype.val r p hpe
      (hR.1 p).1 ((hR.1 p).2 e he d hd hpe hpd) ((hr p.val).2 d hd f hf hpd hpf)).symm.trans hcst
  have hle : LinearMap.range K.toLinearMap ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hz x
  have heq : LinearMap.range K.toLinearMap = LinearMap.ker L.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.finrank_range_of_inj (f := K.toLinearMap) hi]
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L.toLinearMap from hs),
      finrank_top] at h
    simp [ModelData.Euclidean] at h ⊢
    omega
  have hcomp := FiniteRegularity.chartDerivative_comp ⊤ le_top e d c Subtype.val Subtype.val p
    hpe (hR.1 p).1 ((hR.1 p).2 e he d hd hpe hpd) ((A.embedded.1 p.val).2 d hd c hc hpd hp)
  let I := chartDerivative d c Subtype.val p.val
  have hrange : LinearMap.range (chartDerivative e c (fun z => z.val.val) p).toLinearMap =
      (LinearMap.ker L.toLinearMap).map I.toLinearMap := by
    rw [← heq, ← LinearMap.range_comp]
    exact congrArg (fun D => LinearMap.range (ContinuousLinearMap.toLinearMap D)) hcomp
  rw [hrange]
  rfl

end JointTopology.Whitney
