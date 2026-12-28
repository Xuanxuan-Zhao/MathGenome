import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.SardNonzeroRankStep
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.BoundaryData Filter Set Topology
universe u v

variable {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

private theorem continuous_chart (e : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (x : M) (hx : x ∈ e.source) (h : MapData.ChartContDiffAt ⊤ e d f x) :
    ContinuousAt (chartDerivative e d f) x := by
  obtain ⟨U,hu,hxU,F,hF,heq⟩ := h
  have hc : ContinuousAt (fun y => (e y).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousOn.continuousAt
      (e.open_source.mem_nhds hx))
  have H := ((hF.contDiffAt (hu.mem_nhds hxU)).continuousAt_fderiv (by simp)).comp (f := fun y => (e y).val) hc
  apply H.congr
  filter_upwards [e.open_source.mem_nhds hx, hc.preimage_mem_nhds (hu.mem_nhds hxU),
    heq.eventuallyEq_nhds] with y hy hyU hyEq
  symm
  exact FiniteRegularity.coordinateDerivative_eq e _ y hy _
    ⟨F, ((hF.contDiffAt (hu.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt, hyEq⟩

private theorem closed_of_relative {D : Set M} (hD : IsClosed D) (P : M → Prop)
    (outside : ∀ x, x ∉ D → P x) (h : IsOpen {p : D | P p.val}) :
    IsClosed {x | ¬ P x} := by
  have eq : {x | ¬ P x} = Subtype.val '' ({p : D | P p.val}ᶜ) := by
    ext x
    exact ⟨fun hx => ⟨⟨x, Classical.byContradiction fun hn => hx (outside x hn)⟩,hx,rfl⟩,
      by rintro ⟨p,hp,rfl⟩; exact hp⟩
  rw [eq]
  exact hD.isClosedMap_subtype_val _ h.isClosed_compl

variable (A : Manifold m a M) (T : Manifold n b N) {s : Set N}
  (R : Manifold k c s) (f : M → N)

private theorem closed_full (hf : IsSmooth A T f) (hs : IsClosed s)
    (hi : IsSmoothEmbedding R T Subtype.val) :
    IsClosed {x | ¬ IsTransverseAt A T R f x} := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  apply closed_of_relative (hs.preimage cf) _ (fun _ hn h => (hn h).elim)
  let g : (f ⁻¹' s) → s := fun p => ⟨f p.val,p.property⟩
  have cg : Continuous g := (cf.comp continuous_subtype_val).subtype_mk _
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 p.val
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (f p.val)
  obtain ⟨r,hr,hz⟩ := R.smoothStructure.property.1.1 (g p)
  let L := fun q : (f ⁻¹' s) => chartDerivative e d f q.val
  let I := fun q : (f ⁻¹' s) => chartDerivative r d Subtype.val (g q)
  have cl : ContinuousAt L p := (continuous_chart e d f p.val hx
    ((hf _).2 e he d hd hx hy)).comp continuous_subtype_val.continuousAt
  have ci : ContinuousAt I p := (continuous_chart r d Subtype.val (g p) hz
    ((hi.1 _).2 r hr d hd hz hy)).comp cg.continuousAt
  have test (q : (f ⁻¹' s)) (h₁ : q.val ∈ e.source) (h₂ : f q.val ∈ d.source)
      (h₃ : g q ∈ r.source) :
      IsTransverseAt A T R f q.val ↔ Function.Surjective ((L q).coprod (I q)) := by
    change _ ↔ Function.Surjective ((L q).toLinearMap.coprod (I q).toLinearMap)
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod]
    exact (DTransversality.chartTest A T R f hf hi q.val q.property e d r he hd hr h₁ h₂ h₃).1
  have ho := (cl.continuousLinearMapCoprod ci).preimage_mem_nhds
    (Ch04.SardNonzeroRank.isOpen_surjective.mem_nhds ((test p hx hy hz).mp hp))
  filter_upwards [ho, (e.open_source.preimage continuous_subtype_val).mem_nhds hx,
    (d.open_source.preimage (cf.comp continuous_subtype_val)).mem_nhds hy,
    (r.open_source.preimage cg).mem_nhds hz] with q hq h₁ h₂ h₃
  exact (test q h₁ h₂ h₃).mpr hq

private theorem same_derivative {X : Type u} [TopologicalSpace X]
    (e e' : ModelChart m a X) (d : ModelChart n b N) (g : X → N) (p : X)
    (hp : p ∈ e.source) (hp' : p ∈ e'.source)
    (hh : ∀ q ∈ e.source, (e q).val = (e' q).val)
    (h : MapData.ChartContDiffAt ⊤ e d g p) :
    chartDerivative e d g p = chartDerivative e' d g p := by
  obtain ⟨U,hu,hpU,F,hF,heq⟩ := h
  have H := ((hF.contDiffAt (hu.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  refine (FiniteRegularity.coordinateDerivative_eq e (fun y => (d (g y)).val) p hp _
    ⟨F,H,heq⟩).trans ?_
  symm
  refine FiniteRegularity.coordinateDerivative_eq e' _ p hp' _ ⟨F,?_,?_⟩
  · rw [← hh p hp]
    exact H
  · filter_upwards [e.open_source.mem_nhds hp,heq] with q hq hEq
    simpa only [hh q hq] using hEq

private theorem boundary_test (hf : IsSmooth A T f)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (B : Manifold (m-1) .euclidean (boundary A)) (hB : IsNaturalBoundaryStructure A B)
    (p : boundary A) :
    IsBoundaryTransverseAt A T R f p.val ↔ IsTransverseAt B T R (f ∘ Subtype.val) p := by
  refine ⟨fun h => h p.property B hB, ?_⟩
  intro ht _ C hC
  cases m with
  | zero =>
    have hp : p.val ∈ SmoothManifolds.intrinsicBoundary A := p.property
    rw [intrinsicBoundary_zero] at hp
    exact hp.elim
  | succ m =>
    by_cases h : f p.val ∈ s
    · obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 p.val
      obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (f p.val)
      obtain ⟨r,hr,hz⟩ := R.smoothStructure.property.1.1 ⟨f p.val,h⟩
      obtain ⟨j,hj,sj,tj,ej⟩ := hB.2 e he ⟨⟨p,hx⟩⟩
      obtain ⟨l,hl,sl,tl,el⟩ := hC.2 e he ⟨⟨p,hx⟩⟩
      have pj : p ∈ j.source := sj.symm ▸ (show p ∈ Subtype.val ⁻¹' e.source from hx)
      have pl : p ∈ l.source := by rw [sl]; exact hx
      let g : boundary A → N := f ∘ Subtype.val
      have hb : IsSmooth B T g :=
        manifoldContDiff_comp ⊤ _ _ _ A.smoothStructure.property.1.1 Subtype.val f hB.1 hf
      have hc : IsSmooth C T g :=
        manifoldContDiff_comp ⊤ _ _ _ A.smoothStructure.property.1.1 Subtype.val f hC.1 hf
      have eq := same_derivative j l d g p pj pl (by
        intro q hq
        have hq' : q ∈ l.source := by rw [sl, ← sj]; exact hq
        exact funext fun i => (ej q hq i).trans (el q hq' i).symm)
        ((hb p).2 j hj d hd pj hy)
      have hs := (DTransversality.chartTest B T R g hb hi p h j d r hj hd hr pj hy hz).1.mp ht
      apply (DTransversality.chartTest C T R g hc hi p h l d r hl hd hr pl hy hz).1.mpr
      rw [← eq]
      exact hs
    · exact fun hh => (h hh).elim

theorem closedFailures : closedFailuresType.{u,v} := by
  intro m n k a b c M N _ _ A T s R f hf hs _ hi
  refine ⟨closed_full A T R f hf hs hi, ?_⟩
  obtain ⟨B,hB,_,hb⟩ := DCoordinates.boundary.{u,v} A
  apply closed_of_relative (isClosed_intrinsicBoundary A) _ (fun _ hn h => (hn h).elim)
  have ho := (closed_full B T R (f ∘ Subtype.val) (hb T f hf) hs hi).isOpen_compl
  convert ho using 1
  ext p
  exact (boundary_test A T R f hf hi B hB p).trans not_not.symm

end JointTopology.Differential
