import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FrameChange
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalPrimitiveHomotopy

set_option autoImplicit false

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.BundleData SmoothManifolds.FrameData SmoothManifolds.CovectorData
open P202.ConnectionData
open Filter Set
open scoped Topology

namespace Geo0702.FrameChange

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- Work with a smooth representative near each point, allowing the
zero extension of the local function to be nonsmooth off its domain. -/
private theorem locallyConstant_of_scalarDerivative_zero (hU : IsOpen U) (f : U → ℝ)
    (hrep : ∀ p : U, ∃ g : SmoothManifolds.GlobalSmooth S,
      g.val =ᶠ[𝓝 p.val] totalize f)
    (hzero : ∀ (p : U) (v : TangentSpace S p.val),
      scalarDerivative S (totalize f) p.val v = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro p
  obtain ⟨g, hg⟩ := hrep p
  obtain ⟨V, hVeq, hV, hpV⟩ := eventually_nhds_iff.mp hg
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  let pW : W := ⟨p.val, p.property, hpV⟩
  have gs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S g.val).mp g.property
  have hd : ∀ q ∈ W, dFunction S g.val gs q = 0 := by
    intro q hq
    ext v
    change v.val (SmoothManifolds.globalToGerm S q g) = 0
    rw [← P202.Geometry.ConnectionForms.scalarDerivative_representative (totalize f) g q
      (mem_of_superset (hV.mem_nhds hq.2) hVeq) v]
    exact hzero ⟨q, hq.1⟩ v
  have hloc := SmoothManifolds.LocalPrimitiveHomotopy.locallyConstantOn_of_dFunction_zero
    S g.val gs W hW hd
  have hnear : ∀ᶠ q in 𝓝 p.val, totalize f q = totalize f p.val := by
    rw [← hW.isOpenEmbedding_subtypeVal.map_nhds_eq pW]
    change ∀ᶠ q : W in 𝓝 pW, totalize f q.val = totalize f p.val
    filter_upwards [hloc.eventually_eq pW] with q hq
    exact (hVeq q.val q.property.2).symm.trans (hq.trans (hVeq p.val hpV))
  filter_upwards [continuous_subtype_val.continuousAt.eventually hnear] with q hq
  simpa only [totalize_of_mem _ _ q.property, totalize_of_mem _ _ p.property] using hq

private theorem transition_locallyConstant (hU : IsOpen U) (C : Connection B)
    (b c : LocalFrame B U hU)
    (hb : ∀ (p : U) (j : Fin r) (v : TangentSpace S p.val),
      pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j))
        p.val v = 0)
    (hc : ∀ (p : U) (j : Fin r) (v : TangentSpace S p.val),
      pointDerivative C (SmoothManifolds.SectionExtension.totalSection (c.section_ j))
        p.val v = 0)
    (i j : Fin r) : IsLocallyConstant (fun p => localTransition c b p i j) := by
  apply locallyConstant_of_scalarDerivative_zero hU
  · intro p
    obtain ⟨g, hg⟩ := P202.Geometry.ConnectionForms.local_coefficients_representative
      B c (b.section_ j) (b.smooth j) p
    exact ⟨g i, hg i⟩
  · intro p v
    have hz (k : Fin r) : connectionForm C c p i k v = 0 := by
      change (c.basis p).equivFun
        (pointDerivative C (SmoothManifolds.SectionExtension.totalSection (c.section_ k))
          p.val v) i = 0
      simp [hc p k v]
    have h := Geo0702.BundleCalculus.local_frame_formula B C c
      ⟨b.section_ j, b.smooth j⟩ p v i
    simpa only [hb p j v, map_zero, Pi.zero_apply, hz, zero_mul,
      Finset.sum_const_zero, add_zero, localTransition, coefficients] using h.symm

theorem constant_frame_change :
    Specs.Geo0702.Immersion.FrameChange.constant_frame_changeType.{u,v,w} := by
  intro n r kind M _ S ι E _ _ _ B C g Q _ U hU hconn b c hb hc
  let : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  rcases U.eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · refine ⟨LinearEquiv.refl ℝ (Euclidean r), fun _ _ => rfl, ?_⟩
    intro p
    exact (by simpa [hempty] using p.property : False).elim
  let q : U := ⟨p₀, hp₀⟩
  let A := (b.basis q).equivFun.symm.trans (c.basis q).equivFun
  refine ⟨A, ?_, ?_⟩
  · intro x y
    change Q ((c.basis q).equivFun ((b.basis q).equivFun.symm x))
      ((c.basis q).equivFun ((b.basis q).equivFun.symm y)) = Q x y
    rw [hc.2 q, ← hb.2 q, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · intro p z
    let z₀ := (b.basis q).equivFun.symm ((b.basis p).equivFun z)
    have hz₀ : (b.basis q).equivFun z₀ = (b.basis p).equivFun z :=
      LinearEquiv.apply_symm_apply _ _
    change (c.basis p).equivFun z = (c.basis q).equivFun z₀
    funext i
    rw [P202.Geometry.ConnectionForms.local_coefficient_change B c b p z i,
      P202.Geometry.ConnectionForms.local_coefficient_change B c b q z₀ i, hz₀]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : ℝ => a * (b.basis p).equivFun z j)
      ((transition_locallyConstant hU C b c hb.1 hc.1 i j).apply_eq_of_preconnectedSpace p q)

end Geo0702.FrameChange
