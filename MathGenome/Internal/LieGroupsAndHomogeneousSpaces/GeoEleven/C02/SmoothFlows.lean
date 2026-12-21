import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.SmoothFlows
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.GenomeCurves
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.MaximalFlow

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.IntegralCurveData SmoothManifolds.MaximalFlowData

namespace GeoEleven.SmoothFlows

open GenomeAtlas GenomeTangent
open _root_.Specs.GeoEleven.SmoothFlows

local notation "RI" => 𝓘(ℝ, ℝ)

theorem maximalFamily_iff : maximalFamily_iffType := by
  intro E M _ _ _ _ _ n a S B L hS hL X Y hXY F
  exact forall_congr' fun p =>
    GenomeCurves.maximalThrough L hS hL X Y hXY p (F.interval p) (F.curve p)

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "Field" => _root_.Specs.GeoEleven.Fields.SmoothFieldValue I

set_option maxHeartbeats 1000000 in
private theorem transportField (X : ∀ p : M, TangentSpace I p) (hX : Field X) :
    ∃ (a : E ≃L[ℝ] Euclidean (Module.finrank ℝ E))
      (S : SmoothManifolds.AtlasData.SmoothManifold (Module.finrank ℝ E) .euclidean M)
      (B : TangentBundleStructure S)
      (L : ∀ p : M, TangentSpace I p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
      (Y : SmoothManifolds.VectorFieldData.SmoothField B),
      Matches a S ∧ (∀ p, Evaluates p (L p)) ∧ ∀ p, Y.val p = L p (X p) := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨B, L, hL, hFields, _⟩ := GenomeSections.sectionComparison.{_, _, 0, 0} a S hS
  obtain ⟨e, he⟩ := hFields.1
  exact ⟨a, S, B, L, e ⟨X, hX⟩, hS, hL, he ⟨X, hX⟩⟩
end

theorem maximalFamily_exists : maximalFamily_existsType := by
  intro E M _ _ _ _ _ _ _ _ X hX
  obtain ⟨a, S, B, L, Y, hS, hL, hXY⟩ := transportField X hX
  obtain ⟨F, hF⟩ := SmoothManifolds.MaximalFlow.maximal_family_exists S B Y
  exact ⟨F, (maximalFamily_iff L hS hL X Y hXY F).mpr hF⟩

theorem maximalThrough_unique : maximalThrough_uniqueType := by
  intro E M _ _ _ _ X p U V γ η hγ hη
  obtain ⟨hUV, hEq⟩ := hη.2.2.2 U γ hγ.1 hγ.2.1 hγ.2.2.1
  have hVU := (hγ.2.2.2 V η hη.1 hη.2.1 hη.2.2.1).1
  exact ⟨Subset.antisymm hUV hVU, hEq.symm⟩

theorem overlap_unique : overlap_uniqueType := by
  intro E M _ _ _ _ _ _ _ _ X hX U V γ η hγ hη
  obtain ⟨a, S, B, L, Y, hS, hL, hXY⟩ := transportField X hX
  exact SmoothManifolds.IntegralCurves.overlap_unique S B Y U V γ η
    ((GenomeCurves.integralCurveOn L hS hL X Y hXY U.carrier U.isOpen γ).mp hγ)
    ((GenomeCurves.integralCurveOn L hS hL X Y hXY V.carrier V.isOpen η).mp hη)

theorem domain_open_smooth : domain_open_smoothType := by
  intro E M _ _ _ _ _ _ _ _ X hX F hF
  obtain ⟨a, S, B, L, Y, hS, hL, hXY⟩ := transportField X hX
  obtain ⟨hOpen, hSmooth⟩ := SmoothManifolds.MaximalFlow.domain_open_smooth S B Y F
    ((maximalFamily_iff L hS hL X Y hXY F).mp hF)
  exact ⟨hOpen, (GenomeCurves.flowSmoothOn hS F _ hOpen).mpr hSmooth⟩

theorem lifespan_flow_law : lifespan_flow_lawType := by
  intro E M _ _ _ _ _ _ _ _ X hX F hF
  obtain ⟨a, S, B, L, Y, hS, hL, hXY⟩ := transportField X hX
  exact SmoothManifolds.MaximalFlow.lifespan_flow_law S B Y F ((maximalFamily_iff L hS hL X Y hXY F).mp hF)

theorem time_diffeomorph : time_diffeomorphType := by
  intro E M _ _ _ _ _ _ _ _ X hX F hF s
  obtain ⟨hD, hSmooth⟩ := domain_open_smooth X hX F hF
  have hopen (r : ℝ) : IsOpen (timeDomain F r) := SmoothManifolds.MaximalFlow.timeDomain_isOpen F hD r
  let U : Opens M := ⟨timeDomain F s, hopen s⟩
  let V : Opens M := ⟨timeDomain F (-s), hopen (-s)⟩
  have hInv (r : ℝ) (p : M) (hp : p ∈ timeDomain F r) :
      F.curve p r ∈ timeDomain F (-r) ∧ F.curve (F.curve p r) (-r) = p := by
    obtain ⟨hI, hEq⟩ := lifespan_flow_law X hX F hF p r hp
    have h0 : r + -r ∈ (F.interval p).carrier := by simpa using (hF p).1
    constructor
    · change -r ∈ (F.interval (F.curve p r)).carrier
      rw [hI]
      exact h0
    · simpa [(hF p).2.1] using hEq (-r) h0
  let e : U ≃ V :=
    { toFun := fun p => ⟨F.curve p.val s, (hInv s p.val p.property).1⟩
      invFun := fun q => ⟨F.curve q.val (-s), by
        change F.curve q.val (-s) ∈ timeDomain F s
        simpa using (hInv (-s) q.val q.property).1⟩
      left_inv := fun p => Subtype.ext (hInv s p.val p.property).2
      right_inv := fun q => Subtype.ext (by simpa using (hInv (-s) q.val q.property).2) }
  have hSlice (r : ℝ) (W : Opens M) (hW : (W : Set M) ⊆ timeDomain F r) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p : W => F.curve p.val r) := by
    have hPair : ContMDiff 𝓘(ℝ, E) (RI |>.prod 𝓘(ℝ, E)) ∞
        (fun p : W => (r, p.val)) :=
      contMDiff_const.prodMk contMDiff_subtype_val
    exact hSmooth.comp_contMDiff hPair (fun p => hW p.property)
  refine ⟨hopen s, hopen (-s), ⟨e, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact (ContMDiff.subtypeVal_comp_iff V e).mp (hSlice s U Subset.rfl)
  · exact (ContMDiff.subtypeVal_comp_iff U e.symm).mp (hSlice (-s) V Subset.rfl)

theorem extend_at_endpoint : extend_at_endpointType := by
  intro E M _ _ _ _ _ _ _ _ X hX U γ hγ b q hb hlim
  obtain ⟨a, S, B, L, Y, hS, hL, hXY⟩ := transportField X hX
  obtain ⟨F, hF⟩ := SmoothManifolds.MaximalFlow.maximal_family_exists S B Y
  have hD := (SmoothManifolds.MaximalFlow.domain_open_smooth S B Y F hF).1
  have hγY := (GenomeCurves.integralCurveOn L hS hL X Y hXY U.carrier U.isOpen γ).mp hγ
  let : NeBot (𝓝[U.carrier] b) := mem_closure_iff_nhdsWithin_neBot.mp hb.1
  have hTime : Tendsto (fun t : ℝ => b - t) (𝓝[U.carrier] b) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[U.carrier] b) (𝓝 b) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub hId
  have hRestart : ∀ᶠ t in 𝓝[U.carrier] b, (b - t, γ t) ∈ flowDomain F :=
    (hTime.prodMk_nhds hlim).eventually (hD.mem_nhds ((hF q).1 : (0, q) ∈ flowDomain F))
  have hMem : ∀ᶠ t in 𝓝[U.carrier] b, t ∈ U.carrier := self_mem_nhdsWithin
  obtain ⟨s, hsRestart, hsU⟩ := (hRestart.and hMem).exists
  let p := γ s
  let J := SmoothManifolds.MaximalFlow.translatedInterval U s
  have hJ : IsIntegralCurveOn Y J.carrier (fun t => γ (s + t)) :=
    SmoothManifolds.MaximalFlow.integralCurve_translate hγY s
  have h0J : 0 ∈ J.carrier := by
    change s + 0 ∈ U.carrier
    rwa [add_zero]
  have hInit : γ (s + 0) = p := by simp [p]
  obtain ⟨hSub, hEq⟩ := (hF p).2.2.2 J _ h0J hInit hJ
  let V := SmoothManifolds.MaximalFlow.translatedInterval (F.interval p) (-s)
  let η := fun t : ℝ => F.curve p (-s + t)
  have hηY : IsIntegralCurveOn Y V.carrier η :=
    SmoothManifolds.MaximalFlow.integralCurve_translate (hF p).2.2.1 (-s)
  have hbV : b ∈ V.carrier := by
    change -s + b ∈ (F.interval p).carrier
    change b - s ∈ (F.interval p).carrier at hsRestart
    simpa only [sub_eq_add_neg, add_comm] using hsRestart
  have hTimeMem (t : ℝ) (ht : t ∈ U.carrier) : -s + t ∈ J.carrier := by
    simpa [J, SmoothManifolds.MaximalFlow.translatedInterval] using ht
  have hUV : U.carrier ⊆ V.carrier := fun t ht => hSub (hTimeMem t ht)
  have hAgree : EqOn η γ U.carrier := by
    intro t ht
    simpa [η] using hEq (hTimeMem t ht)
  have hlimη : Tendsto η (𝓝[U.carrier] b) (𝓝 (η b)) :=
    (hηY.1.continuousAt (V.isOpen.mem_nhds hbV)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨V, η, hUV, hbV,
    (GenomeCurves.integralCurveOn L hS hL X Y hXY V.carrier V.isOpen η).mpr hηY,
    hAgree, tendsto_nhds_unique hlimη (hlim.congr' (eventuallyEq_nhdsWithin_of_eqOn hAgree.symm))⟩

end GeoEleven.SmoothFlows
