import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClStabilizer
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTranslation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattice
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set Function Filter Topology
open scoped Topology

noncomputable section

namespace YeChenII.ClStabilizer

open ClCurveSpec ClFlatSpec ClStabilizerSpec ClTranslationSpec

variable {s : Roots} {F : ℂ → Curve s → Curve s}

private theorem orbit_analytic (h : JointlyHolomorphic univ F) (o : Curve s)
    (d : Chart s) (a : ℂ) (ha : F a o ∈ d.chart.source) :
    AnalyticAt ℂ (fun b => d.chart (F b o)) a := by
  obtain ⟨c, hc⟩ := YeChenII.ClCurve.chart_covers s o
  let u := c.chart o
  have hu : c.chart.symm u = o := c.chart.left_inv hc
  have hj := h.2 c d a u (mem_univ _) (c.chart.map_source hc) (by simpa only [hu] using ha)
  have hp : AnalyticAt ℂ (fun b : ℂ => (b, u)) a :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      ((fun p : ℂ × ℂ => d.chart (F p.1 (c.chart.symm p.2))) ∘ fun b : ℂ => (b, u)) a :=
    hj.comp_of_eq hp rfl
  simpa only [Function.comp_def, hu] using hcomp

private theorem orbit_chart_inverse (h : IsTranslationAction F) (o : Curve s) (d : Chart s)
    (a : ℂ) (ha : F a o ∈ d.chart.source) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧
      (e : ℂ → ℂ) = (fun b => d.chart (F b o)) ∧ AnalyticAt ℂ e.symm (e a) := by
  let g : ℂ → ℂ := fun b => d.chart (F b o)
  have hg : AnalyticAt ℂ g a := orbit_analytic h.2.2.1 o d a ha
  have hp : omega d (g a) * deriv g a = 1 := h.2.2.2.2 o d a ha
  have hn : deriv g a ≠ 0 := by
    intro he
    rw [he, mul_zero] at hp
    exact zero_ne_one hp
  let H := hg.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  let e := H.toOpenPartialHomeomorph g
  have he : (e : ℂ → ℂ) = g := H.toOpenPartialHomeomorph_coe
  exact ⟨e, H.mem_toOpenPartialHomeomorph_source, he, by
    rw [show e a = g a from congrFun he a]
    exact hg.analyticAt_localInverse hn⟩

private theorem orbit_localHomeomorph (h : IsTranslationAction F) (o : Curve s) :
    IsLocalHomeomorph (fun a => F a o) := by
  apply IsLocalHomeomorph.mk
  intro a
  obtain ⟨d, hd⟩ := YeChenII.ClCurve.chart_covers s (F a o)
  obtain ⟨e, he, heq, _⟩ := orbit_chart_inverse h o d a hd
  have hcont : Continuous (fun b : ℂ => F b o) :=
    (continuousOn_univ.mp (by simpa only [univ_prod_univ] using h.2.2.1.1)).comp
      (continuous_id.prodMk continuous_const)
  let U := (fun b : ℂ => F b o) ⁻¹' d.chart.source
  have hU : IsOpen U := d.chart.open_source.preimage hcont
  let k := (e.restr U).trans d.chart.symm
  refine ⟨k, ?_, ?_⟩
  · have hmem : e a ∈ d.chart.target := by rw [heq]; exact d.chart.map_source hd
    exact ⟨⟨he, mem_interior_iff_mem_nhds.mpr (hU.mem_nhds hd)⟩, hmem⟩
  · intro b hb
    have hbU : b ∈ U := interior_subset hb.1.2
    change F b o = d.chart.symm (e b)
    rw [heq, d.chart.left_inv hbU]

private def stabilizer (h : IsTranslationAction F) (o : Curve s) : Submodule ℤ ℂ :=
  ({ carrier := {a | F a o = o}
     zero_mem' := h.1 o
     add_mem' := fun {a b} ha hb => by change F (a + b) o = o; rw [h.2.1, hb, ha]
     neg_mem' := fun {a} ha => by
       change F (-a) o = o
       calc
         F (-a) o = F (-a) (F a o) := congrArg (F (-a)) ha.symm
         _ = o := by rw [← h.2.1, neg_add_cancel, h.1] } : AddSubgroup ℂ).toIntSubmodule

private theorem orbit_fiber (h : IsTranslationAction F) (o : Curve s) (a b : ℂ) :
    F a o = F b o ↔ a - b ∈ stabilizer h o := by
  change F a o = F b o ↔ F (a - b) o = o
  have hex : ∀ z : ℂ, F (z - b) o = F (-b) (F z o) := fun z => by
    rw [sub_eq_add_neg, add_comm, h.2.1]
  constructor
  · intro he
    rw [hex, he, ← h.2.1, neg_add_cancel, h.1]
  · intro he
    calc
      F a o = F ((a - b) + b) o := by rw [sub_add_cancel]
      _ = F b (F (a - b) o) := by rw [add_comm, h.2.1]
      _ = F b o := by rw [he]

private theorem full_span (L : Submodule ℤ ℂ) [CompactSpace (ℂ ⧸ L.toAddSubgroup)] :
    Submodule.span ℝ (L : Set ℂ) = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
  have hker : L.toAddSubgroup ≤ f.toAddMonoidHom.ker := by
    intro a ha
    have hfa : f a ∈ (Submodule.span ℝ (L : Set ℂ)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ha)
    rw [hmap, Submodule.mem_bot] at hfa
    exact hfa
  let g := QuotientAddGroup.lift L.toAddSubgroup f.toAddMonoidHom hker
  have hg : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
      f.continuous_of_finiteDimensional
  have hsurj : Surjective g := fun y => by
    obtain ⟨z, hz⟩ := LinearMap.surjective hf y
    exact ⟨(z : ℂ ⧸ L.toAddSubgroup), hz⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (hsurj.compactSpace hg)

theorem uniformize : uniformize_type := by
  intro s F h o
  let L := stabilizer h o
  let p : ℂ → Curve s := fun a => F a o
  have hp : IsLocalHomeomorph p := orbit_localHomeomorph h o
  have hsurj : Surjective p := h.2.2.2.1 o
  have hdisc : DiscreteTopology L := by
    have himg : p '' (L : Set ℂ) = {o} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨a, ha, rfl⟩
        exact ha
      · intro x hx
        have hxo : x = o := hx
        exact ⟨0, L.zero_mem, (h.1 o).trans hxo.symm⟩
    have : DiscreteTopology (p '' (L : Set ℂ)) := by rw [himg]; infer_instance
    exact (hp.isLocalHomeomorphOn (s := (L : Set ℂ))).discreteTopology_of_image
  let q : ℂ → ℂ ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  have hfib (a b : ℂ) : p a = p b ↔ q a = q b := by
    change F a o = F b o ↔ (a : ℂ ⧸ L.toAddSubgroup) = (b : ℂ ⧸ L.toAddSubgroup)
    rw [orbit_fiber h o a b, QuotientAddGroup.eq_iff_sub_mem]
    rfl
  let k : (ℂ ⧸ L.toAddSubgroup) → Curve s :=
    Quotient.lift p (fun _ _ hab => (hfib _ _).mpr (Quotient.sound hab))
  have hk : k ∘ q = p := rfl
  have hq := QuotientAddGroup.isOpenQuotientMap_mk (N := L.toAddSubgroup)
  have hkbij : Bijective k := by
    refine ⟨?_, fun x => ?_⟩
    · intro x y he
      obtain ⟨a, rfl⟩ := hq.surjective x
      obtain ⟨b, rfl⟩ := hq.surjective y
      exact (hfib a b).mp he
    · obtain ⟨a, ha⟩ := hsurj x
      exact ⟨q a, ha⟩
  let e := (Equiv.ofBijective k hkbij).toHomeomorphOfContinuousOpen
    (hq.isQuotientMap.continuous_iff.mpr (hk.symm ▸ hp.continuous))
    (hq.isOpenMap_iff.mpr (hk.symm ▸ hp.isOpenMap))
  have := YeChenII.ClCover.compact s
  have : CompactSpace (ℂ ⧸ L.toAddSubgroup) := e.symm.surjective.compactSpace e.symm.continuous
  let Λ : FullLattice := ⟨L, hdisc, ⟨full_span L⟩⟩
  obtain ⟨b, hb⟩ := YeChenII.exists_flatLatticeBasis Λ
  refine ⟨⟨Λ, fun _ => Iff.rfl, orbit_fiber h o, e, fun _ => rfl, ?_, ?_, b, hb⟩⟩
  · exact orbit_analytic h.2.2.1 o
  · intro d u hu
    obtain ⟨a, ha⟩ := hsurj (d.chart.symm u)
    change F a o = d.chart.symm u at ha
    have had : F a o ∈ d.chart.source := by rw [ha]; exact d.chart.map_target hu
    obtain ⟨j, hj, hjeq, hjana⟩ := orbit_chart_inverse h o d a had
    have hju : j a = u := (congrFun hjeq a).trans
      ((congrArg d.chart ha).trans (d.chart.right_inv hu))
    refine ⟨j.symm, hju ▸ hjana, ?_⟩
    have hva : ContinuousAt j.symm u :=
      (j.continuousOn_symm u (hju ▸ j.map_source hj)).continuousAt
        (j.open_target.mem_nhds (hju ▸ j.map_source hj))
    have hja : j.symm u = a := by rw [← hju, j.left_inv hj]
    have hnear : ∀ᶠ v in 𝓝 u, F (j.symm v) o ∈ d.chart.source :=
      ((hp.continuous.continuousAt (x := j.symm u)).comp hva).eventually_mem
        (d.chart.open_source.mem_nhds (show p (j.symm u) ∈ d.chart.source by rwa [hja]))
    filter_upwards [hnear, j.open_target.mem_nhds (hju ▸ j.map_source hj)] with v hv hvt
    apply e.injective
    change F (j.symm v) o = e (e.symm (d.chart.symm v))
    rw [e.apply_symm_apply]
    have hjv : d.chart (F (j.symm v) o) = v :=
      (congrFun hjeq (j.symm v)).symm.trans (j.right_inv hvt)
    exact (d.chart.left_inv hv).symm.trans (congrArg d.chart.symm hjv)

theorem exists_uniformization : exists_uniformization_type := by
  intro s
  obtain ⟨_, _, F, _, _, _, _, hzero, hadd, hhol, htrans, hpull, _⟩ :=
    YeChenII.ClTranslation.translation_action s
  obtain ⟨o, ho⟩ := YeChenII.ClCover.projection_surjective s (DiskSpec.sphereFinite (s 0))
  have ho' : projection s o ∈ ClCoverSpec.branchValues s := ⟨0, ho.symm⟩
  have hF : IsTranslationAction F := ⟨hzero, hadd, hhol, htrans, hpull⟩
  exact ⟨F, o, ho', hF, uniformize s F hF o⟩

end YeChenII.ClStabilizer
