import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.ODEData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.Continuation
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.CompactEscape
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.RegularPerturbation

namespace JointExpansions.AN15
open Set Metric D13Unified
open Specs.D13Unified.Ch04.MaximalSolutionMap
open Specs.D13Unified.Ch01.SolutionConcepts
universe u

private theorem clampField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {U : Set (ℝ × E)} {F : ℝ → E → E}
    (h : ODE.RelativeField T U F) (hT : 0 ≤ T) :
    ∃ G : D13Unified.ODE E, G.LocallyLipschitzInState ∧ U ⊆ G.domain ∧
      ∀ t ∈ Icc 0 T, ∀ x, (t,x) ∈ G.domain → (t,x) ∈ U ∧ G.eval t x = F t x := by
  obtain ⟨⟨V,hV,hU⟩,hc,hl⟩ := h
  let c := fun t : ℝ => min T (max 0 t)
  have cc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have cr (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  have ce (t : ℝ) (ht : t ∈ Icc 0 T) : c t = t :=
    by simp [c, max_eq_right ht.1, min_eq_right ht.2]
  let f := fun p : ℝ × E => (c p.1,p.2)
  have cf : Continuous f := (cc.comp continuous_fst).prodMk continuous_snd
  have ho : IsOpen (f ⁻¹' U) := by
    have eq : f ⁻¹' U = f ⁻¹' V := by
      ext p
      rw [hU]
      exact ⟨fun hp => hp.2, fun hp => ⟨⟨cr _, trivial⟩,hp⟩⟩
    rw [eq]
    exact hV.preimage cf
  let G : D13Unified.ODE E :=
    ⟨f ⁻¹' U, ho, fun p => F (c p.val.1) p.val.2,
      (hc.comp cf.continuousOn (mapsTo_preimage f U)).domRestrict⟩
  have ev (t : ℝ) (x : E) (hx : (t,x) ∈ G.domain) : G.eval t x = F (c t) x := by
    rw [D13Unified.ODE.eval, dite_eq_left hx]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro s ξ hs
    obtain ⟨a,b,L,ha,hb,hL,hsub,hLip⟩ := hl (c s) ξ hs
    obtain ⟨r,hr,hrc⟩ := Metric.continuousAt_iff.mp (cc.continuousAt (x := s)) a ha
    have sub : ball s r ×ˢ ball ξ b ⊆ G.domain :=
      fun p hp => hsub ⟨⟨hrc hp.1,cr _⟩,hp.2⟩
    refine ⟨r,b,L,hr,hb,hL,sub,?_⟩
    intro t ht x hx y hy
    rw [ev t x (sub ⟨ht,hx⟩), ev t y (sub ⟨ht,hy⟩)]
    exact hLip _ ⟨hrc ht, cr _⟩ x hx y hy
  · rintro ⟨t,x⟩ hp
    change (c t,x) ∈ U
    rw [ce t (show t ∈ Icc 0 T from (hU ▸ hp : (t,x) ∈ (Icc 0 T ×ˢ univ) ∩ V).1.1)]
    exact hp
  · intro t ht x hx
    rw [ev t x hx, ce t ht]
    change (c t,x) ∈ U at hx
    rw [ce t ht] at hx
    exact ⟨hx,rfl⟩

/-- Relative-domain continuation for the finite-time residual estimate. -/
theorem continuation : ODE.continuationExpected.{u} := by
  intro E _ _ _ T U F x₀ h h₀
  have hT : 0 ≤ T := by
    obtain ⟨V,_,he⟩ := h.1
    rw [he] at h₀
    exact h₀.1.1.2
  obtain ⟨G,hG,sub,ev⟩ := clampField h hT
  have hg := sub h₀
  obtain ⟨hx,hz,hi,_,hend,_⟩ := D13Unified.ODE.canonical_solution G hG 0 x₀ hg
  let I := maximalIntervalValue G 0 x₀
  let x := solutionCurveValue G 0 x₀
  refine ⟨I.carrier,x,I.isOpen,I.ordConnected,hz,?_,?_,?_⟩
  · intro s hs hsI
    have inc : Icc 0 s ⊆ I.carrier := I.ordConnected.out hz hsI
    have graph (t : ℝ) (ht : t ∈ Icc 0 s) :=
      ev t ⟨ht.1,ht.2.trans hs.2⟩ (x t) (hx.2.1 t (inc ht))
    refine ⟨⟨⟨le_rfl,hs.1⟩,hi,?_,?_⟩, fun t ht => (graph t ht).1⟩
    · have cx : ContinuousOn x (Icc 0 s) := hx.1.continuousOn.mono inc
      exact h.2.1.comp (continuousOn_id.prodMk cx) (fun t ht => (graph t ht).1)
    · intro t ht
      change HasDerivWithinAt x (F t (x t)) (Icc 0 s) t
      rw [← (graph t ht).2]
      exact (hx.2.2 t (inc ht)).hasDerivWithinAt
  · intro s hs y hy hyU
    have hc : compactSolutionOnValue G 0 s y := by
      refine ⟨hs.1,C1OnInterval.continuousOn hy.2.2,fun t ht => sub (hyU t ht),?_⟩
      intro t ht
      rw [(ev t ⟨ht.1,ht.2.trans hs.2⟩ (y t) (sub (hyU t ht))).2]
      exact hy.2.2.2 t ht
    have hr := Ch06.RegularPerturbation.compact_reference G hG hy.1 hc
    rw [hy.2.1] at hr
    exact hr
  · intro K hK hKU hstay
    have hI : I.carrier = {t : ℝ | lowerEndpointValue G 0 x₀ < (t : EReal) ∧
        (t : EReal) < upperEndpointValue G 0 x₀} := hend.2.2
    have hlo : lowerEndpointValue G 0 x₀ < ((0 : ℝ) : EReal) := hend.1
    have hup : ((0 : ℝ) : EReal) < upperEndpointValue G 0 x₀ := hend.2.1
    rw [hI]
    refine ⟨hlo.trans_le (EReal.coe_le_coe_iff.mpr hT),?_⟩
    by_contra! hle
    have nt := ne_top_of_lt (hle.trans_lt (EReal.coe_lt_top T))
    lift upperEndpointValue G 0 x₀ to ℝ using ⟨nt,ne_bot_of_gt hup⟩ with b hb
    have hbT : b ≤ T := EReal.coe_le_coe_iff.mp hle
    have hb0 : 0 < b := EReal.coe_lt_coe_iff.mp hup
    obtain ⟨τ,hτ,escape⟩ := Ch04.CompactEscape.right_escape G hG 0 x₀ hg b hb.symm
      K hK (hKU.trans sub)
    obtain ⟨t,ht,htb⟩ := exists_between (max_lt hτ hb0)
    have ht0 := (le_max_right τ 0).trans_lt ht
    have htI : t ∈ I.carrier := by
      rw [hI]
      exact ⟨hlo.trans (EReal.coe_lt_coe_iff.mpr ht0), EReal.coe_lt_coe_iff.mpr htb⟩
    apply escape t ⟨(le_max_left τ 0).trans_lt ht,htb⟩
    rw [(D13Unified.ODE.solutionValue_on_domain G hG t 0 x₀ ⟨hg,htI⟩).1]
    exact hstay t ⟨⟨ht0.le,htb.le.trans hbT⟩,htI⟩

end JointExpansions.AN15
