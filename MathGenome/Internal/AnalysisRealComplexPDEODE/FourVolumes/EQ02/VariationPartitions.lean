import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VariationPartitions
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.HigherVariations

noncomputable section
open Set Filter D13Unified D13Unified.Ch06
open StateDerivative C1Dependence HigherVariations
open scoped Topology ContDiff
namespace FourVolumes.EQ02.VariationPartitions
open VariationSpec
universe u v
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma shift (f : X → Z) (d : Z) {i : ℕ} (hi : 0 < i) (x : X) :
    iteratedFDeriv ℝ i (fun y => d + f y) x = iteratedFDeriv ℝ i f x := by
  cases i with
  | zero => omega
  | succ i =>
    ext v
    simp only [iteratedFDeriv_succ_apply_right, fderiv_const_add]

private lemma restrictJet (L : X →L[ℝ] Z) (R : Z →L[ℝ] X) (hR : ∀ y, R (L y) = y)
    (a d : Z) (f : Z → Z) (g : X → X) (x : X) {j : ℕ}
    (hf : ContDiffAt ℝ j f (a + L x))
    (he : ∀ᶠ y in 𝓝 x, f (a + L y) = d + L (g y))
    {i : ℕ} (hi : 0 < i) (hij : i ≤ j) (v : Fin i → X) :
    iteratedFDeriv ℝ i f (a + L x) (L ∘ v) = L (iteratedFDeriv ℝ i g x v) := by
  let w := fun z => f (a + z)
  have hw : ContDiffAt ℝ j w (L x) :=
    hf.comp _ (contDiffAt_const.add contDiffAt_id)
  have hg : ContDiffAt ℝ j g x := by
    have hc : ContDiffAt ℝ j (fun y => R (w (L y) - d)) x :=
      R.contDiff.contDiffAt.comp x ((hw.comp x L.contDiff.contDiffAt).sub contDiffAt_const)
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp only [w, hy, add_sub_cancel_left, hR]
  obtain ⟨U,hU,hu⟩ := hw.contDiffOn le_rfl (by simp)
  obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
  have hh := L.iteratedFDerivWithin_comp_right (hu.mono hVU) hV.uniqueDiffOn
    (hV.preimage L.continuous).uniqueDiffOn hx (i := i) (by exact_mod_cast hij)
  rw [iteratedFDerivWithin_of_isOpen i (hV.preimage L.continuous) (show x ∈ L ⁻¹' V from hx),
      iteratedFDerivWithin_of_isOpen i hV hx] at hh
  have heq : w ∘ L =ᶠ[𝓝 x] fun y => d + (L ∘ g) y := he
  rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds, shift _ _ hi,
      L.iteratedFDeriv_comp_left hg (by exact_mod_cast hij : (i : ℕ∞ω) ≤ j)] at hh
  unfold w at hh
  rw [iteratedFDeriv_comp_add_left] at hh
  exact congrArg (fun A : X [×i]→L[ℝ] Z => A v) hh.symm

private lemma sliceLaw [FiniteDimensional ℝ Z] (G : AutonomousODE Z)
    (L : X →L[ℝ] Z) (R : Z →L[ℝ] X) (hR : ∀ y, R (L y) = y)
    (a : ℝ → Z) (d : Z) (g b : ℝ → X → X) (s t : ℝ) (x : X)
    (j : ℕ) (hj : 0 < j) (hG : ContDiffOn ℝ j G.eval G.domain)
    (ht : (t-s,a s + L x) ∈ flowDomain G)
    (hflow : ∀ r y, (r-s,a s + L y) ∈ flowDomain G →
      flow G (r-s) (a s + L y) = a r + L (g r y))
    (hb : ∀ y, a t + L y ∈ G.domain → G.eval (a t + L y) = d + L (b t y)) :
    Law G (a s + L x) L g b s t x j hj := by
  have h1 : ContDiffOn ℝ 1 G.eval G.domain := hG.of_le (by exact_mod_cast hj)
  have ho := isOpen_flowDomain G h1
  have jets (r : ℝ) (hr : (r-s,a s + L x) ∈ flowDomain G)
      {i : ℕ} (hi : 0 < i) (hij : i ≤ j) (v : Fin i → X) :
      H G i (r-s) (a s + L x) (L ∘ v) = L (iteratedFDeriv ℝ i (g r) x v) := by
    refine restrictJet L R hR (a s) (a r) (flow G (r-s)) (g r) x
      (contDiffAt_flow_state j hj G hG hr) ?_ hi hij v
    have hc : Continuous (fun y => (r-s,a s + L y)) :=
      continuous_const.prodMk (continuous_const.add L.continuous)
    filter_upwards [(ho.preimage hc).mem_nhds (show x ∈ _ from hr)] with y hy
    exact hflow r y hy
  constructor
  · intro h2
    have hs : (s-s,a s + L x) ∈ flowDomain G := by
      rw [sub_self]
      exact ⟨ht.1,(flow_ivp G h1 ht.1).2.1⟩
    ext v
    have he := jets s hs hj le_rfl v
    rw [sub_self,(initial_values j hj G hG _ ht.1).2 j h2 le_rfl] at he
    simpa only [hR, zero_apply, map_zero] using congrArg R he.symm
  intro v
  have ht' : a t + L (g t x) ∈ G.domain := by
    rw [← hflow t x ht]
    exact (flow_ivp G h1 ht.1).1.2.1 _ ht.2
  have terms (c : OrderedFinpartition j) :
      partitionTerm G c (t-s) (a s + L x) (L ∘ v) = L (term g b t x v c) := by
    have he : (fun i => H G (c.partSize i) (t-s) (a s + L x) ((L ∘ v) ∘ c.emb i)) =
        L ∘ (fun i => iteratedFDeriv ℝ (c.partSize i) (g t) x (v ∘ c.emb i)) :=
      funext fun i => jets t ht (c.partSize_pos i) (c.partSize_le i) (v ∘ c.emb i)
    unfold partitionTerm
    rw [he,hflow t x ht]
    refine restrictJet L R hR (a t) d G.eval (b t) (g t x)
      (hG.contDiffAt (G.isOpen_domain.mem_nhds ht')) ?_ (c.length_pos hj) c.length_le _
    have hc : Continuous (fun y => a t + L y) := continuous_const.add L.continuous
    filter_upwards [(G.isOpen_domain.preimage hc).mem_nhds (show g t x ∈ _ from ht')] with y hy
    exact hb y hy
  refine ⟨jets t ht hj le_rfl v, terms, ?_, ?_⟩
  · change iteratedFDeriv ℝ 1 (b t) (g t x)
      (fun _ => iteratedFDeriv ℝ j (g t) x (v ∘ id)) = _
    rw [iteratedFDeriv_one_apply]
    rfl
  · have hd : HasDerivAt (fun u => H G j u (a s + L x) (L ∘ v))
        (partitionSum G j (t-s) (a s + L x) (L ∘ v)) (t-s) :=
      time_equations j hj G hG j hj le_rfl _ ht (L ∘ v)
    have hd' := hd.scomp t ((hasDerivAt_id' t).sub_const s)
    rw [one_smul] at hd'
    have hp := R.hasFDerivAt.comp_hasDerivAt t hd'
    have hsum : R (partitionSum G j (t-s) (a s + L x) (L ∘ v)) =
        ∑ c, term g b t x v c := by
      unfold partitionSum
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [terms, hR]
    rw [hsum] at hp
    apply hp.congr_of_eventuallyEq
    have hc : Continuous (fun r => (r-s,a s + L x)) :=
      (continuous_id.sub continuous_const).prodMk continuous_const
    filter_upwards [(ho.preimage hc).mem_nhds (show t ∈ _ from ht)] with r hr
    exact (congrArg R (jets r hr hj le_rfl v) |>.trans (hR _)).symm

theorem equations : VariationSpec.equations.{u,v} := by
  intro E _ _ _ P _ _ _ F k hf j hj hjk s t ξ p ht
  have hF : ContDiffOn ℝ j (field F) F.domain := hf.of_le hjk
  have h1 : ContDiffOn ℝ 1 (field F) F.domain := hF.of_le (by exact_mod_cast hj)
  have hG : ContDiffOn ℝ j F.autonomize.eval F.autonomize.domain :=
    (((contDiffOn_const (c := (1 : ℝ))).prodMk hF).prodMk
      (contDiffOn_const (c := (0 : P)))).congr
        (fun q hq => ParameterODE.autonomize_eval F q hq)
  have hdom : (t-s,((s,ξ),p)) ∈ flowDomain F.autonomize :=
    (autonomization_domain F h1 (t,((s,ξ),p))).mp ht
  have value (r : ℝ) (y : E) (q : P)
      (hr : (r-s,((s,y),q)) ∈ flowDomain F.autonomize) :
      flow F.autonomize (r-s) ((s,y),q) = ((r,solutionValue F r s y q),q) :=
    autonomized_flow_value F h1 ((autonomization_domain F h1 (r,((s,y),q))).mpr hr)
  constructor
  · let L : E →L[ℝ] ((ℝ × E) × P) :=
      (ContinuousLinearMap.inl ℝ (ℝ × E) P).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let R : ((ℝ × E) × P) →L[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) P)
    let a : ℝ → ((ℝ × E) × P) := fun r => ((r,0),p)
    have ha (r : ℝ) (y : E) : a r + L y = ((r,y),p) := by
      change ((r+0,0+y),p+0) = _
      simp
    rw [← ha s ξ]
    refine sliceLaw F.autonomize L R (fun _ => rfl) a ((1,0),0)
      (fun r y => solutionValue F r s y p) (fun r y => F.eval r y p)
      s t ξ j hj hG (by rwa [ha]) ?_ ?_
    · intro r y
      rw [ha,ha]
      exact value r y p
    · intro y
      rw [ha]
      intro hy
      rw [ParameterODE.autonomize_eval F _ hy]
      change ((1,F.eval t y p),0) = ((1+0,0+F.eval t y p),0+(0 : P))
      simp
  · let L : E × P →L[ℝ] ((ℝ × E) × P) :=
      ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ E P)).prod
        (ContinuousLinearMap.snd ℝ E P)
    let R : ((ℝ × E) × P) →L[ℝ] E × P :=
      ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) P)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × E) P)
    let a : ℝ → ((ℝ × E) × P) := fun r => ((r,0),0)
    have ha (r : ℝ) (y : E × P) : a r + L y = ((r,y.1),y.2) := by
      change ((r+0,0+y.1),0+y.2) = _
      simp
    have he : ((s,ξ),p) = a s + L (ξ,p) := (ha s (ξ,p)).symm
    rw [he]
    refine sliceLaw F.autonomize L R (fun _ => rfl) a ((1,0),0)
      (fun r y => (solutionValue F r s y.1 y.2,y.2)) (fun r y => (F.eval r y.1 y.2,0))
      s t (ξ,p) j hj hG (by rwa [← he]) ?_ ?_
    · intro r y
      rw [ha,ha]
      exact value r y.1 y.2
    · intro y
      rw [ha]
      intro hy
      rw [ParameterODE.autonomize_eval F _ hy]
      change ((1,F.eval t y.1 y.2),0) = ((1+0,0+F.eval t y.1 y.2),0+(0 : P))
      simp

end FourVolumes.EQ02.VariationPartitions
