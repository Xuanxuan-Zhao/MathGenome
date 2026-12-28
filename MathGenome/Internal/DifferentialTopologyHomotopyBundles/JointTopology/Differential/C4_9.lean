import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFields
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.IrrationalLine
import Batteries.Tactic.OpenPrivate

namespace JointTopology.MorseStability
open SmoothManifolds AtlasData IrrationalLineData TangentBundleData EvolutionData
  MorseOpen MorseData TimeFlow Filter Topology Set
open scoped ContDiff
open private Reg Rep realize change_rep coord from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
open private pull from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
open private extendAt mix mixExt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCriticalTracks
open private smoothAt germ_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
noncomputable section
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : Manifold n .euclidean M} {B : TangentBundleStructure S}

private abbrev J := Icc (0 : ℝ) 1

/- Restarting at the terminal time supplies the smooth inverse. The same compact set controls all times. -/
private lemma integrate (X : SmoothTimeDependentField B univ)
    (K : Set M) (hk : IsCompact K)
    (hoff : ∀ t ∈ J, ∀ x ∉ K, X.val ⟨(t,x),mem_univ _⟩ = 0) :
    ∃ H : ℝ → M → M, IsAmbientIsotopy S (fun z => H z.1.val z.2) ∧
      (∀ t ∈ J, ∀ x ∉ K, H t x = x) ∧ ∀ x, Solves X J (fun t => H t x) := by
  obtain ⟨F,hf,_,_,hsm,hr,_⟩ := Evolution.evolution_exists S B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) X
  let z := fun s x => (⟨(s,x),mem_univ _⟩ : (univ : Set (ℝ × M)))
  let E := fun s t x => evolution F (t,s,x)
  have eq (s t : ℝ) (x : M) : E s t x = F.curve (z s x) t :=
    Evolution.evolution_apply F (z s x) t
  have sup (s) (hs : s ∈ J) (x : M) :=
    TimeFlow.support isOpen_univ X F hf (z s x) J ordConnected_Icc hs
  have dom (s) (hs : s ∈ J) (x : M) : J ⊆ (F.interval (z s x)).carrier :=
    (sup s hs x).2 isCompact_Icc K hk (subset_univ _)
      (fun t ht y hy => ⟨mem_univ _,hoff t ht y hy⟩)
  have inv (s t) (hs : s ∈ J) (ht : t ∈ J) (x : M) : E t s (E s t x) = x := by
    obtain ⟨_,_,_,h⟩ := hr (z s x) t (dom s hs x ht)
    rw [eq s,eq t]
    exact (h s (dom s hs x hs)).trans (hf (z s x)).2.1
  have path (s) (hs : s ∈ J) : IsSmoothPathFamily S S (fun p => E s p.1.val p.2) := by
    let i := fun p : unitInterval × M => (p.1.val,s,p.2)
    have hi : Continuous i :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    have sm (p : unitInterval × M) := hsm (i p) ⟨mem_univ _,dom s hs p.2 p.1.property⟩
    refine ⟨continuous_iff_continuousAt.mpr (fun p => (sm p).1.comp hi.continuousAt),?_⟩
    intro p c hc d hd hx hy
    exact pull (i := fun w : ℝ × ℝ × M => (w.1,w.2.1,(c w.2.2).val)) (g := fun w => (d (evolution F w)).val) (h := i) (y := p) ((sm p).2 c hc d hd hx hy) hi.continuousAt
      (fun q => (q.1.val,(c q.2).val)) (fun w => (w.1,s,w.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)) (fun _ => rfl)
  have sm (s t : unitInterval) : IsSmooth S S (E s.val t.val) :=
    (DCoordinates.time.2 S S _ (path s.val s.property)).1 t
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  refine ⟨E 0,⟨path 0 h0,fun t => ⟨sm 0 t,E t.val 0,sm t 0,
    inv 0 t.val h0 t.property,inv t.val 0 t.property h0⟩,
    fun x => (eq 0 0 x).trans (hf (z 0 x)).2.1⟩,?_,?_⟩
  · intro t ht x hx
    exact (eq 0 t x).trans (((sup 0 h0 x).1
      (fun r hr' => ⟨mem_univ _,hoff r hr' x hx⟩)).2 t ht)
  · intro x
    rw [show (fun t => E 0 t x) = F.curve (z 0 x) from funext (fun t => eq 0 t x)]
    exact (solves_family hf _).mono (dom 0 h0 x)

/- In the global line chart the velocity is A. The transition Jacobian gives the equation in every chart, so uniqueness applies to scalar solutions. -/
private lemma lineFlow (L : Manifold 1 .euclidean ℝ)
    (he : realChart ∈ L.smoothStructure.val)
    (A : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ A) (hk : HasCompactSupport A) :
    ∃ ψ : unitInterval × ℝ → ℝ, IsAmbientIsotopy L ψ ∧
      (∃ K : Set ℝ, IsCompact K ∧ ∀ t : unitInterval, ∀ y ∉ K, ψ (t,y) = y) ∧
      ∀ γ : ℝ → ℝ, (∀ t ∈ J, HasDerivWithinAt γ (A (t,γ t)) J t) →
        γ 1 = ψ (1,γ 0) := by
  obtain ⟨D⟩ := TangentBundle.exists_bundle L
  let e := fun x => D.fiberCoordinates.equiv realChart he x (mem_univ _)
  let v := fun q : ℝ × ℝ => (e q.2).symm (fun _ => A q)
  have hv : Reg D v := by
    intro q d hd hx
    apply change_rep (e := realChart) (he := he) (mem_univ _) _ d hd hx
    refine ⟨univ,isOpen_univ,mem_univ _,fun p _ => A (p.1,p.2 0),?_,?_⟩
    · apply contDiffOn_pi.mpr
      intro i
      exact (ha.comp (contDiff_fst.prodMk
        ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp contDiff_snd))).contDiffOn
    · exact Eventually.of_forall fun p _ => ((e p.2).apply_symm_apply _).symm
  obtain ⟨X,hX⟩ := realize hv
  let K := Prod.snd '' tsupport A
  have off (t) (_ : t ∈ J) (x) (hx : x ∉ K) : X.val ⟨(t,x),mem_univ _⟩ = 0 := by
    have hz : A (t,x) = 0 := by
      by_contra h
      exact hx ⟨(t,x),subset_tsupport A h,rfl⟩
    rw [hX]
    change (e x).symm (fun _ => A (t,x)) = 0
    rw [hz]
    exact map_zero _
  obtain ⟨H,hH,hK,hsol⟩ := integrate X K (hk.image continuous_snd) off
  refine ⟨_,hH,⟨K,hk.image continuous_snd,fun t => hK t.val t.property⟩,?_⟩
  intro γ hγ
  have hc : ContinuousOn γ J := fun t ht => (hγ t ht).continuousWithinAt
  have sol : Solves X J γ := by
    refine ⟨hc,fun t ht => ⟨mem_univ _,?_⟩⟩
    intro d hd hx
    obtain ⟨U,ho,hu,F,hF,hf⟩ := chartContDiffAt_of_compatible
      (L.smoothStructure.property.1.2 realChart he d hd) (mem_univ _) hx
    rw [TangentBundle.transition_jacobian L D.fiberCoordinates realChart d he hd
      (γ t) (mem_univ _) hx U F ho hu hF hf,hX]
    have hdγ : HasDerivWithinAt (fun r => (realChart (γ r)).val)
        (e (γ t) (v (t,γ t))) J t := by
      unfold v
      rw [LinearEquiv.apply_symm_apply]
      exact hasDerivWithinAt_pi.mpr (fun _ => hγ t ht)
    exact (((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hdγ).congr_of_eventuallyEq_of_mem
        (hf.symm.comp_tendsto (hc t ht)) ht
  exact TimeFlow.uniqueness isOpen_univ X J ordConnected_Icc γ _ sol (hsol (γ 0))
    0 (left_mem_Icc.mpr zero_le_one) (hH.2.2 (γ 0)).symm (right_mem_Icc.mpr zero_le_one)

open private chartMap chart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFields

/- Extend a weighted vector by zero. In its chart we test the same coefficient function at every point, obtaining smoothness on an open set. -/
private lemma weighted (B : TangentBundleStructure S) (hb : IsBoundaryless S)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (w : ℝ × M → ℝ) (V : ℝ × Euclidean n → Euclidean n)
    (hw : ∀ z : ℝ × M, z.2 ∈ c.source → ∃ W : ℝ × Euclidean n → ℝ, ContDiffAt ℝ ∞ W (coord c z) ∧
      (fun y => W (coord c y)) =ᶠ[𝓝 z] w)
    (hs : ∀ z ∈ tsupport w, z.2 ∈ c.source ∧ ContDiffAt ℝ ∞ V (coord c z)) :
    ∃ v : (q : ℝ × M) → TangentSpace S q.2, Reg B v ∧
      (∀ q, w q = 0 → v q = 0) ∧ ∀ q (h : q.2 ∈ c.source),
        B.fiberCoordinates.equiv c hc q.2 h (v q) = w q • V (coord c q) := by
  classical
  let v := fun q : ℝ × M => if h : q.2 ∈ c.source then
    (B.fiberCoordinates.equiv c hc q.2 h).symm (w q • V (coord c q)) else 0
  have val (q : ℝ × M) (h : q.2 ∈ c.source) :
      B.fiberCoordinates.equiv c hc q.2 h (v q) = w q • V (coord c q) := by
    simp [v,h]
  have zero (q) (h : w q = 0) : v q = 0 := by simp [v,h]
  refine ⟨v,?_,zero,val⟩
  intro q d hd hy
  by_cases hq : q ∈ tsupport w
  · have hx := (hs q hq).1
    apply change_rep (e := c) (he := hc) hx _ d hd hy
    let b := fun y : ℝ × Euclidean n => (y.1,c.symm (MaximalFlow.euclideanModelPoint y.2))
    let G := fun y => w (b y) • V y
    have eq (p : ℝ × M) (hp : p.2 ∈ c.source) : b (coord c p) = p :=
      Prod.ext rfl (c.left_inv hp)
    have sm (p : ℝ × M) (hp : p.2 ∈ c.source) : ContDiffAt ℝ ∞ G (coord c p) := by
      have hm : map (coord c) (𝓝 p) = 𝓝 (coord c p) := chartMap hb hc hp
      by_cases h : p ∈ tsupport w
      · obtain ⟨W,hW,he⟩ := hw p hp
        apply (hW.smul (hs p h).2).congr_of_eventuallyEq
        rw [← hm]
        apply eventually_map.mpr
        filter_upwards [he,continuousAt_snd.preimage_mem_nhds
          (c.open_source.mem_nhds hp)] with r hr hr'
        change w (b (coord c r)) • V (coord c r) = W (coord c r) • V (coord c r)
        rw [eq r hr',hr]
      · apply (contDiffAt_const (c := (0 : Euclidean n))).congr_of_eventuallyEq
        rw [← hm]
        apply eventually_map.mpr
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds h,
          continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hp)] with r hr hr'
        have hz : w r = 0 := Classical.byContradiction fun hn => hr (subset_tsupport w hn)
        simp [G,eq r hr',hz]
    have hn : ∀ᶠ y in 𝓝 (coord c q), ContDiffAt ℝ ∞ G y := by
      rw [← show map (coord c) (𝓝 q) = 𝓝 (coord c q) from chartMap hb hc hx]
      apply eventually_map.mpr
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (c.open_source.mem_nhds hx)] with p hp
      exact sm p hp
    obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hn
    refine ⟨U,ho,hm,G,fun y hy' => ?_,?_⟩
    · exact (show ContDiffAt ℝ ∞ G y from hu hy').contDiffWithinAt
    · exact Eventually.of_forall fun p hp => by rw [val p hp]; simp only [G,eq p hp]
  · refine ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,?_⟩
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hq] with p hp
    intro h
    rw [zero p (Classical.byContradiction fun hn => hp (subset_tsupport w hn)),map_zero]

private lemma negSum {k : ℕ} (v : Fin k → (q : ℝ × M) → TangentSpace S q.2)
    (hv : ∀ i, Reg B (v i)) (s : Finset (Fin k)) :
    Reg B (fun q => (-1 : ℝ) • ∑ i ∈ s, v i q) := by
  induction s using Finset.induction_on with
  | empty =>
    intro q d hd hx
    refine ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,?_⟩
    exact Eventually.of_forall fun p hp => by simp only [Finset.sum_empty,smul_zero,map_zero]
  | @insert i s hi ih =>
    intro q d hd hx
    obtain ⟨U,ho,hu,F,hF,hf⟩ := ih q d hd hx
    obtain ⟨V,hp,hw,G,hG,hg⟩ := hv i q d hd hx
    refine ⟨U ∩ V,ho.inter hp,⟨hu,hw⟩,fun y => F y - G y,
      (hF.mono inter_subset_left).sub (hG.mono inter_subset_right),?_⟩
    filter_upwards [hf,hg] with p h h'
    intro hy
    rw [h hy,h' hy,Finset.sum_insert hi,smul_add,map_add,map_smul,map_smul,neg_one_smul,neg_one_smul,sub_eq_add_neg,add_comm]

/- The scalar differential on a tangent vector is independent of the chart and the chosen extension. -/
private lemma invariant (B : TangentBundleStructure S) {x : M} {h : M → ℝ}
    {c d : ModelChart n .euclidean M} {F G : Euclidean n → ℝ}
    (hf : IsChartExtension S h x c F) (hg : IsChartExtension S h x d G)
    (v : TangentSpace S x) :
    fderiv ℝ F (c x).val (B.fiberCoordinates.equiv c hf.1 x hf.2.1 v) =
    fderiv ℝ G (d x).val (B.fiberCoordinates.equiv d hg.1 x hg.2.1 v) := by
  obtain ⟨U,ho,hu,T,hT,ht⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c hf.1 d hg.1) hf.2.1 hg.2.1
  have eq : T (c x).val = (d x).val := ht.eq_of_nhds
  have dg : DifferentiableAt ℝ G (T (c x).val) := by
    rw [eq]
    exact (smoothAt hg).differentiableAt (by simp)
  have dt := (hT.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have df := germ_unique hf.2.1 ((smoothAt hf).differentiableAt (by simp)).hasFDerivAt
    (dg.hasFDerivAt.comp _ dt.hasFDerivAt)
    (hf.2.2.choose_spec.2.2.2.trans ((ht.fun_comp G).trans hg.2.2.choose_spec.2.2.2).symm)
  rw [df,eq,TangentBundle.transition_jacobian S B.fiberCoordinates c d hf.1 hg.1
    x hf.2.1 hg.2.1 U T ho hu hT ht]
  rfl

/- Differentiate the affine interpolation along a solution, with one-sided derivatives at the endpoints. -/
private lemma along (X : SmoothTimeDependentField B univ)
    (f g : Functions S) (A : ℝ × ℝ → ℝ)
    (eq : ∀ s ∈ J, ∀ x : M, ∀ d G,
      ∀ hg : IsChartExtension S (mix f.val g.val s) x d G,
      fderiv ℝ G (d x).val (B.fiberCoordinates.equiv d hg.1 x hg.2.1
        (X.val ⟨(s,x),mem_univ _⟩)) =
        -(g.val x - f.val x - A (s,mix f.val g.val s x)))
    (p : ℝ → M) (hp : Solves X J p) (s : ℝ) (hs : s ∈ J) :
    HasDerivWithinAt (fun t => mix f.val g.val t (p t))
      (A (s,mix f.val g.val s (p s))) J s := by
  obtain ⟨d,hd,hx⟩ := S.smoothStructure.property.1.1 (p s)
  obtain ⟨F,hf⟩ := extendAt f hd hx
  obtain ⟨G,hg⟩ := extendAt g hd hx
  obtain ⟨_,h⟩ := hp.2 s hs
  let v := B.fiberCoordinates.equiv d hd (p s) hx (X.val ⟨(s,p s),mem_univ _⟩)
  have deriv (u : M → ℝ) (U : Euclidean n → ℝ) (hu : IsChartExtension S u (p s) d U) :
      HasDerivWithinAt (u ∘ p) (fderiv ℝ U (d (p s)).val v) J s :=
    (((smoothAt hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt s
      (h d hd hx)).congr_of_eventuallyEq_of_mem
        (hu.2.2.choose_spec.2.2.2.symm.comp_tendsto (hp.1 s hs)) hs
  have df := deriv _ F hf
  have dg := deriv _ G hg
  obtain ⟨hm,dh⟩ := mixExt hf hg s
  have e := eq s hs (p s) d _ hm
  change fderiv ℝ _ (d (p s)).val v = _ at e
  change fderiv ℝ _ (d (p s)).val = _ at dh
  rw [dh] at e
  have hh := df.add ((hasDerivWithinAt_id s J).mul (dg.sub df))
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, one_mul] at hh
  change fderiv ℝ F (d (p s)).val v + s * (fderiv ℝ G (d (p s)).val v - fderiv ℝ F (d (p s)).val v) = _ at e
  have aux (a b r z : ℝ) (he : a + b = -(r - z)) : a + (r + b) = z := by linarith
  rw [aux _ _ _ _ e] at hh
  exact hh

/-- TOP02-4.9, stability under small smooth perturbations in the compact-coordinate C² topology. -/
theorem stability : stabilityType.{u} := by
  classical
  intro n M _ _ S f hf hi
  have hb : IsBoundaryless S := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨c,_,_,h⟩
    exact h
  let := cTwo S
  filter_upwards [MorseFields.fields S hb f hf hi] with g hg
  obtain ⟨A,ha,hk,k,c,w,V,hw,he⟩ := hg
  obtain ⟨L,hL⟩ := IrrationalLine.standardManifolds.1
  have hc : realChart ∈ L.smoothStructure.val := by
    rw [hL]
    exact subset_maximalExtension IrrationalLine.realAtlas_smooth rfl
  obtain ⟨ψ,hψ,hK,hu⟩ := lineFlow L hc A ha hk
  obtain ⟨B⟩ := TangentBundle.exists_bundle S
  choose v hv hz hv' using fun i => weighted B hb (c i) (hw i).1 (w i) (V i)
    (fun z hx => (hw i).2.2.1 z (c i) (hw i).1 hx) (hw i).2.2.2
  obtain ⟨X,hX⟩ := realize (negSum v hv Finset.univ)
  obtain ⟨H,hH,_,hp⟩ := integrate X univ isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
  refine ⟨L,hL,_,ψ,hH,hψ,hK,?_⟩
  intro x
  let γ := fun t => mix f.val g.val t (H t x)
  have sol : ∀ t ∈ J, HasDerivWithinAt γ (A (t,γ t)) J t := by
    apply along X f g A _ _ (hp x)
    intro s hs y d G hG
    have ext (i : Fin k) : ∃ F, w i (s,y) ≠ 0 →
        IsChartExtension S (mix f.val g.val s) y (c i) F := by
      by_cases h : w i (s,y) = 0
      · exact ⟨0,fun hn => (hn h).elim⟩
      have hy := ((hw i).2.2.2 (s,y) (subset_tsupport _ h)).1
      obtain ⟨U,hU⟩ := extendAt f (hw i).1 hy
      obtain ⟨W,hW⟩ := extendAt g (hw i).1 hy
      exact ⟨_,fun _ => (mixExt hU hW s).1⟩
    choose F hF using ext
    rw [hX]
    dsimp only
    rw [map_smul,map_sum,map_smul,map_sum,smul_eq_mul,neg_one_mul]
    apply congrArg Neg.neg
    refine Eq.trans ?_ (he s hs y F hF)
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i (s,y) = 0
    · rw [hz i _ h,map_zero,map_zero,h,zero_mul]
    rw [invariant B hG (hF i h),hv' i (s,y) (hF i h).2.1,map_smul,smul_eq_mul]
    rfl
  have h := hu γ sol
  have h0 : H 0 x = x := hH.2.2 x
  simpa [γ,mix,h0] using h

end
end JointTopology.MorseStability

