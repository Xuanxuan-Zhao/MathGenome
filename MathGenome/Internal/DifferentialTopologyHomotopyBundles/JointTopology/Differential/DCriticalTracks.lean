import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCriticalTracks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

namespace JointTopology.CriticalTracks
open SmoothManifolds MorseData MorseOpen Filter Topology Set Metric
open scoped ContDiff NNReal
open private nearby smoothAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
open private localTest jet uniformize regular nonsingular_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {x : M} {c : ModelChart n a M}

private lemma root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : E} {r : ℝ} (hr : 0 < r) (F : E → E)
    (hb : ‖F b‖ < r/2)
    (hd : ∀ z ∈ closedBall b r, DifferentiableAt ℝ F z ∧
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ F z‖ < 1/2) :
    ∃! z, z ∈ ball b r ∧ F z = 0 := by
  let G := fun z => z - F z
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hK : (K : ℝ) = 1/2 := rfl
  have hl : LipschitzOnWith K G (closedBall b r) :=
    (convex_closedBall b r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun z => ContinuousLinearMap.id ℝ E - fderiv ℝ F z)
      (fun z hz => ((hasFDerivAt_id z).sub (hd z hz).1.hasFDerivAt).hasFDerivWithinAt)
      (fun z hz => (hd z hz).2.le)
  have h0 := mem_closedBall_self (x := b) hr.le
  have hm : MapsTo G (closedBall b r) (ball b r) := by
    intro z hz
    have h := hl.dist_le_mul z hz b h0
    rw [hK] at h
    have he : dist (G b) b = ‖F b‖ := by simp [G]
    apply lt_of_le_of_lt (dist_triangle (G z) (G b) b)
    linarith [mem_closedBall.mp hz]
  have hm' := hm.mono_right ball_subset_closedBall
  have hc : ContractingWith K (hm'.restrict G _ _) :=
    ⟨show (1/2 : ℝ) < 1 by norm_num, fun x y => hl x.property y.property⟩
  obtain ⟨z,hz,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm' hc h0 (edist_ne_top _ _)
  change z - F z = z at he
  have hz0 : F z = 0 := sub_eq_self.mp he
  refine ⟨z, ⟨he ▸ (show z - F z ∈ ball b r from hm hz), hz0⟩, ?_⟩
  rintro w ⟨hw,hw0⟩
  have h := hl.dist_le_mul w (ball_subset_closedBall hw) z hz
  simp only [G,hz0,hw0,sub_zero,hK] at h
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := w) (y := z)])

private lemma smoothRoot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (p : ℝ → E) {s : ℝ} {U : Set E}
    (hp : U ∈ 𝓝 (p s)) (hz : F s (p s) = 0)
    (hu : ∀ᶠ t in 𝓝 s, ∀ z ∈ U, F t z = 0 → z = p t)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry F) (s,p s))
    (hi : Function.Injective (fderiv ℝ (F s) (p s))) :
    ContDiffAt ℝ ∞ p s := by
  let A := fderiv ℝ (Function.uncurry F) (s,p s)
  let B := (ContinuousLinearMap.fst ℝ ℝ E).prod A
  have hd : HasFDerivAt (Function.uncurry F) A (s,p s) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hb : Function.Injective B := by
    rintro ⟨t,x⟩ ⟨u,y⟩ h
    have ht : t = u := congrArg Prod.fst h
    subst u
    have ha : A (t,x) = A (t,y) := congrArg Prod.snd h
    have he : A ((t,x) - (t,y)) = 0 := by rw [map_sub,ha,sub_self]
    simp only [Prod.mk_sub_mk, sub_self] at he
    suffices x - y = 0 by rw [sub_eq_zero.mp this]
    apply hi
    rw [map_zero]
    have hh : HasFDerivAt (F s) (A.comp (ContinuousLinearMap.inr ℝ ℝ E)) (p s) :=
      hd.comp _ (hasFDerivAt_prodMk_right s (p s))
    rw [hh.fderiv]
    exact he
  let e := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hb rfl).toContinuousLinearEquiv
  let G := fun z : ℝ × E => (z.1,F z.1 z.2)
  have hg : ContDiffAt ℝ ∞ G (s,p s) := contDiffAt_fst.prodMk hs
  have dg : HasFDerivAt G (e : ℝ × E →L[ℝ] ℝ × E) (s,p s) := hasFDerivAt_fst.prodMk hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let J := hg.localInverse dg hn
  have hj : ContDiffAt ℝ ∞ J (s,0) := by
    simpa only [G,hz] using hg.to_localInverse dg hn
  have hj0 : J (s,0) = (s,p s) := by
    simpa only [G,hz] using hg.localInverse_apply_image dg hn
  have hjr : ∀ᶠ y in 𝓝 (s,(0 : E)), G (J y) = y := by
    rw [← show G (s,p s) = (s,0) by simp [G,hz]]
    exact (hg.hasStrictFDerivAt' dg hn).eventually_right_inverse
  have hq : ContDiffAt ℝ ∞ (fun t : ℝ => (t,(0 : E))) s := contDiffAt_id.prodMk contDiffAt_const
  have ht := (hj.comp s hq).snd
  apply ht.congr_of_eventuallyEq
  have hv : U ∈ 𝓝 (J (s,0)).2 := by rwa [hj0]
  filter_upwards [hu,hq.continuousAt.eventually hjr, ht.continuousAt.preimage_mem_nhds hv]
    with t hut ht' hv'
  symm
  apply hut _ hv'
  have he : (J (t,0)).1 = t := congrArg Prod.fst ht'
  have hzero : F (J (t,0)).1 (J (t,0)).2 = 0 := congrArg Prod.snd ht'
  rw [he] at hzero
  exact hzero

private lemma equivH {H : Euclidean n →L[ℝ] Cov n} (h : IsNonsingular H) :
    ∃ e : Euclidean n ≃L[ℝ] Cov n, e.toContinuousLinearMap = H := by
  have he : Module.finrank ℝ (Euclidean n) = Module.finrank ℝ (Cov n) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Euclidean n) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap
    ((nonsingular_iff H).mp h) he).toContinuousLinearEquiv,rfl⟩

private def coord (c : ModelChart n a M) (y : M) := (c y).val

private lemma coordMap (hb : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) : map (coord c) (𝓝 x) = 𝓝 (coord c x) := by
  have hi : (c x).val ∈ interior (ModelData.modelSet n a) := by
    by_contra hn
    have h : x ∈ boundary S := (intrinsicBoundary_iff_chart S c hc x hx).mpr
      ((mem_modelFace_iff_not_mem_interior _).mpr hn)
    rw [hb] at h
    exact h
  change map (Subtype.val ∘ c) _ = _
  rw [← map_map,c.map_nhds_eq hx,map_nhds_subtype_val,
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]
  rfl

section
variable [Nonempty M]
private def back (c : ModelChart n a M) := Function.invFunOn (coord c) c.source

private lemma back_eq (hx : x ∈ c.source) : back c (coord c x) = x :=
  (show InjOn (coord c) c.source from fun _ h _ k e =>
    c.injOn h k (Subtype.ext e)).leftInvOn_invFunOn hx

private lemma canonical (hb : IsBoundaryless S) {f : M → ℝ} {g : Euclidean n → ℝ}
    (he : IsChartExtension S f x c g) :
    (f ∘ back c) =ᶠ[𝓝 (coord c x)] g := by
  rw [← coordMap hb he.1 he.2.1]
  apply eventually_map.mpr
  filter_upwards [he.2.2.choose_spec.2.2.2,c.open_source.mem_nhds he.2.1] with y hy h
  simpa only [Function.comp_apply, back_eq h] using
    (show f (back c (coord c y)) = g (coord c y) by rw [back_eq h]; exact hy.symm)

private lemma back_tendsto (hb : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) : Tendsto (back c) (𝓝 (coord c x)) (𝓝 x) := by
  rw [← coordMap hb hc hx,tendsto_map'_iff]
  exact tendsto_id.congr' (by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact (back_eq hy).symm)
end

private def mix (f g : M → ℝ) (s : ℝ) (x : M) := f x + s * (g x - f x)

private lemma mixExt {f g : M → ℝ} {F G : Euclidean n → ℝ}
    (hf : IsChartExtension S f x c F) (hg : IsChartExtension S g x c G) (s : ℝ) :
    IsChartExtension S (mix f g s) x c (mix F G s) ∧
    fderiv ℝ (mix F G s) (coord c x) = fderiv ℝ F (coord c x) +
      s • (fderiv ℝ G (coord c x) - fderiv ℝ F (coord c x)) := by
  have df := ((smoothAt hf).differentiableAt (by simp)).hasFDerivAt
  have dg := ((smoothAt hg).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hc,hx,U,ho,hu,hF,eF⟩ := hf
  obtain ⟨_,_,V,hv,hm,hG,eG⟩ := hg
  have h := hF.mono (inter_subset_left (s := U) (t := V))
  refine ⟨⟨hc,hx,U ∩ V,ho.inter hv,⟨hu,hm⟩,
    h.add (contDiffOn_const.mul (((hG.mono inter_subset_right).sub h))),?_⟩,
    (df.add ((dg.sub df).const_smul s)).fderiv⟩
  filter_upwards [eF,eG] with y hy hy'
  simp only [mix,hy,hy']


private abbrev J (n : ℕ) := ℝ × Cov n × (Euclidean n →L[ℝ] Cov n)
private abbrev times := Icc (-1 : ℝ) 2

private lemma tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : E) {V : Set (E)} (ho : IsOpen V) (hj : j ∈ V) :
    ∃ W ∈ 𝓝 j, ∀ u ∈ W, ∀ v ∈ W, ∀ s ∈ times, u + s • (v-u) ∈ V := by
  let A := fun p : ℝ × E × E => p.2.1 + p.1 • (p.2.2 - p.2.1)
  have ha : Continuous A := continuous_snd.fst.add (continuous_fst.smul (continuous_snd.snd.sub continuous_snd.fst))
  have h : times ×ˢ ({(j,j)} : Set (E × E)) ⊆ A ⁻¹' V := by
    rintro ⟨s,u,v⟩ ⟨_,he⟩
    change (u,v) = (j,j) at he
    cases he
    change j + s • (j - j) ∈ V
    rw [sub_self,smul_zero,add_zero]
    exact hj
  obtain ⟨_,B,_,hb,hs,hy,hsub⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (ho.preimage ha) h
  have hm := hb.mem_nhds (hy (mem_singleton (j,j)))
  rw [nhds_prod_eq] at hm
  obtain ⟨C,hc,D,hd,hcd⟩ := mem_prod_iff.mp hm
  refine ⟨C ∩ D,inter_mem hc hd,?_⟩
  intro u hu v hv s ht
  exact hsub (a := (s,u,v)) ⟨hs ht,hcd ⟨hu.1,hv.2⟩⟩

variable [CompactSpace M]
private lemma test (f : Functions S) {F : Euclidean n → ℝ}
    (hf : IsChartExtension S f.val x c F) {V : Set (J n)} (ho : IsOpen V)
    (hj : (jet c f.val F x).2 ∈ V) :
    letI := cTwo S
    ∃ K ∈ 𝓝 x, ∀ᶠ g in 𝓝 f, ∀ y ∈ K, ∀ s ∈ times, ∃ H,
      IsChartExtension S (mix f.val g.val s) y c H ∧
      (jet c (mix f.val g.val s) H y).2 ∈ V := by
  let := cTwo S
  obtain ⟨W,hw,h⟩ := tube _ ho hj
  obtain ⟨K,hk,hh⟩ := localTest f hf (continuous_snd.continuousAt.preimage_mem_nhds hw)
  refine ⟨K,hk,?_⟩
  filter_upwards [hh] with g hg y hy s hs
  obtain ⟨u,hu,eu⟩ := hh.self_of_nhds y hy
  obtain ⟨v,hv,ev⟩ := hg y hy
  obtain ⟨hm,hd⟩ := mixExt hu hv s
  have he : fderiv ℝ (mix u v s) =ᶠ[𝓝 (coord c y)]
      fun z => fderiv ℝ u z + s • (fderiv ℝ v z - fderiv ℝ u z) := by
    obtain ⟨_,_,U,hoU,hyU,hU,_⟩ := hu
    obtain ⟨_,_,B,hoB,hyB,hB,_⟩ := hv
    filter_upwards [hoU.mem_nhds hyU,hoB.mem_nhds hyB] with z hz hz'
    have du := ((hU.contDiffAt (hoU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have dv := ((hB.contDiffAt (hoB.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    exact (du.add ((dv.sub du).const_smul s)).fderiv
  have du := (((smoothAt hu).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have dv := (((smoothAt hv).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ := (he.fderiv_eq (𝕜 := ℝ)).trans (du.add ((dv.sub du).const_smul s)).fderiv
  refine ⟨_,hm,?_⟩
  unfold jet chartHessian
  unfold coord at hd h₂
  rw [hd,h₂]
  exact h _ eu _ ev s hs

private lemma outside (f : Functions S) {U : Set M} (ho : IsOpen U)
    (hu : {x | IsCritical S f.val x} ⊆ U) :
    letI := cTwo S
    ∀ᶠ g in 𝓝 f, ∀ y ∉ U, ∀ s ∈ times, ¬ IsCritical S (mix f.val g.val s) y := by
  let := cTwo S
  let P := fun (_ : ℝ) (g : Functions S) (y : M) =>
    ∀ s ∈ times, ¬ IsCritical S (mix f.val g.val s) y
  suffices ∃ r : ℝ, 0 < r ∧ ∀ᶠ g in 𝓝 f, ∀ y ∈ Uᶜ, P r g y from this.choose_spec.2
  apply uniformize f ho.isClosed_compl.isCompact P (fun _ h => h)
  intro x hx
  obtain ⟨c,F,hf⟩ := extension f x
  have hd : fderiv ℝ F (c x).val ≠ 0 := fun h => hx (hu ⟨c,F,hf,h⟩)
  obtain ⟨K,hk,h⟩ := test f hf (V := {z | z.2.1 ≠ 0})
    (isOpen_ne.preimage continuous_snd.fst) hd
  refine ⟨K,hk,1,one_pos,?_⟩
  filter_upwards [h] with g hg y hy s hs
  obtain ⟨_,hh,hn⟩ := hg y hy s hs
  exact regular hh hn

section
variable [Nonempty M]
private def grad (c : ModelChart n a M) (e : Euclidean n ≃L[ℝ] Cov n)
    (h : M → ℝ) (z : Euclidean n) := e.symm (fderiv ℝ (h ∘ back c) z)

omit [CompactSpace M] in
private lemma gradData (hb : IsBoundaryless S) (e : Euclidean n ≃L[ℝ] Cov n)
    {h : M → ℝ} {H : Euclidean n → ℝ} (hh : IsChartExtension S h x c H) :
    HasFDerivAt (grad c e h) (e.symm.toContinuousLinearMap.comp (chartHessian H (coord c x)))
      (coord c x) ∧
    grad c e h (coord c x) = e.symm (fderiv ℝ H (coord c x)) ∧
    (IsCritical S h x ↔ grad c e h (coord c x) = 0) := by
  have he := (canonical hb hh).fderiv (𝕜 := ℝ)
  have hd := (((smoothAt hh).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have hg : grad c e h (coord c x) = e.symm (fderiv ℝ H (coord c x)) :=
    congrArg e.symm he.eq_of_nhds
  refine ⟨(e.symm.toContinuousLinearMap.hasFDerivAt.comp _ hd).congr_of_eventuallyEq
    (he.fun_comp e.symm),hg,?_⟩
  rw [hg,map_eq_zero_iff _ e.symm.injective]
  exact ⟨fun hx => by_contra fun hn => regular hh hn hx, fun hz => ⟨c,H,hh,hz⟩⟩

omit [CompactSpace M] in
private lemma gradSmooth (hb : IsBoundaryless S) (e : Euclidean n ≃L[ℝ] Cov n)
    {f g : M → ℝ} {F G : Euclidean n → ℝ}
    (hf : IsChartExtension S f x c F) (hg : IsChartExtension S g x c G) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => grad c e (mix f g t))) (s,coord c x) := by
  have hF := ((smoothAt hf).congr_of_eventuallyEq (canonical hb hf)).fderiv_right
    (m := ∞) (by simp)
  have hG := ((smoothAt hg).congr_of_eventuallyEq (canonical hb hg)).fderiv_right
    (m := ∞) (by simp)
  have u := hF.comp (s,coord c x) contDiffAt_snd
  have v := hG.comp (s,coord c x) contDiffAt_snd
  apply (e.symm.contDiff.contDiffAt.comp _ (u.add (contDiffAt_fst.smul (v.sub u)))).congr_of_eventuallyEq
  have h₁ := ((smoothAt hf).congr_of_eventuallyEq (canonical hb hf)).of_le (m := 1) (by simp) |>.eventually
     (by simp)
  have h₂ := ((smoothAt hg).congr_of_eventuallyEq (canonical hb hg)).of_le (m := 1) (by simp) |>.eventually
     (by simp)
  filter_upwards [continuousAt_snd.eventually h₁, continuousAt_snd.eventually h₂] with z hz hz'
  have du := (hz.differentiableAt (by simp)).hasFDerivAt
  have dv := (hz'.differentiableAt (by simp)).hasFDerivAt
  exact congrArg e.symm (du.add ((dv.sub du).const_smul z.1)).fderiv
end

private lemma time_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : times ∈ 𝓝 s :=
  Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])

omit [CompactSpace M] in
private lemma extendAt (f : Functions S) (hc : c ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) : ∃ F, IsChartExtension S f.val x c F := by
  obtain ⟨U,ho,hu,F,hF,he⟩ := (f.property x).2 c hc hx
  exact ⟨fun z => F z 0,hc,hx,U,ho,hu,
    (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp_contDiffOn hF,
    he.fun_comp (fun v => v 0)⟩

private def good (S : Manifold n a M) (h : M → ℝ) (U : Set M)
    (p : ℝ → M) (s : ℝ) : Prop :=
  p s ∈ U ∧ ContinuousAt p s ∧
    (∃ c ∈ S.smoothStructure.val, p s ∈ c.source ∧
      ContDiffAt ℝ ∞ (fun t => (c (p t)).val) s ∧
      MapsTo p (Ioo (-1 : ℝ) 2) c.source ∧
      ContDiffOn ℝ ∞ (fun t => (c (p t)).val) (Ioo (-1 : ℝ) 2)) ∧
    IsNondegenerateCritical S h (p s) ∧
    ∀ y ∈ U, IsCritical S h y ↔ y = p s

set_option maxHeartbeats 900000 in
private lemma one (hb : IsBoundaryless S) (f : Functions S)
    (hx : IsNondegenerateCritical S f.val x) {W : Set M} (hw : W ∈ 𝓝 x)
    {δ : ℝ} (hδ : 0 < δ) :
    letI := cTwo S
    ∃ U : Set M, (IsOpen U ∧ x ∈ U ∧ U ⊆ W) ∧
      ∀ᶠ g in 𝓝 f, ∃ p : ℝ → M, p 0 = x ∧ ∀ s ∈ Icc (0:ℝ) 1,
        good S (mix f.val g.val s) U p s ∧
        dist (mix f.val g.val s (p s)) (f.val x) < δ := by
  let := cTwo S
  let : Nonempty M := ⟨x⟩
  obtain ⟨c,F,H,⟨⟨hf,hz⟩,rfl⟩,hn⟩ := hx
  obtain ⟨e,he⟩ := equivH hn
  let b := coord c x
  let L := e.symm.toContinuousLinearMap
  let V := {j : J n | dist j.1 (f.val x) < δ ∧ Function.Injective j.2.2 ∧
    ‖ContinuousLinearMap.id ℝ (Euclidean n) - L.comp j.2.2‖ < 1/2}
  have ho : IsOpen V := by
    exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((ContinuousLinearMap.isOpen_injective.preimage continuous_snd.snd).inter
        (isOpen_lt (continuous_const.sub (continuous_const.clm_comp continuous_snd.snd)).norm
          continuous_const))
  have hm : (jet c f.val F x).2 ∈ V := by
    refine ⟨by simpa [jet] using hδ,(nonsingular_iff _).mp hn,?_⟩
    have hh : L.comp (chartHessian F (c x).val) = ContinuousLinearMap.id ℝ (Euclidean n) := by
      rw [← he]
      exact ContinuousLinearMap.ext fun v => e.symm_apply_apply v
    simp only [jet,hh,sub_self,norm_zero]
    norm_num
  obtain ⟨K,hk,ht⟩ := test f hf ho hm
  have ha : ∀ᶠ z in 𝓝 b, back c z ∈ K ∩ W ∧ back c z ∈ c.source ∧
      coord c (back c z) = z := by
    unfold b
    rw [← coordMap hb hf.1 hf.2.1]
    apply eventually_map.mpr
    filter_upwards [hk,hw,c.open_source.mem_nhds hf.2.1] with y hy hy' hy''
    rw [back_eq hy'']
    exact ⟨⟨hy,hy'⟩,hy'',rfl⟩
  obtain ⟨r,hr,hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  let U := c.source ∩ coord c ⁻¹' ball b r
  have hu : IsOpen U := c.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  have hux : x ∈ U := ⟨hf.2.1,mem_ball_self hr⟩
  have hsub : U ⊆ K ∩ W := by
    intro y hy
    have h := (hrb (ball_subset_closedBall hy.2)).1
    rwa [back_eq hy.1] at h
  let B := {j : J n | ‖L j.2.1‖ < r/2}
  have hB : IsOpen B := isOpen_lt (L.continuous.comp continuous_snd.fst).norm continuous_const
  have hbx : (jet c f.val F x).2 ∈ B := by
    change ‖L (fderiv ℝ F (c x).val)‖ < r/2
    rw [hz,map_zero,norm_zero]
    exact half_pos hr
  obtain ⟨D,hd,ht'⟩ := test f hf hB hbx
  refine ⟨U,⟨hu,hux,hsub.trans inter_subset_right⟩,?_⟩
  filter_upwards [ht,ht'] with g hg hg'
  let h := mix f.val g.val
  let A := fun t => grad c e (h t)
  have roots : ∀ t ∈ times, ∃! z, z ∈ ball b r ∧ A t z = 0 := by
    intro t ht
    apply root hr
    · obtain ⟨G,hG,hv⟩ := hg' x (mem_of_mem_nhds hd) t ht
      change ‖grad c e (h t) (coord c x)‖ < _
      rw [(gradData hb e hG).2.1]
      exact hv
    · intro z hz'
      obtain ⟨G,hG,hv⟩ := hg _ (hrb hz').1.1 t ht
      have da := (gradData hb e hG).1
      have hh := hv.2.2
      change ‖ContinuousLinearMap.id ℝ (Euclidean n) -
        L.comp (chartHessian G (coord c (back c z)))‖ < 1/2 at hh
      rw [(hrb hz').2.2] at da hh
      exact ⟨da.differentiableAt,by rw [show fderiv ℝ (A t) z = _ from da.fderiv]; exact hh⟩
  choose! q hq using fun t ht => (roots t ht).exists
  have uniq : ∀ t ∈ times, ∀ z ∈ ball b r, A t z = 0 → z = q t :=
    fun t ht _ hz' he' => (roots t ht).unique ⟨hz',he'⟩ (hq t ht)
  let p := back c ∘ q
  have hp (t : ℝ) (ht : t ∈ times) : p t ∈ U ∧ coord c (p t) = q t := by
    have hq' := (hq t ht).1
    have hh := hrb (ball_subset_closedBall hq')
    exact ⟨⟨hh.2.1,show coord c (back c (q t)) ∈ ball b r by rwa [hh.2.2]⟩,hh.2.2⟩
  refine ⟨p,?_,?_⟩
  · have h0 : h 0 = f.val := by ext; simp [h,mix]
    have eq : b = q 0 := by
      apply uniq 0 (by norm_num [times]) b (mem_ball_self hr)
      change grad c e (h 0) (coord c x) = 0
      rw [h0]
      exact (gradData hb e hf).2.2.mp ⟨c,F,hf,hz⟩
    change back c (q 0) = x
    rw [← eq]
    exact back_eq hf.2.1
  -- The same chosen root agrees locally with the implicit solution at
  -- every interior time of the enlarged compact interval.
  have smoothQ (s : ℝ) (hs : times ∈ 𝓝 s) : ContDiffAt ℝ ∞ q s := by
    have hst := mem_of_mem_nhds hs
    obtain ⟨hpu,heq⟩ := hp s hst
    obtain ⟨G,hG,hv⟩ := hg _ (hsub hpu).1 s hst
    have hd := (gradData hb e hG).1
    have hi : Function.Injective (fderiv ℝ (A s) (q s)) := by
      rw [← heq,show fderiv ℝ (A s) (coord c (p s)) = _ from hd.fderiv]
      exact e.symm.injective.comp hv.2.1
    obtain ⟨F',hf'⟩ := extendAt f hf.1 hpu.1
    obtain ⟨G',hg''⟩ := extendAt g hf.1 hpu.1
    have sm : ContDiffAt ℝ ∞ (Function.uncurry A) (s,q s) := by
      rw [← heq]
      exact gradSmooth hb e hf' hg'' s
    exact smoothRoot A q (isOpen_ball.mem_nhds (hq s hst).1) (hq s hst).2
      (Filter.eventually_of_mem hs uniq) sm hi
  have smoothP : ContDiffOn ℝ ∞ (fun t => (c (p t)).val) (Ioo (-1 : ℝ) 2) := by
    intro t ht
    have htn : times ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    exact ((smoothQ t htn).congr_of_eventuallyEq
      (show (fun v => (c (p v)).val) =ᶠ[𝓝 t] q from
        Filter.eventually_of_mem htn fun v hv => (hp v hv).2)).contDiffWithinAt
  intro s hs
  have hst := mem_of_mem_nhds (time_mem hs)
  obtain ⟨hpu,heq⟩ := hp s hst
  obtain ⟨G,hG,hv⟩ := hg _ (hsub hpu).1 s hst
  have az : A s (coord c (p s)) = 0 := heq.symm ▸ (hq s hst).2
  have hc := (gradData hb e hG).2.2.mpr az
  have sq := smoothQ s (time_mem hs)
  refine ⟨⟨hpu,?_,⟨c,hf.1,hpu.1,?_,?_,smoothP⟩,?_,?_⟩,hv.1⟩
  · have htend := back_tendsto hb hf.1 hpu.1
    rw [heq] at htend
    exact htend.comp sq.continuousAt
  · exact sq.congr_of_eventuallyEq (Filter.eventually_of_mem (time_mem hs)
      fun t ht => (hp t ht).2)
  · exact fun t ht => (hp t ⟨ht.1.le,ht.2.le⟩).1.1
  · obtain ⟨d,u,hd'⟩ := hc
    exact ⟨c,G,_,⟨(Hessian.change S _ _ c d G u hd' hG).1,rfl⟩,
      (nonsingular_iff _).mpr hv.2.1⟩
  · intro y hy
    refine ⟨fun hcy => ?_,fun eq => eq.symm ▸ hc⟩
    obtain ⟨Y,hY,_⟩ := hg _ (hsub hy).1 s hst
    exact c.injOn hy.1 hpu.1 (Subtype.ext
      ((uniq s hst _ hy.2 ((gradData hb e hY).2.2.mp hcy)).trans heq.symm))

private lemma spacing {I : Type u} [Finite I] (v : I → ℝ) (hv : Function.Injective v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ a b : ℝ,
      dist a (v i) < δ → dist b (v j) < δ → δ ≤ dist a b := by
  have he : ∀ᶠ d : ℝ in 𝓝 0, ∀ i j, i ≠ j → 3*d < dist (v i) (v j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hpos := dist_pos.mpr (hv.ne hij)
    have h : ∀ᶠ d : ℝ in 𝓝 0, 3*d < dist (v i) (v j) :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa using hpos))
    exact h.mono fun _ hd _ => hd
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h⟩ := (hpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro i j hij a b ha hb
  rw [dist_comm] at ha
  linarith [h i j hij,dist_triangle (v i) a (v j),dist_triangle a b (v j)]

theorem tracks : tracksType.{u} := by
  intro n a M _ _ S hb f hf hinj I W hw
  let := cTwo S
  let : Finite I := (finiteCritical S f.val hf).to_subtype
  let v := fun i : I => f.val i.val
  obtain ⟨δ,hδ,hsep⟩ := spacing v (fun i j h =>
    Subtype.ext (hinj i.property j.property h))
  have hn (i : I) : W i ∩ f.val ⁻¹' ball (v i) δ ∈ 𝓝 i.val := by
    have hc : ContinuousAt f.val i.val :=
      (continuous_apply (0 : Fin 1)).continuousAt.comp (f.property i.val).1
    exact inter_mem (hw i) (hc.preimage_mem_nhds (ball_mem_nhds _ hδ))
  choose U hu hg using fun i : I => one hb f (hf.2 i.val i.property) (hn i) hδ
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hy hy'
    have h := hsep i j hij (f.val y) (f.val y) ((hu i).2.2 hy).2 ((hu j).2.2 hy').2
    rw [dist_self] at h
    exact hδ.not_ge h
  refine ⟨U,δ,hδ,fun i => ⟨(hu i).1,(hu i).2.1,(hu i).2.2.trans inter_subset_left⟩,hd,?_⟩
  have ho := outside f (isOpen_iUnion fun i => (hu i).1)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(hu ⟨y,hy⟩).2.1⟩)
  filter_upwards [eventually_all.mpr hg,ho] with g hgo hout
  choose p hp hp' using hgo
  refine ⟨p,hp,?_⟩
  intro s hs
  refine ⟨fun i => (hp' i s hs).1,?_,?_⟩
  · intro y hy
    have hm : y ∈ ⋃ i, U i := by
      by_contra h
      exact hout y h s (mem_of_mem_nhds (time_mem hs)) hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact ⟨i,((hp' i s hs).1.2.2.2.2 y hi).mp hy⟩
  · intro i j hij
    exact hsep i j hij _ _ (hp' i s hs).2 (hp' j s hs).2
end
end JointTopology.CriticalTracks
