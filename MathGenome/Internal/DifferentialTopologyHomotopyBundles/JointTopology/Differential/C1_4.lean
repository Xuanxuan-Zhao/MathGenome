import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Differential
open SmoothManifolds Filter Topology Set
open private partialContinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
open private tube from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_3
noncomputable section
universe u v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {f : M → N}

private def RegularAt (S : Manifold m a M) (T : Manifold n b N)
    (F : E × M → N) (z : E × M) : Prop :=
  ContinuousAt F z ∧ ∀ c ∈ S.smoothStructure.val, ∀ e ∈ T.smoothStructure.val,
    z.2 ∈ c.source → F z ∈ e.source →
    JointExtension (fun w => (w.1,(c w.2).val)) (fun w => (e (F w)).val) z

private theorem pullShift (hf : IsSmooth S T f) {P : E × N → N} {z : E × M}
    (hp : RegularAt T T P (z.1,f z.2)) :
    RegularAt S T (fun w => P (w.1,f w.2)) z := by
  have ct : ContinuousAt (fun w : E × M => (w.1,f w.2)) z :=
    continuousAt_fst.prodMk_nhds ((hf z.2).1.comp continuousAt_snd)
  refine ⟨hp.1.comp (f := fun w : E × M => (w.1,f w.2)) ct,?_⟩
  intro c hc e he hx hy
  obtain ⟨d,hd,hm⟩ := T.smoothStructure.property.1.1 (f z.2)
  obtain ⟨U,ho,hu,G,hg,eg⟩ := (hf z.2).2 c hc d hd hx hm
  obtain ⟨V,hv,hw,H,hh,eh⟩ := hp.2 d hd e he hm hy
  let R := fun t : E × Euclidean m => (t.1,G t.2)
  let X : Set (E × Euclidean m) := Prod.snd ⁻¹' U
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) R X :=
    contDiff_fst.contDiffOn.prodMk (hg.comp contDiff_snd.contDiffOn (fun _ h => h))
  let q := (z.1,(c z.2).val)
  have hq : X ∈ 𝓝 q := (ho.preimage continuous_snd).mem_nhds (x := q) hu
  have hrv : R q ∈ V := by
    change (z.1,G (c z.2).val) ∈ V
    rw [show G (c z.2).val = (d (f z.2)).val from eg.eq_of_nhds]
    exact hw
  obtain ⟨W,hs,ow,mw⟩ := mem_nhds_iff.mp
    (inter_mem hq ((hr.continuousOn.continuousAt hq) (hv.mem_nhds hrv)))
  refine ⟨W,ow,mw,H ∘ R,hh.comp (hr.mono fun _ h => (hs h).1) (fun _ h => (hs h).2),?_⟩
  filter_upwards [eg.comp_tendsto (continuousAt_snd (p := z)),eh.comp_tendsto ct] with w h k
  exact (congrArg (fun y => H (w.1,y)) h).trans k

private def Flat (S : Manifold m a M) (ρ : M → ℝ) : Prop :=
  Continuous ρ ∧ ∀ x, ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
    ∃ U, IsOpen U ∧ (c x).val ∈ U ∧ ∃ R : Euclidean m → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) R U ∧ (fun y => R (c y).val) =ᶠ[𝓝 x] ρ ∧
      (ρ x = 0 → HasFDerivAt R (0 : Euclidean m →L[ℝ] ℝ) (c x).val)

private theorem flatSquare {η : M → ℝ} (h : PartitionData.ScalarSmooth S.smoothStructure.val η) :
    Flat S (fun y => (1 - η y)^2) := by
  have hc : Continuous η := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (h x).1
  refine ⟨(continuous_const.sub hc).pow 2,?_⟩
  intro x c hcx hx
  obtain ⟨U,ho,hu,G,hg,eg⟩ := (h x).2 c hcx hx
  let A := fun t => 1 - G t 0
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) A U :=
    contDiffOn_const.sub ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp_contDiffOn hg)
  have ea : (fun y => A (c y).val) =ᶠ[𝓝 x] fun y => 1 - η y := by
    filter_upwards [eg] with y hy
    exact congrArg (fun v : Euclidean 1 => 1 - v 0) hy
  refine ⟨U,ho,hu,fun t => A t ^ 2,ha.pow 2,?_,?_⟩
  · filter_upwards [ea] with y hy
    exact congrArg (fun v : ℝ => v^2) hy
  · intro hz
    have h0 : A (c x).val = 0 := ea.eq_of_nhds.trans (sq_eq_zero_iff.mp hz)
    have da := ((ha.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    simpa only [Pi.mul_def, sq, h0, zero_smul, add_zero] using da.mul da

private theorem flatSmooth {ρ : M → ℝ} (h : Flat S ρ) :
    PartitionData.ScalarSmooth S.smoothStructure.val ρ := by
  intro x
  refine ⟨(continuous_pi fun _ => h.1).continuousAt,?_⟩
  intro c hc hx
  obtain ⟨U,ho,hu,R,hr,er,_⟩ := h.2 x c hc hx
  refine ⟨U,ho,hu,fun t _ => R t,contDiffOn_pi.mpr fun _ => hr,?_⟩
  filter_upwards [er] with y hy
  exact funext fun _ => hy

private theorem scaleShift {ρ : M → ℝ} (h : Flat S ρ) {F : E × M → N} {z : E × M}
    (hf : RegularAt S T F (ρ z.2 • z.1,z.2)) :
    RegularAt S T (fun w => F (ρ w.2 • w.1,w.2)) z := by
  let i := fun w : E × M => (ρ w.2 • w.1,w.2)
  have hi : Continuous i := ((h.1.comp continuous_snd).smul continuous_fst).prodMk continuous_snd
  refine ⟨hf.1.comp (f := i) hi.continuousAt,?_⟩
  intro c hc e he hx hy
  obtain ⟨U,ho,hu,R,hr,er,_⟩ := h.2 z.2 c hc hx
  obtain ⟨V,hv,hw,G,hg,eg⟩ := hf.2 c hc e he hx hy
  let A := fun t : E × Euclidean m => (R t.2 • t.1,t.2)
  let X : Set (E × Euclidean m) := Prod.snd ⁻¹' U
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) A X :=
    ((hr.comp contDiff_snd.contDiffOn (fun _ h => h)).smul
      contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn
  let q := (z.1,(c z.2).val)
  have hq : X ∈ 𝓝 q := (ho.preimage continuous_snd).mem_nhds (x := q) hu
  have hav : A q ∈ V := by
    change (R (c z.2).val • z.1,(c z.2).val) ∈ V
    rw [show R (c z.2).val = ρ z.2 from er.eq_of_nhds]
    exact hw
  obtain ⟨W,hs,ow,mw⟩ := mem_nhds_iff.mp
    (inter_mem hq ((ha.continuousOn.continuousAt hq) (hv.mem_nhds hav)))
  refine ⟨W,ow,mw,G ∘ A,hg.comp (ha.mono fun _ h => (hs h).1) (fun _ h => (hs h).2),?_⟩
  filter_upwards [er.comp_tendsto (continuousAt_snd (p := z)),eg.comp_tendsto (hi.tendsto z)]
    with w h' k
  exact (congrArg (fun y : ℝ => G (y • w.1,(c w.2).val)) h').trans k

private theorem zeroSlice {ρ : M → ℝ} (h : Flat S ρ) {F : E × M → N}
    (h0 : ∀ y, F (0,y) = f y) {x : M} (hz : ρ x = 0) (hf : RegularAt S T F (0,x))
    (p : E) {c : ModelData.ModelChart m a M} {e : ModelData.ModelChart n b N}
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ T.smoothStructure.val)
    (hx : x ∈ c.source) (hy : f x ∈ e.source) :
    ∃ G H, ChartExtension c e (fun y => F (ρ y • p,y)) x G ∧ ChartExtension c e f x H ∧
      fderiv ℝ G (c x).val = fderiv ℝ H (c x).val := by
  obtain ⟨U,ho,hu,R,hr,er,dr⟩ := h.2 x c hc hx
  obtain ⟨V,hv,hw,G,hg,eg⟩ := hf.2 c hc e he hx (by rw [h0]; exact hy)
  let q := (c x).val
  let A := fun (t : E) (y : Euclidean m) => (R y • t,y)
  have aq (t : E) : A t q = (0,q) := by
    have ez : R q = 0 := er.eq_of_nhds.trans hz
    simp [A,ez]
  have extn (t : E) : ChartExtension c e (fun y => F (ρ y • t,y)) x (G ∘ A t) := by
    have ha : ContDiffOn ℝ (⊤ : ℕ∞) (A t) U :=
      (hr.smul contDiffOn_const).prodMk contDiffOn_id
    have hq : U ∈ 𝓝 q := ho.mem_nhds hu
    have hav : A t q ∈ V := by rw [aq]; exact hw
    obtain ⟨W,hs,ow,mw⟩ := mem_nhds_iff.mp
      (inter_mem hq ((ha.continuousOn.continuousAt hq) (hv.mem_nhds hav)))
    refine ⟨W,ow,mw,hg.comp (ha.mono fun _ h => (hs h).1) (fun _ h => (hs h).2),?_⟩
    have ht : Tendsto (fun y => (ρ y • t,y)) (𝓝 x) (𝓝 (0,x)) := by
      have hc : Continuous (fun y => (ρ y • t,y)) := (h.1.smul continuous_const).prodMk continuous_id
      simpa only [hz,zero_smul] using hc.tendsto x
    filter_upwards [er,eg.comp_tendsto ht] with y i j
    exact (congrArg (fun r : ℝ => G (r • t,(c y).val)) i).trans j
  let J := ContinuousLinearMap.inr ℝ E (Euclidean m)
  have deriv (t : E) : fderiv ℝ (G ∘ A t) q = (fderiv ℝ G (0,q)).comp J := by
    have d : HasFDerivAt (fun y => R y • t) (0 : Euclidean m →L[ℝ] E) q := by
      simpa using (dr hz).smul_const t
    have da : HasFDerivAt (A t) J q := d.prodMk (hasFDerivAt_id _)
    have dg : DifferentiableAt ℝ G (A t q) := by
      rw [aq]
      exact (hg.contDiffAt (hv.mem_nhds hw)).differentiableAt (by simp)
    rw [(dg.hasFDerivAt.comp q da).fderiv,aq]
  refine ⟨_,_,extn p,?_,(deriv p).trans (deriv 0).symm⟩
  simpa only [smul_zero,h0] using extn 0

private theorem scaleOnto {g : E → Euclidean n} {p : E} {r : ℝ} (hr : 0 < r)
    (h : Function.Surjective (fderiv ℝ g (r • p))) :
    Function.Surjective (fderiv ℝ (fun t => g (r • t)) p) := by
  by_cases hd : DifferentiableAt ℝ g (r • p)
  · let L := r • ContinuousLinearMap.id ℝ E
    change Function.Surjective (fderiv ℝ (g ∘ L) p)
    rw [(hd.hasFDerivAt.comp (f := L) p L.hasFDerivAt).fderiv]
    intro y
    obtain ⟨t,ht⟩ := h y
    refine ⟨r⁻¹ • t,?_⟩
    change fderiv ℝ g (r • p) (r • r⁻¹ • t) = y
    rwa [smul_inv_smul₀ hr.ne']
  · rw [fderiv_zero_of_not_differentiableAt hd] at h
    intro y
    obtain ⟨t,ht⟩ := h y
    exact ⟨0,(map_zero _).trans ht⟩

private theorem smoothSection {F : E × M → N} {p : E}
    (h : ∀ x, RegularAt S T F (p,x)) : IsSmooth S T (fun x => F (p,x)) := by
  intro x
  have ct : Continuous (fun y : M => (p,y)) := continuous_const.prodMk continuous_id
  refine ⟨(h x).1.comp (f := fun y => (p,y)) ct.continuousAt,?_⟩
  intro c hc e he hx hy
  obtain ⟨U,ho,hu,G,hg,eg⟩ := (h x).2 c hc e he hx hy
  exact ⟨(fun t => (p,t)) ⁻¹' U,ho.preimage (continuous_const.prodMk continuous_id),hu,
    fun t => G (p,t),hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (mapsTo_preimage _ _),eg.comp_tendsto (ct.tendsto x)⟩

private theorem partialAt (g : E → SmoothMaps S T) {z : E × M}
    (h : RegularAt S T (fun w => (g w.1).val w.2) z)
    {c : ModelData.ModelChart m a M} {e : ModelData.ModelChart n b N}
    (hc : c ∈ S.smoothStructure.val) (he : e ∈ T.smoothStructure.val)
    (hx : z.2 ∈ c.source) (hy : (g z.1).val z.2 ∈ e.source) (j : ℕ) :
    ContinuousAt (fun w : E × M => chartDerivative c e (g w.1).val w.2 j) z := by
  obtain ⟨U,ho,hu,G,hg,eg⟩ := h.2 c hc e he hx hy
  let i := fun w : E × M => (w.1,(c w.2).val)
  have hi : ContinuousAt i z := continuousAt_fst.prodMk
    (continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp continuousAt_snd))
  apply ((partialContinuous (z := i z) ho hg hu j).comp (f := i) hi).congr
  filter_upwards [hi (ho.mem_nhds hu),eg.eventuallyEq_nhds,
    continuousAt_snd (p := z) (c.open_source.mem_nhds hx),h.1 (e.open_source.mem_nhds hy)]
    with w hw eq a b
  symm
  apply (DMapTopology.chartDerivative_eq S T (g w.1) c e w.2 hc he a b).2
    (fun t => G (w.1,t)) _ j
  have ct : Continuous (fun y : M => (w.1,y)) := continuous_const.prodMk continuous_id
  exact ⟨(fun t => (w.1,t)) ⁻¹' U,ho.preimage (continuous_const.prodMk continuous_id),hw,
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _),
    eq.comp_tendsto (ct.tendsto w.2)⟩

private theorem liftLimit (g : E → SmoothMaps S T)
    (h : ∀ x, RegularAt S T (fun w => (g w.1).val w.2) (0,x)) :
    Tendsto g (𝓝 0) (@nhds _ (smoothTopology S T) (g 0)) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨c,hc,e,he,K,hK,hsub,k,hk,l,_,ε,_,rfl⟩ h0
  change g 0 ∈ chartBall S T c e K k l ε at h0
  let P := fun w : E × M => (g w.1).val w.2 ∈ e.source ∧ ∀ j ≤ l,
    ‖chartDerivative c e (g w.1).val w.2 j - chartDerivative c e k.val w.2 j‖ < ε
  have hp (x : M) (hx : x ∈ K) : ∀ᶠ w in 𝓝 ((0:E),x), P w := by
    have hk' : RegularAt S T (fun w : E × M => k.val w.2) (0,x) := by
      refine ⟨(k.property x).1.comp (f := Prod.snd) continuousAt_snd,?_⟩
      intro d hd b hb a v
      obtain ⟨U,ho,hu,G,hg,eg⟩ := (k.property x).2 d hd b hb a v
      exact ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,G ∘ Prod.snd,
        hg.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _),
        eg.comp_tendsto (continuousAt_snd (p := ((0:E),x)))⟩
    refine ((h x).1.eventually (e.open_source.eventually_mem (h0.1 hx))).and ?_
    apply (eventually_all_finite (finite_Iic l)).mpr
    intro j hj
    have a := partialAt g (h x) hc he (hsub hx) (h0.1 hx) j
    have b := partialAt (fun _ : E => k) hk' hc he (hsub hx) (hk hx) j
    exact (a.sub b).norm.eventually (gt_mem_nhds (h0.2 x hx j hj))
  filter_upwards [tube hK (p := P) hp] with p ha
  exact ⟨fun _ hx => (ha _ hx).1, fun x hx => (ha x hx).2⟩

private theorem radialBall {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D} {r : ℝ} (hp : p ∈ Metric.ball (0:D) r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s • p ∈ Metric.ball (0:D) r := by
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg p) hs.2)
    (by simpa only [Metric.mem_ball,dist_zero_right] using hp)

private theorem liftFamily {F : E × M → N} {r : ℝ} (hr : 0 < r)
    (hf : IsSmooth S T f) (h0 : ∀ x, F (0,x) = f x)
    (h : ∀ z : E × M, z.1 ∈ Metric.ball (0:E) r → RegularAt S T F z) :
    ∃ g : E → SmoothMaps S T,
      (∀ p ∈ Metric.ball (0:E) r, ∀ x, (g p).val x = F (p,x)) ∧
      Tendsto g (𝓝 0) (@nhds _ (smoothTopology S T) ⟨f,hf⟩) ∧
      ∀ W ∈ @nhds _ (smoothTopology S T) (show SmoothMaps S T from ⟨f,hf⟩),
        ∀ᶠ p in 𝓝 (0:E), ∀ t : unitInterval,
          t.val • p ∈ Metric.ball (0:E) r ∧ g (t.val • p) ∈ W := by
  classical
  let g := fun p : E => if hp : p ∈ Metric.ball (0:E) r then
    (⟨fun x => F (p,x),smoothSection (fun x => h (p,x) hp)⟩ : SmoothMaps S T) else ⟨f,hf⟩
  have eq (p) (hp : p ∈ Metric.ball (0:E) r) (x) : (g p).val x = F (p,x) := by
    simp only [g,dite_eq_left hp]
  have hzero : g 0 = ⟨f,hf⟩ :=
    Subtype.ext (funext fun x => (eq 0 (Metric.mem_ball_self hr) x).trans (h0 x))
  have lim : Tendsto g (𝓝 0) (@nhds _ (smoothTopology S T) ⟨f,hf⟩) := by
    rw [← hzero]
    apply liftLimit
    intro x
    have a := h (0,x) (Metric.mem_ball_self hr)
    have b : F =ᶠ[𝓝 ((0:E),x)] (fun w => (g w.1).val w.2) := by
      filter_upwards [continuousAt_fst (p := ((0:E),x)) (Metric.ball_mem_nhds _ hr)] with w hw
      exact (eq _ hw _).symm
    refine ⟨a.1.congr b,?_⟩
    intro c hc e he hx hy
    obtain ⟨U,ho,hu,G,hg,eg⟩ := a.2 c hc e he hx (b.eq_of_nhds.symm ▸ hy)
    exact ⟨U,ho,hu,G,hg,eg.trans (b.fun_comp (fun y => (e y).val))⟩
  refine ⟨g,eq,lim,?_⟩
  intro W hw
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (lim hw)
  filter_upwards [Metric.ball_mem_nhds (0:E) hr,Metric.ball_mem_nhds (0:E) hδ] with p hp hq t
  exact ⟨radialBall hp t.property,hs (radialBall hq t.property)⟩

/-- TOP02-1.4. Squaring the complement of the cutoff kills the full
differential even when its zero is on a boundary face. -/
theorem compactParameters : Contracts.compactParametersType.{u,v} := by
  intro m a M _ n b N _ S T hM hT f hf C U hC hU hCU
  obtain ⟨η,hs,_,hsub,V,hV,hCV,he⟩ := fixedCutoff S C U hC.isCompact hU hCU
  let ρ := fun y => (1 - (η y).val)^2
  have flat : Flat S ρ := flatSquare hs
  have bounds (x) : ρ x ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (sub_nonneg.mpr (η x).property.2)
      (sub_le_self _ (η x).property.1)⟩
  have zeros (x) (hx : ρ x = 0) : x ∈ U := by
    apply hsub
    apply subset_closure
    change (η x).val ≠ 0
    rw [← sub_eq_zero.mp (sq_eq_zero_iff.mp hx)]
    exact one_ne_zero
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  obtain ⟨d,hd,r,hr,P,hP,reg⟩ := spanningShifts T hT (range f) (isCompact_range cf)
  let D := EuclideanSpace ℝ (Fin d)
  let A := fun w : D × M => P (w.1,f w.2)
  let F := fun w : D × M => A (ρ w.2 • w.1,w.2)
  have a0 (x) : A (0,x) = f x := hP _
  have ra (z : D × M) (hz : z.1 ∈ Metric.ball (0:D) r) : RegularAt S T A z := by
    have H := reg (z.1,f z.2) hz
    exact pullShift (z := z) (P := P) hf ⟨H.1,H.2.1⟩
  have rf (z : D × M) (hz : z.1 ∈ Metric.ball (0:D) r) : RegularAt S T F z :=
    scaleShift (F := A) (z := z) flat (ra _ (radialBall hz (bounds z.2)))
  have f0 (x) : F (0,x) = f x := by simp only [F,smul_zero,a0]
  have fixed (x) (hx : ρ x = 0) (p : D) : F (p,x) = f x := by
    simp only [F,hx,zero_smul,a0]
  refine ⟨d,hd,r,hr,ρ,flatSmooth flat,bounds,zeros,F,f0,rf,?_,?_,?_,liftFamily hr hf f0 rf⟩
  · intro p hp x hx
    obtain ⟨e,he,hy,onto⟩ :=
      (reg (ρ x • p,f x) (radialBall hp (bounds x))).2.2 (mem_range_self x)
    exact ⟨e,he,hy,scaleOnto (g := fun t => (e (P (t,f x))).val) hx onto⟩
  · intro p _ x hx
    refine ⟨fixed x hx p,?_⟩
    intro c hc e he hx' hy
    obtain ⟨G,H,hg,hh,eq⟩ :=
      zeroSlice flat a0 hx (ra (0,x) (Metric.mem_ball_self hr)) p hc he hx' hy
    exact ⟨G,H,hg,hh,eq,fun _ L => congrArg (fun K => ContinuousLinearMap.comp K L) eq⟩
  · refine ⟨V,hV,hCV,?_⟩
    intro x hx
    have hz : ρ x = 0 := by simp [ρ,he x hx]
    exact ⟨hz,fun p hp => ⟨fixed x hz p,fun t =>
      ⟨radialBall hp t.property,fixed x hz _⟩⟩⟩

end
end JointTopology.Differential
