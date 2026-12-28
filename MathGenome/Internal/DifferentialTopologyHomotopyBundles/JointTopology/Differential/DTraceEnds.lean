import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceEnds
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage
/-!
The residual face uses the full clopen complement in the natural boundary.
For the end coordinates we apply the extension argument of collar comparison
directly to an isotopy of germs. In a given collar the final germ keeps the
base coordinate and replaces time by the defining function. Its inverse
pulls the height back to the required linear expression. The extension has
closed support inside the open collar, so it fixes a neighborhood of each
point on every other face, even for overlapping collars.
-/

noncomputable section
namespace JointTopology.TraceMorse
open SmoothManifolds HandleData SurgeryData MorseData Set Filter Topology
open StageContracts EndContracts CollarComparison
universe u

theorem outgoing_conditional (cp : collar_plotType.{u}) : outgoingType.{u} := by
  intro d k q W B ks a st ha hd
  let := st.1
  let : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  let U := ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B)ᶜ
  have hu : IsClopen U := st.2.2.1.compl
  obtain ⟨N,hn,J,_⟩ := DCollar.full W
  obtain ⟨R,hr,hb⟩ := BoundaryRegularLevels.open_subset_embedding_boundary N U hu.isOpen
  have he : boundary N = ∅ := by
    ext x
    exact iff_of_false (by rintro ⟨e,_,_,h⟩; exact h) id
  have hc : IsClosedManifold R := by
    refine ⟨isCompact_iff_compactSpace.mp hu.isClosed.isCompact,?_⟩
    change boundary R = Subtype.val ⁻¹' boundary N at hb
    rw [IsBoundaryless,hb,he,preimage_empty]
  let L : Closed d := ⟨⟨U, .euclidean,R⟩,hc⟩
  have er : range (Subtype.val : U → boundary W.smooth) = U := by
    ext y
    exact ⟨by rintro ⟨w,rfl⟩; exact w.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  let F : Face W L := ⟨Subtype.val,N,hn,hr,er.symm ▸ hu⟩
  let b : Wall k q → L.X := fun z =>
    ⟨⟨a z,ha.2.1 (mem_range_self _)⟩,fun h => disjoint_left.mp hd h (mem_range_self z)⟩
  obtain ⟨c,_⟩ := DCollar.restrict J L.toBody F.incl F.embedding F.components.isOpen
  have emb : IsEmbedding b := by
    have h : IsEmbedding F.map := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact h.of_comp_iff.mp ha.2.2.1
  refine ⟨L,F,?_,⟨ha.1,b,emb,?_⟩,rfl⟩
  · ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.val.property,y.property⟩,
      fun h => ⟨⟨⟨x,h.1⟩,h.2⟩,rfl⟩⟩
  · intro z n s g t eq
    exact (ha.2.2.2 z n s g t eq).trans (cp c (b ∘ g)).symm

namespace Ends
variable {n : ℕ} {L : Closed.{u} n} {W : Body.{u} (n+1)} {i : L.X → W.X}
  (c : Collar L.smooth W i)

structure Defining (c : Collar L.smooth W i) (f : W.X → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ f y
  zero : ∀ x, f (i x) = 0
  localChart : ∀ x, ∀ j ∈ W.smooth.smoothStructure.val, i x ∈ j.source →
    ∃ F : Euclidean (n+1) → ℝ, Nice F (j (i x)).val ∧
      (∀ᶠ y in 𝓝 (i x), F (j y).val = f y) ∧ fderiv ℝ F (j (i x)).val ≠ 0

variable {f : W.X → ℝ} (x : L.X)

/-- Squared weights keep time nonnegative for parameters on both sides
of the endpoints. The fallback base point only supplies values off the collar. -/
def deform (f : W.X → ℝ) (t : ℝ) (y : W.X) :=
  atHeight c (readCollar c x y).1
    ((1-t)^2 * (readCollar c x y).2.val + t^2 * f y)

lemma read_base (z : L.X) : readCollar c x (i z) = (z,⟨0,le_rfl,c.pos⟩) := by
  rw [← c.base z,readCollar_left]

lemma fixed (hf : Defining c f) (t : ℝ) (z : L.X) : deform c x f t (i z) = i z := by
  simp [deform,read_base,hf.zero]

lemma face_mem {y : W.X} (h : y ∈ range c.j) (hb : y ∈ boundary W.smooth) :
    y ∈ range i := by
  obtain ⟨⟨z,s⟩,rfl⟩ := h
  exact ⟨z,(c.base z).symm.trans (congrArg (fun r => c.j (z,r))
    (Subtype.ext ((c.inward _).mp hb).symm))⟩

local notation "R₊" => CollarComparison.Height

lemma read_time (z : L.X) {r : ℝ} (hr : r ∈ Ico 0 c.width) :
    (readCollar c x (atHeight c z r)).2.val = r := by
  rw [atHeight,dite_eq_left hr,readCollar_left]

lemma plot (hf : Defining c f) (z : L.X)
    {m : ℕ} {D : Set (Euclidean m)} {p : D} {u : D → ℝ} {v : D → W.X}
    (ev : v p = i z) (ht : ambient id D u p) (hv : charts W.smooth D v p) :
    charts W.smooth D (fun q => deform c x f (u q) (v q)) p := by
  have hr := readCollar_plot c x hv (by rw [ev]; exact ⟨_,c.base z⟩)
  obtain ⟨j,hj,hz⟩ := W.smooth.smoothStructure.property.1.1 (i z)
  obtain ⟨F,⟨U,ho,hu,hF⟩,eF,_⟩ := hf.localChart z j hj hz
  have hp : ambient id D (f ∘ v) p := by
    obtain ⟨V,vo,vp,G,hG,eG⟩ := hv.2 j hj (ev.symm ▸ hz)
    refine ⟨_,hG.continuousOn.isOpen_inter_preimage vo ho,⟨vp,?_⟩,
      F ∘ G,hF.comp_inter hG,?_⟩
    · change G p.val ∈ U
      rw [show G p.val = (j (v p)).val from eG.eq_of_nhds,ev]
      exact hu
    · rw [← ev] at eF
      exact (eG.fun_comp F).trans (EventuallyEq.comp_tendsto eF hv.1)
  apply atHeight_plot c hr.1 (scalar_sum (scalar_weight ht hr.2).1 (scalar_weight ht hp).2)
  · intro q
    exact add_nonneg (mul_nonneg (sq_nonneg _) (readCollar c x _).2.property.1)
      (mul_nonneg (sq_nonneg _) (hf.nonneg _))
  · simp [ev,read_base,hf.zero]

lemma nonzero_normal {A B : Euclidean (n+1) →L[ℝ] ℝ} {v : Euclidean (n+1)}
    (ha : A ≠ 0) (hb : B v = 1)
    (ta : ∀ w, w (Fin.last n) = 0 → A w = 0)
    (tb : ∀ w, w (Fin.last n) = 0 → B w = 0) : A v ≠ 0 := by
  have hn : v (Fin.last n) ≠ 0 := fun e => one_ne_zero (hb.symm.trans (tb v e))
  intro h
  apply ha
  ext w
  have e := ta (v (Fin.last n) • w - w (Fin.last n) • v) (by simp [mul_comm])
  simp only [map_sub,map_smul,h,mul_zero,sub_zero,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hn

/- On the face the deformation has identity tangential derivative.
The differential of collar time detects an inward velocity v with value one.
The defining function annihilates tangential vectors and has nonzero
differential, so its derivative on v is nonzero. Nonnegativity fixes the sign. -/
set_option maxHeartbeats 1200000 in
lemma invertible (hf : Defining c f) (z : L.X) (t : ℝ)
    {j : ModelChart (n+1) W.kind W.X} (hj : j ∈ W.smooth.smoothStructure.val)
    (hz : i z ∈ j.source) (h0 : (j (i z)).val (Fin.last n) = 0)
    (face : ∀ y ∈ j.source, (j y).val (Fin.last n) = 0 → y ∈ boundary W.smooth)
    {F : Euclidean (n+1) → Euclidean (n+1)}
    (df : DifferentiableAt ℝ F (j (i z)).val)
    (ef : ∀ᶠ y in 𝓝 (i z), F (j y).val = (j (deform c x f t y)).val)
    (ct : ContinuousAt (deform c x f t) (i z)) :
    Function.Bijective (fderiv ℝ F (j (i z)).val) := by
  let p := j (i z)
  have mc : i z ∈ range c.j := ⟨_,c.base z⟩
  have et := j.map_source hz
  have hp := chart_symm_identity_plot (R := W.smooth) hj et
  obtain ⟨U,uo,up,G,hG,eg⟩ := (readCollar_plot c x hp (by rwa [j.left_inv hz])).2
  have dg := ((hG.contDiffAt (uo.mem_nhds up)).differentiableAt (by simp)).hasFDerivAt
  have gc : ∀ᶠ y in 𝓝 (i z), G (j y).val = (readCollar c x y).2.val := by
    filter_upwards [(j.continuousAt hz).eventually eg,j.open_source.mem_nhds hz] with y hy h
    simpa only [Function.comp_apply,j.left_inv h,id_eq] using hy
  obtain ⟨A,hA,ea,na⟩ := hf.localChart z j hj hz
  have da := hA.diff.hasFDerivAt
  have es : Tendsto j.symm (𝓝 p) (𝓝 (i z)) := by
    simpa only [p,j.left_inv hz] using (j.symm.continuousAt et).tendsto
  have flat : ∀ᶠ w in 𝓝 p.val, w (Fin.last n) = 0 → F w = w ∧ G w = 0 ∧ A w = 0 := by
    have inside : ∀ᶠ w in 𝓝[ModelData.modelSet (n+1) W.kind] p.val,
        w (Fin.last n) = 0 → F w = w ∧ G w = 0 ∧ A w = 0 := by
      rw [nhdsWithin_eq_map_subtype_coe p.property]
      apply eventually_map.mpr
      filter_upwards [es.eventually ef,es.eventually ea,es.eventually gc,
        j.open_target.mem_nhds et,es (c.product.1.isOpen_range.mem_nhds mc)]
        with w fw aw gw hw mw
      intro e
      obtain ⟨b,eb⟩ := face_mem c mw (face _ (j.map_target hw) (by rwa [j.right_inv hw]))
      rw [j.right_inv hw,← eb,fixed c x hf] at fw
      rw [j.right_inv hw,← eb,read_base] at gw
      rw [j.right_inv hw,← eb,hf.zero] at aw
      exact ⟨fw.trans (by rw [eb,j.right_inv hw]),gw,aw⟩
    rw [eventually_nhdsWithin_iff] at inside
    exact inside.mono fun w hw e => hw (by
      cases W.kind
      · exact le_of_eq e.symm
      · exact mem_univ _) e
  have fg := flat.mono fun _ h e => (h e).2.1
  have ff := flat.mono fun _ h e => (h e).1
  obtain ⟨cc,v,dv⟩ := collar_curve c z j hj hz
  have ca : Tendsto (atHeight c z) (𝓝[R₊] 0) (𝓝 (i z)) := by
    simpa only [atHeight_zero] using cc.tendsto
  have chain (D : Euclidean (n+1) → ℝ) (B : Euclidean (n+1) →L[ℝ] ℝ)
      (hd : HasFDerivAt D B p.val) :
      HasDerivWithinAt (fun r => D (j (atHeight c z r)).val) (B v) R₊ 0 := by
    unfold p at hd
    rw [← atHeight_zero c z] at hd
    exact hd.comp_hasDerivWithinAt 0 dv
  have small : ∀ᶠ r in 𝓝[R₊] (0:ℝ), r ∈ Ico 0 c.width :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds c.pos))
  have eqg : id =ᶠ[𝓝[R₊] (0:ℝ)] fun r => G (j (atHeight c z r)).val := by
    filter_upwards [small,ca.eventually gc] with r hr er
    exact (er.trans (read_time c x z hr)).symm
  have gv := (uniqueDiffWithinAt_Ici _).eq_deriv _ ((chain _ _ dg).congr_of_eventuallyEq
    eqg (eqg.eq_of_nhdsWithin self_mem_Ici)) (hasDerivWithinAt_id _ _)
  have av := nonzero_normal na gv (face_derivative da h0 (flat.mono fun _ h e => (h e).2.2))
    (face_derivative dg h0 fg)
  have eqa : (f ∘ atHeight c z) =ᶠ[𝓝[R₊] 0] fun r => A (j (atHeight c z r)).val :=
    (ca.eventually ea).mono fun _ h => h.symm
  have ad := (chain _ _ da).congr_of_eventuallyEq eqa (eqa.eq_of_nhdsWithin self_mem_Ici)
  have pos : 0 < fderiv ℝ A p.val v := by
    apply lt_of_le_of_ne _ av.symm
    have h := DGlue.slopeNonpos ad.neg (Eventually.of_forall fun r => by
      simp only [Pi.neg_apply,Function.comp_apply,atHeight_zero,hf.zero]
      exact neg_le_neg (hf.nonneg _))
    exact neg_nonpos.mp h
  refine transverse_bijective df.hasFDerivAt h0 ff dg fg (v := v) ?_
  have dg' : HasFDerivAt G (fderiv ℝ G p.val) (F p.val) := by rw [ff.self_of_nhds h0]; exact dg
  have de := chain _ _ (dg'.comp p.val df.hasFDerivAt)
  let s := fun r => (1-t)^2 * r + t^2 * f (atHeight c z r)
  have ds : HasDerivWithinAt s ((1-t)^2 * 1 + t^2 * (fderiv ℝ A p.val v)) R₊ 0 :=
    ((hasDerivWithinAt_id _ _).const_mul _).add (ad.const_mul _)
  have sc := ds.continuousWithinAt.tendsto
  have hc := ct.tendsto.comp ca
  rw [fixed c x hf] at hc
  have eq : s =ᶠ[𝓝[R₊] 0] fun r => (G ∘ F) (j (atHeight c z r)).val := by
    filter_upwards [small,ca.eventually ef,hc.eventually gc,
      sc (gt_mem_nhds (show s 0 < c.width by simpa [s,hf.zero] using c.pos))]
      with r hr er gr sr
    simp only [Function.comp_apply] at gr
    rw [Function.comp_apply,er,gr]
    unfold deform
    rw [read_time c x z hr]
    exact (read_time c x _ (show s r ∈ Ico 0 c.width from
      ⟨add_nonneg (mul_nonneg (sq_nonneg _) hr.1) (mul_nonneg (sq_nonneg _) (hf.nonneg _)),sr⟩)).symm
  apply ((uniqueDiffWithinAt_Ici _).eq_deriv _ (de.congr_of_eventuallyEq eq
    (eq.eq_of_nhdsWithin self_mem_Ici)) ds).trans_ne
  apply ne_of_gt
  by_cases ht : t = 0
  · simp [ht]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) zero_le_one)
      (mul_pos (sq_pos_of_ne_zero ht) pos)

lemma regular (hf : Defining c f) (z : L.X) (t : ℝ) :
    ∀ᶠ y in 𝓝 (i z), RegularAt W (deform c x f) t y := by
  have mc : i z ∈ range c.j := ⟨_,c.base z⟩
  have mb : i z ∈ boundary W.smooth := by
    rw [← c.base z]
    exact (c.inward _).mpr rfl
  obtain ⟨j,hj,hz,e⟩ := mb
  have hk : W.kind = ModelKind.halfSpace := by
    have aux : ∀ k, ∀ w ∈ BoundaryData.modelFace (n+1) k, k = ModelKind.halfSpace := by
      intro k w h
      cases k
      · rfl
      · exact False.elim h
    exact aux _ _ e
  have eq : BoundaryData.modelFace (n+1) W.kind = ModelData.halfSpaceFace (n+1) := by
    rw [hk]; rfl
  rw [eq] at e
  have face (w) (hw : w ∈ j.source) (h : (j w).val (Fin.last n) = 0) :
      w ∈ boundary W.smooth := ⟨j,hj,hw,by rw [eq]; exact h⟩
  obtain ⟨F,h⟩ := represents_of_plots (H := deform c x f) (M := W) (t := t) hj hz
    (by rw [fixed c x hf]; exact hz) (fun _ _ _ _ _ ev => plot c x hf z ev)
  have ns : Nice (fun y => F (t,y)) (j (i z)).val :=
    h.2.1.comp ((Nice.of_global contDiff_const).pair (Nice.of_global contDiff_id))
  have bi := invertible c x hf z t hj hz e face ns.diff (h.slice.mono fun _ h' => h'.2)
    (h.cont.comp (continuousAt_const.prodMk continuousAt_id))
  have hm := represents_model h (c.product.1.isOpen_range.mem_nhds mc)
    (fun s w hw hb => by obtain ⟨a,rfl⟩ := face_mem c hw hb; exact fixed c x hf s a) face
  have em : ModelData.modelSet (n+1) W.kind = ModelData.halfSpaceSet (n+1) := by
    rw [hk]; rfl
  simp only [em] at hm
  apply regular_near hj h bi
  simp only [em]
  exact track_sign h.2.1 bi e
    (hm.mono fun w he h0 => by rw [(he (le_of_eq h0.symm)).2 h0]; exact h0)
    (hm.mono fun w he h0 => (he h0).1)

/-- Invert the final germ by reversing the ambient equivalence of germs. -/
lemma adjust (hf : Defining c f) :
    ∃ g : W.X → W.X, IsDiffeomorphism W.smooth W.smooth g ∧
      EqOn g id (boundary W.smooth) ∧
      (∀ y ∈ boundary W.smooth, y ∉ range i → g =ᶠ[𝓝 y] id) ∧
      ∀ z, ∀ᶠ p in 𝓝 (z, (⟨0,le_rfl,c.pos⟩ : Ico (0:ℝ) c.width)),
        f (g (c.j p)) = p.2.val := by
  cases isEmpty_or_nonempty L.X with
  | inl he =>
    exact ⟨id,⟨smoothId W,id,smoothId W,fun _ => rfl,fun _ => rfl⟩,
      fun _ _ => rfl,fun _ _ _ => .rfl,fun z => isEmptyElim z⟩
  | inr he =>
    obtain ⟨a⟩ := he
    let H := deform c a f
    have base (t : ℝ) (y) (hy : y ∈ range i) : H t y = y := by
      obtain ⟨z,rfl⟩ := hy
      exact fixed c a hf _ _
    let := L.closed.1
    have ci : Continuous i := by
      rw [show i = fun z => c.j (z, ⟨0,le_rfl,c.pos⟩) from (funext c.base).symm]
      exact c.product.1.continuous.comp (continuous_id.prodMk continuous_const)
    have rel := extendRegular (W := W) H (isCompact_range ci) c.product.1.isOpen_range
      (by rintro t _ ⟨y,hy,rfl⟩; rw [base _ y hy]; obtain ⟨z,rfl⟩ := hy; exact ⟨_,c.base z⟩)
      (fun t y hy w hw eq => (base _ y hy).symm.trans (eq.trans (base _ w hw)))
      (by rintro t _ ⟨z,rfl⟩; exact regular c a hf z t)
    obtain ⟨g,hg,hs,eg⟩ := rel.symm
    have off (y) (hy : y ∈ boundary W.smooth) (h : y ∉ range i) : g =ᶠ[𝓝 y] id := by
      have hn : y ∉ closure {w | g w ≠ w} := fun e => h (face_mem c (hs e) hy)
      exact (isClosed_closure.isOpen_compl.eventually_mem hn).mono fun w hw => not_not.mp (fun h => hw (subset_closure h))
    have fix (y) (hy : y ∈ range i) : g y = y := by
      have e : g (H 1 y) = H 0 y := (eg y hy).eq_of_nhds
      rwa [base _ y hy,base _ y hy] at e
    refine ⟨g,hg,fun y hy => ?_,off,?_⟩
    · by_cases h : y ∈ range i
      · exact fix y h
      · exact (off y hy h).eq_of_nhds
    intro z
    have ez : i z ∈ range i := mem_range_self _
    have ct : Tendsto g (𝓝 (i z)) (𝓝 (i z)) := by
      simpa only [fix _ ez] using (hg.1 (i z)).1.tendsto
    have hct : Tendsto c.j (𝓝 (z, (⟨0,le_rfl,c.pos⟩ : Ico (0:ℝ) c.width))) (𝓝 (i z)) := by
      simpa only [c.base] using (c.product.1.continuous.continuousAt
        (x := (z, (⟨0,le_rfl,c.pos⟩ : Ico (0:ℝ) c.width)))).tendsto
    have cf : ContinuousAt f (i z) := by
      obtain ⟨j,hj,hz⟩ := W.smooth.smoothStructure.property.1.1 (i z)
      obtain ⟨A,hA,eA,_⟩ := hf.localChart z j hj hz
      have cj := continuous_subtype_val.continuousAt.comp (j.continuousAt hz)
      have ca := hA.diff.continuousAt.comp (f := Subtype.val ∘ j) cj
      exact ca.congr eA
    have tg := ct.comp hct
    filter_upwards [tg.eventually (eg _ ez),tg (c.product.1.isOpen_range.mem_nhds
      (show i z ∈ range c.j from ⟨_,c.base z⟩)),tg (cf (gt_mem_nhds
      (show f (i z) < c.width by rw [hf.zero]; exact c.pos)))] with p ep mp sp
    let y := g (c.j p)
    have hm : y ∈ range c.j := mp
    have h0 : H 0 y = y := by
      simp only [H,deform,sub_zero,one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
      rw [atHeight,dite_eq_left (readCollar c a y).2.property]
      exact readCollar_right c a hm
    have e : H 1 y = c.j p := by
      obtain ⟨b,hb,hl,_⟩ := hg.2
      exact Function.LeftInverse.injective (show Function.LeftInverse b g from hl)
        ((show g (H 1 y) = H 0 y from ep).trans h0)
    have hy : f y ∈ Ico 0 c.width := ⟨hf.nonneg _,sp⟩
    simp only [H,deform,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,one_pow,one_mul,zero_add,
      atHeight,dite_eq_left hy] at e
    exact congrArg (fun q => q.2.val) (c.product.1.injective e)
variable {B : Set W.X} {ks : List ℕ} {h : W.X → ℝ}

/-- Transport the actual critical point enumeration by the inverse map. -/
lemma pull (tr : transferType.{u,u}) (hb : B ⊆ boundary W.smooth)
    (hh : Good W B ks h) {g : W.X → W.X} (hg : IsDiffeomorphism W.smooth W.smooth g)
    (fix : EqOn g id (boundary W.smooth)) : Good W B ks (h ∘ g) := by
  obtain ⟨b,hs,hl,hr⟩ := hg.2
  let E : W.X ≃ₜ W.X := {
    toFun := g
    invFun := b
    left_inv := hl
    right_inv := hr
    continuous_toFun := continuous_iff_continuousAt.mpr fun y => (hg.1 y).1
    continuous_invFun := continuous_iff_continuousAt.mpr fun y => (hs y).1 }
  have op : openProduct (charts W.smooth) (charts W.smooth) g :=
    ⟨E.isOpenEmbedding,fun _ _ _ p t _ => DGlue.diffeoPlots hg p t⟩
  obtain ⟨⟨sm,nd⟩,bd,h0,h1,nc,r,mo,ix,ex⟩ := hh
  have ht (y : W.X) := tr (S := W.smooth) (T := W.smooth) (x := y) (g := h) op (sm (g y))
  have lvl {s : Set W.X} {l : ℝ} (hs : s ⊆ boundary W.smooth) (he : level h l = s) :
      level (h ∘ g) l = s := by
    ext y
    change g y ∈ level h l ↔ y ∈ s
    rw [he]
    constructor
    · intro hy
      have eq : g y = y := hl.injective (fix (hs hy))
      rwa [← eq]
    · intro hy
      rwa [show g y = y from fix (hs hy)]
  refine ⟨⟨fun y => (ht y).1,fun y hcy => (ht y).2.2.1.mpr (nd _ ((ht y).2.1.mp hcy))⟩,
    fun y => bd _,lvl hb h0,lvl sdiff_subset h1,?_,b ∘ r,?_,?_,?_⟩
  · intro y hy cy
    have e := (ht y).2.1.mp cy
    rw [show g y = y from fix hy] at e
    exact nc y hy e
  · rwa [show (h ∘ g) ∘ b ∘ r = h ∘ r from funext fun j => congrArg h (hr (r j))]
  · intro j
    apply (ht _).2.2.2 _ |>.mpr
    rw [Function.comp_apply,hr]
    exact ix j
  · intro y
    rw [(ht y).2.1,ex]
    constructor
    · rintro ⟨j,ej⟩
      exact ⟨j,(congrArg b ej).trans (hl y)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j,(hr _).symm⟩

lemma uniform {P : L.X × Ico (0:ℝ) c.width → Prop}
    (hp : ∀ z, ∀ᶠ p in 𝓝 (z, (⟨0,le_rfl,c.pos⟩ : Ico (0:ℝ) c.width)), P p) :
    ∃ ε : ℝ, 0 < ε ∧ ε < c.width ∧ ∀ p, p.2.val < ε → P p := by
  let := L.closed.1
  let o : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  have hu : ∀ᶠ s in 𝓝 o, ∀ z ∈ (univ : Set L.X), P (z,s) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact (continuous_swap.continuousAt (x := (o,z))).eventually (hp z)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min r (c.width/2),lt_min hr (half_pos c.pos),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self c.pos),?_⟩
  rintro ⟨z,s⟩ hs
  apply he (a := s) _ z (mem_univ z)
  change dist s.val (0:ℝ) < r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg s.property.1]
  exact hs.trans_le (min_le_left _ _)

lemma chart (hh : Good W B ks h) {y} (hy : y ∈ boundary W.smooth)
    (j : ModelChart (n+1) W.kind W.X) (hj : j ∈ W.smooth.smoothStructure.val)
    (hz : y ∈ j.source) :
    ∃ A : Euclidean (n+1) → ℝ, Nice A (j y).val ∧
      (∀ᶠ w in 𝓝 y, A (j w).val = h w) ∧ fderiv ℝ A (j y).val ≠ 0 := by
  obtain ⟨A,ha,ea⟩ := cutoff_nice (M := W) hj hh.1.1 hz
  refine ⟨A,ha,ea,fun e => hh.2.2.2.2.1 y hy ⟨j,A,⟨hj,hz,?_⟩,e⟩⟩
  obtain ⟨U,ho,hu,hs⟩ := ha
  exact ⟨U,ho,hu,hs,ea⟩

lemma upper (hh : Good W B ks h) (eq : range i = boundary W.smooth \ B) :
    Defining c (fun y => 1 - h y) := by
  refine ⟨fun y => sub_nonneg.mpr (hh.2.1 y).2,?_,?_⟩
  · intro z
    have e : i z ∈ level h 1 := by rw [hh.2.2.2.1,← eq]; exact mem_range_self _
    exact sub_eq_zero.mpr (Eq.symm e)
  intro z j hj hz
  have hy : i z ∈ boundary W.smooth := (eq ▸ mem_range_self (f := i) z : i z ∈ boundary W.smooth \ B).1
  obtain ⟨A,ha,ea,na⟩ := chart hh hy j hj hz
  refine ⟨fun w => 1 - A w,?_,ea.mono fun w e => congrArg (1 - ·) e,?_⟩
  · obtain ⟨U,ho,hu,hs⟩ := ha
    exact ⟨U,ho,hu,contDiffOn_const.sub hs⟩
  · rw [(ha.diff.hasFDerivAt.const_sub (1:ℝ)).fderiv]
    exact neg_ne_zero.mpr na

end Ends
open Ends

theorem normalize_conditional (tr : transferType.{u,u}) : normalizeType.{u} := by
  intro d W B ks L F U st eq
  obtain ⟨h,hh⟩ := st.2.2.2
  obtain ⟨g,hg,fix,_,he⟩ := adjust U (upper U hh eq)
  obtain ⟨ε,hε,hlt,hu⟩ := uniform U he
  refine ⟨h ∘ g,pull tr st.2.1 hh hg fix,ε,hε,hlt,fun p hp => ?_⟩
  change h (g (U.j p)) = 1 - p.2.val
  rw [← hu p hp,sub_sub_cancel]

lemma Ends.complement {d : ℕ} {L M : Closed.{u} d} (C : Cobordism L M) :
    range C.outgoing.map = boundary C.W.smooth \ range C.incoming.map := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(C.outgoing.incl z).property,?_⟩
    rintro ⟨x,e⟩
    exact disjoint_left.mp C.separate (mem_range_self x) ⟨z,Subtype.ext e.symm⟩
  · rintro ⟨hy,h⟩
    have hmem : (⟨y,hy⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases hmem with ⟨x,e⟩ | ⟨z,e⟩
    · exact (h ⟨x,congrArg Subtype.val e⟩).elim
    · exact ⟨z,congrArg Subtype.val e⟩

theorem realize_conditional (tr : transferType.{u,u}) (reg : regular_of_no_criticalType.{u}) :
    realizeType.{u} := by
  intro d L M C D ks st
  have eq := Ends.complement C
  obtain ⟨h,hh,r,hr,hR,er⟩ := normalize_conditional tr C.outgoing D.right st eq
  have low : Defining D.left h := by
    refine ⟨fun y => (hh.2.1 y).1,?_,?_⟩
    · intro x
      change C.incoming.map x ∈ level h 0
      rw [hh.2.2.1]
      exact mem_range_self _
    · intro x
      exact chart hh (st.2.1 (mem_range_self x))
  obtain ⟨g,hg,fix,off,he⟩ := adjust D.left low
  obtain ⟨l,hl,hL,el⟩ := uniform D.left he
  have preserve (z : M.X) :
      ∀ᶠ p in 𝓝 (z,(⟨0,le_rfl,D.right.pos⟩ : Ico (0:ℝ) D.right.width)),
        g (D.right.j p) = D.right.j p := by
    have hz : C.outgoing.map z ∈ boundary C.W.smooth \ range C.incoming.map := by
      rw [← eq]
      exact mem_range_self _
    have ez := off _ hz.1 hz.2
    rw [← D.right.base z] at ez
    exact D.right.product.1.continuous.continuousAt.eventually ez
  obtain ⟨s,hs,_,es⟩ := uniform D.right preserve
  obtain ⟨hm,bd,h0,h1,nc,crit⟩ := pull tr st.2.1 hh hg fix
  refine ⟨h ∘ g,hm,bd,h0,h1.trans eq.symm,reg hm.1 0 ?_,reg hm.1 1 ?_,?_,crit⟩
  · intro y ey
    exact nc y (st.2.1 (show y ∈ range C.incoming.map by rw [← h0]; exact ey))
  · intro y ey
    have hy : y ∈ level (h ∘ g) 1 := ey
    rw [h1] at hy
    exact nc y hy.1
  · refine ⟨min l (min r s),lt_min hl (lt_min hr hs),
      lt_of_le_of_lt (min_le_left _ _) hL,
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) hR,
      fun p hp => el p (lt_min_iff.mp hp).1,?_⟩
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp (lt_min_iff.mp hp).2
    rw [Function.comp_apply,es p hp₂,er p hp₁]

end JointTopology.TraceMorse

universe v8_closure_24789226f1485ae4_u0
theorem _root_.«JointTopology».«TraceMorse».«normalize» : _root_.«JointTopology».«TraceMorse».«EndContracts».«normalizeType».{v8_closure_24789226f1485ae4_u0} :=
  @_root_.«JointTopology».«TraceMorse».«normalize_conditional».{v8_closure_24789226f1485ae4_u0} (@_root_.«JointTopology».«TraceMorse».«transfer».{v8_closure_24789226f1485ae4_u0, v8_closure_24789226f1485ae4_u0})
theorem _root_.«JointTopology».«TraceMorse».«outgoing» : _root_.«JointTopology».«TraceMorse».«EndContracts».«outgoingType».{v8_closure_24789226f1485ae4_u0} :=
  @_root_.«JointTopology».«TraceMorse».«outgoing_conditional».{v8_closure_24789226f1485ae4_u0} (@_root_.«JointTopology».«TraceMorse».«collar_plot».{v8_closure_24789226f1485ae4_u0})
theorem _root_.«JointTopology».«TraceMorse».«realize» : _root_.«JointTopology».«TraceMorse».«EndContracts».«realizeType».{v8_closure_24789226f1485ae4_u0} :=
  @_root_.«JointTopology».«TraceMorse».«realize_conditional».{v8_closure_24789226f1485ae4_u0} (@_root_.«JointTopology».«TraceMorse».«transfer».{v8_closure_24789226f1485ae4_u0, v8_closure_24789226f1485ae4_u0}) (@_root_.«JointTopology».«TraceMorse».«regular_of_no_critical».{v8_closure_24789226f1485ae4_u0})
