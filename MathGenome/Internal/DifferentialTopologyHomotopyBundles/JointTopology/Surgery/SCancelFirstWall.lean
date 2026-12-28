import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstWall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFaceExtension
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds Domain
open CancelData (Point Width H P Y)
open FramedFilling Radial RimCoordinates.Reduction
open scoped ContDiff
universe u
namespace Wall
variable {k q : ℕ}

private lemma extendHeight (ext : Patching.extendFacesType)
    {K V : Set (Point k q)} {g : Point k q → Point k q}
    (hk : IsCompact K) (hk0 : K ⊆ {x | x.2.1 = 0}) (ho : IsOpen V) (hs : K ⊆ V)
    (hd : ContDiffOn ℝ ∞ g V) (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ g x))
    (hf : ∀ x ∈ V, x.2.1 = 0 → g x = x)
    (hn : ∀ x ∈ V, x.2.1 ≤ 0 → (g x).2.1 ≤ 0)
    (hp : ∀ x ∈ V, 0 ≤ x.2.1 → 0 ≤ (g x).2.1) :
    ∃ T : Point k q ≃ₜ Point k q, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ T.symm ∧
      tsupport (fun x => T x - x) ⊆ V ∧ (∀ x, x.2.1 ≤ 0 ↔ (T x).2.1 ≤ 0) ∧
      (∀ x, g x = x → T x = x) ∧ ∀ x ∈ K, T =ᶠ[𝓝 x] g := by
  let W := V ∩ {x | (g x).2.1 = 0 → g x = x}
  have hw : K ⊆ interior W := by
    intro x hx
    obtain ⟨j,hj,he,_⟩ := Surgery.Radial.smoothInverse ho hd (hs hx) (hi x hx)
    have inj : InjOn g j.source := he ▸ j.injOn
    have hc := (hd.contDiffAt (ho.mem_nhds (hs hx))).continuousAt
    have hm : g x ∈ V ∩ j.source := by rw [hf x (hs hx) (hk0 hx)]; exact ⟨hs hx,hj⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.eventually_mem (hs hx), j.open_source.eventually_mem hj,
      hc.eventually ((ho.inter j.open_source).eventually_mem hm)] with y hy hyj hgy
    exact ⟨hy,fun h => inj hgy.2 hyj (hf _ hgy.1 h)⟩
  let l : Unit → Point k q →L[ℝ] ℝ := fun _ =>
    (ContinuousLinearMap.fst ℝ ℝ (HandleData.V q)).comp
      (ContinuousLinearMap.snd ℝ (HandleData.V k) (ℝ × HandleData.V q))
  have sub : interior W ⊆ V := interior_subset.trans inter_subset_left
  have signs (x) (hx : x ∈ interior W) : Patching.sameFaces l x (g x) := by
    have fix : (g x).2.1 = 0 → g x = x := (interior_subset hx : x ∈ W).2
    intro i
    change (0 ≤ x.2.1 ↔ 0 ≤ (g x).2.1) ∧ (x.2.1 ≤ 0 ↔ (g x).2.1 ≤ 0)
    refine ⟨⟨hp x (sub hx),fun h => ?_⟩,⟨hn x (sub hx),fun h => ?_⟩⟩
    · by_contra! h'
      rw [fix (le_antisymm (hn x (sub hx) h'.le) h)] at h
      exact h'.not_ge h
    · by_contra! h'
      rw [fix (le_antisymm h (hp x (sub hx) h'.le))] at h
      exact h'.not_ge h
  obtain ⟨T,d,i,s,t,f,a⟩ := ext l hk ho hs (fun _ h _ => hk0 h) isOpen_interior hw
    (hd.mono sub) hi (fun x h z => hf x (sub h) (z ())) signs
  exact ⟨T,d,i,s,fun x => (t x ()).2,f,a⟩

private def half (T : Point k q ≃ₜ Point k q)
    (sg : ∀ x, x.2.1 ≤ 0 ↔ (T x).2.1 ≤ 0)
    (fix : ∀ x, x.2.1 = 0 → T x = x) : Point k q ≃ₜ Point k q where
  toFun x := if x.2.1 ≤ 0 then x else T x
  invFun x := if x.2.1 ≤ 0 then x else T.symm x
  left_inv := by
    intro x
    by_cases h : x.2.1 ≤ 0
    · simp [h]
    simp [h,mt (sg x).mpr h]
  right_inv := by
    intro x
    by_cases h : x.2.1 ≤ 0
    · simp [h]
    have e := sg (T.symm x)
    rw [T.apply_symm_apply] at e
    simp [h,mt e.mp h]
  continuous_toFun := continuous_id.if_le T.continuous continuous_snd.fst continuous_const
    (fun x h => (fix x h).symm)
  continuous_invFun := continuous_id.if_le T.symm.continuous continuous_snd.fst continuous_const
    (fun x h => T.injective ((fix x h).trans (T.apply_symm_apply x).symm))

variable {d : ℕ} [NeZero k] [NeZero q]
  {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  {e : Width} {c : Collared C}

private lemma globalize (T : Point k q ≃ₜ Point k q)
    {U : Set (Point k q)} (hc : IsCompact U) (hm : U ⊆ w.main)
    (off : ∀ x ∉ U, T x = x) :
    ∃ J : G.Z ≃ₜ G.Z, (∀ x : w.main, ∃ y : w.main, J (G.chart x) = G.chart y ∧
      y.val = T x.val) ∧ ∀ z ∉ G.chart '' {x : w.main | x.val ∈ U}, J =ᶠ[𝓝 z] id := by
  have inv (x) : x ∈ w.main ↔ T x ∈ w.main := by
    constructor
    · intro h
      by_contra hn
      exact hn ((T.injective (off (T x) (mt (@hm _) hn))).symm ▸ h)
    intro h
    by_contra hn
    exact hn (off x (mt (@hm _) hn) ▸ h)
  let t := T.subtype inv
  have fix (x : w.main) (hx : x.val ∉ U) : t x = x := Subtype.ext (off _ hx)
  have closed : IsClosed (G.chart '' {x : w.main | x.val ∈ U}) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ G.chartOpen.continuous
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {x : w.main | x.val ∈ U} = U :=
      Set.ext fun x => ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨⟨x,hm h⟩,h,rfl⟩⟩
    rwa [he]
  have germ (f : w.main ≃ₜ w.main) (hf : ∀ x : w.main, x.val ∉ U → f x = x)
      (z) (hz : z ∉ G.chart '' {x : w.main | x.val ∈ U}) : extend G f =ᶠ[𝓝 z] id := by
    filter_upwards [closed.isOpen_compl.eventually_mem hz] with y hy
    by_cases h : y ∈ range G.chart
    · obtain ⟨x,rfl⟩ := h
      rw [extend_chart,hf x (fun h => hy ⟨x,h,rfl⟩)]
      rfl
    exact outside_chart G f h
  have cont (f : w.main ≃ₜ w.main) (hf : ∀ x : w.main, x.val ∉ U → f x = x) :
      Continuous (extend G f) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z ∈ range G.chart
    · obtain ⟨x,rfl⟩ := h
      rw [ContinuousAt,← G.chartOpen.map_nhds_eq,tendsto_map'_iff]
      simp only [Function.comp_def,extend_chart]
      exact (G.chartOpen.continuous.comp f.continuous).continuousAt
    exact continuousAt_id.congr (germ f hf z (fun hy => h (image_subset_range _ _ hy))).symm
  let J : G.Z ≃ₜ G.Z :=
    { toFun := extend G t
      invFun := extend G t.symm
      left_inv := extend_left G t
      right_inv := extend_left G t.symm
      continuous_toFun := cont t fix
      continuous_invFun := cont t.symm fun x h =>
        t.injective ((t.apply_symm_apply x).trans (fix x h).symm) }
  exact ⟨J,fun x => ⟨t x,extend_chart G t x,rfl⟩,germ t fix⟩

private lemma plotChange {J : G.Z ≃ₜ G.Z} {T : Point k q ≃ₜ Point k q}
    (hd : ContDiff ℝ ∞ T) (hi : ContDiff ℝ ∞ T.symm)
    (eq : ∀ x : w.main, 0 < x.val.2.1 → ∃ y : w.main,
      J (G.chart x) = G.chart y ∧ y.val = T x.val)
    {m : ℕ} {s : Set (ModelData.Euclidean m)} {f : s → G.Z} {z : s}
    (hc : ContinuousAt f z) (x : w.main) (hx : f z = G.chart x) (hp : 0 < x.val.2.1) :
    plots G s f z ↔ plots G s (J ∘ f) z := by
  let g := J ∘ f
  have hg : ContinuousAt g z := J.continuous.continuousAt.comp hc
  have hm : f z ∈ (modelRead G).source := by rw [model_source,hx]; exact mem_range_self _
  have hm' : g z ∈ (modelRead G).source := by
    obtain ⟨y,hy,_⟩ := eq x hp
    rw [model_source]
    exact ⟨y,by rw [← hy,← hx]; rfl⟩
  have pos : ∀ᶠ y in 𝓝 z, 0 < (modelRead G (f y)).val.2.1 := by
    have h := ((modelRead G).continuousAt hm).comp hc
    apply (continuous_subtype_val.continuousAt.comp h).snd.fst.eventually (lt_mem_nhds ?_)
    simp only [Function.comp_apply,hx,model_chart,hp]
  have he : (fun y => (modelRead G (g y)).val) =ᶠ[𝓝 z]
      T ∘ (fun y => (modelRead G (f y)).val) := by
    filter_upwards [pos,hc.eventually ((modelRead G).open_source.eventually_mem hm)] with y hy hm
    obtain ⟨a,ha,ha'⟩ := eq _ hy
    rw [model_inv G hm] at ha
    change (modelRead G (J (f y))).val = _
    rw [ha,model_chart]
    exact ha'
  have iff : Good z (fun y => (modelRead G (f y)).val) ↔
      Good z (fun y => (modelRead G (g y)).val) := by
    rw [goodCongr he]
    refine ⟨fun h => goodMap h _ hd,fun h => ?_⟩
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using goodMap h _ hi
  exact ⟨fun h => ⟨hg,fun _ => iff.mp (h.2.1 hm),
      fun ho => (overlap_test G hg hm' ho).mp (iff.mp (h.2.1 hm))⟩,
    fun h => ⟨hc,fun _ => iff.mpr (h.2.1 hm'),
      fun ho => (overlap_test G hc hm ho).mp (iff.mpr (h.2.1 hm'))⟩⟩

end Wall
open Wall

set_option maxHeartbeats 1600000 in
theorem finishWall_conditional (ext : Patching.extendFacesType) : finishWallType.{u} := by
  intro d k q ik iq A L M C D a N S p B w G e c _ R repair
  obtain ⟨axis,disk,K,V,g,hk,hk0,ho,hb,hs,hv,hd,hmap,hi,hf,hn,hp,stat,base,F,fp,fo,test⟩ := repair
  obtain ⟨T,dt,di,supp,sg,fixed,localEq⟩ := extendHeight ext hk hk0 ho hs hd hi hf hn hp
  let U := tsupport (fun x => T x - x)
  have uc : IsCompact U := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_tsupport _,hb.subset supp⟩
  have room (x) (h : x ∈ U) : x ∈ w.main ∧ 0 < H p.r e x := hv (subset_closure (supp h))
  have off (x) (h : x ∉ U) : T x = x := by
    by_contra he
    exact h (subset_tsupport _ (show T x - x ≠ 0 from sub_ne_zero.mpr he))
  have zero (x) (h : x.2.1 = 0) : T x = x := by
    by_cases hx : x ∈ U
    · exact fixed x (hf x (supp hx) h)
    exact off x hx
  let t := half T sg zero
  have act (x) : t x = if x.2.1 ≤ 0 then x else T x := rfl
  have still (x) (hx : T x = x) : t x = x := by rw [act,hx,ite_self]
  obtain ⟨J,chart,germ⟩ := globalize G t uc (fun x h => (room x h).1)
    (fun x hx => still x (off x hx))
  have jfix (x : w.main) (hx : t x.val = x.val) : J (G.chart x) = G.chart x := by
    obtain ⟨y,hy,he⟩ := chart x
    exact hy.trans (congrArg G.chart (Subtype.ext (he.trans hx)))
  have low (z) (hz : height G z ≤ 0) : J z = z := by
    by_cases h : z ∈ range G.chart
    · obtain ⟨x,rfl⟩ := h
      rw [height_chart] at hz
      exact jfix x ((act _).trans (ite_eq_left hz))
    exact (germ z (fun hy => h (image_subset_range _ _ hy))).eq_of_nhds
  have outside (z) (hz : z ∉ region G e) : J z = z := by
    apply (germ z ?_).eq_of_nhds
    rintro ⟨x,hx,rfl⟩
    exact hz ((region_chart G e x).mpr (room _ hx).2.le)
  have inv (z) : z ∈ region G e ↔ J z ∈ region G e := by
    constructor
    · intro h
      by_contra hn
      exact hn ((J.injective (outside _ hn)).symm ▸ h)
    intro h
    by_contra hn
    exact hn (outside z hn ▸ h)
  let j := J.subtype inv
  let put := R.put ∘ J
  have emb : IsOpenEmbedding ((region G e).domRestrict put) :=
    R.emb.comp j.isOpenEmbedding
  refine ⟨R.push,R.fixed,R.smooth,put,⟨emb,?_⟩,?_,?_,?_,?_⟩
  case refine_2 =>
    have eq : J '' region G e = region G e := by
      ext y
      obtain ⟨x,rfl⟩ := J.surjective y
      rw [J.injective.mem_set_image,inv x]
    unfold put
    rw [image_comp,eq,R.image]
  case refine_3 =>
    intro x hx
    rw [R.overlap x hx]
    change _ = R.put (J _)
    rw [low]
    rw [inward,height_old]
    exact mul_nonpos_of_nonpos_of_nonneg (scale_neg (w := w) c.right).le x.2.property.1
  case refine_4 =>
    intro x hz hy hh hl y ha
    change R.put (J _) = _
    rw [jfix x (still _ (off _ (fun h => (room _ h).2.ne' hh)))]
    exact axis x hz hy hh hl y ha
  case refine_5 =>
    intro b hl hz x hx
    change R.put (J _) = _
    rw [low _ (by rw [height_chart,hx])]
    exact disk b hl hz x hx
  intro z n s f b hfb
  by_cases hc : ContinuousAt f b
  swap
  · refine iff_of_false (fun h => hc (IsInducing.subtypeVal.continuousAt_iff.mpr h.1))
      (fun h => hc (emb.isInducing.continuousAt_iff.mpr h.1))
  have hval : ContinuousAt (Subtype.val ∘ f) b := continuous_subtype_val.continuousAt.comp hc
  have compare (A' : G.Z → D.W.X)
      (matchA : matchesAt (fun s f z => plots G s (Subtype.val ∘ f) z) (charts D.W.smooth)
        ((region G e).domRestrict A') z)
      (eq : A' =ᶠ[𝓝 z.val] put) :
      plots G s (Subtype.val ∘ f) b ↔ charts D.W.smooth s ((region G e).domRestrict put ∘ f) b := by
    refine (matchA n s f b hfb).trans (DGlue.chartsCongr D.W.smooth ?_)
    rw [← hfb] at eq
    exact hval.eventually eq
  have liftEq (x : w.main) (hx : G.chart x = z.val) (A' : G.Z → D.W.X)
      (eq : ∀ᶠ y in 𝓝 x, A' (G.chart y) = put (G.chart y)) :
      A' =ᶠ[𝓝 z.val] put := by
    rw [← hx,← G.chartOpen.map_nhds_eq]
    exact eq
  by_cases defect : z.val ∈ G.chart '' {x : w.main | x.val ∈ K}
  · obtain ⟨x,hx,he⟩ := defect
    obtain ⟨hm,hz,hmch⟩ := test x.val hx
    have ez : (⟨G.chart ⟨x.val,hm⟩,hz⟩ : region G e) = z := Subtype.ext he
    rw [ez] at hmch
    apply compare F hmch
    apply liftEq x he
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((ho.eventually_mem (hs hx)).and (localEq _ hx))] with y hy
    by_cases h : 0 < y.val.2.1
    · obtain ⟨a,ha,ha'⟩ := chart y
      rw [act,ite_eq_right h.not_ge,hy.2] at ha'
      have hm' := (hmap hy.1).1
      rw [fp y hy.1 h hm',show put = R.put ∘ J from rfl,Function.comp_apply,ha,show a = ⟨g y.val,hm'⟩ from Subtype.ext ha']
    have away : G.chart y ∉ G.chart '' {a : w.main | a.val ∈ V ∧ 0 < a.val.2.1} := by
      rw [G.chartOpen.injective.mem_set_image]
      exact fun hy => h hy.2
    rw [fo _ away,show put = R.put ∘ J from rfl,Function.comp_apply,low _ (by rw [height_chart]; exact le_of_not_gt h)]
  by_cases inside : z.val ∈ G.chart '' {x : w.main | x.val ∈ U}
  swap
  · exact compare R.put (base z defect) ((germ _ inside).symm.fun_comp R.put)
  obtain ⟨x,hx,he⟩ := inside
  by_cases pos : 0 < x.val.2.1
  · have above (y : w.main) (hy : 0 < y.val.2.1) :
        ∃ a : w.main, J (G.chart y) = G.chart a ∧ a.val = T y.val := by
      obtain ⟨a,ha,ha'⟩ := chart y
      rw [act,ite_eq_right hy.not_ge] at ha'
      exact ⟨a,ha,ha'⟩
    have hj : 0 < height G (J z.val) := by
      obtain ⟨a,ha,ha'⟩ := above x pos
      rw [← he,ha,height_chart,ha']
      exact lt_of_not_ge (mt (sg _).mpr pos.not_ge)
    have away : (j z).val ∉ G.chart '' {a : w.main | a.val ∈ K} := by
      rintro ⟨a,ha,ha'⟩
      change G.chart a = J z.val at ha'
      rw [← ha',height_chart,show a.val.2.1 = 0 from hk0 ha] at hj
      exact lt_irrefl _ hj
    have eq : (Subtype.val ∘ f) b = G.chart x := by rw [Function.comp_apply,hfb,he]
    exact (plotChange G dt di above hval x eq pos).trans
      (base (j z) away n s (j ∘ f) b (congrArg j hfb))
  apply compare R.put (base z defect)
  apply liftEq x he
  have stationary : ∀ᶠ y in 𝓝 x, t y.val = y.val := by
    rcases (le_of_not_gt pos).eq_or_lt with h|h
    · have nk : x.val ∉ K := fun h => defect ⟨x,h,he⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (stat _ (supp hx) h nk)] with y hy
      exact still _ (fixed _ hy)
    filter_upwards [continuous_subtype_val.snd.fst.continuousAt.eventually
      (gt_mem_nhds h)] with y hy
    exact (act _).trans (ite_eq_left (le_of_lt hy))
  filter_upwards [stationary] with y hy
  rw [show put = R.put ∘ J from rfl,Function.comp_apply,jfix y hy]

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

universe v8_closure_4aa39a82955c49b2_u0
theorem _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«finishWall» : _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«finishWallType».{v8_closure_4aa39a82955c49b2_u0} :=
  @_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«finishWall_conditional».{v8_closure_4aa39a82955c49b2_u0} (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«Patching».«extend_faces»)
