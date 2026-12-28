import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleDomains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds SliceStructures SliceData
open MorseData HandleData HandleBlock Set Filter Topology
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M} {ε d : ℝ}
  {L : LocalModel S f p k q} {A : Set M}
set_option maxHeartbeats 800000
namespace Domains

def Good (S : Manifold n a M) {b : ModelKind} (c : ModelChart n b A) : Prop :=
  ∀ x ∈ c.source, ∀ e ∈ S.smoothStructure.val, x.val ∈ e.source →
    ChartContDiffAt ⊤ c e Subtype.val x ∧
    LocalCoordinateExtension ⊤ (fun y : A => (e y.val).val) (fun y => (c y).val) x

lemma transition {b b' : ModelKind} {c : ModelChart n b A} {c' : ModelChart n b' A}
    (hc : Good S c) (hc' : Good S c') (x : A) (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    ChartContDiffAt ⊤ c c' id x := by
  obtain ⟨e,he,hy⟩ := S.smoothStructure.property.1.1 x.val
  exact LocalCoordinateExtension.comp (hc' x hx' e he hy).2 (hc x hx e he hy).1

lemma build (hcl : frontier A ⊆ A)
    (h : ∀ x : A, ∃ (b : ModelKind) (c : ModelChart n b A), Good S c ∧ x ∈ c.source ∧
      ((c x).val ∈ modelFace n b ↔ x.val ∈ boundary S ∨ x.val ∈ frontier A)) :
    Nonempty (Domain S A) := by
  let B := {c : ModelChart n .halfSpace A | Good S c}
  have ha : IsContDiffAtlas ⊤ B := by
    refine ⟨?_, fun c hc e he => contDiffCompatible_of_germs (transition hc he) (transition he hc)⟩
    intro x
    obtain ⟨b,c,hc,hx,_⟩ := h x
    obtain ⟨e,he,hr⟩ := model_refinement (a := .halfSpace) c (by cases b <;> simp) x hx
    refine ⟨e,?_,he⟩
    intro y hy j hj hjy
    obtain ⟨hy',h₁,h₂⟩ := hr y hy
    obtain ⟨h₃,h₄⟩ := hc y hy' j hj hjy
    exact ⟨LocalCoordinateExtension.comp h₃ h₁,LocalCoordinateExtension.comp h₂ h₄⟩
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let T : Manifold n .halfSpace A := {
    topologicalManifold := ⟨inferInstance, inferInstance, _, ha.1⟩
    smoothStructure := ⟨_, maximalExtension_isMaximal ha⟩ }
  have compat {b} {c : ModelChart n b A} (hc : Good S c) : CompatibleChart T c :=
    compatibleChart_of_generating_atlas T B ha.1 rfl c fun e he y hy hy' =>
      ⟨transition hc he y hy hy',transition he hc y hy' hy⟩
  have hb (x : A) : x ∈ boundary T ↔ x.val ∈ boundary S ∨ x.val ∈ frontier A := by
    obtain ⟨b,c,hc,hx,hb⟩ := h x
    exact (RegularDomains.boundary_iff_compatible_chart T c (compat hc) x hx).trans hb
  refine ⟨⟨⟨A,.halfSpace,T⟩,Subtype.val,IsEmbedding.subtypeVal,Subtype.range_val,?_,?_⟩⟩
  · intro z m s g x _
    obtain ⟨c,hc,hx⟩ := ha.1 (g x)
    have hct : c ∈ T.smoothStructure.val := subset_maximalExtension ha hc
    have hg : Good S c := hc
    constructor
    · rintro ⟨hcont,hplot⟩
      refine ⟨continuousAt_subtype_val.comp hcont,?_⟩
      intro e he hy
      have h1 := LocalCoordinateExtension.precomp (hg _ hx e he hy).1 hcont rfl
      exact LocalCoordinateExtension.comp h1 (hplot c hct hx)
    · rintro ⟨hcont,hplot⟩
      have ht : ContinuousAt g x := IsInducing.subtypeVal.continuousAt_iff.mpr hcont
      refine ⟨ht,?_⟩
      intro j hj hjx
      obtain ⟨e,he,hy⟩ := S.smoothStructure.property.1.1 (g x).val
      exact LocalCoordinateExtension.comp
        (LocalCoordinateExtension.precomp ((compat hg) j hj _ hx hjx).1 ht rfl)
        (LocalCoordinateExtension.comp
          (LocalCoordinateExtension.precomp (hg _ hx e he hy).2 ht rfl) (hplot e he hy))
  · change Subtype.val '' boundary T = _
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((hb x).mp hx).imp_left (fun h => ⟨x.property,h⟩)
    · rintro (⟨hy,hy'⟩|hy)
      · exact ⟨⟨y,hy⟩,(hb _).mpr (.inl hy'),rfl⟩
      · exact ⟨⟨y,hcl hy⟩,(hb _).mpr (.inr hy),rfl⟩

lemma interiorChart (S : Manifold n a M) (x : A) (hi : x.val ∈ interior A) :
    ∃ c : ModelChart n a A, Good S c ∧ x ∈ c.source ∧
      ((c x).val ∈ modelFace n a ↔ x.val ∈ boundary S ∨ x.val ∈ frontier A) := by
  classical
  let j : M → A := fun y => if h : y ∈ A then ⟨y,h⟩ else x
  have hj (y : M) (hy : y ∈ A) : (j y).val = y := by simp [j,hy]
  let i : OpenPartialHomeomorph A M := {
    toFun := Subtype.val
    invFun := j
    source := Subtype.val ⁻¹' interior A
    target := interior A
    map_source' := fun _ h => h
    map_target' := fun y h => by change (j y).val ∈ interior A; rwa [hj y (interior_subset h)]
    left_inv' := fun y _ => Subtype.ext (hj _ y.property)
    right_inv' := fun y h => hj y (interior_subset h)
    open_source := isOpen_interior.preimage continuous_subtype_val
    open_target := isOpen_interior
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr (fun y hy => hj y (interior_subset hy))) }
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
  refine ⟨i.trans c,?_,⟨hi,hx⟩,?_⟩
  · intro y hy e he he'
    have hy' : y.val ∈ c.source := hy.2
    exact ⟨LocalCoordinateExtension.precomp
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc e he) hy' he')
      continuousAt_subtype_val rfl, LocalCoordinateExtension.precomp
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he c hc) he' hy')
      continuousAt_subtype_val rfl⟩
  · rw [or_iff_left (show x.val ∉ frontier A from fun h => h.2 hi)]
    exact (intrinsicBoundary_iff_chart S c hc x.val hx).symm

def Regular (S : Manifold n a M) (A : Set M) (x : M) : Prop :=
  ∃ (e : ModelChart n a M) (F : Euclidean n → ℝ), e ∈ S.smoothStructure.val ∧
    x ∈ e.source ∧ (∃ U ∈ 𝓝 (e x).val, ContDiffOn ℝ ∞ F U) ∧ F (e x).val = 0 ∧
    fderiv ℝ F (e x).val ≠ 0 ∧ ∀ᶠ z in 𝓝 x, z ∈ A ↔ F (e z).val ≤ 0

lemma domain (hcl : frontier A ⊆ A)
    (h : ∀ x ∈ frontier A, x ∉ boundary S ∧ Regular S A x) : Nonempty (Domain S A) := by
  apply build hcl
  intro x
  by_cases hi : x.val ∈ interior A
  · exact ⟨a,interiorChart S x hi⟩
  have hx : x.val ∈ frontier A := ⟨subset_closure x.property,hi⟩
  obtain ⟨hb,e,F,he,hxe,hF,hz,hD,hm⟩ := h _ hx
  have hxi : (e x.val).val ∈ interior (modelSet n a) := by
    by_contra hn
    exact hb ((intrinsicBoundary_iff_chart S e he _ hxe).mpr
      ((mem_modelFace_iff_not_mem_interior _).mpr hn))
  obtain ⟨U,hU,hFU⟩ := hF
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp hm
  cases n with
  | zero =>
    obtain ⟨i,_⟩ := RegularDomains.exists_nonzero_coordinate _ hD
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨R,hxR,hR,hRi,hr⟩ := RegularDomains.euclidean_defining_coordinate F
      (interior U) isOpen_interior (hFU.mono interior_subset) _ (mem_interior_iff_mem_nhds.mpr hU) hD
    let d₀ : ModelChart (n+1) .euclidean M :=
      ((InteriorInverse.ambientChart e).trans R).transHomeomorph
        (Homeomorph.Set.univ (Euclidean (n+1))).symm
    let d := d₀.restrOpen V ho
    have hd : CompatibleChart S d := RegularDomains.compatibleChart_restrOpen S d₀
      (RegularDomains.compatible_changed_chart S e he R hR hRi) V ho
    have hxd : x.val ∈ d.source := ⟨⟨⟨hxe,hxi⟩,hxR⟩,hxV⟩
    have hs : IsSliceChart A (n+1) .halfSpace d := by
      apply RegularDomains.isSliceChart_of_mem_iff d le_rfl (fun _ => Nat.succ_pos _)
      intro y hy
      rw [coordinateSlice_full]
      change y ∈ A ↔ 0 ≤ R (e y).val (Fin.last n)
      rw [hr (e y).val hy.1.2,neg_nonneg]
      exact hV hy.2
    let hn : Nonempty {p : A // p.val ∈ d.source} := ⟨⟨x,hxd⟩⟩
    let c := restrictedSliceChart d hs hn
    refine ⟨.halfSpace,c,?_,hxd,?_⟩
    · intro y hy j hj hjy
      obtain ⟨h₁,h₂⟩ := hd j hj y.val hy hjy
      have h₃ := LocalCoordinateExtension.precomp h₁ (continuousAt_subtype_val (x := y)) rfl
      have h₄ := LocalCoordinateExtension.precomp h₂ (continuousAt_subtype_val (x := y)) rfl
      exact ⟨LocalCoordinateExtension.comp h₃ (restrictedSliceChart_inclusion d hs hn y hy),
        LocalCoordinateExtension.comp (restrictedSliceChart_projection d hs hn y hy) h₄⟩
    · refine iff_of_true ?_ (.inr hx)
      have hv : (c x).val = (d x.val).val := by
        rw [(restrictedSliceChart_isSliceRestriction d hs hn).2.2 x hxd,
          RegularDomains.full_sliceProjection sliceProjection_embedding]
      rw [hv]
      change R (e x.val).val (Fin.last n) = 0
      rw [hr _ hxR,hz,neg_zero]

lemma height (hf : IsSmoothReal S f) {x : M} (hn : ¬ IsCritical S f x)
    {t : ℝ} (hx : f x = t) (hm : ∀ᶠ y in 𝓝 x, y ∈ A ↔ f y ≤ t) : Regular S A x := by
  obtain ⟨c,g,hg⟩ := HandleBlock.extension hf x
  have hd : fderiv ℝ g (c x).val ≠ 0 := fun h => hn ⟨c,g,hg,h⟩
  obtain ⟨hc,hx',U,ho,hu,hg,he⟩ := hg
  refine ⟨c,fun z => g z - t,hc,hx',⟨U,ho.mem_nhds hu,hg.sub contDiffOn_const⟩,
    sub_eq_zero.mpr (he.eq_of_nhds.trans hx),?_,?_⟩
  · rwa [fderiv_sub_const]
  · filter_upwards [hm,he] with y hy hy'
    simp only [hy',sub_nonpos,hy]

lemma ends (I : Input L ε d) {t : ℝ} (ht : t ∈ Icc (f p - d) (f p + d)) (hne : f p ≠ t) :
    Nonempty (Domain S (sublevel f t)) := by
  have hf := scalarCont I.smooth
  have hc : IsClosed (sublevel f t) := isClosed_le hf continuous_const
  apply domain hc.frontier_subset
  intro x hx
  have he : f x = t := by
    refine le_antisymm (hc.frontier_subset hx) (le_of_not_gt fun h => hx.2 ?_)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt hf
      (continuous_const (y := t))).mem_nhds h) fun y hy => (show f y < t from hy).le)
  obtain ⟨hb,hr⟩ := I.regular x (show f x ∈ Icc _ _ by rwa [he])
  exact ⟨hb,height I.smooth (fun h => hne (hr h ▸ he)) he (Eventually.of_forall fun _ => Iff.rfl)⟩

lemma morseChart {x : M} (hx : x ∈ L.e.source) (F : Space k q → ℝ)
    (hf : ContDiff ℝ ∞ F) (hz : F (L.e x) = 0)
    (hd : 0 < fderiv ℝ F (L.e x) (radial (L.e x)))
    (hm : ∀ᶠ y in 𝓝 x, y ∈ A ↔ F (L.e y) ≤ 0) : Regular S A x := by
  obtain ⟨c,hc,hs,U,g,h,ho,sg,sh,hg,hh⟩ := L.smooth
  obtain ⟨⟨_,_,V,hV,hxV,hf',he⟩,ht⟩ := HandleBlock.transport (L := L) hc hs ho sg sh hg hh hx
    F hf (r := F ∘ L.e) (fun _ _ => rfl)
  refine ⟨c,F ∘ g,hc,hs hx,⟨V,hV.mem_nhds hxV,hf'⟩,he.eq_of_nhds.trans hz,?_,?_⟩
  · intro hzero
    rw [← ht, hzero] at hd
    exact lt_irrefl _ hd
  · filter_upwards [hm,he] with y hy he'
    rw [he']
    exact hy

def roundedHeight (ε : ℝ) (φ : ℝ → ℝ) (w : Space k q) : ℝ :=
  (normals ε w).1 + (normals ε w).2 - φ ((normals ε w).1 - (normals ε w).2)

lemma roundedRegular (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (w : Space k q) (hw : w.2 ≠ 0) (ε : ℝ) :
    ContDiff ℝ ∞ (roundedHeight (k := k) (q := q) ε φ) ∧
    0 < fderiv ℝ (roundedHeight ε φ) w (radial w) := by
  let u := fun z : Space k q => ε - ‖z.1‖^2 + ‖z.2‖^2
  let v := fun z : Space k q => ‖z.2‖^2 - ε/4
  let r := fun z : V k => φ (ε - ‖z‖^2 + ε/4)
  have eq : roundedHeight (k := k) (q := q) ε φ = (u + v) - r ∘ Prod.fst := by
    funext z
    change u z + v z - φ (u z - v z) = u z + v z - φ (ε - ‖z.1‖^2 + ε/4)
    unfold u v
    ring_nf
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)
  have hv : ContDiff ℝ ∞ v := (contDiff_snd.norm_sq ℝ).sub contDiff_const
  have hr : ContDiff ℝ ∞ r := hφ.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).add contDiff_const)
  rw [eq]
  refine ⟨(hu.add hv).sub (hr.comp contDiff_fst),?_⟩
  have du := (hu.differentiable (by simp) w).hasFDerivAt
  have dv := (hv.differentiable (by simp) w).hasFDerivAt
  have dr := (hr.differentiable (by simp) w.1).hasFDerivAt.comp w
    (ContinuousLinearMap.fst ℝ (V k) (V q)).hasFDerivAt
  erw [((du.add dv).sub dr).fderiv]
  change 0 < fderiv ℝ u w (radial w) + fderiv ℝ v w (radial w) - fderiv ℝ r w.1 0
  obtain ⟨h₁,h₂⟩ := radial_deriv w hw ε ε
  rw [map_zero,sub_zero]
  exact add_pos (h₁.symm ▸ zero_lt_one : (0:ℝ) < fderiv ℝ u w (radial w)) h₂

lemma zoneOpen (L : LocalModel S f p k q) (ε r : ℝ) : IsOpen (zone L ε r) := by
  apply L.e.isOpen_inter_preimage (s := normals ε ⁻¹' square r)
  exact ((isOpen_lt (continuous_fst.abs) continuous_const).inter
    (isOpen_lt (continuous_snd.abs) continuous_const)).preimage (by unfold normals; fun_prop)

lemma zoneClosure {r s : ℝ} (hr : s < r)
    (fit : ∀ w : Space k q, normals ε w ∈ square r → w ∈ L.e.target) :
    closure (zone L ε s) ⊆ zone L ε r := by
  let := S.topologicalManifold.hausdorff
  let A := {w : Space k q | |(normals ε w).1| ≤ s ∧ |(normals ε w).2| ≤ s}
  have hc : IsClosed A := by
    have h : Continuous (normals (k := k) (q := q) ε) := by unfold normals; fun_prop
    exact (isClosed_le h.fst.abs continuous_const).inter (isClosed_le h.snd.abs continuous_const)
  have ha : IsCompact A := by
    refine (isCompact_closedBall (0 : Space k q) (2*s+2*|ε|+1)).of_isClosed_subset hc ?_
    intro w hw
    obtain ⟨h₁,h₂⟩ := hw
    unfold normals at h₁ h₂
    simp only at h₁ h₂
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    obtain ⟨u,v⟩ := abs_le.mp h₁
    obtain ⟨j,l⟩ := abs_le.mp h₂
    constructor <;> nlinarith [le_abs_self ε,abs_nonneg ε,sq_nonneg (‖w.1‖-1),
      sq_nonneg (‖w.2‖-1)]
  have hs (w) (h : w ∈ A) : normals ε w ∈ square r :=
    ⟨h.1.trans_lt hr,h.2.trans_lt hr⟩
  have ht : A ⊆ L.e.target := fun w h => fit w (hs w h)
  refine (closure_minimal ?_ (ha.image_of_continuousOn
    (L.e.symm.continuousOn.mono ht)).isClosed).trans ?_
  · rintro x ⟨hx,h₁,h₂⟩
    exact ⟨_,⟨h₁.le,h₂.le⟩,L.e.left_inv hx⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨L.e.map_target (ht hw),by rw [L.e.right_inv (ht hw)]; exact hs w hw⟩

lemma roundedDomain (I : Input L ε d) (C : Cut L ε) : Nonempty (Domain S C.Y) := by
  let := S.topologicalManifold.hausdorff
  have hf := scalarCont I.smooth
  have hr := C.pos.trans C.small
  apply domain (by rw [C.lower]; exact inter_subset_left)
  intro x hx
  rw [C.lower] at hx
  have hs := C.smaller hx.2
  obtain ⟨hl,hb,hn⟩ := I.sharp.regular x hs
  refine ⟨hb,?_⟩
  by_cases hz : x ∈ zone L ε C.r
  · have hne : (L.e x).2 ≠ 0 := by
      have h : |‖(L.e x).2‖^2 - ε/4| < C.r := hz.2.2
      intro he
      rw [he,norm_zero] at h
      linarith [(abs_lt.mp h).1,C.thin]
    obtain ⟨hF,hd⟩ := roundedRegular C.graph.φ C.graph.smooth (L.e x) hne ε
    obtain ⟨h₁,h₂⟩ := C.inside x hz
    refine morseChart hz.1 _ hF (le_antisymm (h₁.mp hx.1) (h₂.mp hx.2)) hd ?_
    filter_upwards [(zoneOpen L ε C.r).mem_nhds hz] with y hy
    exact (C.inside y hy).1
  have hout : ∀ᶠ y in 𝓝 x, y ∈ C.Y ↔ y ∈ unionSet L ε := by
    have h : x ∉ closure (zone L ε C.s) := fun h => hz (zoneClosure C.small C.fits h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact (C.outside y (fun h => hy (subset_closure h))).1
  by_cases ha : x ∈ range (attach L ε)
  · have he : x ∈ L.e.source := by
      obtain ⟨z,rfl⟩ := ha
      exact member I.pos I.block.fits z
    have ht : ‖(L.e x).2‖^2 ≤ ε/4 := ((range_iff I.pos I.block.fits he).mp ha).1
    obtain ⟨hu,hv,_⟩ := I.sharp.localShape x he (C.strict x hx.1)
    have hzero : (normals ε (L.e x)).2 = 0 := le_antisymm (sub_nonpos.mpr ht) (hv.mp hs).2
    have hp : f p - ε < f x := by
      refine lt_of_le_of_ne hl.1 ?_
      intro heq
      apply hz
      refine ⟨he,?_,?_⟩
      · rw [hu,heq,sub_self,abs_zero]; exact hr
      · rw [hzero,abs_zero]; exact hr
    have hne : (L.e x).2 ≠ 0 := by
      change ‖(L.e x).2‖^2 - ε/4 = 0 at hzero
      intro heq
      rw [heq,norm_zero] at hzero
      linarith [I.pos]
    refine morseChart he (fun w => ‖w.2‖^2 - ε/4)
      ((contDiff_snd.norm_sq ℝ).sub contDiff_const) hzero
      (radial_deriv _ hne ε ε).2 ?_
    filter_upwards [hout,L.e.open_source.mem_nhds he,
      (isOpen_lt (continuous_const (y := f p - ε)) hf).mem_nhds hp] with y hy hy' hlt
    rw [hy,union_iff I.pos I.block hy',or_iff_right (not_le.mpr hlt),sub_nonpos]
  · have he : f x = f p - ε :=
      le_antisymm (((hout.self_of_nhds).mp hx.1).resolve_right ha) hl.1
    apply height I.smooth hn he
    filter_upwards [hout,I.block.compact.isClosed.isOpen_compl.mem_nhds ha] with y hy hy'
    exact hy.trans (or_iff_left hy')

end Domains

theorem domains : domainsSpec.{u} := by
  intro n k q a M _ S f p L ε d I C _
  have hp := I.pos
  have hd := I.small
  obtain ⟨A⟩ := Domains.ends I (t := f p - ε) (by constructor <;> linarith) (by linarith)
  obtain ⟨T⟩ := Domains.ends I (t := f p + ε) (by constructor <;> linarith) (by linarith)
  obtain ⟨W⟩ := Domains.roundedDomain I C
  exact ⟨⟨A,W,T⟩⟩

end JointTopology.SmoothHandle
