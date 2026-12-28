import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetFamily
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Parametric
import Batteries.Tactic.OpenPrivate
namespace JointTopology.DJetTest
open SmoothManifolds JetAtlas JetFamily JetTest DJetAtlas DJetFamily Filter Topology Set
open private partialContinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v
variable {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → SmoothMaps S T} {p : E}

theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z : X × Y in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ K, P t y := by
  let W : Set (X × Y) := {z | P z.1 z.2}
  have sub : ({x} : Set X) ×ˢ K ⊆ interior W := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = x at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨A,B,ha,_,hx,hb,hw⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior sub
  filter_upwards [ha.mem_nhds (hx (mem_singleton x))] with t ht y hy
  exact (interior_subset : interior W ⊆ W) (hw (show (t,y) ∈ A ×ˢ B from ⟨ht,hb hy⟩))

theorem deriv_cont {x : M} (h : SmoothAt S T (fun t => (F t).val) p x)
    (c : Chart S) (d : Chart T) (hx : x ∈ c.val.source) (hy : (F p).val x ∈ d.val.source)
    (j : ℕ) : ContinuousAt (fun z : E × M => chartDerivative c.val d.val (F z.1).val z.2 j) (p,x) := by
  obtain ⟨G,U,ho,hu,hG,he⟩ := h.2 c d hx hy
  let i := fun y : E × M => (y.1,(c.val y.2).val)
  have hi : ContinuousAt i (p,x) :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
      ((c.val.continuousAt hx).comp continuousAt_snd))
  apply ((partialContinuous (z := i (p,x)) ho hG hu j).comp (f := i) hi).congr
  filter_upwards [hi.eventually (ho.eventually_mem hu), eventually_eventually_nhds.mpr he,
    continuousAt_snd.eventually (c.val.open_source.eventually_mem hx),
    h.1.eventually (d.val.open_source.eventually_mem hy)] with y hU he' hc' hd'
  symm
  apply (DMapTopology.chartDerivative_eq S T (F y.1) c.val d.val y.2 c.property d.property hc' hd').2
    (fun t => G (y.1,t)) _ j
  have ht : ContinuousAt (fun z : M => (y.1,z)) y.2 := continuousAt_const.prodMk continuousAt_id
  exact ⟨(fun t => (y.1,t)) ⁻¹' U,ho.preimage (continuous_const.prodMk continuous_id),
    hU,hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _),ht.eventually he'⟩

theorem fixed (g : SmoothMaps S T) (p : E) (x : M) :
    SmoothAt S T (fun _ : E => g.val) p x := by
  refine ⟨(g.property x).1.comp continuousAt_snd,?_⟩
  intro c d hx hy
  obtain ⟨U,ho,hu,G,hG,he⟩ := (g.property x).2 c.val c.property d.val d.property hx hy
  exact ⟨G ∘ Prod.snd,Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,
    hG.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _),he.comp_tendsto (continuousAt_snd (p := (p,x)))⟩

theorem family_limit (h : ∀ x, SmoothAt S T (fun t => (F t).val) p x) :
    Tendsto F (𝓝 p) (@nhds _ (smoothTopology S T) (F p)) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨c,hc,d,hd,K,hK,hcK,g,hg,s,_,ε,_,rfl⟩ hp
  change F p ∈ chartBall S T c d K g s ε at hp
  let P := fun t x => (F t).val x ∈ d.source ∧ ∀ j ≤ s,
    ‖chartDerivative c d (F t).val x j - chartDerivative c d g.val x j‖ < ε
  suffices ∀ᶠ t in 𝓝 p, ∀ x ∈ K, P t x from
    this.mono fun t ht => ⟨fun x hx => (ht x hx).1, fun x hx => (ht x hx).2⟩
  apply tube hK
  intro x hx
  refine ((h x).1.eventually (d.open_source.eventually_mem (hp.1 hx))).and ?_
  change ∀ᶠ y : E × M in 𝓝 (p,x), ∀ j ∈ Iic s,
    ‖chartDerivative c d (F y.1).val y.2 j - chartDerivative c d g.val y.2 j‖ < ε
  apply (eventually_all_finite (finite_Iic s)).mpr
  intro j hj
  have ha := deriv_cont (F := F) (h x) ⟨c,hc⟩ ⟨d,hd⟩ (hcK hx) (hp.1 hx) j
  have hb := deriv_cont (F := fun _ => g) (fixed g p x) ⟨c,hc⟩ ⟨d,hd⟩ (hcK hx) (hg hx) j
  exact (ha.sub hb).norm.eventually (gt_mem_nhds (hp.2 x hx j hj))

section RealBand
variable {R : Manifold 1 .euclidean ℝ}

def blend (f g : SmoothMaps S R) (t : ℝ) (x : M) :=
  (1-t) * f.val x + t * g.val x

theorem blend_smooth (hR : Standard R) (f g : SmoothMaps S R) (t : ℝ) (x : M) :
    SmoothAt S R (blend f g) t x := by
  obtain ⟨d,A,hd,hA⟩ := hR
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  have hy : ∀ z, z ∈ d.val.source := by simp [hd]
  obtain ⟨U,hu,hu',G,hG,eG⟩ := (f.property x).2 c hc d.val d.property hx (hy _)
  obtain ⟨V,hv,hv',H,hH,eH⟩ := (g.property x).2 c hc d.val d.property hx (hy _)
  apply smooth_one ⟨c,hc⟩ d hx (hy _) (G := fun z : ℝ × Euclidean m =>
    (1-z.1) • G z.2 + z.1 • H z.2)
  · exact ((continuousAt_const.sub continuousAt_fst).mul
      ((f.property x).1.comp continuousAt_snd)).add
        (continuousAt_fst.mul ((g.property x).1.comp continuousAt_snd))
  · refine ⟨Prod.snd ⁻¹' (U ∩ V),(hu.inter hv).preimage continuous_snd,⟨hu',hv'⟩,?_⟩
    exact ((contDiffOn_const.sub contDiffOn_fst).smul
      (hG.comp contDiff_snd.contDiffOn (fun _ h => h.1))).add
        (contDiffOn_fst.smul (hH.comp contDiff_snd.contDiffOn (fun _ h => h.2)))
  · filter_upwards [eG.comp_tendsto (continuousAt_snd (p := (t,x))),
      eH.comp_tendsto (continuousAt_snd (p := (t,x)))] with z hg hh
    change G (c z.2).val = (d.val (f.val z.2)).val at hg
    change H (c z.2).val = (d.val (g.val z.2)).val at hh
    change (1-z.1) • G (c z.2).val + z.1 • H (c z.2).val = _
    rw [hg,hh,hA,hA,hA]
    exact Eq.trans (congrArg₂ (· + ·)
      (map_smul A (1-z.1) (f.val z.2)).symm (map_smul A z.1 (g.val z.2)).symm) (map_add A _ _).symm

theorem slack (hR : Standard R) {f g : SmoothMaps S R} (hf : f ∈ JetTest.band g)
    {U : Set (SmoothMaps S R)} (hu : U ∈ @nhds _ (smoothTopology S R) f) :
    ∃ w ∈ U, ∃ η : ℝ, 0 < η ∧ ∀ x, |w.val x - g.val x| ≤ 1 - η := by
  let B : ℝ → SmoothMaps S R := fun t => ⟨blend f g t,slice_smooth (blend_smooth hR f g t)⟩
  have e : B 0 = f := Subtype.ext (funext fun x => by simp [B,blend])
  have h := family_limit (F := B) (blend_smooth hR f g 0)
  rw [e] at h
  obtain ⟨t,⟨ht,ht'⟩,h0⟩ := ((h.eventually (show ∀ᶠ w in @nhds _ (smoothTopology S R) f, w ∈ U from hu)
    |>.and (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  refine ⟨B t,ht,t,h0,fun x => ?_⟩
  change |(1-t)*f.val x + t*g.val x - g.val x| ≤ 1-t
  rw [show (1-t)*f.val x + t*g.val x - g.val x = (1-t)*(f.val x - g.val x) by ring,
    abs_mul,abs_of_pos (sub_pos.mpr ht')]
  exact mul_le_of_le_one_right (sub_nonneg.mpr ht'.le) (hf x)

theorem keep_band {f g : SmoothMaps S R} {F : E → SmoothMaps S R} {δ η : ℝ}
    (hF : Through f ∅ F δ) (hη : 0 < η) (h : ∀ x, |f.val x - g.val x| ≤ 1 - η) :
    ∀ᶠ t in 𝓝 0, F t ∈ JetTest.band g := by
  obtain ⟨hδ,e,hs,B,hB,_,he⟩ := hF
  have hb : ∀ᶠ t in 𝓝 0, ∀ x ∈ B, |(F t).val x - g.val x| < 1 := by
    apply tube hB
    intro x _
    have hc := (hs 0 (Metric.mem_ball_self hδ) x).1
    have hl : |(F 0).val x - g.val x| < 1 := by rw [e]; exact (h x).trans_lt (by linarith)
    exact (hc.sub ((g.property x).1.comp continuousAt_snd)).abs.eventually (gt_mem_nhds hl)
  filter_upwards [hb,Metric.ball_mem_nhds (0 : E) hδ] with t ht ht' x
  by_cases hx : x ∈ B
  · exact (ht x hx).le
  rw [he t ht' x hx]
  exact (h x).trans (by linarith)

end RealBand

theorem through_limit {f : SmoothMaps S T} {δ : ℝ} (h : Through f ∅ F δ) :
    Tendsto F (𝓝 0) (@nhds _ (smoothTopology S T) f) := by
  simpa only [h.2.1] using family_limit (F := F) (h.2.2.1 0 (Metric.mem_ball_self h.1))

variable [tj : TopologicalSpace (Jet S T r)]
  {e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)}
  {K : Set (Fin q → M)} {Z L : Set (Power S T r q)}

def Approximates (A : Set (SmoothMaps S T)) :=
  ∀ f, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (F : E → SmoothMaps S T) (δ : ℝ), Through f ∅ F δ ∧ ∃ᶠ t in 𝓝 0, F t ∈ A

theorem approx_dense {A : Set (SmoothMaps S T)} (h : Approximates A) :
    @Dense _ (smoothTopology S T) A := by
  let := smoothTopology S T
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨f,hf⟩
  obtain ⟨E,_,_,F,δ,ht,ha⟩ := h f
  obtain ⟨p,hp,hp'⟩ := (ha.and_eventually ((through_limit ht).eventually
    (hU.eventually_mem hf))).exists
  exact ⟨F p,hp',hp⟩

theorem approx_band {R : Manifold 1 .euclidean ℝ} (hR : Standard R)
    {A : Set (SmoothMaps S R)} (h : Approximates A) (g : SmoothMaps S R) :
    letI := smoothTopology S R
    Dense ((Subtype.val : JetTest.band g → SmoothMaps S R) ⁻¹' A) := by
  let := smoothTopology S R
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨f,hf⟩
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨w,hw,η,hη,hmargin⟩ := slack hR f.property (hU.mem_nhds hf)
  obtain ⟨E,_,_,F,δ,ht,ha⟩ := h w
  obtain ⟨p,hp,hu,hb⟩ := (ha.and_eventually (((through_limit ht).eventually
    (hU.eventually_mem hw)).and (keep_band ht hη hmargin))).exists
  exact ⟨⟨F p,hb⟩,hu,hp⟩

theorem approx_of_slices (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hq : 1 ≤ q)
    (hk : IsCompact K) (hi : ∀ x ∈ K, Function.Injective x)
    (slices : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : SmoothMaps S T} {F : E → SmoothMaps S T} {δ : ℝ} {U : Set (Fin q → M)},
      Through f ∅ F δ → IsOpen U → K ⊆ U →
      (∀ x ∈ U, Function.Injective x ∧ ∀ t ∈ Metric.ball 0 δ, Onto r F t x) →
      ∃ᶠ t in 𝓝 0, F t ∈ test e Z K L) :
    Approximates (test e Z K L) := by
  intro f
  obtain ⟨E,_,_,_,F,δ,U,hF,ho,hu,hs⟩ := full hS hT hq r f K hk hi
  exact ⟨E,_,_,F,δ,hF,slices hF ho hu hs⟩

theorem local_pi {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Fin q → E → V} (h : ∀ j, Local (J j) p) :
    Local (fun z j => J j z) p := by
  choose U ho hu hs using h
  exact ⟨⋂ j, U j,isOpen_iInter_of_finite ho,mem_iInter.mpr hu,
    contDiffOn_pi.mpr fun j => (hs j).mono (iInter_subset U j)⟩

theorem total_onto {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {J : E × B → V} {x : B}
    (hd : DifferentiableAt ℝ J (p,x))
    (hs : Function.Surjective (fderiv ℝ (fun t => J (t,x)) p)) :
    Function.Surjective (fderiv ℝ (fun z : E × B => (z.2,J z)) (p,x)) := by
  have hi : HasFDerivAt (fun t => (t,x)) (ContinuousLinearMap.inl ℝ E B) p :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  change Function.Surjective (fderiv ℝ (J ∘ fun t => (t,x)) p) at hs
  rw [(hd.hasFDerivAt.comp (f := fun t => (t,x)) p hi).fderiv] at hs
  rw [(hasFDerivAt_snd.prodMk hd.hasFDerivAt).fderiv]
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := hs (v - fderiv ℝ J (p,x) (0,u))
  change fderiv ℝ J (p,x) (a,0) = _ at ha
  refine ⟨(a,u),Prod.ext rfl ?_⟩
  change fderiv ℝ J (p,x) (a,u) = v
  rw [show (a,u) = (a,(0:B)) + (0,u) by simp,map_add,ha,sub_add_cancel]

theorem linear_post {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {H : E → V} (L : V →L[ℝ] W)
    (hl : Function.Surjective L) (hh : Local H p) (h : Function.Surjective (fderiv ℝ H p)) :
    Local (L ∘ H) p ∧ Function.Surjective (fderiv ℝ (L ∘ H) p) := by
  refine ⟨Local.compose (f := H) (local_of_smooth L.contDiff) hh,?_⟩
  rw [fderiv_comp _ L.differentiableAt (hh.atPoint.differentiableAt (by simp)),L.fderiv]
  exact hl.comp h

theorem joint (hS : IsBoundaryless S) (he : Compatible e)
    (hf : ∀ x, SmoothAt S T (fun t => (F t).val) p x)
    {x : Fin q → M} (ho : Onto r F p x) :
    ∃ (i : Fin q → Index S T) (G : E × Base m q → Space m n r q),
      Local G (p,base i x) ∧ Function.Surjective (fderiv ℝ G (p,base i x)) ∧
      ∀ᶠ z : E × (Fin q → M) in 𝓝 (p,x),
        jets r (F z.1) z.2 ∈ (productChart e i).source ∧
        productChart e i (jets r (F z.1) z.2) = G (z.1,base i z.2) := by
  obtain ⟨J,hJ,_,hs⟩ := ho
  unfold Represents at hJ
  choose c d hc using hJ
  let i : Fin q → Index S T := fun j => (c j,d j)
  choose A hA ea using fun j => family_coordinates (F := F) hS r (hf (x j)) (c j) (d j)
    (hc j).self_of_nhds.2.2.1 (hc j).self_of_nhds.2.2.2.1
  let B : E × Base m q → Fin q → Vertical m n r := fun z j => A j (z.1,z.2 j)
  have hB : Local B (p,base i x) := by
    apply local_pi (J := fun j (z : E × Base m q) => A j (z.1,z.2 j))
    intro j
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × Base m q => (z.1,z.2 j)) :=
      contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin q => Euclidean m) j).comp contDiff_snd)
    exact Local.compose (f := fun z : E × Base m q => (z.1,z.2 j)) (x := (p,base i x)) (hA j) (local_of_smooth hu)
  have eq : (fun t => B (t,base i x)) =ᶠ[𝓝 p] J := by
    suffices ∀ᶠ t in 𝓝 p, ∀ j, B (t,base i x) j = J t j from this.mono fun _ h => funext h
    apply eventually_all.mpr
    intro j
    have hi : ContinuousAt (fun t : E => (t,x j)) p := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi.eventually (ea j),hc j] with t ha hj
    exact congrArg Prod.snd (coord_unique (c := c j) (d := d j) ha hj)
  let L : (Base m q × (Fin q → Vertical m n r)) →L[ℝ] Space m n r q :=
    ContinuousLinearMap.pi fun j =>
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  have hl : Function.Surjective L := fun w => ⟨(fun j => (w j).1,fun j => (w j).2),rfl⟩
  let H := fun z : E × Base m q => (z.2,B z)
  have hh : Local H (p,base i x) := (local_of_smooth contDiff_snd).pair hB
  have hsur : Function.Surjective (fderiv ℝ H (p,base i x)) := by
    apply total_onto (hB.atPoint.differentiableAt (by simp))
    rw [eq.fderiv_eq]
    exact hs
  obtain ⟨ha,hb⟩ := linear_post (W := Space m n r q) (H := H) L hl hh hsur
  refine ⟨i,L ∘ H,ha,hb,?_⟩
  · have hv : ∀ᶠ z : E × (Fin q → M) in 𝓝 (p,x), ∀ j,
        jets r (F z.1) z.2 j ∈ (e (i j)).source ∧
        e (i j) (jets r (F z.1) z.2 j) = (L (H (z.1,base i z.2))) j := by
      apply eventually_all.mpr
      intro j
      have hi : ContinuousAt (fun z : E × (Fin q → M) => (z.1,z.2 j)) (p,x) :=
        continuousAt_fst.prodMk ((continuous_apply j).continuousAt.comp continuousAt_snd)
      exact (hi.eventually (ea j)).mono fun _ h => ((he (i j)).2.2 _ _).mp h
    exact hv.mono fun z h => ⟨fun j _ => (h j).1,funext fun j => (h j).2⟩

section Sard
open MeasureTheory
open scoped ContDiff
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem onto_near [FiniteDimensional ℝ V] {A : E →L[ℝ] V} (ha : Function.Surjective A) :
    ∀ᶠ D : E →L[ℝ] V in 𝓝 A, Function.Surjective D := by
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  let R := L.toContinuousLinearMap
  have hi : (A.comp R).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ V,?_⟩
    ext v
    exact (DFunLike.congr_fun hL v).symm
  have hc : ContinuousAt (fun D : E →L[ℝ] V => D.comp R) A :=
    continuousAt_id.clm_comp continuousAt_const
  filter_upwards [hc.eventually hi.eventually_nhds] with D h
  obtain ⟨e,he⟩ := h
  exact Function.Surjective.of_comp (g := R) (show Function.Surjective (D.comp R) by
    rw [← he]; exact e.surjective)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Project locally onto a regular zero set by keeping the kernel coordinate fixed. -/
theorem retract_zero {H : E → V} (hh : Local H p) (h0 : H p = 0)
    (hs : Function.Surjective (fderiv ℝ H p)) :
    ∃ φ : E → E, Local φ p ∧ ∀ᶠ y in 𝓝 p, H (φ y) = 0 ∧ (H y = 0 → φ y = y) := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ V
  let A := fderiv ℝ H p
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hd : HasStrictFDerivAt H A p := hh.atPoint.hasStrictFDerivAt (by simp)
  let d := hd.implicitFunctionDataOfComplemented H A hr A.ker_closedComplemented_of_finiteDimensional_range
  let b := d.toOpenPartialHomeomorph
  have hb : p ∈ b.source := d.pt_mem_toOpenPartialHomeomorph_source
  have hR : ContDiff ℝ ∞ d.rightFun := by
    dsimp [d, HasStrictFDerivAt.implicitFunctionDataOfComplemented]
    fun_prop
  have hl : Local d.prodFun p := hh.pair (local_of_smooth hR)
  have hi := (hl.atPoint.continuousAt_fderiv (by simp)).eventually
    d.isInvertible_fderiv_prodFun.eventually_nhds
  let J : E → V × A.ker := fun y => (0,d.rightFun y)
  have hj : ContDiff ℝ ∞ J := contDiff_const.prodMk hR
  have ep : J p = b p := Prod.ext h0.symm rfl
  have ht : Tendsto J (𝓝 p) (𝓝 (b p)) := ep ▸ hj.continuous.continuousAt.tendsto
  have ht' : Tendsto (b.symm ∘ J) (𝓝 p) (𝓝 p) := by
    simpa only [b.left_inv hb] using (b.symm.continuousAt (b.map_source hb)).tendsto.comp ht
  have hmem := ht.eventually (b.open_target.eventually_mem (b.map_source hb))
  refine ⟨b.symm ∘ J,?_,?_⟩
  · obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp (hmem.and (ht'.eventually (hl.eventually.and hi)))
    refine ⟨U,ho,hp,fun y hy => ?_⟩
    obtain ⟨hy',hy'',C,hC⟩ := hu hy
    have hc : HasFDerivAt b (C : E →L[ℝ] V × A.ker) (b.symm (J y)) := by
      rw [hC]
      exact (hy''.atPoint.differentiableAt (by simp)).hasFDerivAt
    exact ((b.contDiffAt_symm hy' hc hy''.atPoint).comp y hj.contDiffAt).contDiffWithinAt
  · filter_upwards [hmem,b.open_source.eventually_mem hb] with y hy hy'
    refine ⟨congrArg Prod.fst (b.right_inv hy),fun h => ?_⟩
    change b.symm (J y) = y
    rw [show J y = b y from Prod.ext h.symm rfl,b.left_inv hy']

abbrev coord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] Euclidean (Module.finrank ℝ E) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

theorem critical_null {H : E → V} {U : Set E} (ho : IsOpen U) (hh : ContDiffOn ℝ ∞ H U) :
    volume ((coord V ∘ H) '' {y ∈ U | ¬ Function.Surjective (fderiv ℝ H y)}) = 0 := by
  let A := coord E
  let B := coord V
  let G := B ∘ H ∘ A.symm
  have hg : ContDiffOn ℝ ∞ G (A.symm ⁻¹' U) :=
    B.contDiff.comp_contDiffOn (hh.comp A.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  apply measure_mono_null _ (Ch04.euclidean_sard _ _ _ G (ho.preimage A.symm.continuous) hg)
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  refine ⟨A x,⟨by simpa using hx,?_⟩,by simp [G,A,B]⟩
  have dh := (hh.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have dh' : DifferentiableAt ℝ H (A.symm (A x)) := by simpa
  unfold G
  rw [fderiv_comp _ B.differentiableAt (dh'.comp _ A.symm.differentiableAt),
    fderiv_comp _ dh' A.symm.differentiableAt,A.symm_apply_apply,B.fderiv]
  intro h
  apply hn
  intro v
  obtain ⟨w,hw⟩ := h (B v)
  exact ⟨_,B.injective hw⟩

variable [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] in
theorem regular_slice {H : E × B → V} {φ : E × B → E × B} {z : E × B}
    (hd : DifferentiableAt ℝ H z) (hs : Function.Surjective (fderiv ℝ H z))
    (hp : DifferentiableAt ℝ φ z) (he : φ z = z)
    (hz : ∀ᶠ y in 𝓝 z, H (φ y) = 0)
    (h : Function.Surjective (fderiv ℝ (Prod.fst ∘ φ) z)) :
    Function.Surjective (fderiv ℝ (fun b => H (z.1,b)) z.2) := by
  have h0 := ((show DifferentiableAt ℝ H (φ z) by rwa [he]).hasFDerivAt.comp z hp.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : V) z (𝕜 := ℝ)).congr_of_eventuallyEq hz)
  rw [he] at h0
  rw [fderiv_comp _ differentiableAt_fst hp, fderiv_fst] at h
  have hi : HasFDerivAt (fun b => (z.1,b)) (ContinuousLinearMap.inr ℝ E B) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have eq : fderiv ℝ (fun b => H (z.1,b)) z.2 =
      (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E B) :=
    (hd.hasFDerivAt.comp (f := fun b => (z.1,b)) z.2 hi).fderiv
  rw [eq]
  intro v
  obtain ⟨u,hu⟩ := hs v
  obtain ⟨w,hw⟩ := h u.1
  change (fderiv ℝ φ z w).1 = u.1 at hw
  have hzero : fderiv ℝ H z (fderiv ℝ φ z w) = 0 := DFunLike.congr_fun h0 w
  refine ⟨u.2 - (fderiv ℝ φ z w).2,?_⟩
  change fderiv ℝ H z (0,u.2 - (fderiv ℝ φ z w).2) = v
  rw [show ((0:E),u.2 - (fderiv ℝ φ z w).2) = u - fderiv ℝ φ z w from
    Prod.ext (by simp [hw]) rfl,map_sub,hu,hzero,sub_zero]

theorem slice_null {H : E × B → V} {z : E × B}
    (hh : Local H z) (h0 : H z = 0) (hs : Function.Surjective (fderiv ℝ H z)) :
    ∃ bad : Set (Euclidean (Module.finrank ℝ E)), volume bad = 0 ∧
    ∀ᶠ y in 𝓝 z, H y = 0 → coord E y.1 ∉ bad →
      DifferentiableAt ℝ (fun b => H (y.1,b)) y.2 ∧
      Function.Surjective (fderiv ℝ (fun b => H (y.1,b)) y.2) := by
  obtain ⟨φ,⟨U,ho,hu,hφ⟩,he⟩ := retract_zero hh h0 hs
  refine ⟨_,critical_null ho hφ.fst,?_⟩
  have ha := (hh.atPoint.continuousAt_fderiv (by simp)).eventually (onto_near hs)
  filter_upwards [ho.eventually_mem hu,he.eventually_nhds,hh.eventually,ha] with y hy hy' hH hA hzero hgood
  have hd := hH.atPoint.differentiableAt (by simp)
  refine ⟨hd.comp (f := fun b => (y.1,b)) y.2 ((differentiableAt_const _).prodMk differentiableAt_id),?_⟩
  apply regular_slice hd hA ((hφ.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    (hy'.self_of_nhds.2 hzero) (hy'.mono fun _ h => h.1)
  by_contra hn
  exact hgood ⟨y,⟨hy,hn⟩,congrArg (fun x => coord E x.1) (hy'.self_of_nhds.2 hzero)⟩
end Sard
open MeasureTheory

theorem defines_near {k : ℕ} {D : Space m n r q → Euclidean k} {i : Fin q → Index S T}
    {w} (h : Defines e Z i D w) : ∀ᶠ y in 𝓝 w, Defines e Z i D y := by
  have hl : Local D w := h.2.1
  exact h.1.eventually_nhds.and (hl.eventually.and
    ((hl.atPoint.continuousAt_fderiv (by simp)).eventually (onto_near h.2.2)))

theorem base_cont (he : Compatible e) {i : Fin q → Index S T} {f : SmoothMaps S T}
    {x : Fin q → M} (hx : jets r f x ∈ (productChart e i).source) :
    ContinuousAt (base i) x := by
  apply continuousAt_pi.mpr
  intro j
  have hj : jets r f x j ∈ (e (i j)).source := hx j (mem_univ j)
  rw [(he (i j)).1] at hj
  exact continuous_subtype_val.continuousAt.comp
    (((i j).1.val.continuousAt hj.1).comp (f := fun y : Fin q → M => y j) (continuous_apply j).continuousAt)

variable [FiniteDimensional ℝ E]

theorem local_good (hS : IsBoundaryless S) (he : Compatible e) (hz : Embedded e Z)
    (hf : ∀ x, SmoothAt S T (fun t => (F t).val) p x)
    {x : Fin q → M} (ho : Onto r F p x) (hx : jets r (F p) x ∈ Z) :
    ∃ bad : Set (Euclidean (Module.finrank ℝ E)), volume bad = 0 ∧
    ∀ᶠ z : E × (Fin q → M) in 𝓝 (p,x), jets r (F z.1) z.2 ∈ Z → coord E z.1 ∉ bad →
      Transverse e Z (F z.1) z.2 := by
  obtain ⟨i,G,hG,hs,eg⟩ := joint hS he hf ho
  obtain ⟨hsr,ev⟩ := eg.self_of_nhds
  obtain ⟨k,D,hd⟩ := (hz _ hx).2 i hsr
  have h0 := hd.1.self_of_nhds.mp (by rwa [(productChart e i).left_inv hsr])
  rw [ev] at hd h0
  have hl : Local D (G (p,base i x)) := hd.2.1
  have hh := Local.compose (f := G) hl hG
  have ha : Function.Surjective (fderiv ℝ (D ∘ G) (p,base i x)) := by
    rw [fderiv_comp _ (hl.atPoint.differentiableAt (by simp)) (hG.atPoint.differentiableAt (by simp))]
    exact hd.2.2.comp hs
  obtain ⟨bad,hb,hgood⟩ := slice_null hh h0 ha
  refine ⟨bad,hb,?_⟩
  let I := fun z : E × (Fin q → M) => (z.1,base i z.2)
  have hi : ContinuousAt I (p,x) := continuousAt_fst.prodMk
    ((base_cont he hsr).comp continuousAt_snd)
  filter_upwards [hi.eventually hgood,eg.eventually_nhds,
    (hG.atPoint.continuousAt.comp (f := I) hi).eventually (defines_near hd)] with z h h' hD hz' hn
  obtain ⟨hs',eq⟩ := h'.self_of_nhds
  have hd' : Defines e Z i D (productChart e i (jets r (F z.1) z.2)) := by rw [eq]; exact hD
  have hv := hd'.1.self_of_nhds.mp (by rwa [(productChart e i).left_inv hs'])
  rw [eq] at hv
  refine ⟨i,hs',k,D,hd',fun y => D (G (z.1,y)),?_,h hv hn⟩
  have hc : ContinuousAt (fun y => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  exact (hc.eventually h').mono fun y hy => congrArg D hy.2.symm

theorem slices_good (hS : IsBoundaryless S) (he : Compatible e) (hz : Embedded e Z)
    (hl : L ⊆ Z) {f : SmoothMaps S T} {δ : ℝ} {U : Set (Fin q → M)}
    (ht : Through f ∅ F δ) (hu : K ⊆ U)
    (ho : ∀ x ∈ U, Function.Injective x ∧ ∀ t ∈ Metric.ball 0 δ, Onto r F t x) :
    ∃ᶠ t in 𝓝 0, F t ∈ test e Z K L := by
  let := S.topologicalManifold.secondCountable
  let := finite_second E
  let A : Set (E × (Fin q → M)) := {z | z.1 ∈ Metric.ball 0 δ ∧ z.2 ∈ K ∧
    jets r (F z.1) z.2 ∈ L ∧ ¬ Transverse e Z (F z.1) z.2}
  let bad := (coord E ∘ Prod.fst) '' A
  have hb : volume bad = 0 := by
    apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
    rintro ⟨p,x⟩ ⟨hp,hx,hz',_⟩
    obtain ⟨B,hB,h⟩ := local_good (F := F) hS he hz (ht.2.2.1 p hp)
      ((ho x (hu hx)).2 p hp) (hl hz')
    obtain ⟨W,hw,hw',ha⟩ := mem_nhds_iff.mp h
    refine ⟨W,hw',ha,measure_mono_null ?_ hB⟩
    rintro _ ⟨z,⟨⟨_,_,hi,hn⟩,hzW⟩,rfl⟩
    exact by_contra fun hc => hn (hw hzW (hl hi) hc)
  by_contra! h
  have h' := (h.and (Metric.ball_mem_nhds (0:E) ht.1)).filter_mono (le_refl _)
  have hm : bad ∈ 𝓝 (coord E 0) := by
    change bad ∈ 𝓝 ((coord E).toHomeomorph 0)
    rw [← (coord E).toHomeomorph.map_nhds_eq 0]
    apply mem_map.mpr
    filter_upwards [h'] with p hp
    have hn := hp.1
    unfold test at hn
    simp only [mem_ofPred_eq,not_forall] at hn
    obtain ⟨x,hx,hz',hn'⟩ := hn
    exact ⟨(p,x),⟨hp.2,hx,hz',hn'⟩,rfl⟩
  exact (volume.measure_pos_of_mem_nhds hm).ne' hb

omit [FiniteDimensional ℝ E] in
theorem approximations (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hq : 1 ≤ q)
    (he : Compatible e) (hz : Embedded e Z) (hk : IsCompact K)
    (hi : ∀ x ∈ K, Function.Injective x) (hl : L ⊆ Z) : Approximates (test e Z K L) :=
  approx_of_slices hS hT hq hk hi fun ht _ hu ho => slices_good hS he hz hl ht hu ho

section Openness
local instance smoothSpace : TopologicalSpace (SmoothMaps S T) := smoothTopology S T
variable {c : Chart S} {d : Chart T} {f : SmoothMaps S T} {x : M}

def Valid (c : Chart S) (d : Chart T) (z : SmoothMaps S T × M) :=
  z.2 ∈ c.val.source ∧ z.1.val z.2 ∈ d.val.source

theorem close_deriv (hx : Valid c d (f,x)) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : SmoothMaps S T × M in 𝓝 (f,x), Valid c d z ∧
      dist (chartDerivative c.val d.val z.1.val z.2 j) (chartDerivative c.val d.val f.val z.2 j) < ε := by
  have hf : Continuous f.val := continuous_iff_continuousAt.mpr fun y => (f.property y).1
  obtain ⟨χ,_,hk,hu,V,hV,hxV,he⟩ := Differential.fixedCutoff S {x} _
    isCompact_singleton (c.val.open_source.inter (d.val.open_source.preimage hf))
    (singleton_subset_iff.mpr hx)
  let K := tsupport (fun y => (χ y).val)
  have hv : V ⊆ K := fun y hy => subset_tsupport _ (show (χ y).val ≠ 0 by rw [he y hy];norm_num)
  have hb : IsOpen (chartBall S T c.val d.val K f j ε) :=
    TopologicalSpace.GenerateOpen.basic _ ⟨_,c.property,_,d.property,K,hk,fun _ h => (hu h).1,
      f,fun _ h => (hu h).2,j,le_top,ε,hε,rfl⟩
  have hm : f ∈ chartBall S T c.val d.val K f j ε :=
    ⟨fun _ h => (hu h).2,fun _ _ _ _ => by simpa using hε⟩
  filter_upwards [continuousAt_fst.eventually (hb.eventually_mem hm),
    continuousAt_snd.eventually (hV.eventually_mem (hxV (mem_singleton x)))] with z hz hz'
  exact ⟨⟨(hu (hv hz')).1,hz.1 (hv hz')⟩,by rw [dist_eq_norm];exact hz.2 _ (hv hz') _ le_rfl⟩

theorem valid_near (hx : Valid c d (f,x)) : ∀ᶠ z in 𝓝 (f,x), Valid c d z :=
  (close_deriv hx 0 one_pos).mono fun _ h => h.1

theorem chart_cont (hx : Valid c d (f,x)) (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M => chartDerivative c.val d.val z.1.val z.2 j) (f,x) := by
  have ha := deriv_cont (F := fun _ : ℝ => f) (fixed f 0 x) c d hx.1 hx.2 j
  have hi : ContinuousAt (fun z : SmoothMaps S T × M => ((0:ℝ),z.2)) (f,x) :=
    continuousAt_const.prodMk continuousAt_snd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [close_deriv hx j (half_pos hε),
    (ha.comp (f := fun z : SmoothMaps S T × M => ((0:ℝ),z.2)) hi).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))] with z h h'
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_halves ε ▸ add_lt_add h.2 (Metric.mem_ball.mp h'))


def rep (c : Chart S) (d : Chart T) (z : SmoothMaps S T × M) :=
  by
    classical
    exact if h : Valid c d z then
      ((DMapTopology.chartDerivative_eq S T z.1 c.val d.val z.2 c.property d.property h.1 h.2).1).choose
    else (0 : Euclidean m → Euclidean n)

theorem rep_ok {z : SmoothMaps S T × M} (h : Valid c d z) :
    ChartExtension c.val d.val z.1.val z.2 (rep c d z) := by
  unfold rep
  rw [dite_eq_left h]
  exact ((DMapTopology.chartDerivative_eq S T z.1 c.val d.val z.2 c.property d.property h.1 h.2).1).choose_spec

theorem rep_cont (hx : Valid c d (f,x)) (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M => iteratedFDeriv ℝ j (rep c d z) (c.val z.2).val) (f,x) := by
  apply (chart_cont hx j).congr
  filter_upwards [valid_near hx] with z h
  exact (DMapTopology.chartDerivative_eq S T z.1 c.val d.val z.2 c.property d.property h.1 h.2).2
    _ (rep_ok h) j

theorem value_cont (hx : Valid c d (f,x)) :
    ContinuousAt (fun z : SmoothMaps S T × M => rep c d z (c.val z.2).val) (f,x) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Euclidean m) (Euclidean n) 0
  exact (L.continuous.continuousAt.comp (rep_cont hx 0)).congr
    (Eventually.of_forall fun z => iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := rep c d z) (x := (c.val z.2).val) 0)

theorem pack_cont (hx : Valid c d (f,x)) (r : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M => pack r (rep c d z) (c.val z.2).val) (f,x) := by
  have hc : ContinuousAt (fun z : SmoothMaps S T × M => (c.val z.2).val) (f,x) :=
    continuous_subtype_val.continuousAt.comp ((c.val.continuousAt hx.1).comp continuousAt_snd)
  exact hc.prodMk ((value_cont hx).prodMk (continuousAt_pi.mpr fun i =>
    (project m n (i.val+1)).continuous.continuousAt.comp (rep_cont hx (i.val+1))))

theorem rep_diff_cont (hx : Valid c d (f,x)) (j : ℕ) :
    ContinuousAt (fun z : SmoothMaps S T × M =>
      fderiv ℝ (iteratedFDeriv ℝ j (rep c d z)) (c.val z.2).val) (f,x) := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Euclidean m) (Euclidean n)
  apply (C.continuous.continuousAt.comp (rep_cont hx (j+1))).congr
  apply Eventually.of_forall
  intro z
  simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_left]
  exact C.apply_symm_apply _

theorem first_cont (hx : Valid c d (f,x)) :
    ContinuousAt (fun z : SmoothMaps S T × M =>
      fderiv ℝ (rep c d z) (c.val z.2).val) (f,x) := by
  apply continuousAt_clm_apply.mpr
  intro v
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euclidean m) (Euclidean n) (fun _ => v)
  exact (L.continuous.continuousAt.comp (rep_cont hx 1)).congr
    (Eventually.of_forall fun z => iteratedFDeriv_one_apply (fun _ => v))

theorem post_deriv {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : X → Y} {y : X} (L : Y →L[ℝ] W) (hg : DifferentiableAt ℝ g y) :
    HasFDerivAt (fun z => L (g z)) (L.comp (fderiv ℝ g y)) y :=
  L.hasFDerivAt.comp y hg.hasFDerivAt

theorem pack_diff {g : Euclidean m → Euclidean n} {y : Euclidean m} (hg : Local g y)
    (r : ℕ) (v : Euclidean m) :
    fderiv ℝ (pack r g) y v = (v,fderiv ℝ g y v,fun i : Fin r =>
      project m n _ (fderiv ℝ (iteratedFDeriv ℝ (i.val+1) g) y v)) := by
  let A (i : Fin r) := (project m n (i.val+1)).comp (fderiv ℝ (iteratedFDeriv ℝ (i.val+1) g) y)
  have ha (i : Fin r) : HasFDerivAt (fun z => project m n _ (iteratedFDeriv ℝ (i.val+1) g z)) (A i) y :=
    post_deriv (W := ↥(symmetricTerm m n (i.val+1))) _ ((hg.deriv (i.val+1)).differentiableAt (by simp))
  have h1 := (hasFDerivAt_pi (φ := fun i : Fin r => fun z => project m n _ (iteratedFDeriv ℝ (i.val+1) g z)) (φ' := A)).mpr ha
  have h2 := (hg.atPoint.differentiableAt (by simp)).hasFDerivAt.prodMk (G := Arrays m n r) h1
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (G := Vertical m n r) h2
  exact congrArg (fun L : Euclidean m →L[ℝ] JetCoordinates m n r => L v) h.fderiv

set_option synthInstance.maxHeartbeats 200000 in
theorem pack_diff_cont (hx : Valid c d (f,x)) (r : ℕ) (v : Euclidean m) :
    ContinuousAt (fun z : SmoothMaps S T × M =>
      fderiv ℝ (pack r (rep c d z)) (c.val z.2).val v) (f,x) := by
  have hv : ContinuousAt (fun _ : SmoothMaps S T × M => v) (f,x) := continuousAt_const
  apply (hv.prodMk (((first_cont hx).clm_apply hv).prodMk
    ((continuousAt_pi (ι := Fin r)).mpr fun i =>
      (project m n (i.val+1)).continuous.continuousAt.comp
        ((rep_diff_cont hx (i.val+1)).clm_apply hv)))).congr
  filter_upwards [valid_near hx] with z hz
  exact (pack_diff (unpack (rep_ok hz)).1 r v).symm

theorem pack_local {z : SmoothMaps S T × M} (hz : Valid c d z) (r : ℕ) :
    Local (pack r (rep c d z)) (c.val z.2).val := by
  obtain ⟨U,ho,hu,hs⟩ := (unpack (rep_ok hz)).1
  exact ⟨U,ho,hu,smooth_pack r ho hs⟩

theorem pack_near (hS : IsBoundaryless S) (he : Compatible e)
    {z : SmoothMaps S T × M} (hz : Valid c d z) :
    ∀ᶠ y in 𝓝 z.2, jetExtension r z.1 y ∈ (e (c,d)).source ∧
      e (c,d) (jetExtension r z.1 y) = pack r (rep c d z) (c.val y).val := by
  filter_upwards [nearby hz.1 (rep_ok hz),c.val.open_source.eventually_mem hz.1,
    (z.1.property z.2).1.eventually (d.val.open_source.eventually_mem hz.2)] with y hy hc hd
  exact ((he (c,d)).2.2 _ _).mp (pack_graph hS c d ⟨_,z.1.property y⟩ hc hd hy)

variable {i : Fin q → Index S T} {X : Fin q → M}
abbrev Pairs (S : Manifold m a M) (T : Manifold n b N) (q : ℕ) :=
  SmoothMaps S T × (Fin q → M)

def slot (j : Fin q) (z : Pairs S T q) := (z.1,z.2 j)
theorem slot_cont (j : Fin q) : Continuous (slot (S := S) (T := T) j) :=
  continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)

def Fits (i : Fin q → Index S T) (z : Pairs S T q) :=
  ∀ j, Valid (i j).1 (i j).2 (slot j z)

theorem fits_iff (he : Compatible e) {z : Pairs S T q} :
    Fits i z ↔ jets r z.1 z.2 ∈ (productChart e i).source := by
  have h (j : Fin q) : Valid (i j).1 (i j).2 (slot j z) ↔
      jetExtension r z.1 (z.2 j) ∈ (e (i j)).source := by rw [(he (i j)).1];rfl
  exact ⟨fun hf j _ => (h j).mp (hf j),fun hf j => (h j).mpr (hf j (mem_univ j))⟩

theorem fits_near (hx : Fits i (f,X)) : ∀ᶠ z in 𝓝 (f,X), Fits i z :=
  eventually_all.mpr fun j => (slot_cont j).continuousAt.eventually (valid_near (hx j))

def expr (r : ℕ) (i : Fin q → Index S T) (z : Pairs S T q) (w : Base m q) : Space m n r q :=
  fun j => pack r (rep (i j).1 (i j).2 (slot j z)) (w j)

theorem expr_near (hS : IsBoundaryless S) (he : Compatible e) {z : Pairs S T q}
    (hx : Fits i z) :
    ∀ᶠ y in 𝓝 z.2, expr r i z (base i y) = productChart e i (jets r z.1 y) := by
  suffices ∀ᶠ y in 𝓝 z.2, ∀ j, expr r i z (base i y) j = productChart e i (jets r z.1 y) j from
    this.mono fun _ h => funext h
  apply eventually_all.mpr
  intro j
  exact ((continuous_apply j).continuousAt.eventually (pack_near hS he (hx j))).mono fun _ h => h.2.symm

theorem expr_cont (hx : Fits i (f,X)) (r : ℕ) :
    ContinuousAt (fun z : Pairs S T q => expr r i z (base i z.2)) (f,X) :=
  continuousAt_pi.mpr fun j => (pack_cont (hx j) r).comp (f := slot j) (slot_cont j).continuousAt

theorem expr_local {z : Pairs S T q} (hx : Fits i z) (r : ℕ) :
    Local (expr r i z) (base i z.2) := by
  apply local_pi (J := fun j (w : Base m q) => pack r (rep (i j).1 (i j).2 (slot j z)) (w j))
  intro j
  exact Local.compose (x := base i z.2) (f := fun w : Base m q => w j) (pack_local (hx j) r)
    (local_of_smooth (contDiff_apply ℝ _ j))

theorem expr_diff {z : Pairs S T q} (hx : Fits i z) (r : ℕ) (v : Base m q) (j : Fin q) :
    fderiv ℝ (expr r i z) (base i z.2) v j =
      fderiv ℝ (pack r (rep (i j).1 (i j).2 (slot j z))) (base i z.2 j) (v j) := by
  let P : Space m n r q →L[ℝ] JetCoordinates m n r := ContinuousLinearMap.proj j
  let Q : Base m q →L[ℝ] Euclidean m := ContinuousLinearMap.proj j
  have ha := post_deriv (W := JetCoordinates m n r) P
    ((expr_local hx r).atPoint.differentiableAt (by simp))
  have hb := ((pack_local (hx j) r).atPoint.differentiableAt (by simp)).hasFDerivAt.comp
    (base i z.2) (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Base m q) (F := Euclidean m) Q)
  exact DFunLike.congr_fun (ha.unique hb) v

theorem expr_dir (hx : Fits i (f,X)) (r : ℕ) (v : Base m q) :
    ContinuousAt (fun z : Pairs S T q => fderiv ℝ (expr r i z) (base i z.2) v) (f,X) := by
  apply continuousAt_pi.mpr
  intro j
  apply ((pack_diff_cont (hx j) r (v j)).comp (f := slot j) (slot_cont j).continuousAt).congr
  filter_upwards [fits_near hx] with z hz
  exact (expr_diff hz r v j).symm

theorem comp_cont {A B V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ A] {Y : Type*} [TopologicalSpace Y] {y : Y}
    {G : Y → A → B} {b : Y → A} {D : B → V}
    (hD : Local D (G y (b y))) (hG : ∀ᶠ z in 𝓝 y, Local (G z) (b z))
    (hc : ContinuousAt (fun z => G z (b z)) y)
    (ha : ∀ v, ContinuousAt (fun z => fderiv ℝ (G z) (b z) v) y) :
    ContinuousAt (fun z => fderiv ℝ (D ∘ G z) (b z)) y := by
  have hb : ContinuousAt (fun z => fderiv ℝ (G z) (b z)) y := continuousAt_clm_apply.mpr ha
  apply (((hD.atPoint.continuousAt_fderiv (by simp)).comp (f := fun z => G z (b z)) hc).clm_comp hb).congr
  filter_upwards [hc.eventually hD.eventually,hG] with z hd hg
  exact (fderiv_comp _ (hd.atPoint.differentiableAt (by simp))
    (hg.atPoint.differentiableAt (by simp))).symm

theorem base_nhds (hS : IsBoundaryless S) (hx : Fits i (f,X)) :
    map (base i) (𝓝 X) = 𝓝 (base i X) := by
  rw [nhds_pi,nhds_pi]
  change map (Pi.map (fun j y => ((i j).1.val y).val)) _ = _
  rw [map_piMap_pi (by simp [Filter.cofinite_eq_bot])]
  exact congrArg Filter.pi (funext fun j => coord_nhds hS (i j).1 (hx j).1)

theorem transverse_near (hS : IsBoundaryless S) (he : Compatible e)
    (hx : Transverse e Z f X) :
    ∀ᶠ z : Pairs S T q in 𝓝 (f,X), Transverse e Z z.1 z.2 := by
  obtain ⟨i,hi,k,D,hd,G,eg,_,hs⟩ := hx
  have h : Fits i (f,X) := (fits_iff he).mpr hi
  have eq : D ∘ expr r i (f,X) =ᶠ[𝓝 (base i X)] G := by
    rw [← base_nhds hS h]
    apply eventually_map.mpr
    filter_upwards [expr_near hS he h,eg] with y hy hg
    exact (congrArg D hy).trans hg.symm
  rw [← eq.fderiv_eq] at hs
  have hD : Defines e Z i D (expr r i (f,X) (base i X)) := by
    rw [(expr_near hS he h).self_of_nhds];exact hd
  have hc := comp_cont (G := expr r i) (b := fun z => base i z.2) (D := D)
    (y := (f,X)) hD.2.1 ((fits_near h).mono fun _ hz => expr_local hz r)
    (expr_cont h r) (expr_dir h r)
  filter_upwards [hc.eventually (onto_near hs),fits_near h,
    (expr_cont h r).eventually (defines_near hD)] with z hz hfit hdef
  have hnear := expr_near hS he hfit
  have hloc : Local D (expr r i z (base i z.2)) := hdef.2.1
  refine ⟨i,(fits_iff he).mp hfit,k,D,?_,D ∘ expr r i z,?_,?_,hz⟩
  · rw [← hnear.self_of_nhds];exact hdef
  · exact hnear.mono fun _ hy => congrArg D hy
  · exact (Local.compose (f := expr r i z) hloc (expr_local hfit r)).atPoint.differentiableAt (by simp)

theorem jets_cont (hS : IsBoundaryless S) (he : Compatible e) :
    ContinuousAt (fun z : Pairs S T q => jets r z.1 z.2) (f,X) := by
  choose i hi using fun j => base_cover S T (X j) (f.val (X j))
  have h : Fits i (f,X) := hi
  apply ((productChart e i).continuousAt_iff_continuousAt_comp_left
    ((fits_near h).mono fun _ hz => (fits_iff he).mp hz)).mpr
  exact (expr_cont h r).congr ((fits_near h).mono fun _ hz => (expr_near hS he hz).self_of_nhds)

theorem chart_transfer {Y Y' W : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    [TopologicalSpace W] {g : Y → Y'} {y : Y}
    (a : OpenPartialHomeomorph Y W) (b : OpenPartialHomeomorph Y' W)
    (hy : y ∈ a.source) (hs : ∀ w ∈ a.source, g w ∈ b.source ∧ b (g w) = a w) :
    ContinuousAt g y := by
  have h := (a.open_source.eventually_mem hy).mono hs
  apply (b.continuousAt_iff_continuousAt_comp_left (f := g) (x := y) (h.mono fun _ hw => hw.1)).mpr
  exact (a.continuousAt hy).congr (h.mono fun _ hw => hw.2.symm)

theorem transfer_t2 {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    [T2Space Y'] (g : Y → Y') (hg : Function.Injective g) (h : ∀ y, ContinuousAt g y) :
    T2Space Y := T2Space.of_injective_continuous hg (continuous_iff_continuousAt.mpr h)

theorem jet_t2 (hS : IsBoundaryless S) (hT : IsBoundaryless T) (he : Compatible e) :
    T2Space (Jet S T r) := by
  obtain ⟨t,_,ht,_,_,_,b,_,hb,_⟩ := atlasLaw S T hS hT r
  refine @transfer_t2 _ _ tj t ht id Function.injective_id ?_
  intro z
  obtain ⟨i,hx,hy⟩ := base_cover S T (jetSource z) (jetTarget z)
  refine @chart_transfer _ _ _ tj t _ (g := id) z (e i) (b i) ?_ ?_
  · rw [(he i).1];exact ⟨hx,hy⟩
  · intro w hw
    exact ((hb i).2.2 w _).mp (((he i).2.2 w _).mpr ⟨hw,rfl⟩)

theorem open_test (hS : IsBoundaryless S) (hT : IsBoundaryless T) (he : Compatible e)
    (hk : IsCompact K) (hl : IsCompact L) : IsOpen (test e Z K L) := by
  let := jet_t2 hS hT he
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  apply tube (P := fun g x => jets r g x ∈ L → Transverse e Z g x) hk
  intro x hx
  by_cases h : jets r f x ∈ L
  · exact (transverse_near hS he (hf x hx h)).mono fun _ h _ => h
  · exact ((jets_cont hS he).eventually (hl.isClosed.isOpen_compl.eventually_mem h)).mono
      fun _ h hh => (h hh).elim
end Openness

theorem general : generalType.{u,v} := by
  intro m n r q a b M N _ _ S T hS hT hq _ e he Z hz K hk hi L hl hs
  exact ⟨open_test hS hT he hk hl,approx_dense (approximations hS hT hq he hz hk hi hs)⟩

theorem band : bandType.{u} := by
  intro m r q a M _ S T hS ht hq _ e he Z hz K hk hi L hl hs g
  have hT : IsBoundaryless T := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨c,_,_,hx⟩
    exact hx
  let := smoothTopology S T
  exact ⟨(open_test hS hT he hk hl).preimage continuous_subtype_val,
    approx_band ht (approximations hS hT hq he hz hk hi hs) g⟩
end
end JointTopology.DJetTest
