import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldExtension
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.InteriorHomotopyEquivalence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow

noncomputable section
namespace JointTopology.RegularSlab
open SmoothManifolds ModelData HandleData MorseData Set Filter Topology
  MaximalFlowData TangentBundleData VectorFieldData
universe u

theorem counterexample : counterexampleType := by
  let h : Icc (0 : ℝ) 1 → ℝ := Subtype.val
  let i : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let o : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hi : i ∈ slab h (-1) 0 := ⟨by change (-1 : ℝ) ≤ 0; norm_num, le_rfl⟩
  have hs : slab h (-1) 0 = {i} := by
    ext x
    exact ⟨fun hx => Subtype.ext (le_antisymm hx.2 x.property.1),
      fun hx => (show x = i from hx).symm ▸ hi⟩
  have he : level h (-1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hn : 0 ≤ h x := x.property.1
    rw [show h x = -1 from hx] at hn
    norm_num at hn
  have hem : IsEmpty (level h (-1) × Icc (-1 : ℝ) 0) := by
    rw [he]
    infer_instance
  refine ⟨inferInstance, contDiff_id, ?_, hs.symm ▸ isCompact_singleton, hs, he, hem,
    ?_, rfl, rfl, fun t => (zero_add t.val).symm, ?_⟩
  · intro x
    refine ⟨rfl, hasDerivAt_id _, ?_⟩
    intro hz
    have := DFunLike.congr_fun hz (1 : ℝ)
    simp at this
  · rintro ⟨E⟩
    exact hem.false (E.symm ⟨i,hi⟩)
  · intro bad
    rcases bad i hi (.inl rfl) with e | e
    · norm_num at e
    · have eq := congrArg Subtype.val e.1
      change (0 : ℝ) = 1 at eq
      exact zero_ne_one eq

variable {n d : ℕ} {M : Type u} [TopologicalSpace M]
  {s : Set (ModelData.Euclidean d)} {x : s} {g : s → M} {f : M → ℝ}

lemma scalarExtension {k : ModelKind} {S : Manifold n k M} (hf : IsSmoothReal S f)
    (p : M) : ∃ e G, IsChartExtension S f p e G := by
  obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U,hU,hu,G,hG,eq⟩ := (hf p).2 e he hp
  exact ⟨e,fun z => G z 0,he,hp,U,hU,hu,contDiffOn_pi.mp hG 0,
    eq.mono fun _ h => congrFun h 0⟩

lemma scalarPlot {k : ModelKind} {S : Manifold n k M} (hf : IsSmoothReal S f)
    (hg : charts S s g x) : ambient id s (f ∘ g) x := by
  obtain ⟨e,F,he,hp,U,hU,hu,hF,ef⟩ := scalarExtension hf (g x)
  obtain ⟨V,hV,hv,G,hG,eg⟩ := hg.2 e he hp
  have h : G x.val ∈ U := by rw [show G x.val = (e (g x)).val from eg.eq_of_nhds]; exact hu
  refine ⟨V ∩ G ⁻¹' U,hG.continuousOn.isOpen_inter_preimage hV hU,⟨hv,h⟩,
    F ∘ G,hF.comp (hG.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [eg, hg.1.eventually ef] with y hy h'
  exact (congrArg F hy).trans h'

variable {S : Manifold n .euclidean M} {F : CurveFamily M}

lemma flowPlot {t : s → ℝ} (ht : ambient id s t x)
    (hg : charts S s g x) (h : FlowSmoothAt S F (t x,g x)) :
    charts S s (fun y => F.curve (g y) (t y)) x := by
  obtain ⟨W,hW,hw,T,hT,et⟩ := ht
  have ct : ContinuousAt t x :=
    ((hT.continuousOn.continuousAt (hW.mem_nhds hw)).comp
      continuous_subtype_val.continuousAt).congr et
  have c : ContinuousAt (fun y => (t y,g y)) x := ct.prodMk_nhds hg.1
  refine ⟨h.1.comp (f := fun y => (t y,g y)) c,?_⟩
  intro r hr hrx
  obtain ⟨e,he,hex⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨V,hV,hv,G,hG,eg⟩ := hg.2 e he hex
  obtain ⟨U,hU,hu,A,hA,ea⟩ := h.2 e he r hr hex hrx
  let B := fun z => (T z,G z)
  have hb : B x.val ∈ U := by
    dsimp [B]
    rw [show T x.val = t x from et.eq_of_nhds,show G x.val = (e (g x)).val from eg.eq_of_nhds]
    exact hu
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) B (W ∩ V) :=
    (hT.mono inter_subset_left).prodMk (hG.mono inter_subset_right)
  refine ⟨(W ∩ V) ∩ B ⁻¹' U,hB.continuousOn.isOpen_inter_preimage (hW.inter hV) hU,
    ⟨⟨hw,hv⟩,hb⟩, A ∘ B,hA.comp (hB.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  filter_upwards [et,eg,c.eventually ea] with y hy hz ha
  exact (congrArg A (Prod.ext hy hz)).trans ha

variable {a b : ℝ}

lemma shellData (hab : a < b) (hf : IsSmoothReal S f)
    (hk : IsCompact (slab f a b))
    (speed : ∀ p t, t ∈ (F.interval p).carrier →
      HasDerivAt (fun r => f (F.curve p r)) 1 t) :
    Shell.Data S F (slab f a b) (level f a) f b := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun p =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (hf p).1
  have sub : level f a ⊆ slab f a b := by
    intro p hp
    exact ⟨(show f p = a from hp).ge,(show f p = a from hp).le.trans hab.le⟩
  refine ⟨hk,hk.of_isClosed_subset (isClosed_eq hc continuous_const) sub,sub,
    fun p hp => (show f p = a from hp).trans_lt hab,fun _ hp => hp.2,hf,hc,speed,?_,?_⟩
  · intro p hp hn
    have h : a < f p := lt_of_le_of_ne hp.1 (Ne.symm hn)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
    exact ⟨fun h => h.2, fun h => ⟨hq.le,h⟩⟩
  · intro p t ht h
    let z := F.curve p t
    have hz : f z < b := (show f z = a from h).trans_lt hab
    refine ⟨fun q => f q - a,1,one_pos,(speed p t ht).sub_const a,?_,?_⟩
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with q hq
      exact ⟨⟨fun h => sub_nonneg.mpr h.1,fun h => ⟨sub_nonneg.mp h,hq.le⟩⟩,
        sub_eq_zero.symm⟩
    · obtain ⟨e,G,he,hp,U,hU,hu,hG,eg⟩ := scalarExtension hf z
      exact ⟨e,fun y => G y - a,he,hp,U,hU,hu,hG.sub contDiffOn_const,
        eg.mono fun _ eq => congrArg (· - a) eq⟩

def timeChange (f : M → ℝ) (a b : ℝ) :
    (level f a × Icc a b) ≃ₜ Shell.tube (level f a) f b where
  toFun w := ⟨(w.2.val - a,w.1.val),w.1.property,sub_nonneg.mpr w.2.property.1,
    by rw [show f w.1.val = a from w.1.property]; exact sub_le_sub w.2.property.2 le_rfl⟩
  invFun w := (⟨w.val.2,w.property.1⟩,⟨w.val.1 + a,by linarith [w.property.2.1],
    by linarith [w.property.2.2,show f w.val.2 = a from w.property.1]⟩)
  left_inv w := Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))
  right_inv w := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem productOfSpeed {T : TangentBundleStructure S} {X : SmoothField T}
    (H : IsMaximalFamily X F) (hab : a < b) (hf : IsSmoothReal S f)
    (hk : IsCompact (slab f a b))
    (speed : ∀ p t, t ∈ (F.interval p).carrier →
      HasDerivAt (fun r => f (F.curve p r)) 1 t) :
    ProductConclusion S f a b := by
  obtain ⟨empty,E,forward,back⟩ :=
    Shell.coordinates X F H _ _ _ _ (shellData hab hf hk speed)
  let L := timeChange f a b
  let P := L.trans E
  have height (w : level f a × Icc a b) : f (P w).val = w.2.val := by
    have eq := (forward (L w)).2.2.2
    change f (P w).val = f w.1.val + (w.2.val - a) at eq
    rw [eq,show f w.1.val = a from w.1.property]
    ring
  have fw (w : level f a × Icc a b) :
      (P w).val = F.curve w.1.val (w.2.val - a) := (forward (L w)).2.2.1
  have bw (w : level f a × Icc a b) :
      w.1.val = F.curve (P w).val (a - w.2.val) ∧
      FlowSmoothAt S F (a - w.2.val,(P w).val) := by
    have h := back (E (L w))
    dsimp only at h
    rw [E.symm_apply_apply] at h
    rw [← neg_sub]
    exact ⟨h.2.2.1,h.2.1⟩
  refine ⟨empty,P,height,?_,?_⟩
  · intro w hw
    rw [fw,hw,sub_self,(H _).2.1]
  intro w d s g x _
  constructor
  · rintro ⟨hg,ht⟩
    obtain ⟨U,hU,hu,G,hG,eg⟩ := ht
    change charts S s (fun y => (P (g y)).val) x
    simp_rw [fw]
    apply flowPlot (t := fun y => (g y).2.val - a) (g := fun y => (g y).1.val)
      _ hg (forward (L (g x))).2.1
    exact ⟨U,hU,hu,fun z => G z - a,hG.sub contDiffOn_const,
      eg.mono fun _ eq => congrArg (· - a) eq⟩
  · intro hg
    change charts S s (fun y => (P (g y)).val) x at hg
    have ht : ambient id s (fun y => (g y).2.val) x := by
      have hh := scalarPlot hf hg
      simp only [Function.comp_def,height] at hh
      exact hh
    refine ⟨?_,ht⟩
    change charts S s (fun y => (g y).1.val) x
    have eq : (fun y => (g y).1.val) =
        (fun y => F.curve (P (g y)).val (a - (g y).2.val)) := funext fun y => (bw (g y)).1
    rw [eq]
    apply flowPlot (t := fun y => a - (g y).2.val) _ hg (bw (g x)).2
    obtain ⟨U,hU,hu,G,hG,eg⟩ := ht
    exact ⟨U,hU,hu,fun z => a - G z,contDiffOn_const.sub hG,
      eg.mono fun _ e => congrArg (a - ·) e⟩

open VectorFields Collars
section Lift
variable {k : ModelKind} {R : Manifold n k M} (B : TangentBundleStructure R)

def action (u : GlobalSmooth R) (p : M) : TangentSpace R p →ₗ[ℝ] ℝ where
  toFun v := v.val (globalToGerm R p u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma positiveAt (u : GlobalSmooth R) (p : M) (hr : ¬ IsCritical R u.val p) :
    ∃ X : SmoothField B, 0 < action u p (X.val p) := by
  classical
  let _ := R.topologicalManifold.hausdorff
  obtain ⟨e,G,he,hp,U,hU,hu,hG,eg⟩ :=
    scalarExtension ((mem_globalSmoothAlgebra_iff R _).mp u.property) p
  have hn : fderiv ℝ G (e p).val ≠ 0 :=
    fun h => hr ⟨e,G,⟨he,hp,U,hU,hu,hG,eg⟩,h⟩
  have hv : ∃ v, 0 < fderiv ℝ G (e p).val v := by
    by_contra! h
    apply hn
    ext v
    exact le_antisymm (h v) (by simpa using h (-v))
  obtain ⟨v,hv⟩ := hv
  obtain ⟨χ,hχ,_,⟨V,_,hV,h1⟩,hs⟩ :=
    exists_smooth_cutoff R {p} e.source isClosed_singleton e.open_source (singleton_subset_iff.mpr hp)
  let X : SmoothField B := ⟨weightedChartSection B e he χ v,
    weightedChartSection_smooth B e he χ hχ hs v⟩
  refine ⟨X,?_⟩
  change 0 < (X.val p).val (globalToGerm R p u)
  rw [tangent_action_coordinates R B.fiberCoordinates p e he hp _ _ G
    ⟨⟨U,hU,hu,hG⟩,Germ.coe_eq.mpr eg⟩]
  have hχp : χ p = 1 := h1 (hV (mem_singleton _))
  simpa [X,weightedChartSection,hp,hχp] using hv

lemma scalarContinuous (hf : IsSmoothReal R f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun p =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (hf p).1

lemma unitField (u : GlobalSmooth R) (hr : ∀ p, ¬ IsCritical R u.val p) :
    ∃ X : SmoothField B, ∀ p, action u p (X.val p) = 1 := by
  classical
  let U := fun X : SmoothField B => {p | 0 < action u p (X.val p)}
  have ho (X : SmoothField B) : IsOpen (U X) :=
    isOpen_lt continuous_const (scalarContinuous (field_action_smooth R B X u))
  obtain ⟨ρ,hρ,hs⟩ := exists_smooth_partition R U ho (fun p => positiveAt B u p (hr p))
  let V := fun (X : SmoothField B) (p : M) => ρ X p • X.val p
  let Y : SmoothField B := ⟨fun p => ∑ᶠ X, V X p,
    section_finsum_smooth B V (fun X => ModelData.sectionSupport (ρ X)) hρ.2.2.1
      (fun X p hp => by
        have hz : ρ X p = 0 := by by_contra hn; exact hp (subset_closure hn)
        simp [V,hz])
      (fun X => (TangentBundle.operations_smooth R B R id X.val X.val (ρ X)).2
        X.smooth (hρ.1 X))⟩
  let r := fun p => action u p (Y.val p)
  have pos (p : M) : 0 < r p := by
    have fin : Function.HasFiniteSupport (fun X => ρ X p) :=
      (hρ.2.2.1.point_finite p).subset fun _ h => subset_closure h
    have sub : Function.support (fun X => V X p) ⊆ fin.toFinset := by
      intro X h
      apply fin.mem_toFinset.mpr
      intro hz
      exact h (by simp [V,show ρ X p = 0 from hz])
    have nonempty : fin.toFinset.Nonempty := by
      by_contra h
      have hz (X : SmoothField B) : ρ X p = 0 := by
        by_contra hn
        exact h ⟨X,fin.mem_toFinset.mpr hn⟩
      have eq := hρ.2.2.2 p
      simp [hz] at eq
    change 0 < action u p (∑ᶠ X, V X p)
    rw [finsum_eq_sum_of_support_subset _ sub,map_sum]
    apply Finset.sum_pos _ nonempty
    intro X hX
    have hn : ρ X p ≠ 0 := fin.mem_toFinset.mp hX
    dsimp [V]
    rw [map_smul,smul_eq_mul]
    exact mul_pos (lt_of_le_of_ne (hρ.2.1 X p) hn.symm) (hs X (subset_closure hn))
  refine ⟨⟨fun p => (r p)⁻¹ • Y.val p,
    (TangentBundle.operations_smooth R B R id Y.val Y.val (fun p => (r p)⁻¹)).2
      Y.smooth (scalarContDiff_inv (field_action_smooth R B Y u) (fun p => (pos p).ne'))⟩,?_⟩
  intro p
  change action u p ((r p)⁻¹ • Y.val p) = 1
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (pos p).ne'

end Lift

lemma speedOfUnit {B : TangentBundleStructure S} {X : SmoothField B}
    (H : IsMaximalFamily X F) (u : GlobalSmooth S)
    (h : ∀ p, action u p (X.val p) = 1) (p : M) (t : ℝ)
    (ht : t ∈ (F.interval p).carrier) :
    HasDerivAt (fun r => u.val (F.curve p r)) 1 t := by
  let q := F.curve p t
  obtain ⟨e,G,he,hq,U,hU,hu,hG,eg⟩ :=
    scalarExtension ((mem_globalSmoothAlgebra_iff S _).mp u.property) q
  have hv := h q
  change (X.val q).val (globalToGerm S q u) = 1 at hv
  rw [tangent_action_coordinates S B.fiberCoordinates q e he hq _ _ G
    ⟨⟨U,hU,hu,hG⟩,Germ.coe_eq.mpr eg⟩] at hv
  have hc := (H p).2.2.1
  have hd := (hG.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  rw [← hv]
  apply (hd.hasFDerivAt.comp_hasDerivAt t (hc.2 t ht e he hq).2).congr_of_eventuallyEq
  exact (hc.1.continuousAt ((F.interval p).isOpen.mem_nhds ht)).eventually eg.symm

theorem productOfRegular (hab : a < b) (hf : IsSmoothReal S f)
    (hk : IsCompact (slab f a b)) (hr : ∀ p, ¬ IsCritical S f p) :
    ProductConclusion S f a b := by
  obtain ⟨B⟩ := TangentBundle.exists_bundle S
  let u : GlobalSmooth S := ⟨f,(mem_globalSmoothAlgebra_iff S _).mpr hf⟩
  obtain ⟨X,h⟩ := unitField B u hr
  obtain ⟨F,H⟩ := Flow.flow.1 S B X
  exact productOfSpeed H hab hf hk (speedOfUnit H u h)

section Restrict
variable {k : ModelKind} {R : Manifold n k M}

lemma regularIff {B : TangentBundleStructure R} (u : GlobalSmooth R) (p : M) :
    (¬ IsCritical R u.val p) ↔ ∃ X : SmoothField B, 0 < action u p (X.val p) := by
  refine ⟨positiveAt B u p,?_⟩
  rintro ⟨X,hX⟩ ⟨e,G,⟨he,hp,V,hV,hv,hG,eg⟩,hz⟩
  change 0 < (X.val p).val (globalToGerm R p u) at hX
  rw [tangent_action_coordinates R B.fiberCoordinates p e he hp _ _ G
    ⟨⟨V,hV,hv,hG⟩,Germ.coe_eq.mpr eg⟩,hz] at hX
  exact lt_irrefl _ hX

lemma regularOpen (hf : IsSmoothReal R f) : IsOpen {p | ¬ IsCritical R f p} := by
  obtain ⟨B⟩ := TangentBundle.exists_bundle R
  let u : GlobalSmooth R := ⟨f,(mem_globalSmoothAlgebra_iff R _).mpr hf⟩
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨X,hX⟩ := positiveAt B u p hp
  have hc : Continuous (fun q => action u q (X.val q)) :=
    scalarContinuous (field_action_smooth R B X u)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hX)] with q hq
  exact (regularIff (B := B) u q).mpr ⟨X,hq⟩

open private euclideanInteriorChart euclideanInteriorChart_source from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

lemma regularDomain (hf : IsSmoothReal R f) (U : Set M) (ho : IsOpen U)
    (hi : Disjoint U (boundary R)) (hr : ∀ p ∈ U, ¬ IsCritical R f p) :
    ∃ E : Manifold n .euclidean U, IsSmoothReal E (f ∘ Subtype.val) ∧
      (∀ p, ¬ IsCritical E (f ∘ Subtype.val) p) ∧
      ∀ {d : ℕ} (s : Set (ModelData.Euclidean d)) (g : s → U) (x : s),
        charts E s g x ↔ restricted R U s g x := by
  let _ := R.topologicalManifold.hausdorff
  let _ := R.topologicalManifold.secondCountable
  let c := fun (e : ModelData.ModelChart n k M) (h : Nonempty U) =>
    (euclideanInteriorChart e).subtypeRestr (s := ⟨U,ho⟩) h
  let A : Set (ModelData.ModelChart n .euclidean U) :=
    {d | ∃ e ∈ R.smoothStructure.val, ∃ h, d = c e h}
  have src (p : U) (e) (he : e ∈ R.smoothStructure.val) (h : Nonempty U) :
      p ∈ (c e h).source ↔ p.val ∈ e.source := by
    simp only [c, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage]
    rw [euclideanInteriorChart_source]
    refine ⟨fun hp => hp.1,fun hp => ⟨hp,?_⟩⟩
    by_contra hn
    exact Set.disjoint_left.mp hi p.property ((intrinsicBoundary_iff_chart R e he _ hp).mpr
      ((mem_modelFace_iff_not_mem_interior (e p.val)).mpr hn))
  have cov : AtlasData.IsAtlas A := by
    intro p
    obtain ⟨e,he,hp⟩ := R.smoothStructure.property.1.1 p.val
    exact ⟨c e ⟨p⟩,⟨e,he,⟨p⟩,rfl⟩,(src p e he _).mpr hp⟩
  have test : ∀ d ∈ A, DGlue.Tests (restricted R U) d := by
    rintro _ ⟨e,he,h,rfl⟩ d s g x hx
    refine (DGlue.testChart R he s (Subtype.val ∘ g) x ((src _ e he h).mp hx)).trans ?_
    exact and_congr Topology.IsInducing.subtypeVal.continuousAt_iff.symm Iff.rfl
  obtain ⟨E,hA,_,ht⟩ := DGlue.assemble (restricted R U) ∅ cov test
    (by intros; simp [BoundaryData.modelFace]) (by simp)
  have extn (p : U) : ∃ e G, IsChartExtension E (f ∘ Subtype.val) p e G ∧
      fderiv ℝ G (e p).val ≠ 0 := by
    obtain ⟨e,G,h⟩ := scalarExtension hf p.val
    have ne : fderiv ℝ G (e p.val).val ≠ 0 := fun hz => hr _ p.property ⟨e,G,h,hz⟩
    obtain ⟨he,hp,V,hV,hv,hG,eg⟩ := h
    exact ⟨c e ⟨p⟩,G,⟨hA ⟨e,he,⟨p⟩,rfl⟩,(src p e he _).mpr hp,V,hV,hv,hG,
      continuousAt_subtype_val.eventually eg⟩,ne⟩
  have smooth : IsSmoothReal E (f ∘ Subtype.val) := by
    intro p
    obtain ⟨e,G,⟨he,hp,V,hV,hv,hG,eg⟩,_⟩ := extn p
    exact scalarContDiffAt_of_chart E.smoothStructure.property.1 he hp ⟨V,hV,hv,G,hG,eg⟩
  refine ⟨E,smooth,?_,ht⟩
  intro p
  obtain ⟨B⟩ := TangentBundle.exists_bundle E
  let u : GlobalSmooth E := ⟨_,(mem_globalSmoothAlgebra_iff E _).mpr smooth⟩
  obtain ⟨e,G,⟨he,hp,V,hV,hv,hG,eg⟩,hn⟩ := extn p
  rintro ⟨d,H,⟨hd,hdp,W,hW,hw,hH,eh⟩,hz⟩
  apply hn
  ext v
  let w := (B.fiberCoordinates.equiv e he p hp).symm v
  have h := tangent_action_coordinates E B.fiberCoordinates p e he hp w (globalToGerm E p u)
    G ⟨⟨V,hV,hv,hG⟩,Germ.coe_eq.mpr eg⟩
  rw [tangent_action_coordinates E B.fiberCoordinates p d hd hdp w _ H
    ⟨⟨W,hW,hw,hH⟩,Germ.coe_eq.mpr eh⟩,hz] at h
  simpa [w] using h.symm
end Restrict

def shrink (U K : Set M) (h : K ⊆ U) : K ≃ₜ (Subtype.val ⁻¹' K : Set U) where
  toFun p := ⟨⟨p.val,h p.property⟩,p.property⟩
  invFun q := ⟨q.val.val,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem interiorProduct {k : ModelKind} {R : Manifold n k M}
    (hi : Disjoint (slab f a b) (boundary R)) (hab : a < b)
    (hf : IsSmoothReal R f) (hk : IsCompact (slab f a b))
    (hr : ∀ p ∈ slab f a b, ¬ IsCritical R f p) : ProductConclusion R f a b := by
  let U := {p | ¬ IsCritical R f p} ∩ (boundary R)ᶜ
  have ho : IsOpen U := (regularOpen hf).inter (isClosed_intrinsicBoundary R).isOpen_compl
  have sub : slab f a b ⊆ U := fun p hp => ⟨hr p hp,Set.disjoint_left.mp hi hp⟩
  have lo : level f a ⊆ U := by
    intro p hp
    apply sub
    rw [slab,mem_preimage,show f p = a from hp]
    exact left_mem_Icc.mpr hab.le
  obtain ⟨E,hg,reg,plots⟩ := regularDomain hf U ho
    (Set.disjoint_left.mpr fun _ hp h => hp.2 h) (fun _ h => h.1)
  let L := shrink U (level f a) lo
  let K := shrink U (slab f a b) sub
  have comp : IsCompact (slab (f ∘ (Subtype.val : U → M)) a b) := by
    let _ := isCompact_iff_compactSpace.mp hk
    exact isCompact_iff_compactSpace.mpr (K.compactSpace)
  obtain ⟨_,P,height,base,smooth⟩ := productOfRegular hab hg comp reg
  let Q := (L.prodCongr (Homeomorph.refl (Icc a b))).trans (P.trans K.symm)
  refine ⟨?_,Q,fun w => height (L w.1,w.2),fun w h =>
    congrArg Subtype.val (base (L w.1,w.2) h),?_⟩
  · intro h
    apply eq_empty_of_forall_notMem
    intro p hp
    have hq := (Q.symm ⟨p,hp⟩).1.property
    exact (Set.nonempty_iff_ne_empty.mp ⟨_,hq⟩) h
  · intro w d s g x _
    let j := fun y => (L (g y).1,(g y).2)
    have h := smooth (j x) d s j x rfl
    simp only [pair,restricted] at h
    rw [plots,plots] at h
    exact h

open Absorption
open private localSolve shearReg shearSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb

lemma stretch {c : ℝ} (hc : c < a) (hab : a < b) :
    ∃ e : ℝ ≃o ℝ, e a = b ∧ (∀ t ≤ (c+a)/2, e t = t) ∧
      ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm := by
  let C := cutoff (a-c) (sub_pos.mpr hc)
  let g := fun t => t + (b-a)*C.r (t-a)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_id.add (contDiff_const.mul (C.sm.comp (contDiff_id.sub contDiff_const)))
  have inc : StrictMono g := by
    intro x y h
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
      (C.mono (sub_le_sub h.le le_rfl)) (sub_nonneg.mpr hab.le))
  have lo (t) (ht : t ≤ (c+a)/2) : g t = t := by
    dsimp [g]
    rw [C.lo _ (by linarith),mul_zero,add_zero]
  have hi (t) (ht : a ≤ t) : g t = t + (b-a) := by
    dsimp [g]
    rw [C.hi _ (by linarith),mul_one]
  have surj : Function.Surjective g := by
    apply hg.continuous.surjective
    · apply tendsto_atTop.2
      intro r
      filter_upwards [eventually_ge_atTop a,eventually_ge_atTop r] with t ht hr
      rw [hi t ht]; linarith
    · apply tendsto_atBot.2
      intro r
      filter_upwards [eventually_le_atBot ((c+a)/2),eventually_le_atBot r] with t ht hr
      rwa [lo t ht]
  let e := StrictMono.orderIsoOfSurjective g inc surj
  refine ⟨e,by change g a = b; rw [hi a le_rfl]; ring,lo,hg,?_⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  let p : Absorption.Plane := (b-a,e.symm t - a)
  obtain ⟨V,hV,hp,G,hG,hq⟩ := localSolve (shearSmooth C.sm) p
    (shearReg C.sm C.mono p (sub_nonneg.mpr hab.le))
  have ep : shear C.r p = (b-a,t-a) := by
    have eq : g (e.symm t) = t := e.apply_symm_apply t
    refine Prod.ext rfl ?_
    dsimp [shear,p]
    unfold g at eq
    linarith
  rw [ep] at hp
  let z := fun y => (b-a,y-a)
  have hz : ContDiff ℝ (⊤ : ℕ∞) z := contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  apply (((hG.contDiffAt (hV.mem_nhds hp)).comp t (hz.contDiffAt (x := t))).snd.add
    (contDiffAt_const (c := a))).congr_of_eventuallyEq
  filter_upwards [hz.continuous.continuousAt.eventually (hV.eventually_mem hp)] with y hy
  have h := hq (z y) hy
  have h1 : (G (z y)).1 = b-a := congrArg Prod.fst h
  have h2 : (G (z y)).2 + (G (z y)).1 * C.r (G (z y)).2 = y-a := congrArg Prod.snd h
  rw [h1] at h2
  apply e.injective
  rw [e.apply_symm_apply]
  change y = g ((G (z y)).2 + a)
  dsimp [g]
  rw [add_sub_cancel_right]
  linarith

section Compression
variable {k : ModelKind} {R : Manifold n k M} {c l r : ℝ} {K L : Set M}

structure Band (R : Manifold n k M) (f : M → ℝ) (c b : ℝ) (K L : Set M) where
  closed : IsClosed K
  localMem : ∀ p ∈ K, c < f p → ∀ᶠ q in 𝓝 p, f q ≤ b → q ∈ K
  P : (L × Icc c b) ≃ₜ K
  height : ∀ w, f (P w).val = w.2.val
  smooth : ∀ w, matchesAt (pair (restricted R L) (ambient Subtype.val)) (restricted R K) P w

namespace Band
variable (D : Band R f c b K L)

lemma coord (p : K) : (D.P.symm p).2.val = f p.val := by
  rw [← D.height,D.P.apply_symm_apply]

structure Change (c b l r : ℝ) where
  e : ℝ ≃o ℝ
  sm : ContDiff ℝ (⊤ : ℕ∞) e
  fixed : ∀ᶠ t in 𝓝 c, e t = t
  top : e l = r
  src : l ≤ b
  tgt : r ≤ b

variable (A : Change c b l r)

def shift (p : K) (hp : f p.val ≤ l) : K :=
  D.P ((D.P.symm p).1,⟨A.e (f p.val),by
    have hc := (D.P.symm p).2.property.1
    rw [D.coord] at hc
    exact (A.fixed.self_of_nhds.ge.trans (A.e.monotone hc)),
    (A.e.monotone hp).trans (A.top.le.trans A.tgt)⟩)

open Classical in
def move (p : sublevel f l) : M :=
  if h : p.val ∈ K then (D.shift A ⟨p.val,h⟩ p.property).val else p.val

lemma onBand (p : sublevel f l) (h : p.val ∈ K) :
    D.move A p = (D.shift A ⟨p.val,h⟩ p.property).val := dite_eq_left h

lemma outside (p : sublevel f l) (h : p.val ∉ K) : D.move A p = p.val := dite_eq_right h

lemma movedHeight (p : K) (hp : f p.val ≤ l) :
    f (D.shift A p hp).val = A.e (f p.val) := D.height _

lemma unchanged (p : sublevel f l) (hp : A.e (f p.val) = f p.val) : D.move A p = p.val := by
  by_cases h : p.val ∈ K
  · rw [D.onBand A p h]
    refine congrArg (fun q : K => q.val) (show D.shift A ⟨p.val,h⟩ p.property = ⟨p.val,h⟩ from ?_)
    apply D.P.symm.injective
    unfold shift
    rw [D.P.symm_apply_apply]
    refine Prod.ext rfl (Subtype.ext (hp.trans (D.coord ⟨p.val,h⟩).symm))
  exact D.outside A p h

lemma target (outsideLow : ∀ p ∉ K, f p ≤ l → f p ≤ r) (p : sublevel f l) :
    D.move A p ∈ sublevel f r := by
  by_cases h : p.val ∈ K
  · change f (D.move A p) ≤ r
    rw [D.onBand A p h]
    erw [D.movedHeight]
    exact (A.e.monotone p.property).trans A.top.le
  rw [D.outside A p h]
  exact outsideLow _ h p.property

lemma localForm (hf : Continuous f) {Y : Type*} [TopologicalSpace Y]
    {g : Y → sublevel f l} {x : Y} (hg : ContinuousAt (Subtype.val ∘ g) x) :
    (D.move A ∘ g =ᶠ[𝓝 x] Subtype.val ∘ g) ∨
    ∃ w v : Y → L × Icc c b, ContinuousAt v x ∧
      (Subtype.val ∘ D.P ∘ w =ᶠ[𝓝 x] Subtype.val ∘ g) ∧
      (Subtype.val ∘ D.P ∘ v =ᶠ[𝓝 x] D.move A ∘ g) ∧
      Prod.fst ∘ v = Prod.fst ∘ w ∧
      (∀ᶠ y in 𝓝 x, (v y).2.val = A.e (w y).2.val) := by
  classical
  by_cases h : (g x).val ∈ K
  case neg =>
    left
    filter_upwards [hg.eventually (D.closed.isOpen_compl.eventually_mem h)] with y hy
    exact D.outside A _ hy
  have hc := (D.P.symm ⟨_,h⟩).2.property.1
  rw [D.coord] at hc
  have ht := hf.continuousAt.comp hg
  rcases hc.eq_or_lt with he|hlt
  · left
    have eq : c = f (g x).val := he
    have ha := A.fixed
    rw [show 𝓝 c = 𝓝 (f (g x).val) from congrArg nhds eq] at ha
    filter_upwards [ht.eventually ha] with y hy
    exact D.unchanged A _ hy
  right
  have ev : ∀ᶠ y in 𝓝 x, (g y).val ∈ K :=
    (hg.eventually (D.localMem _ h hlt)).mono fun y hy => hy
      (le_trans (g y).property A.src)
  let q : Y → K := fun y => if hy : (g y).val ∈ K then ⟨_,hy⟩ else ⟨_,h⟩
  have eq (y) (hy : (g y).val ∈ K) : q y = ⟨_,hy⟩ := dite_eq_left hy
  have cq : ContinuousAt q x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hg.congr (ev.mono fun y hy => (congrArg Subtype.val (eq y hy)).symm))
  have low (y) : f (q y).val ≤ l := by
    dsimp [q]
    split
    · exact (g y).property
    · exact (g x).property
  let w := D.P.symm ∘ q
  let v := fun y => D.P.symm (D.shift A (q y) (low y))
  have ve (y) : (v y).1 = (w y).1 ∧ (v y).2.val = A.e (f (q y).val) := by
    dsimp [v,shift,w]
    rw [D.P.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  refine ⟨w,v,?_,?_,?_,funext fun y => (ve y).1,Eventually.of_forall fun y => ?_⟩
  · have cw := D.P.symm.continuous.continuousAt.comp cq
    have cv : ContinuousAt (fun y => (v y).2) x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        ((A.sm.continuous.continuousAt.comp (hf.continuousAt.comp
          (continuousAt_subtype_val.comp cq))).congr
            (Eventually.of_forall fun y => (ve y).2.symm))
    exact ((cw.fst.congr (Eventually.of_forall fun y => (ve y).1.symm)).prodMk_nhds cv)
  · filter_upwards [ev] with y hy
    simp [w,eq y hy]
  · filter_upwards [ev] with y hy
    simp only [Function.comp_apply,v,D.P.apply_symm_apply,D.onBand A _ hy]
    simp [eq y hy]
  · exact (ve y).2.trans (congrArg A.e (D.coord (q y)).symm)

lemma moveContinuous (hf : Continuous f) : Continuous (D.move A) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases D.localForm A hf (g := id) (x := x) continuousAt_subtype_val with h|⟨_,v,hv,_,h,_⟩
  · exact continuousAt_subtype_val.congr h.symm
  · exact (continuousAt_subtype_val.comp (D.P.continuous.continuousAt.comp hv)).congr h

lemma moveSmooth (hf : Continuous f) (g : s → sublevel f l)
    (hg : restricted R (sublevel f l) s g x) : charts R s (D.move A ∘ g) x := by
  rcases D.localForm A hf (g := g) (x := x) hg.1 with h|⟨w,v,_,hw,hv,h1,h2⟩
  · exact (DGlue.chartsCongr R h.symm).mp hg
  have h := (D.smooth _ d s w x rfl).mpr ((DGlue.chartsCongr R hw).mpr hg)
  apply (DGlue.chartsCongr R hv).mp
  apply (D.smooth _ d s v x rfl).mp
  constructor
  · rw [h1]
    exact h.1
  obtain ⟨V,hV,hx,G,hG,eg⟩ := h.2
  refine ⟨V,hV,hx,A.e ∘ G,A.sm.comp_contDiffOn hG,?_⟩
  filter_upwards [eg,h2] with y he hy
  exact (congrArg A.e he).trans hy.symm

lemma undo (B : Change c b r l) (inv : Function.LeftInverse B.e A.e)
    (p : sublevel f l) (hp : D.move A p ∈ sublevel f r) :
    D.move B ⟨_,hp⟩ = p.val := by
  by_cases h : p.val ∈ K
  · let q : K := ⟨p.val,h⟩
    let y := D.shift A q p.property
    have eq : D.move A p = y.val := D.onBand A p h
    have hy : f y.val ≤ r := eq ▸ (show f (D.move A p) ≤ r from hp)
    have he : (⟨_,hp⟩ : sublevel f r) = ⟨y.val,hy⟩ := Subtype.ext eq
    rw [he,D.onBand B _ y.property]
    refine congrArg (fun z : K => z.val) (show D.shift B y hy = q from ?_)
    apply D.P.symm.injective
    unfold shift
    rw [D.P.symm_apply_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp [y,shift]; rw [D.P.symm_apply_apply]
    · change B.e (f y.val) = (D.P.symm q).2.val
      rw [D.coord,show f y.val = A.e (f q.val) from D.movedHeight A q p.property,inv _]
  have hn : D.move A p ∉ K := by rwa [D.outside A p h]
  exact (D.outside B _ hn).trans (D.outside A p h)

end Band

theorem absorbBand (D : Band R f c b K L) (hc : c < a) (hab : a < b)
    (hf : Continuous f) (sub : slab f a b ⊆ K) :
    ∃ E : sublevel f a ≃ₜ sublevel f b,
      (∀ p, p.val ∉ K → (E p).val = p.val) ∧
      ∀ p, matchesAt (restricted R (sublevel f a)) (restricted R (sublevel f b)) E p := by
  obtain ⟨e,he,lo,sm,si⟩ := stretch hc hab
  have ev : ∀ᶠ t in 𝓝 c, e t = t :=
    (gt_mem_nhds (show c < (c+a)/2 by linarith) : ∀ᶠ t in 𝓝 c, t < (c+a)/2).mono
      fun t ht => lo t ht.le
  let A : Band.Change c b a b := ⟨e,sm,ev,he,hab.le,le_rfl⟩
  let B : Band.Change c b b a := ⟨e.symm,si,ev.mono fun t h => e.symm_apply_eq.mpr h.symm,
    e.symm_apply_eq.mpr he.symm,le_rfl,hab.le⟩
  have hA := D.target A (fun _ _ h => h.trans hab.le)
  have hB := D.target B (fun p hp h => le_of_not_ge fun h' => hp (sub ⟨h',h⟩))
  let E : sublevel f a ≃ₜ sublevel f b := {
    toFun := fun p => ⟨_,hA p⟩
    invFun := fun p => ⟨_,hB p⟩
    left_inv := fun p => Subtype.ext (D.undo A B e.symm_apply_apply p (hA p))
    right_inv := fun p => Subtype.ext (D.undo B A e.apply_symm_apply p (hB p))
    continuous_toFun := (D.moveContinuous A hf).subtype_mk _
    continuous_invFun := (D.moveContinuous B hf).subtype_mk _ }
  refine ⟨E, D.outside A,?_⟩
  intro p d s g x _
  refine ⟨D.moveSmooth A hf g,fun h => ?_⟩
  have h' : restricted R (sublevel f a) s (E.symm ∘ E ∘ g) x :=
    D.moveSmooth B hf (E ∘ g) h
  rwa [show E.symm ∘ E ∘ g = g from funext fun y => E.symm_apply_apply _] at h'

end Compression

lemma thickening [T2Space M] [LocallyCompactSpace M] {U : Set M}
    (hf : Continuous f) (hk : IsCompact (slab f a b)) (ho : IsOpen U) (hu : slab f a b ⊆ U) :
    ∃ V : Set M, IsOpen V ∧ slab f a b ⊆ V ∧ V ⊆ U ∧
      ∃ c < a, IsCompact (V ∩ slab f c b) := by
  obtain ⟨C,hC,hv,hU⟩ := exists_compact_between hk ho hu
  let Z := (C ∩ (interior C)ᶜ) ∩ sublevel f b
  have hz : IsCompact Z := (hC.inter_right isOpen_interior.isClosed_compl).inter_right
    (isClosed_le hf continuous_const)
  have gap : ∃ c < a, ∀ p ∈ Z, f p < c := by
    rcases Z.eq_empty_or_nonempty with he|hn
    · exact ⟨a-1,by linarith,by simp [he]⟩
    obtain ⟨p,hp,hm⟩ := hz.exists_isMaxOn hn hf.continuousOn
    have lt : f p < a := lt_of_not_ge fun h => hp.1.2 (hv ⟨h,hp.2⟩)
    obtain ⟨c,hc,ha⟩ := exists_between lt
    exact ⟨c,ha,fun q hq => lt_of_le_of_lt (hm hq) hc⟩
  obtain ⟨c,hc,hgap⟩ := gap
  refine ⟨interior C,isOpen_interior,hv,interior_subset.trans hU,c,hc,?_⟩
  have eq : interior C ∩ slab f c b = C ∩ slab f c b := by
    apply Set.Subset.antisymm (inter_subset_inter interior_subset (Set.Subset.refl _))
    intro p hp
    exact ⟨Classical.byContradiction fun h => (not_lt.mpr hp.2.1) (hgap p ⟨⟨hp.1,h⟩,hp.2.2⟩),hp.2⟩
  rw [eq]
  exact hC.inter_right (isClosed_Icc.preimage hf)

theorem interiorAbsorb {k : ModelKind} {R : Manifold n k M}
    (hi : Disjoint (slab f a b) (boundary R)) (hab : a < b)
    (hf : IsSmoothReal R f) (hk : IsCompact (slab f a b))
    (hr : ∀ p ∈ slab f a b, ¬ IsCritical R f p) : AbsorbConclusion R f a b := by
  let _ := R.topologicalManifold.hausdorff
  let _ := TopologicalManifold.locallyCompactSpace R.topologicalManifold
  intro _ U ho hu
  have cf := scalarContinuous hf
  obtain ⟨V,hV,hv,hsub,c,hc,comp⟩ := thickening cf hk
    (ho.inter ((regularOpen hf).inter (isClosed_intrinsicBoundary R).isOpen_compl))
    (fun p hp => ⟨hu hp,hr p hp,Set.disjoint_left.mp hi hp⟩)
  obtain ⟨E,hg,reg,plots⟩ := regularDomain hf V hV
    (Set.disjoint_left.mpr fun _ hp h => (hsub hp).2.2 h) (fun _ h => (hsub h).2.1)
  let K := V ∩ slab f c b
  let L := V ∩ level f c
  let J : K ≃ₜ slab (f ∘ (Subtype.val : V → M)) c b := {
    toFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩
    invFun := fun p => ⟨p.val.val,p.val.property,p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let I : L ≃ₜ level (f ∘ (Subtype.val : V → M)) c := {
    toFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩
    invFun := fun p => ⟨p.val.val,p.val.property,p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  obtain ⟨_,P,height,_,smooth⟩ := productOfRegular (hc.trans hab) hg
    (isCompact_iff_compactSpace.mpr J.compactSpace) reg
  let Q := (I.prodCongr (Homeomorph.refl (Icc c b))).trans (P.trans J.symm)
  have loc : ∀ p ∈ K, c < f p → ∀ᶠ q in 𝓝 p, f q ≤ b → q ∈ K := by
    intro p hp h
    filter_upwards [hV.eventually_mem hp.1,cf.continuousAt.eventually (lt_mem_nhds h)]
      with q hq h'
    exact fun h'' => ⟨hq,h'.le,h''⟩
  have band : Nonempty (Band R f c b K L) := by
    refine ⟨⟨comp.isClosed,loc,Q,fun w => height (I w.1,w.2),?_⟩⟩
    intro w d s g x _
    let j := fun y => (I (g y).1,(g y).2)
    have h := smooth (j x) d s j x rfl
    simp only [pair,restricted] at h
    rw [plots,plots] at h
    exact h
  obtain ⟨Q',fixed,hQ⟩ := absorbBand band.some hc hab cf
    (fun p hp => ⟨hv hp,hc.le.trans hp.1,hp.2⟩)
  exact ⟨Q',fun p hn => fixed p fun h => hn (hsub h.1).1,hQ⟩

theorem interior : interiorType.{u} := by
  intro n k M inst R f a b hi hab hf hk hr
  exact ⟨interiorProduct hi hab hf hk hr,interiorAbsorb hi hab hf hk hr⟩

section Double
open CollarData BoundaryOrientationData
open private contDiffOn_snoc from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
variable {W : Body.{u} (n+1)}
  {N : Manifold n .euclidean (boundary W.smooth)}

lemma fullCollar (hn : IsNaturalBoundary W.smooth N) :
    Nonempty (HandleData.Collar N W Subtype.val) := by
  obtain ⟨C⟩ := Collars.collar_exists W.smooth
  let j := Subtype.val ∘ C.toHomeomorph
  have hj : IsOpenEmbedding j :=
    C.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp C.toHomeomorph.isOpenEmbedding
  refine ⟨⟨1,one_pos,j,C.zero_section,
    InteriorHomotopies.collar_mem_boundary_iff C,hj,?_⟩⟩
  intro z d s g x _
  obtain ⟨e,he,hex⟩ := W.smooth.smoothStructure.property.1.1 (g x).1.val
  obtain ⟨r,hr,hface⟩ := hn.2 e he ⟨⟨_,hex⟩⟩
  have hrx : (g x).1 ∈ r.source := by rw [hface.1]; exact hex
  obtain ⟨b,hb,hbx⟩ := W.smooth.smoothStructure.property.1.1 (j (g x))
  rw [DGlue.testChart W.smooth hb s _ x hbx]
  have eq (cg : ContinuousAt g x) :
      (fun y => collarCoordinates e (g y)) =ᶠ[𝓝 x]
        fun y => Fin.snoc (r (g y).1).val (g y).2.val := by
    filter_upwards [cg.fst.eventually (r.open_source.eventually_mem hrx)] with y hy
    apply collarCoordinates_eq_face hface
    rw [hface.1] at hy
    exact hy
  constructor
  · rintro ⟨hbase,T,hT,ht,t,ht',et⟩
    have cg : ContinuousAt g x :=
      hbase.1.prodMk_nhds (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (((ht'.continuousOn.continuousAt (hT.mem_nhds ht)).comp continuousAt_subtype_val).congr et))
    refine ⟨hj.continuous.continuousAt.comp cg,?_⟩
    obtain ⟨V,hV,hv,G,hG,eg⟩ := hbase.2 r hr hrx
    let H := fun y => (Fin.snoc (G y) (t y) : ModelData.Euclidean (n+1))
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H (V ∩ T) :=
      contDiffOn_snoc (hG.mono inter_subset_left) (ht'.mono inter_subset_right)
    have eh : (fun y : s => H y.val) =ᶠ[𝓝 x] fun y => collarCoordinates e (g y) := by
      filter_upwards [eg,et,eq cg] with y h k l
      rw [l]
      exact congrArg₂ (fun v a => Fin.snoc v a) h k
    obtain ⟨U,hU,hu,F,hF,ef⟩ := C.smooth_forward e b he hb (g x) hex hbx
    have hm : H x.val ∈ U := by rw [show H x.val = _ from eh.eq_of_nhds]; exact hu
    refine ⟨_,hH.continuousOn.isOpen_inter_preimage (hV.inter hT) hU,⟨⟨hv,ht⟩,hm⟩,
      F ∘ H,hF.comp (hH.mono inter_subset_left) (fun _ h => h.2),?_⟩
    filter_upwards [eh,cg.eventually ef] with y hy hy'
    exact (congrArg F hy).trans hy'
  · rintro ⟨cj,V,hV,hv,G,hG,eg⟩
    have cg : ContinuousAt g x := hj.toIsInducing.continuousAt_iff.mpr cj
    have hex' : (C.toHomeomorph.symm (C.toHomeomorph (g x))).1.val ∈ e.source := by
      rw [C.toHomeomorph.symm_apply_apply]; exact hex
    obtain ⟨U,hU,hu,F,hF,ef⟩ := C.smooth_inverse b e hb he _ hbx hex'
    have hm : G x.val ∈ U := by rw [show G x.val = _ from eg.eq_of_nhds]; exact hu
    have op := hG.continuousOn.isOpen_inter_preimage hV hU
    have hd := hF.comp (hG.mono (inter_subset_left (t := G ⁻¹' U))) (fun _ h => h.2)
    have ev : (fun y : s => F (G y.val)) =ᶠ[𝓝 x]
        fun y => Fin.snoc (r (g y).1).val (g y).2.val := by
      filter_upwards [eg,(C.toHomeomorph.continuous.continuousAt.comp cg).eventually ef,eq cg]
        with y hy hy' h
      rw [← h,← C.toHomeomorph.symm_apply_apply (g y)]
      exact (congrArg F hy).trans hy'
    refine ⟨(DGlue.testChart N hr s _ x hrx).mpr ⟨cg.fst,_,op,⟨hv,hm⟩,
      fun y i => F (G y) i.castSucc,contDiffOn_pi.mpr fun i => contDiffOn_pi.mp hd _,?_⟩,
      _,op,⟨hv,hm⟩,fun y => F (G y) (Fin.last n),contDiffOn_pi.mp hd _,?_⟩
    · filter_upwards [ev] with y hy
      funext i
      exact (congrFun hy i.castSucc).trans (Fin.snoc_castSucc ..)
    · filter_upwards [ev] with y hy
      exact (congrFun hy (Fin.last n)).trans (Fin.snoc_last ..)

structure Double (W : Body.{u} (n+1)) where
  Y : Type u
  [top : TopologicalSpace Y]
  R : Manifold (n+1) .halfSpace Y
  empty : boundary R = ∅
  i : W.X → Y
  j : W.X → Y
  emb : IsEmbedding i
  other : IsEmbedding j
  cover : ∀ y, y ∈ range i ∨ y ∈ range j
  common : ∀ p, i p ∈ range j ↔ p ∈ boundary W.smooth
  plots : ∀ p, matchesAt (charts W.smooth) (charts R) i p

attribute [instance] Double.top

lemma doubleExists (hn : IsNaturalBoundary W.smooth N) (cw : CompactSpace W.X) :
    Nonempty (Double W) := by
  let _ := W.smooth.topologicalManifold.hausdorff
  let _ : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  let A : Closed n := ⟨⟨_,.euclidean,N⟩,inferInstance,intrinsicBoundary_euclidean N⟩
  have m : ∀ p, matchesAt (charts N) (charts N) id p := fun _ _ _ _ _ _ => Iff.rfl
  have sm := DGlue.smoothOfMatches continuous_id m
  let F : Face W A := ⟨id,N,hn,DGlue.embeddingOfMatches IsEmbedding.id sm m,
    by rw [range_id]; exact isClopen_univ⟩
  obtain ⟨C⟩ := fullCollar hn
  let D : GlueData.Input n := ⟨W,W,cw,cw,A,A,F,F,C,C,id,sm,id,sm,
    fun _ => rfl,fun _ => rfl⟩
  obtain ⟨Q⟩ := DGlue.topology D
  obtain ⟨R,_,bd,h,_,_⟩ := DGlue.gluedAtlas Q
  refine ⟨⟨Q.Y,R,?_,Q.i,Q.j,Q.left,Q.right,DGlue.allSides Q,?_,h⟩⟩
  · rw [bd]
    have eq : range F.map = boundary W.smooth := Subtype.range_val
    change Q.i '' (boundary W.smooth \ range F.map) ∪
      Q.j '' (boundary W.smooth \ range F.map) = ∅
    simp [eq]
  · intro p
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_⟩ := (Q.meet p y).mp hy.symm
      exact (show x.val = p from hx) ▸ x.property
    · intro hp
      exact ⟨p,((Q.meet p p).mpr ⟨⟨_,hp⟩,rfl,rfl⟩).symm⟩

lemma regularImage {m : ℕ} {k : ModelKind} {R : Manifold m k M}
    {Y : Type u} [TopologicalSpace Y] {k' : ModelKind} {T : Manifold m k' Y}
    {i : M → Y} {G : Y → ℝ} (hi : IsSmooth R T i) (eq : ∀ p, G (i p) = f p)
    {p : M} (hr : ¬ IsCritical R f p) : ¬ IsCritical T G (i p) := by
  rintro ⟨e,H,⟨he,hp,V,hV,hv,hH,eh⟩,hz⟩
  obtain ⟨d,hd,hx⟩ := R.smoothStructure.property.1.1 p
  obtain ⟨U,hU,hu,F,hF,ef⟩ := (hi p).2 d hd e he hx hp
  have h0 : F (d p).val = (e (i p)).val := ef.eq_of_nhds
  apply hr
  refine ⟨d,H ∘ F,⟨hd,hx,_,hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hu,show F (d p).val ∈ V by rwa [h0]⟩,
    hH.comp (hF.mono inter_subset_left) (fun _ h => h.2),?_⟩,?_⟩
  · filter_upwards [ef,(hi p).1.eventually eh] with q h h'
    exact (congrArg H h).trans (h'.trans (eq q))
  · have hh : DifferentiableAt ℝ H (F (d p).val) := by
      rw [h0]
      exact (hH.contDiffAt (hV.mem_nhds hv)).differentiableAt (by simp)
    rw [fderiv_comp _ hh ((hF.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)),h0,hz]
    simp

end Double

section Sides
open InteriorInverse
variable {k : ModelKind} {R : Manifold n k M} {p : M} {A B : Set M}

/-- A nonzero height derivative supplies short parallel segments of
strictly increasing height. The positive portions cannot switch sheets. -/
lemma positiveSide (ca : IsClosed A) (cb : IsClosed B) (cover : ∀ y, y ∈ A ∨ y ∈ B)
    (e : OpenPartialHomeomorph M (ModelData.Euclidean n)) (hp : p ∈ e.source)
    (G : ModelData.Euclidean n → ℝ)
    (hg : ∀ᶠ z in 𝓝 (e p), ContDiffAt ℝ (⊤ : ℕ∞) G z)
    (hn : fderiv ℝ G (e p) ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, G (e q) = f q)
    (seam : ∀ᶠ q in 𝓝 p, q ∈ A → q ∈ B → f q = f p)
    (freq : ∃ᶠ q in 𝓝 p, q ∈ A ∧ f p < f q) :
    ∀ᶠ q in 𝓝 p, f p ≤ f q → q ∈ A := by
  have hv : ∃ v, 0 < fderiv ℝ G (e p) v := by
    by_contra! h
    apply hn
    ext v
    exact le_antisymm (h v) (by simpa using h (-v))
  obtain ⟨v,hv⟩ := hv
  let Z := fun w : ℝ × M => e w.2 + w.1 • v
  let P := fun w => e.symm (Z w)
  have hz : Z (0,p) = e p := by simp [Z]
  have ct : ContinuousAt Z (0,p) :=
    ((e.continuousAt hp).comp continuousAt_snd).add (continuousAt_fst.smul continuousAt_const)
  have cz : Tendsto Z (𝓝 (0,p)) (𝓝 (e p)) := hz ▸ ct.tendsto
  have cp : Tendsto P (𝓝 (0,p)) (𝓝 p) := by
    have h := (e.symm.continuousAt (e.map_source hp)).tendsto.comp cz
    rw [e.left_inv hp] at h
    exact h
  have cd : ContinuousAt (fun z => fderiv ℝ G z v) (e p) :=
    (hg.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have near : ∀ᶠ w in 𝓝 ((0 : ℝ),p), ContinuousAt P w ∧
      (P w ∈ A → P w ∈ B → f (P w) = f p) ∧ G (Z w) = f (P w) ∧
      DifferentiableAt ℝ G (Z w) ∧ 0 < fderiv ℝ G (Z w) v := by
    filter_upwards [cz.eventually (e.open_target.eventually_mem (e.map_source hp)),
      continuousAt_snd.eventually (e.open_source.eventually_mem hp),cp.eventually seam,
      cp.eventually he,cz.eventually hg,cz.eventually (cd.eventually (lt_mem_nhds hv))]
      with w hw hs h1 h2 h3 h4
    refine ⟨(e.symm.continuousAt hw).comp (f := Z)
      (((e.continuousAt hs).comp continuousAt_snd).add (continuousAt_fst.smul continuousAt_const)),
      h1,?_,h3.differentiableAt (by simp),h4⟩
    exact (congrArg G (e.right_inv hw).symm).trans h2
  obtain ⟨T,hT,U,hU,h⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨δ,hδ,hδT⟩ := exists_Ico_subset_of_mem_nhds hT (exists_gt _)
  obtain ⟨r,hr,hrδ⟩ := exists_between hδ
  have box (q) (hq : q ∈ U) (t) (ht : t ∈ Icc 0 r) :=
    @h (t,q) ⟨hδT ⟨ht.1,ht.2.trans_lt hrδ⟩,hq⟩
  have dich : ∀ᶠ q in 𝓝 p, f p ≤ f q →
      (q ∈ A ∧ P (r,q) ∉ B) ∨ (q ∈ B ∧ P (r,q) ∉ A) := by
    filter_upwards [hU,e.open_source.eventually_mem hp] with q hq hs
    intro hle
    let g := fun t => P (t,q)
    have cg : ContinuousOn g (Icc 0 r) := fun t ht =>
      ((box q hq t ht).1.comp (f := fun t => (t,q))
        (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
    have zero : g 0 = q := by simp [g,P,Z,e.left_inv hs]
    have der (t) (ht : t ∈ Icc 0 r) :
        HasDerivAt (fun s => G (Z (s,q))) (fderiv ℝ G (Z (t,q)) v) t := by
      have hd : HasDerivAt (fun s : ℝ => e q + s • v) v t := by
        simpa using ((hasDerivAt_id' t).smul_const v).const_add (e q)
      exact (box q hq t ht).2.2.2.1.hasFDerivAt.comp_hasDerivAt t hd
    have inc : StrictMonoOn (fun s => G (Z (s,q))) (Icc 0 r) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (der t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [(der t (interior_subset ht)).deriv]
                        exact (box q hq t (interior_subset ht)).2.2.2.2)
    have sub : g '' Ioc 0 r ⊆ Bᶜ ∪ Aᶜ := by
      rintro _ ⟨t,ht,rfl⟩
      have ht' := Ioc_subset_Icc_self ht
      have hlt := inc (left_mem_Icc.mpr hr.le) ht' ht.1
      dsimp only at hlt
      rw [(box q hq _ (left_mem_Icc.mpr hr.le)).2.2.1,(box q hq _ ht').2.2.1] at hlt
      change f (g 0) < f (g t) at hlt
      rw [zero] at hlt
      by_cases hb : g t ∈ B
      · exact .inr (fun ha => (hle.trans_lt hlt).ne' ((box q hq t ht').2.1 ha hb))
      exact .inl hb
    have dis : Disjoint Bᶜ Aᶜ := Set.disjoint_left.mpr fun y hb ha => (cover y).elim ha hb
    have con := isPreconnected_Ioc.image g (cg.mono Ioc_subset_Icc_self)
    have limit {D : Set M} (cl : IsClosed D) (h : g '' Ioc 0 r ⊆ D) : q ∈ D := by
      rw [← zero]
      exact cl.closure_subset (closure_mono h (cg.continuousWithinAt
        (left_mem_Icc.mpr hr.le) |>.mono Ioc_subset_Icc_self |>.mem_closure_image
          (by rw [closure_Ioc hr.ne]; exact left_mem_Icc.mpr hr.le)))
    have endmem : P (r,q) ∈ g '' Ioc 0 r := ⟨r,right_mem_Ioc.mpr hr,rfl⟩
    rcases con.subset_or_subset cb.isOpen_compl ca.isOpen_compl dis sub with h|h
    · exact .inl ⟨limit ca (fun y hy => (cover y).resolve_right (h hy)),h endmem⟩
    · exact .inr ⟨limit cb (fun y hy => (cover y).resolve_left (h hy)),h endmem⟩
  have cr : ContinuousAt (fun q => P (r,q)) p :=
    (box p (mem_of_mem_nhds hU) r (right_mem_Icc.mpr hr.le)).1.comp
      (f := fun q => (r,q)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hpA : P (r,p) ∈ A := by
    apply ca.mem_of_frequently_of_tendsto _ cr
    apply (freq.and_eventually (dich.and seam)).mono
    rintro q ⟨⟨ha,hl⟩,hd,hs⟩
    rcases hd hl.le with h|h
    · exact (cover _).resolve_right h.2
    · exact (hl.ne' (hs ha h.1)).elim
  have hpB := (dich.self_of_nhds le_rfl).resolve_right (fun h => h.2 hpA)
  filter_upwards [dich,cr.eventually (cb.isOpen_compl.eventually_mem hpB.2)] with q h hq
  intro hl
  exact ((h hl).resolve_right fun hn => hq ((cover _).resolve_left hn.2)).1

lemma sideTest (ca : IsClosed A) (cb : IsClosed B) (cover : ∀ y, y ∈ A ∨ y ∈ B)
    (hR : boundary R = ∅) (hf : IsSmoothReal R f) (hr : ¬ IsCritical R f p)
    (seam : ∀ᶠ q in 𝓝 p, q ∈ A → q ∈ B → f q = f p) :
    ((∃ᶠ q in 𝓝 p, q ∈ A ∧ f p < f q) → ∀ᶠ q in 𝓝 p, f p ≤ f q → q ∈ A) ∧
    ((∃ᶠ q in 𝓝 p, q ∈ A ∧ f q < f p) → ∀ᶠ q in 𝓝 p, f q ≤ f p → q ∈ A) := by
  obtain ⟨e,G,h⟩ := scalarExtension hf p
  have hn : fderiv ℝ G (e p).val ≠ 0 := fun hz => hr ⟨e,G,h,hz⟩
  obtain ⟨he,hp,V,hV,hv,hG,eg⟩ := h
  have src : p ∈ (ambientChart e).source := by
    refine ⟨hp,?_⟩
    by_contra h
    have hb := (intrinsicBoundary_iff_chart R e he _ hp).mpr
      ((mem_modelFace_iff_not_mem_interior (e p)).mpr h)
    exact (Set.nonempty_iff_ne_empty.mp ⟨_,hb⟩) hR
  have near : ∀ᶠ z in 𝓝 (e p).val, ContDiffAt ℝ (⊤ : ℕ∞) G z :=
    (hV.eventually_mem hv).mono fun z hz => hG.contDiffAt (hV.mem_nhds hz)
  refine ⟨positiveSide ca cb cover _ src G near hn eg seam,?_⟩
  intro h
  have hn' : fderiv ℝ (fun z => -G z) (e p).val ≠ 0 := by
    change fderiv ℝ (-G) (e p).val ≠ 0
    rw [fderiv_neg]; exact neg_ne_zero.mpr hn
  have hh := positiveSide (f := fun q => -f q) ca cb cover _ src (fun z => -G z)
    (near.mono fun _ hz => hz.neg) hn' (eg.mono fun _ eq => congrArg Neg.neg eq)
    (seam.mono fun _ eq ha hb => congrArg Neg.neg (eq ha hb))
    (h.mono fun _ hq => ⟨hq.1,neg_lt_neg hq.2⟩)
  exact hh.mono fun _ hq hle => hq (neg_le_neg hle)
end Sides

section Contact
variable {W : Body.{u} (n+1)} {L : Closed.{u} n} {i : L.X → W.X}
    {h : W.X → ℝ} {p : W.X}

lemma collarContact (C : HandleData.Collar L.smooth W i)
    {x : L.X} (hx : i x = p) {u : ℝ → ℝ} (h0 : u 0 = h p)
    (he : ∀ᶠ z in 𝓝 (x, (⟨0,le_rfl,C.pos⟩ : Ico (0 : ℝ) C.width)),
      h (C.j z) = u z.2.val) :
    (∀ᶠ q in 𝓝 p, q ∈ boundary W.smooth → h q = h p) ∧
    ∃ᶠ q in 𝓝 p, ∃ t > 0, h q = u t := by
  let z := (x, (⟨0,le_rfl,C.pos⟩ : Ico (0 : ℝ) C.width))
  have hz : C.j z = p := (C.base x).trans hx
  have em := C.product.1.map_nhds_eq z
  rw [hz] at em
  rw [← em]
  constructor
  · exact eventually_map.mpr (he.mono fun y hy hb => hy.trans
      ((congrArg u ((C.inward _).mp hb)).trans h0))
  · intro bad
    obtain ⟨V,hV,T,hT,hs⟩ := mem_nhds_prod_iff.mp ((eventually_map.mp bad).and he)
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hT
    obtain ⟨U,hU,hu⟩ := Filter.mem_comap.mp hT
    obtain ⟨t,ht,ht',htU⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds C.pos)).and
      (eventually_nhdsWithin_of_eventually_nhds (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U from hU)))).exists
    let w : Ico (0 : ℝ) C.width := ⟨t,le_of_lt ht,ht'⟩
    have hw := @hs (x,w) ⟨mem_of_mem_nhds hV,hu (show w ∈ Subtype.val ⁻¹' U from htU)⟩
    exact hw.1 ⟨t,ht,hw.2⟩

lemma contactCases {A B : Closed.{u} n} {C : Cobordism A B} {g : C.W.X → ℝ}
    (ends : EndCondition C g a b) {x : C.W.X} (hx : x ∈ slab g a b)
    (hp : x ∈ boundary C.W.smooth) :
    (∀ᶠ y in 𝓝 x, y ∈ boundary C.W.smooth → g y = g x) ∧
    ((g x = a ∧ ∃ᶠ y in 𝓝 x, g x < g y) ∨ (g x = b ∧ ∃ᶠ y in 𝓝 x, g y < g x)) := by
  rcases ends x hx hp with ⟨ha,z,D,hz,he⟩|⟨hb,z,D,hz,he⟩
  · obtain ⟨h1,h2⟩ := collarContact (L := A) (h := g) D hz (u := fun t => a+t)
      ((add_zero a).trans ha.symm) he
    refine ⟨h1,.inl ⟨ha,h2.mono ?_⟩⟩
    rintro y ⟨t,ht,eq⟩
    rw [ha,eq]; exact lt_add_of_pos_right _ ht
  · obtain ⟨h1,h2⟩ := collarContact (L := B) (h := g) D hz (u := fun t => b-t)
      ((sub_zero b).trans hb.symm) he
    refine ⟨h1,.inr ⟨hb,h2.mono ?_⟩⟩
    rintro y ⟨t,ht,eq⟩
    rw [hb,eq]; exact sub_lt_self _ ht
end Contact

section LiftSlab
variable {A B : Closed.{u} n} {C : Cobordism A B} {h : C.W.X → ℝ}
  (D : Double C.W) {G : D.Y → ℝ}

lemma doubleLocal (ends : EndCondition C h a b) (hs : IsSmoothReal D.R G)
    (eq : ∀ x, G (D.i x) = h x)
    (reg : ∀ p ∈ slab h a b, ¬ IsCritical D.R G (D.i p))
    {x : C.W.X} (hx : x ∈ slab h a b) :
    ∀ᶠ y in 𝓝 (D.i x), G y ≤ b →
      (a ≤ G y ∨ Disjoint (level h a) (boundary C.W.smooth)) → y ∈ range D.i := by
  let _ := C.compact
  let _ := D.R.topologicalManifold.hausdorff
  have ci := (isCompact_range D.emb.continuous).isClosed
  have cj := (isCompact_range D.other.continuous).isClosed
  by_cases hp : x ∈ boundary C.W.smooth
  case neg =>
    filter_upwards [cj.isOpen_compl.eventually_mem (mt (D.common x).mp hp)] with y hy
    exact fun _ _ => (D.cover y).resolve_right hy
  obtain ⟨seam,cases⟩ := contactCases ends hx hp
  have e : ∀ᶠ y in 𝓝 (D.i x), y ∈ range D.i → y ∈ range D.j → G y = G (D.i x) := by
    rw [D.emb.toIsInducing.nhds_eq_comap x] at seam
    obtain ⟨V,hV,hv⟩ := Filter.mem_comap.mp seam
    filter_upwards [hV] with y hy
    rintro ⟨q,rfl⟩ hq
    rw [eq,eq]
    exact @hv q hy ((D.common q).mp hq)
  have tests := sideTest ci cj D.cover D.empty hs (reg x hx) e
  rcases cases with ⟨ha,hf⟩|⟨hb,hf⟩
  · have freq : ∃ᶠ y in 𝓝 (D.i x), y ∈ range D.i ∧ G (D.i x) < G y := by
      intro hn
      obtain ⟨q,hq,hq'⟩ := (hf.and_eventually (D.emb.continuous.continuousAt.eventually hn)).exists
      exact hq' ⟨⟨q,rfl⟩,by rwa [eq,eq]⟩
    filter_upwards [tests.1 freq] with y hy
    intro _ h
    apply hy
    rw [eq,ha]
    exact h.resolve_right fun dis => Set.disjoint_left.mp dis ha hp
  · have freq : ∃ᶠ y in 𝓝 (D.i x), y ∈ range D.i ∧ G y < G (D.i x) := by
      intro hn
      obtain ⟨q,hq,hq'⟩ := (hf.and_eventually (D.emb.continuous.continuousAt.eventually hn)).exists
      exact hq' ⟨⟨q,rfl⟩,by rwa [eq,eq]⟩
    filter_upwards [tests.2 freq] with y hy
    intro h _
    exact hy (by rwa [eq,hb])

end LiftSlab

section Transport
variable {W : Body.{u} (n+1)} (D : Double W)
    {G : D.Y → ℝ} {h : W.X → ℝ} {V : Set D.Y} {c : ℝ}

lemma liftSet (K : Set W.X) (J : Set V) (hk : IsCompact K)
    (eq : ∀ y, y ∈ D.i '' K ↔ ∃ z : V, z ∈ J ∧ z.val = y) :
    ∃ E : K ≃ₜ J, ∀ p, (E p).val.val = D.i p.val := by
  let _ := D.R.topologicalManifold.hausdorff
  let _ := isCompact_iff_compactSpace.mp hk
  have ex (p : K) : ∃ q : J, q.val.val = D.i p.val := by
    obtain ⟨z,hz,e⟩ := (eq _).mp ⟨_,p.property,rfl⟩
    exact ⟨⟨z,hz⟩,e⟩
  choose j hj using ex
  have inj : Function.Injective j := by
    intro p q h
    apply Subtype.ext
    apply D.emb.injective
    rw [← hj,← hj,h]
  have sur : Function.Surjective j := by
    intro q
    obtain ⟨x,hx,e⟩ := (eq _).mpr ⟨q.val,q.property,rfl⟩
    exact ⟨⟨x,hx⟩,Subtype.ext (Subtype.ext ((hj _).trans e))⟩
  have cj : Continuous j := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (D.emb.continuous.comp continuous_subtype_val).congr fun p => (hj p).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j ⟨inj,sur⟩) cj,hj⟩

lemma bandTransport (hs : IsSmoothReal D.R G) (eq : ∀ x, G (D.i x) = h x)
    (ho : IsOpen V) (reg : ∀ y ∈ V, ¬ IsCritical D.R G y)
    (side : ∀ y ∈ V, y ∈ slab G c b → y ∈ range D.i)
    (hc : c < b) (K L : Set W.X)
    (kEq : ∀ x, x ∈ K ↔ D.i x ∈ V ∧ x ∈ slab h c b)
    (lEq : ∀ x, x ∈ L ↔ D.i x ∈ V ∧ x ∈ level h c)
    (hk : IsCompact K) :
    ∃ B : Band W.smooth h c b K L, ∀ w, w.2.val = c → (B.P w).val = w.1.val := by
  let _ := W.smooth.topologicalManifold.hausdorff
  have cf : Continuous h := ((scalarContinuous hs).comp D.emb.continuous).congr eq
  obtain ⟨E,hg,hr,plots⟩ := regularDomain hs V ho
    (by rw [D.empty]; exact disjoint_empty _) reg
  have hl : IsCompact L := by
    have he : L = K ∩ level h c := by
      ext x
      rw [lEq,mem_inter_iff,kEq]
      exact ⟨fun hx => ⟨⟨hx.1,(show h x = c from hx.2).ge,
        (show h x = c from hx.2).le.trans hc.le⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩
    rw [he]
    exact hk.inter_right (isClosed_eq cf continuous_const)
  let g := G ∘ (Subtype.val : V → D.Y)
  have lift (Z : Set W.X) (T : Set ℝ) (ht : T ⊆ Icc c b) (hz : IsCompact Z)
      (he : ∀ x, x ∈ Z ↔ D.i x ∈ V ∧ h x ∈ T) :
      ∃ J : Z ≃ₜ (g ⁻¹' T), ∀ p, (J p).val.val = D.i p.val := by
    apply liftSet D Z _ hz
    intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,((he x).mp hx).1⟩,show G (D.i x) ∈ T by rw [eq]; exact ((he x).mp hx).2,rfl⟩
    rintro ⟨q,hq,rfl⟩
    obtain ⟨x,hx⟩ := side _ q.property (ht hq)
    refine ⟨x,(he x).mpr ⟨hx.symm ▸ q.property,?_⟩,hx⟩
    rw [← eq,hx]
    exact hq
  obtain ⟨J,hJ⟩ := lift K (Icc c b) (Set.Subset.refl _) hk kEq
  obtain ⟨I,hI⟩ := lift L {c} (singleton_subset_iff.mpr (left_mem_Icc.mpr hc.le)) hl lEq
  let _ := isCompact_iff_compactSpace.mp hk
  obtain ⟨_,P,height,base,smooth⟩ := productOfRegular hc hg
    (isCompact_iff_compactSpace.mpr J.compactSpace) hr
  let Q := (I.prodCongr (Homeomorph.refl (Icc c b))).trans (P.trans J.symm)
  have move (w : L × Icc c b) : D.i (Q w).val = (P (I w.1,w.2)).val.val := by
    rw [← hJ]
    exact congrArg (fun q : g ⁻¹' Icc c b => q.val.val) (J.apply_symm_apply (P (I w.1,w.2)))
  refine ⟨⟨hk.isClosed,?_,Q,?_,?_⟩,?_⟩
  · intro p hp h
    filter_upwards [D.emb.continuous.continuousAt.eventually (ho.eventually_mem ((kEq _).mp hp).1),
      cf.continuousAt.eventually (lt_mem_nhds h)] with q hq hq'
    exact fun hqb => (kEq _).mpr ⟨hq,hq'.le,hqb⟩
  · intro w
    rw [← eq,move]
    exact height _
  · intro w d s u x _
    let j := fun y => (I (u y).1,(u y).2)
    have H := smooth (j x) d s j x rfl
    simp only [pair,restricted] at H
    rw [plots,plots] at H
    have hlift (v : s → W.X) (w : s → V) (e : ∀ y, (w y).val = D.i (v y)) :
        charts W.smooth s v x ↔ restricted D.R V s w x := by
      have h := D.plots _ d s v x rfl
      rw [show D.i ∘ v = Subtype.val ∘ w from (funext e).symm] at h
      exact h
    refine (and_congr (hlift (fun y => (u y).1.val) (fun y => (I (u y).1).val)
      (fun _ => hI _)) Iff.rfl).trans (H.trans ?_)
    exact (hlift (fun y => (Q (u y)).val) (fun y => (P (j y)).val)
      (fun y => (move (u y)).symm)).symm
  · intro w hw
    apply D.emb.injective
    change D.i (Q w).val = _
    rw [move,base _ hw,hI]
end Transport

theorem cobordism : cobordismType.{u} := by
  intro n A B C h a b ends hab hf hk hr
  obtain ⟨D⟩ := doubleExists (W := C.W) C.incoming.induced C.compact
  let _ := C.compact
  let _ := C.W.smooth.topologicalManifold.hausdorff
  let _ := TopologicalManifold.locallyCompactSpace C.W.smooth.topologicalManifold
  let _ := D.R.topologicalManifold.hausdorff
  have smooth := DGlue.smoothOfMatches D.emb.continuous D.plots
  have emb := DGlue.embeddingOfMatches D.emb smooth D.plots
  obtain ⟨G,hs,eq⟩ := SubmanifoldExtension.scalar_embedding_extension_closed
    C.W.smooth D.R D.i emb (isCompact_range D.emb.continuous).isClosed h hf
  have reg : ∀ p ∈ slab h a b, ¬ IsCritical D.R G (D.i p) :=
    fun p hp => regularImage smooth eq (hr p hp)
  let T : Set D.Y := {y | G y ≤ b →
      (a ≤ G y ∨ Disjoint (level h a) (boundary C.W.smooth)) → y ∈ range D.i}
  let V := {y | ¬ IsCritical D.R G y} ∩ _root_.interior T
  have ho : IsOpen V := (regularOpen hs).inter isOpen_interior
  have sub : slab h a b ⊆ D.i ⁻¹' V := by
    intro x hx
    exact ⟨reg x hx,mem_interior_iff_mem_nhds.mpr (doubleLocal D ends hs eq reg hx)⟩
  have lo : level h a ⊆ slab h a b := by
    intro x hx
    exact ⟨(show h x = a from hx).ge,(show h x = a from hx).le.trans hab.le⟩
  constructor
  · obtain ⟨P,base⟩ := bandTransport D hs eq ho (fun _ hy => hy.1)
      (fun _ hy h => interior_subset hy.2 h.2 (.inl h.1)) hab (slab h a b) (level h a)
      (fun _ => ⟨fun hx => ⟨sub hx,hx⟩,fun hx => hx.2⟩)
      (fun _ => ⟨fun hx => ⟨sub (lo hx),hx⟩,fun hx => hx.2⟩) hk
    refine ⟨?_,P.P,P.height,base,P.smooth⟩
    intro he
    apply eq_empty_of_forall_notMem
    intro x hx
    exact Set.nonempty_iff_ne_empty.mp ⟨_,(P.P.symm ⟨x,hx⟩).1.property⟩ he
  · intro dis U hU hu
    obtain ⟨O,hO,hsO,hsub,c,hc,hK⟩ := thickening (scalarContinuous hf) hk
      (hU.inter (ho.preimage D.emb.continuous)) (fun _ hx => ⟨hu hx,sub hx⟩)
    obtain ⟨Z,hZ,hz⟩ := D.emb.toIsInducing.isOpen_iff.mp hO
    have iffO (x : C.W.X) : D.i x ∈ V ∩ Z ↔ x ∈ O := by
      have he : D.i x ∈ Z ↔ x ∈ O := Set.ext_iff.mp hz x
      exact ⟨fun hy => he.mp hy.2,fun hx => ⟨(hsub hx).2,he.mpr hx⟩⟩
    obtain ⟨P,_⟩ := bandTransport D hs eq (ho.inter hZ) (fun _ hy => hy.1.1)
      (fun _ hy h => interior_subset hy.1.2 h.2 (.inr dis)) (hc.trans hab)
      (O ∩ slab h c b) (O ∩ level h c)
      (fun x => and_congr (iffO x).symm Iff.rfl) (fun x => and_congr (iffO x).symm Iff.rfl) hK
    obtain ⟨E,fixed,hE⟩ := absorbBand P hc hab (scalarContinuous hf)
      (fun _ hx => ⟨hsO hx,hc.le.trans hx.1,hx.2⟩)
    exact ⟨E,fun p hp => fixed p fun h => hp (hsub h.1).1,hE⟩

end JointTopology.RegularSlab
