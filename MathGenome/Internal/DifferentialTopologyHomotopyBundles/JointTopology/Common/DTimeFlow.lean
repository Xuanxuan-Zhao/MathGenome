import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DTimeFlow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Evolution
import Mathlib.Analysis.ODE.ExistUnique

namespace JointTopology.TimeFlow
open SmoothManifolds TangentBundleData EvolutionData Set Filter Metric
open scoped Topology Interval NNReal
universe u v

theorem evolution : evolutionType.{u} :=
  ⟨Evolution.evolution_exists, Evolution.maximal_unique⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
  {Ω : Set (ℝ × M)} {X : SmoothTimeDependentField B Ω}
  {F : EvolutionFamily Ω} {J : Set ℝ} {γ η : ℝ → M}

theorem Solves.mono (h : Solves X J γ) {I : Set ℝ} (hi : I ⊆ J) :
    Solves X I γ := by
  refine ⟨h.1.mono hi, fun t ht => ?_⟩
  obtain ⟨hz,hd⟩ := h.2 t (hi ht)
  exact ⟨hz, fun e he hp => (hd e he hp).mono hi⟩

theorem solves_family (hf : IsMaximalFamily X F) (z : Ω) :
    Solves X (F.interval z).carrier (F.curve z) := by
  have h := (hf z).2.2.1
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨hz,hd⟩ := h.2 t ht
  exact ⟨hz, fun e he hp => (hd e he hp).2.hasDerivWithinAt⟩

theorem continuation : continuationType.{u} := by
  intro n M _ S B Ω ho X F hf z J hj hs K hk hsub hstay
  have hd := (Evolution.domain_open_smooth S B Ω ho X F hf).1
  let D := (fun p : ℝ × (ℝ × M) => (p.1 + p.2.1, p.2)) ⁻¹' evolutionDomain F
  have hop : IsOpen D := hd.preimage (by fun_prop)
  obtain ⟨U,V,hu,_,h0,hv,huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hk hop (by
      rintro ⟨t,q⟩ ⟨ht,hq⟩
      obtain rfl : t = 0 := ht
      change (0 + q.1,q) ∈ evolutionDomain F
      rw [zero_add]
      exact ⟨hsub hq,(hf ⟨q,hsub hq⟩).1⟩)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton 0)))
  let A := (F.interval z).carrier
  have step (t r : J) (ht : t.val ∈ A) (hr : dist r t < δ) : r.val ∈ A := by
    obtain ⟨hw,hi,_⟩ := Evolution.restart S B Ω X F hf z t.val ht
    have hm : (r.val - t.val, (t.val,F.curve z t.val)) ∈ U ×ˢ V :=
      ⟨hball (by simpa [mem_ball,Real.dist_eq] using
        (show dist r.val t.val < δ from hr)), hv (hstay t.val ⟨t.property,ht⟩)⟩
    have he := huv hm
    change (r.val - t.val + t.val,t.val,F.curve z t.val) ∈ evolutionDomain F at he
    rw [sub_add_cancel] at he
    change r.val ∈ (F.interval z).carrier
    rw [← hi]
    exact ((Evolution.mem_evolutionDomain F ⟨_,hw⟩ _).mp he)
  have hc : IsLocallyConstant (fun t : J => t.val ∈ A) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [ball_mem_nhds t hδ] with r hr
    exact propext ⟨fun h => step r t h (dist_comm r t ▸ mem_ball.mp hr),
      fun h => step t r h hr⟩
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  intro t ht
  exact (hc.apply_eq_of_preconnectedSpace ⟨_,hs⟩ ⟨_,ht⟩).mp (hf z).1

theorem parameters : parametersType.{u,v} := by
  intro n M _ S B Ω X P π J hj hp γ hg s hs t ht
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  suffices IsLocallyConstant (fun r : J => π (γ r.val)) from
    this.apply_eq_of_preconnectedSpace ⟨_,ht⟩ ⟨_,hs⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro r
  obtain ⟨e,he,hx,k,L,hsep,hL⟩ := hp (γ r.val)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hg.1 r.val r.property).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx))
  let I := ball r.val δ ∩ J
  let f := fun a => L (e (γ a)).val
  have hd : ∀ a ∈ I, HasDerivWithinAt f 0 I a := by
    intro a ha
    obtain ⟨hz,h⟩ := hg.2 a ha.2
    have hv := L.hasFDerivAt.comp_hasDerivWithinAt a ((h e he (hsub ha)).mono
      (show I ⊆ J from inter_subset_right))
    rw [hL ⟨_,hz⟩ ha.2 (hsub ha)] at hv
    exact hv
  filter_upwards [ball_mem_nhds r hδ] with q hq
  have hqi : q.val ∈ I := ⟨hq,q.property⟩
  apply hsep _ (hsub hqi)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) hd (C := 0) (by simp)
    ((convex_ball r.val δ).inter hj.convex) ⟨mem_ball_self hδ,r.property⟩ hqi
  simpa [f,sub_eq_zero] using hh

private theorem chart_deriv (ho : IsOpen Ω) (hg : Solves X J γ)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (t : ℝ) (ht : t ∈ J) (hx : γ t ∈ e.source) :
    HasDerivWithinAt (fun a => (e (γ a)).val)
      ((Evolution.chartODE ho X e he).eval t (e (γ t)).val) J t := by
  obtain ⟨hz,h⟩ := hg.2 t ht
  have hd : (t,(e (γ t)).val) ∈ Evolution.chartDomain Ω e := by
    refine ⟨e.map_source hx, ?_⟩
    change (t,e.symm (e (γ t))) ∈ Ω
    rwa [e.left_inv hx]
  rw [Evolution.chartODE_eval ho X e he hd,
    Evolution.chartField_apply X e he ⟨(t,γ t),hz⟩ hx]
  exact h e he hx

private theorem unique_box {f g : ℝ → Euclidean n} {a b : ℝ} (hab : a ≤ b)
    {v : ℝ → Euclidean n → Euclidean n} {K : ℝ≥0} {U : Set (Euclidean n)}
    (h : ∀ t ∈ Icc a b, LipschitzOnWith K (v t) U)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t)
    (hfU : MapsTo f (Icc a b) U) (hgU : MapsTo g (Icc a b) U) :
    (f a = g a → f b = g b) ∧ (f b = g b → f a = g a) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  constructor
  · intro he
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => U)
      (fun t ht => h t (Ico_subset_Icc_self ht)) cf
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun _ ht => hfU (Ico_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun _ ht => hgU (Ico_subset_Icc_self ht)) he (right_mem_Icc.mpr hab)
  · intro he
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => U)
      (fun t ht => h t (Ioc_subset_Icc_self ht)) cf
      (fun t ht => (hf t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)))
      (fun _ ht => hfU (Ioc_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)))
      (fun _ ht => hgU (Ioc_subset_Icc_self ht)) he (left_mem_Icc.mpr hab)

theorem uniqueness : uniquenessType.{u} := by
  intro n M _ S B Ω ho X J hj γ η hg hh s hs heq
  let : T2Space M := S.topologicalManifold.hausdorff
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  have hc : IsClosed {r : J | γ r = η r} := isClosed_eq hg.1.domRestrict hh.1.domRestrict
  have hop : IsOpen {r : J | γ r = η r} := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    change γ r = η r at hr
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 (γ r)
    have hy : η r ∈ e.source := hr ▸ hx
    let f := fun t => (e (γ t)).val
    let g := fun t => (e (η t)).val
    have hfg : f r = g r := congrArg (fun x => (e x).val) hr
    let D := Evolution.chartODE ho X e he
    have hd : (r.val,f r) ∈ D.domain := by
      refine ⟨e.map_source hx,?_⟩
      change (r.val,e.symm (e (γ r))) ∈ Ω
      rw [e.left_inv hx]
      exact (hg.2 r r.property).choose
    obtain ⟨a,b,L,ha,hb,hL,_,hlip⟩ :=
      Evolution.chartODE_locallyLipschitz ho X e he r.val (f r) hd
    let U := ball (f r) b
    have cf : ContinuousWithinAt f J r := (chart_deriv ho hg e he r r.property hx).continuousWithinAt
    have cg : ContinuousWithinAt g J r := (chart_deriv ho hh e he r r.property hy).continuousWithinAt
    have hn : ∀ᶠ t in 𝓝[J] r.val, t ∈ ball r.val a ∧ γ t ∈ e.source ∧ η t ∈ e.source ∧
        f t ∈ U ∧ g t ∈ U := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r.val ha),
        (hg.1 _ r.property).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx),
        (hh.1 _ r.property).preimage_mem_nhdsWithin (e.open_source.mem_nhds hy),
        cf.preimage_mem_nhdsWithin (ball_mem_nhds _ hb),
        cg.preimage_mem_nhdsWithin (show U ∈ 𝓝 (g r) by rw [← hfg]; exact ball_mem_nhds _ hb)]
        with t ht hx hy hf hg'
      exact ⟨ht,hx,hy,hf,hg'⟩
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hn
    let I := ball r.val δ ∩ J
    have box (l u : ℝ) (hlu : l ≤ u) (hi : Icc l u ⊆ I) :=
      unique_box (f := f) (g := g) (v := D.eval) (U := U) (K := ⟨L,hL⟩) hlu
        (fun t ht => lipschitzOnWith_iff_norm_sub_le.mpr
          (fun x hxx y hyy => hlip t (hsub (hi ht)).1 x hxx y hyy))
        (fun t ht => (chart_deriv ho hg e he t (hi ht).2 (hsub (hi ht)).2.1).mono
          (hi.trans inter_subset_right))
        (fun t ht => (chart_deriv ho hh e he t (hi ht).2 (hsub (hi ht)).2.2.1).mono
          (hi.trans inter_subset_right))
        (fun _ ht => (hsub (hi ht)).2.2.2.1) (fun _ ht => (hsub (hi ht)).2.2.2.2)
    filter_upwards [ball_mem_nhds r hδ] with q hq
    have hqi : q.val ∈ I := ⟨hq,q.property⟩
    have hri : r.val ∈ I := ⟨mem_ball_self hδ,r.property⟩
    have hi : OrdConnected I := (convex_ball r.val δ).ordConnected.inter hj
    apply e.injOn (hsub hqi).2.1 (hsub hqi).2.2.1
    apply Subtype.ext
    rcases le_total r.val q.val with h|h
    · exact (box _ _ h (hi.out hri hqi)).1 hfg
    · exact (box _ _ h (hi.out hqi hri)).2 hfg
  have hall := (show IsClopen {r : J | γ r = η r} from ⟨hc,hop⟩).eq_univ ⟨⟨s,hs⟩,heq⟩
  intro t ht
  exact (show (⟨t,ht⟩ : J) ∈ {r : J | γ r = η r} from hall ▸ mem_univ _)

theorem restriction : restrictionType.{u} := by
  intro n M _ S B Ω ho X F hf z J hj hs γ hg he
  have heq := uniqueness ho X (J ∩ (F.interval z).carrier)
    (hj.inter (F.interval z).ordConnected) _ _
    ((solves_family hf z).mono inter_subset_right) (hg.mono inter_subset_left)
    z.val.1 ⟨hs,(hf z).1⟩ ((hf z).2.1.trans he.symm)
  have sub : J ⊆ (F.interval z).carrier := by
    intro t ht
    let I := [[z.val.1,t]]
    have hi : I ⊆ J := hj.uIcc_subset hs ht
    let g := fun r => (r,γ r)
    have hc : IsCompact (g '' I) :=
      isCompact_uIcc.image_of_continuousOn (continuousOn_id.prodMk (hg.1.mono hi))
    have hdom : g '' I ⊆ Ω := by
      rintro _ ⟨r,hr,rfl⟩
      exact (hg.2 r (hi hr)).choose
    apply continuation ho X F hf z I ordConnected_uIcc left_mem_uIcc _ hc hdom _ right_mem_uIcc
    rintro r ⟨hr,hr'⟩
    rw [heq ⟨hi hr,hr'⟩]
    exact mem_image_of_mem g hr
  exact ⟨sub,fun _ ht => heq ⟨ht,sub ht⟩⟩

theorem stationary_on (ho : IsOpen Ω) (hf : IsMaximalFamily X F)
    (z : Ω) (hj : OrdConnected J) (hs : z.val.1 ∈ J)
    (hz : ∀ t ∈ J, ∃ h : (t,z.val.2) ∈ Ω, X.val ⟨(t,z.val.2),h⟩ = 0) :
    J ⊆ (F.interval z).carrier ∧ ∀ t ∈ J, F.curve z t = z.val.2 := by
  have hg : Solves X J (fun _ => z.val.2) := by
    refine ⟨continuousOn_const,fun t ht => ?_⟩
    obtain ⟨h,hzero⟩ := hz t ht
    refine ⟨h,fun e he hx => ?_⟩
    rw [hzero,map_zero]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  obtain ⟨hsub,heq⟩ := restriction ho X F hf z J hj hs _ hg rfl
  exact ⟨hsub,fun _ ht => heq ht⟩

private theorem supported_interval (ho : IsOpen Ω) (hf : IsMaximalFamily X F)
    (z : Ω) (hj : OrdConnected J) (hs : z.val.1 ∈ J)
    (hc : IsCompact J) (K : Set M) (hk : IsCompact K) (hdom : J ×ˢ K ⊆ Ω)
    (hz : ∀ t ∈ J ∩ (F.interval z).carrier, F.curve z t ∉ K →
      ∀ r ∈ J, ∃ h : (r,F.curve z t) ∈ Ω, X.val ⟨(r,F.curve z t),h⟩ = 0) :
    J ⊆ (F.interval z).carrier := by
  by_cases hx : z.val.2 ∈ K
  · apply continuation ho X F hf z J hj hs _ (hc.prod hk) hdom
    rintro t ⟨ht,ht'⟩
    refine ⟨ht,?_⟩
    by_contra h
    obtain ⟨hw,_,_,he⟩ := Evolution.restart S B Ω X F hf z t ht'
    have hv := (stationary_on ho hf ⟨(t,F.curve z t),hw⟩ hj ht
      (hz t ⟨ht,ht'⟩ h)).2 _ hs
    rw [he _ (hf z).1,(hf z).2.1] at hv
    exact h (hv ▸ hx)
  · have hz' := hz z.val.1 ⟨hs,(hf z).1⟩
    rw [(hf z).2.1] at hz'
    exact (stationary_on ho hf z hj hs (hz' hx)).1

theorem support : supportType.{u} := by
  intro n M _ S B Ω ho X F hf z J hj hs
  refine ⟨stationary_on ho hf z hj hs,?_⟩
  intro hc K hk hdom hz
  exact supported_interval ho hf z hj hs hc K hk hdom
    (fun _ _ hx r hr => hz r hr _ hx)

theorem fiberSupport : fiberSupportType.{u,v} := by
  intro n M _ S B Ω ho X F hf P π J hj hc hp z hs K hk hdom hz
  let I := J ∩ (F.interval z).carrier
  have hi : OrdConnected I := hj.inter (F.interval z).ordConnected
  have hπ : ∀ t ∈ I, π (F.curve z t) = π z.val.2 := by
    intro t ht
    have hp' : Frozen π X I := by
      intro x
      obtain ⟨e,he,hx,k,L,hsep,hL⟩ := hp x
      exact ⟨e,he,hx,k,L,hsep,fun w hw => hL w hw.1⟩
    have he := parameters X π I hi hp' _
      ((solves_family hf z).mono inter_subset_right) _ ⟨hs,(hf z).1⟩ t ht
    rwa [(hf z).2.1] at he
  have sub := supported_interval ho hf z hj hs hc K hk hdom
    (fun t ht hx r hr => hz r hr _ hx (hπ t ht))
  intro t ht
  refine ⟨sub ht,hπ t ⟨ht,sub ht⟩,?_⟩
  have he := Evolution.timeMap_inverse hf
    (show z.val.2 ∈ timeDomain F z.val.1 t from ⟨z.property,sub ht⟩)
  rw [Evolution.evolution_apply F z t] at he
  exact he

theorem Solves.changeField {U : Set (ℝ × M)} (h : Solves X J γ)
    (Y : SmoothTimeDependentField B U)
    (he : ∀ q : ℝ × M, ∀ ha : q ∈ Ω, ∀ hu : q ∈ U, X.val ⟨q,ha⟩ = Y.val ⟨q,hu⟩)
    (hu : ∀ t ∈ J, (t,γ t) ∈ U) : Solves Y J γ := by
  refine ⟨h.1,fun t ht => ?_⟩
  obtain ⟨ha,hd⟩ := h.2 t ht
  rw [he _ ha (hu t ht)] at hd
  exact ⟨hu t ht,hd⟩

theorem localExtension : localExtensionType.{u} := by
  intro n M _ S B A U X Y ho he
  obtain ⟨F,hf,hd,_,hsm,_⟩ := Evolution.evolution_exists S B univ isOpen_univ
    ordConnected_univ U ho (fun _ _ => mem_univ _) Y
  refine ⟨F,hf,hd,hsm,fun z J hj hs => ⟨?_,?_⟩⟩
  · intro ha hi
    exact ((solves_family hf z).mono hi).changeField X
      (fun q hu h => (he q h hu).symm) ha
  · intro γ hg hz hu
    exact restriction ho Y F hf z J hj hs γ (hg.changeField Y he hu) hz

open MapData
noncomputable section

private def coord (e : ModelChart n .euclidean M) (q : ℝ × M) :=
  (q.1,(e q.2).val)

private theorem coord_cont (e : ModelChart n .euclidean M) {q : ℝ × M}
    (h : q.2 ∈ e.source) : ContinuousAt (coord e) q :=
  continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
    ((e.continuousAt h).comp continuousAt_snd))

private def Rep (B : TangentBundleStructure S)
    (v : (q : ℝ × M) → TangentSpace S q.2) (q : ℝ × M)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) : Prop :=
  ∃ U, IsOpen U ∧ coord e q ∈ U ∧ ∃ G : ℝ × Euclidean n → Euclidean n,
    ContDiffOn ℝ (⊤ : ℕ∞) G U ∧ ∀ᶠ p in 𝓝 q, ∀ h : p.2 ∈ e.source,
      G (coord e p) = B.fiberCoordinates.equiv e he p.2 h (v p)

private def Reg (B : TangentBundleStructure S)
    (v : (q : ℝ × M) → TangentSpace S q.2) : Prop :=
  ∀ (q : ℝ × M) (e : ModelChart n .euclidean M) he, q.2 ∈ e.source → Rep B v q e he

private theorem change_rep {v : (q : ℝ × M) → TangentSpace S q.2}
    {q : ℝ × M} {e : ModelChart n .euclidean M} {he : e ∈ S.smoothStructure.val}
    (hx : q.2 ∈ e.source) (hr : Rep B v q e he)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hy : q.2 ∈ d.source) : Rep B v q d hd := by
  obtain ⟨U,hu,hq,G,hG,hg⟩ := hr
  obtain ⟨V,hv,hv₀,A,hA,ha⟩ :=
    TangentBundle.transition_smooth S B.fiberCoordinates e d he hd q.2 hx hy
  obtain ⟨W,hw,hw₀,L,hL,hl⟩ :=
    chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 d hd e he) hy hx
  let H := fun p : ℝ × Euclidean n => (p.1,L p.2)
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Prod.snd ⁻¹' W) :=
    contDiffOn_fst.prodMk (hL.comp contDiffOn_snd (fun _ h => h))
  have eq : ∀ᶠ p in 𝓝 q, H (coord d p) = coord e p := by
    filter_upwards [hl.comp_tendsto (continuousAt_snd (p := q))] with p hp
    exact Prod.ext rfl hp
  let T := (Prod.snd ⁻¹' W) ∩ H ⁻¹' (U ∩ Prod.snd ⁻¹' V)
  have ht : IsOpen T := hH.continuousOn.isOpen_inter_preimage
    (hw.preimage continuous_snd) (hu.inter (hv.preimage continuous_snd))
  have hq' : coord d q ∈ T := ⟨hw₀,show H (coord d q) ∈ U ∩ Prod.snd ⁻¹' V by
    rw [eq.self_of_nhds]; exact ⟨hq,hv₀⟩⟩
  have hHT := hH.mono (show T ⊆ Prod.snd ⁻¹' W from inter_subset_left)
  refine ⟨T,ht,hq',fun y => A (H y).2 (G (H y)),
    (hA.comp hHT.snd (fun _ h => h.2.2)).clm_apply
      (hG.comp hHT (fun _ h => h.2.1)),?_⟩
  filter_upwards [eq,hg,continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hx),
    (coord_cont e hx).preimage_mem_nhds ((hv.preimage continuous_snd).mem_nhds hv₀)]
    with p hp hp' hpe hpv
  intro hpd
  rw [hp,hp' hpe]
  exact (ha p.2 hpe hpd hpv _).trans (by rw [LinearEquiv.symm_apply_apply])

private theorem realize {v : (q : ℝ × M) → TangentSpace S q.2}
    (hv : Reg B v) : ∃ Y : SmoothTimeDependentField B univ, ∀ z, Y.val z = v z.val := by
  refine ⟨⟨fun z => v z.val,?_,?_⟩,fun _ => rfl⟩
  · let := B.topology
    let f := fun p : ℝ × M => (⟨p.2,v p⟩ : TotalSpace S)
    suffices Continuous f from this.comp continuous_subtype_val
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 q.2
    obtain ⟨U,hu,hq,G,hG,hg⟩ := hv q e he hx
    have hn : ∀ᶠ p in 𝓝 q, p.2 ∈ e.source :=
      continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hx)
    have ht : f ⁻¹' (B.chart e he).source ∈ 𝓝 q := by
      rw [B.chart_source]
      exact hn
    apply ((B.chart e he).continuousAt_iff_continuousAt_comp_left ht).mpr
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (B.productCoordinates.linearEquiv.continuous.continuousAt.comp
      ((coord_cont e hx).snd.prodMk ((hG.continuousOn.continuousAt
        (hu.mem_nhds hq)).comp (coord_cont e hx)))).congr
    filter_upwards [hn,hg] with p hp h
    change B.productCoordinates.linearEquiv ((e p.2).val,G (coord e p)) =
      (B.chart e he (f p)).val
    rw [B.chart_apply e he (f p) hp,h hp]
  · intro z e he hx
    obtain ⟨U,hu,hq,G,hG,hg⟩ := hv z.val e he hx
    refine ⟨U,hu,hq,G,hG,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hg,
      continuous_subtype_val.snd.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hx)] with w hw hp
    unfold fieldCoefficients
    rw [dite_eq_left (show w.val.2 ∈ e.source from hp)]
    exact hw hp

private theorem cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {W : Set E} (h : W ∈ 𝓝 x) :
    ∃ b : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ W ∧
      ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨f,hf,hc,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let g : ContDiffBump (1 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hz : g 0 = 0 := g.zero_of_le_dist (by simp [g])
  have hs : tsupport (g ∘ f) ⊆ tsupport f := by
    apply closure_mono
    intro y hy
    exact fun he => hy (show g (f y) = 0 by rw [he,hz])
  refine ⟨g ∘ f,g.contDiff.comp hd,IsCompact.of_isClosed_subset hc
    (isClosed_tsupport _) hs,hs.trans hf,?_⟩
  have hn : closedBall 1 g.rIn ∈ 𝓝 (f x) := hx.symm ▸
    (show closedBall (1 : ℝ) g.rIn ∈ 𝓝 1 from closedBall_mem_nhds _ g.rIn_pos)
  filter_upwards [hd.continuous.continuousAt.preimage_mem_nhds hn] with y hy
  exact g.one_of_mem_closedBall hy

private def Patch (X : SmoothTimeDependentField B Ω) (C : Set (ℝ × M)) : Prop :=
  ∀ v, Reg B v → ∃ w, Reg B w ∧ ∃ U, IsOpen U ∧ C ⊆ U ∧
    ∀ z : Ω, z.val ∈ U ∨ X.val z = v z.val → X.val z = w z.val

private theorem patch_near (X : SmoothTimeDependentField B Ω) (z : Ω) :
    ∃ C ∈ 𝓝 z.val, Patch X C := by
  classical
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 z.val.2
  obtain ⟨U,hu,hu₀,G,hG,hg⟩ := X.smooth z e he hx
  obtain ⟨N,hn,hN⟩ := (mem_nhds_subtype Ω z _).mp hg
  obtain ⟨V,hvn,hv,hz⟩ := mem_nhds_iff.mp hn
  let W := U ∩ Evolution.chartDomain V e
  have hw : IsOpen W := hu.inter (Evolution.chartDomain_isOpen hv e)
  have hw₀ : coord e z.val ∈ W := by
    refine ⟨hu₀,e.map_source hx,?_⟩
    change (z.val.1,e.symm (e z.val.2)) ∈ V
    rwa [e.left_inv hx]
  obtain ⟨b,hb,hbc,hbs,hb₀⟩ := cutoff (hw.mem_nhds hw₀)
  let back := fun y : ℝ × Euclidean n => (y.1,e.symm (MaximalFlow.euclideanModelPoint y.2))
  have hback : ContinuousOn back (tsupport b) :=
    continuousOn_fst.prodMk (e.symm.continuousOn.comp
      ((MaximalFlow.continuous_euclideanModelPoint n).comp continuous_snd).continuousOn
      (fun _ h => (hbs h).2.1))
  let K := back '' tsupport b
  have hk : IsClosed K := (IsCompact.image_of_continuousOn hbc hback).isClosed
  have kin (p : ℝ × M) (hp : p ∈ K) :
      p.2 ∈ e.source ∧ coord e p ∈ U ∧ p ∈ V := by
    obtain ⟨y,hy,rfl⟩ := hp
    have h := hbs hy
    refine ⟨e.map_target h.2.1,?_,h.2.2⟩
    have eq : coord e (back y) = y := by
      unfold coord back
      dsimp only
      rw [e.right_inv h.2.1]
      rfl
    rw [eq]
    exact h.1
  have outside (p : ℝ × M) (hp : p ∉ K) (h : p.2 ∈ e.source) : b (coord e p) = 0 := by
    by_contra hne
    apply hp
    refine ⟨coord e p,subset_closure (show coord e p ∈ Function.support b from hne),?_⟩
    change (p.1,e.symm (e p.2)) = p
    rw [e.left_inv h]
  have near : ∀ᶠ p in 𝓝 z.val, p.2 ∈ e.source ∧ b (coord e p) = 1 :=
    (show ∀ᶠ p in 𝓝 z.val, p.2 ∈ e.source from
      continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hx)).and
      ((coord_cont e hx).eventually hb₀)
  obtain ⟨C,hC,hco,hcz⟩ := mem_nhds_iff.mp near
  refine ⟨C,hco.mem_nhds hcz,?_⟩
  intro v hv'
  let w := fun p : ℝ × M => if h : p.2 ∈ e.source then
    (1 - b (coord e p)) • v p + b (coord e p) •
      (B.fiberCoordinates.equiv e he p.2 h).symm (G (coord e p)) else v p
  have off (p : ℝ × M) (hp : p ∉ K) : w p = v p := by
    unfold w
    split
    · rename_i h
      simp [outside p hp h]
    · rfl
  refine ⟨w,?_,C,hco,Subset.rfl,?_⟩
  · intro q d hd hy
    by_cases hq : q ∈ K
    · obtain ⟨hqe,hqu,_⟩ := kin q hq
      apply change_rep hqe _ d hd hy (he := he)
      obtain ⟨T,ht,hqt,L,hL,hl⟩ := hv' q e he hqe
      refine ⟨T ∩ U,ht.inter hu,⟨hqt,hqu⟩,
        fun y => (1 - b y) • L y + b y • G y,
        ((contDiffOn_const.sub hb.contDiffOn).smul (hL.mono inter_subset_left)).add
          (hb.contDiffOn.smul (hG.mono inter_subset_right)),?_⟩
      filter_upwards [hl] with p hp
      intro hpe
      unfold w
      rw [dite_eq_left hpe,map_add,map_smul,map_smul,LinearEquiv.apply_symm_apply,hp hpe]
    · obtain ⟨T,ht,hqt,L,hL,hl⟩ := hv' q d hd hy
      refine ⟨T,ht,hqt,L,hL,?_⟩
      filter_upwards [hl,hk.isOpen_compl.mem_nhds hq] with p hp hp'
      rw [off p hp']
      exact hp
  · intro p hp
    by_cases hpk : p.val ∈ K
    · obtain ⟨hpe,_,hpv⟩ := kin p.val hpk
      have eq : G (coord e p.val) = fieldCoefficients B X.val e he p :=
        hN (show p ∈ Subtype.val ⁻¹' N from hvn hpv)
      unfold fieldCoefficients at eq
      rw [dite_eq_left hpe] at eq
      unfold w
      rw [dite_eq_left hpe,eq,LinearEquiv.symm_apply_apply]
      rcases hp with hp|hp
      · simp [(hC hp).2]
      · rw [← hp,← add_smul,sub_add_cancel,one_smul]
    · rw [off _ hpk]
      rcases hp with hp|hp
      · exact False.elim (zero_ne_one ((outside _ hpk (hC hp).1).symm.trans (hC hp).2))
      · exact hp

theorem compactExtension : compactExtensionType.{u} := by
  intro n M _ S B A X C hc ha
  have patch : Patch X C := by
    refine hc.induction_on (p := Patch X) ?_ ?_ ?_ ?_
    · intro v hv
      exact ⟨v,hv,∅,isOpen_empty,Subset.rfl,fun _ h => h.resolve_left (notMem_empty _)⟩
    · intro s t h ht v hv
      obtain ⟨w,hw,U,hu,hU,he⟩ := ht v hv
      exact ⟨w,hw,U,hu,h.trans hU,he⟩
    · intro s t hs ht v hv
      obtain ⟨w,hw,U,hu,hU,he⟩ := hs v hv
      obtain ⟨y,hy,V,hv',hV,hf⟩ := ht w hw
      refine ⟨y,hy,U ∪ V,hu.union hv',union_subset_union hU hV,fun z h => hf z ?_⟩
      rcases h with (h|h)|h
      · exact Or.inr (he z (.inl h))
      · exact .inl h
      · exact Or.inr (he z (.inr h))
    · intro p hp
      obtain ⟨T,ht,hT⟩ := patch_near X ⟨p,ha hp⟩
      exact ⟨T,mem_nhdsWithin_of_mem_nhds ht,hT⟩
  have zero : Reg B (fun _ => 0) := by
    intro q e he _
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,
      Eventually.of_forall (fun _ _ => (map_zero _).symm)⟩
  obtain ⟨w,hw,U,hu,hU,he⟩ := patch _ zero
  obtain ⟨Y,hy⟩ := realize hw
  refine ⟨Y,U,hu,hU,fun z h => ?_⟩
  rw [hy]
  exact he z h

theorem closedSupport : closedSupportType.{u} := by
  intro n M _ S B J hj hc X K hk hz
  obtain ⟨Y,U,_,hU,he⟩ := compactExtension X (J ×ˢ K) (hc.prod hk)
    (fun _ h => ⟨h.1,mem_univ _⟩)
  have eq : ∀ z, X.val z = Y.val ⟨z.val,mem_univ _⟩ := by
    intro z
    apply he
    by_cases h : z.val.2 ∈ K
    · exact .inl (hU ⟨z.property.1,h⟩)
    · exact .inr (hz z h)
  obtain ⟨F,hf,hd,_,hsm,_,hdi,_⟩ := Evolution.evolution_exists S B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) Y
  refine ⟨Y,eq,F,hf,hd,hsm,hdi,?_⟩
  intro s hs x
  let z : (univ : Set (ℝ × M)) := ⟨(s,x),mem_univ _⟩
  have zero : ∀ t ∈ J, ∀ y ∉ K, ∃ h : (t,y) ∈ (univ : Set (ℝ × M)),
      Y.val ⟨(t,y),h⟩ = 0 := by
    intro t ht y hy
    let p : J ×ˢ (univ : Set M) := ⟨(t,y),ht,mem_univ _⟩
    exact ⟨mem_univ _,(eq p).symm.trans (hz p hy)⟩
  obtain ⟨stat,full⟩ := support isOpen_univ Y F hf z J hj hs
  have sub := full hc K hk (subset_univ _) zero
  refine ⟨sub,?_,fun hx => (stat (fun t ht => zero t ht x hx)).2,?_⟩
  · exact ((solves_family hf z).mono sub).changeField X
      (fun q _ ha => (eq ⟨q,ha⟩).symm) (fun _ ht => ⟨ht,mem_univ _⟩)
  · intro γ hg h
    exact (restriction isOpen_univ Y F hf z J hj hs γ
      (hg.changeField Y (fun q ha _ => eq ⟨q,ha⟩) (fun _ _ => mem_univ _)) h).2

end
end JointTopology.TimeFlow
