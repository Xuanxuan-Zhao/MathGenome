import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetTest
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiskCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse

noncomputable section
namespace JointTopology.DDiskCollar
open SmoothManifolds PairData DiskCollar Set Filter Topology
open scoped ContDiff

theorem compact_rim : IsCompact rim := by
  have ha : Continuous alpha := by unfold alpha; fun_prop
  have hb : Continuous beta := by unfold beta height; fun_prop
  exact (isCompact_Icc.image ha).union (isCompact_Icc.image hb)

theorem locally_inj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ψ : E → F} {p : E}
    (hd : ContDiffAt ℝ ∞ ψ p) (hi : Function.Injective (fderiv ℝ ψ p)) :
    ∃ V ∈ 𝓝 p, InjOn ψ V := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨g,hg⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have h : HasStrictFDerivAt (g ∘ ψ) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) p := by
    have eq : g.comp (fderiv ℝ ψ p) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.ext hg
    rw [← eq]
    exact g.hasStrictFDerivAt.comp p (hd.hasStrictFDerivAt (by simp))
  exact ⟨_,h.toOpenPartialHomeomorph.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    fun _ hx _ hy e => h.toOpenPartialHomeomorph.injOn hx hy (congrArg g e)⟩

theorem injective_near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hk : IsCompact K) {ψ : X → Y} (hi : InjOn ψ K)
    (hc : ∀ p ∈ K, ContinuousAt ψ p) (hl : ∀ p ∈ K, ∃ V ∈ 𝓝 p, InjOn ψ V) :
    ∃ V ∈ 𝓝ˢ K, InjOn ψ V := by
  have H : {q : X × X | ψ q.1 = ψ q.2 → q.1 = q.2} ∈ 𝓝ˢ (K ×ˢ K) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases e : ψ x = ψ y
    · have ex : x = y := hi hx hy e
      subst y
      obtain ⟨V,hv,hj⟩ := hl x hx
      exact mem_of_superset (prod_mem_nhds hv hv) fun _ h => hj h.1 h.2
    · have a := (hc x hx).comp (continuousAt_fst (p := (x,y)))
      have b := (hc y hy).comp (continuousAt_snd (p := (x,y)))
      exact ((a.ne_iff_eventually_ne b).mp e).mono fun _ ne he => (ne he).elim
  rw [hk.nhdsSet_prod_eq hk, mem_prod_iff] at H
  obtain ⟨A,ha,B,hb,h⟩ := H
  exact ⟨A ∩ B,inter_mem ha hb,fun x hx y hy => h (a := (x,y)) ⟨hx.1,hy.2⟩⟩

variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {L : Axis} {T : Ambient m} {f : M → World m}
  {g h : SmoothMaps L S} {ψ : Plane → World m}

theorem param_injective : Function.Injective param :=
  fun _ _ e => congrFun e 0

theorem rim_inj (ig : Function.Injective (f ∘ g.val)) (ih : Function.Injective (f ∘ h.val))
    (meet : ∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1))
    (ga : ∀ t ∈ Icc 0 1, ψ (alpha t) = f (arc g t))
    (hb : ∀ t ∈ Icc 0 1, ψ (beta t) = f (arc h t)) : InjOn ψ rim := by
  have cross (s t : ℝ) (e : f (arc g s) = f (arc h t)) : alpha s = beta t := by
    rcases (meet _ _).mp e with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [show s = 0 from congrFun hs 0, show t = 0 from congrFun ht 0]
      simp [alpha,beta,height]
    · rw [show s = 1 from congrFun hs 0, show t = 1 from congrFun ht 0]
      simp [alpha,beta,height]
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩) _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩) e
  · rw [ga s hs,ga t ht] at e
    exact congrArg alpha (param_injective (ig e))
  · rw [ga s hs,hb t ht] at e
    exact cross s t e
  · rw [hb s hs,ga t ht] at e
    exact (cross t s e.symm).symm
  · rw [hb s hs,hb t ht] at e
    exact congrArg beta (param_injective (ih e))

def incidence (f : M → World m) (g h : SmoothMaps L S) (ψ : Plane → World m)
    (p : Plane) (x : M) : Prop :=
  ψ p = f x → (p = alpha p.1 ∧ x = arc g p.1) ∨ (p = beta p.1 ∧ x = arc h p.1)

def regularAt (T : Ambient m) (f : M → World m) (g h : SmoothMaps L S)
    (ψ : Plane → World m) (p : Plane) : Prop :=
  ContDiffAt ℝ ∞ ψ p ∧ Function.Injective (fderiv ℝ ψ p) ∧
  (p = alpha p.1 → clean T f g alpha ψ p.1) ∧
  (p = beta p.1 → clean T f h beta ψ p.1)

theorem shrink [CompactSpace M] (hf : Continuous f)
    (ig : Function.Injective (f ∘ g.val)) (ih : Function.Injective (f ∘ h.val))
    (meet : ∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1))
    (r : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, regularAt T f g h ψ q)
    (hit : ∀ p ∈ rim, ∀ x, ψ p = f x →
      ∀ᶠ z : Plane × M in 𝓝 (p,x), incidence f g h ψ z.1 z.2)
    (c₀ : corner f g h ψ 0) (c₁ : corner f g h ψ 1) :
    ∃ U, Collar T f g h U ψ := by
  have hr := fun p hp => (r p hp).self_of_nhds
  have i := rim_inj (ψ := ψ) ig ih meet
    (fun t ht => ((hr _ (Or.inl ⟨t,ht,rfl⟩)).2.2.1 rfl).1)
    (fun t ht => ((hr _ (Or.inr ⟨t,ht,rfl⟩)).2.2.2 rfl).1)
  obtain ⟨V,hv,hj⟩ := injective_near compact_rim i
    (fun p hp => (hr p hp).1.continuousAt)
    (fun p hp => locally_inj (hr p hp).1 (hr p hp).2.1)
  have hn : {p | regularAt T f g h ψ p ∧ ∀ x, incidence f g h ψ p x} ∈ 𝓝ˢ rim := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p hp
    have H : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set M), incidence f g h ψ q x := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      by_cases e : ψ p = f x
      · exact hit p hp x e
      have a := (hr p hp).1.continuousAt.comp (continuousAt_fst (p := (p,x)))
      have b := hf.continuousAt.comp (continuousAt_snd (p := (p,x)))
      exact ((a.ne_iff_eventually_ne b).mp e).mono fun _ ne he => (ne he).elim
    exact ((r p hp).and H).mono fun _ hq => ⟨hq.1,fun x => hq.2 x trivial⟩
  obtain ⟨K,⟨hk,hkc⟩,hs⟩ := compact_rim.nhdsSet_basis_isCompact.mem_iff.mp (inter_mem hv hn)
  have hreg : ∀ p ∈ K, regularAt T f g h ψ p ∧ ∀ x, incidence f g h ψ p x :=
    fun _ hp => (hs hp).2
  have hd : ContDiffOn ℝ ∞ ψ K := fun p hp => (hreg p hp).1.1.contDiffWithinAt
  let := isCompact_iff_compactSpace.mp hkc
  have he := (continuousOn_iff_continuous_domRestrict.mp hd.continuousOn).isClosedEmbedding
    (injOn_iff_injective.mp (hj.mono fun _ hp => (hs hp).1))
  refine ⟨interior K,isOpen_interior,subset_interior_iff_mem_nhdsSet.mpr hk,
    hd.mono interior_subset,he.isEmbedding.comp (IsEmbedding.inclusion interior_subset),
    fun p hp => (hreg p (interior_subset hp)).1.2.1,?_,?_,?_,c₀,c₁⟩
  · exact fun t ht => (hreg _ (interior_subset ht)).1.2.2.1 rfl
  · exact fun t ht => (hreg _ (interior_subset ht)).1.2.2.2 rfl
  · exact fun p hp => (hreg p (interior_subset hp)).2


open ContinuousLinearMap
set_option backward.isDefEq.respectTransparency false

/-- Retaining time makes the difference map immersive, even though the
two images have an entire curve in common. -/
theorem difference_inj {P : Euclidean m → World m} {p : Plane} {x : Euclidean m}
    (hd : ContDiffAt ℝ ∞ ψ p) (hi : Function.Injective (fderiv ℝ ψ p))
    (hp : ContDiffAt ℝ ∞ P x) (hj : Function.Injective (fderiv ℝ P x))
    {v : Plane} (hv : v.1 = 1)
    (hs : LinearMap.range (fderiv ℝ ψ p).toLinearMap ⊓
          LinearMap.range (fderiv ℝ P x).toLinearMap =
          Submodule.span ℝ {fderiv ℝ ψ p v}) :
    ∃ V ∈ 𝓝 (p,x), InjOn (fun z : Plane × Euclidean m => (z.1.1, ψ z.1 - P z.2)) V := by
  let A := fst ℝ Plane (Euclidean m)
  let B := snd ℝ Plane (Euclidean m)
  let C := (fst ℝ ℝ ℝ).comp A
  let D := fderiv ℝ ψ p
  let F := fderiv ℝ P x
  have ha : ContDiffAt ℝ ∞ (ψ ∘ A) (p,x) := hd.comp _ A.contDiff.contDiffAt
  have hb : ContDiffAt ℝ ∞ (P ∘ B) (p,x) := hp.comp _ B.contDiff.contDiffAt
  apply locally_inj (C.contDiff.contDiffAt.prodMk (ha.sub hb))
  have de : HasFDerivAt (fun z : Plane × Euclidean m => (z.1.1, ψ z.1 - P z.2))
      (C.prod (D.comp A - F.comp B)) (p,x) :=
    C.hasFDerivAt.prodMk (((hd.differentiableAt (by simp)).hasFDerivAt.comp _ A.hasFDerivAt).sub
      ((hp.differentiableAt (by simp)).hasFDerivAt.comp _ B.hasFDerivAt))
  erw [de.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨w,y⟩ e
  change (w.1,D w - F y) = (0,0) at e
  obtain ⟨hw,he⟩ := Prod.mk.inj e
  have eq := sub_eq_zero.mp he
  have hm : D w ∈ Submodule.span ℝ {D v} := by
    unfold D
    rw [← hs]
    exact ⟨⟨w,rfl⟩,⟨y,eq.symm⟩⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  rw [← map_smul] at hr
  have ew : r • v = w := hi hr
  have er : r = 0 := by simpa [hv] using (congrArg Prod.fst ew).trans hw
  rw [er,zero_smul] at ew
  subst w
  have ey : y = 0 := hj (eq.symm.trans ((map_zero D).trans (map_zero F).symm))
  subst y
  rfl

theorem arc_continuous (g : SmoothMaps L S) : Continuous (arc g) :=
  (continuous_iff_continuousAt.mpr fun x => (g.property x).1).comp
    (continuous_pi fun _ => continuous_id)

theorem local_hit {γ : ℝ → Plane} {t : ℝ} {v : Plane} (hγ : HasDerivAt γ v t)
    (hv : v.1 = 1) (ht : ∀ s, (γ s).1 = s)
    (hf : IsSmoothImmersion S T f) (hd : ContDiffAt ℝ ∞ ψ (γ t))
    (hi : Function.Injective (fderiv ℝ ψ (γ t)))
    (hg : ∀ᶠ s in 𝓝 t, clean T f g γ ψ s) :
    ∀ᶠ z : Plane × M in 𝓝 (γ t,arc g t), ψ z.1 = f z.2 →
      z.1 = γ z.1.1 ∧ z.2 = arc g z.1.1 := by
  obtain ⟨_,_,K,⟨c,hc,hx,d,hd',hu,he,rfl⟩,hs⟩ := hg.self_of_nhds
  let x := arc g t
  let C := fun y => (c y).val
  have hy : f x ∈ d.source := by rw [hu]; trivial
  obtain ⟨U,ho,hu',P,hP,hE⟩ := (hf.1 x).2 _ hc _ hd' hx hy
  have hp : ContDiffAt ℝ ∞ P (C x) := hP.contDiffAt (ho.mem_nhds hu')
  have eq : FiniteRegularityData.chartDerivative c d f x = fderiv ℝ P (C x) :=
    FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨P,(hp.differentiableAt (by simp)).hasFDerivAt,hE⟩
  have hj := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1) x c d hc hd' hx hy).2.1.mp (hf.2 x)
  have ed : deriv (f ∘ arc g) t = fderiv ℝ ψ (γ t) v :=
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ).congr_of_eventuallyEq
      (show f ∘ arc g =ᶠ[𝓝 t] ψ ∘ γ from hg.mono fun _ h => h.1.symm)).deriv
  rw [eq] at hj
  rw [ed] at hs
  obtain ⟨V,hV,hj'⟩ := difference_inj hd hi hp hj hv (by rw [← eq]; exact hs)
  have hC : ContinuousAt C x := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have hlocal : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ P (C y) = f y :=
    ((c.open_source.eventually_mem hx).and hE).mono fun y h => ⟨h.1,h.2.trans (he _)⟩
  have htime : Tendsto (fun z : Plane × M => z.1.1) (𝓝 (γ t,x)) (𝓝 t) := by
    have H := (continuous_fst.comp (continuous_fst (Y := M))).tendsto (γ t,x)
    simp only [Function.comp_apply,ht] at H
    exact H
  have hpair : ContinuousAt (fun z : Plane × M => (z.1,C z.2)) (γ t,x) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := C) hC (f := Prod.snd) (continuousAt_snd (p := (γ t,x))))
  have harc : ContinuousAt (fun s => (γ s,C (arc g s))) t :=
    hγ.continuousAt.prodMk (hC.comp (f := arc g) (arc_continuous g).continuousAt)
  filter_upwards [hpair.preimage_mem_nhds hV, htime.eventually (harc.preimage_mem_nhds hV),
    (continuous_snd.tendsto (γ t,x)).eventually hlocal, htime.eventually hg,
    htime.eventually ((arc_continuous g).continuousAt.eventually hlocal)] with z hz ha hz' ha' he'
  intro e
  have eq' : (z.1,C z.2) = (γ z.1.1,C (arc g z.1.1)) := by
    apply hj' hz ha
    change (z.1.1,ψ z.1 - P (C z.2)) = ((γ z.1.1).1,ψ (γ z.1.1) - P (C (arc g z.1.1)))
    rw [hz'.2,he'.2,e,ha'.1,sub_self,sub_self]
    rw [ht]
  exact ⟨congrArg Prod.fst eq', c.injOn hz'.1 he'.1 (Subtype.ext (congrArg Prod.snd eq'))⟩

open DoubleData

theorem fiber_cases (hf : TripleFree f) (hg : Simple g (Bad f) univ)
    (ha : ∀ t, arc g t ≠ arc h t)
    (he : ∀ t, (t = 0 ∨ t = 1) → f (arc g t) = f (arc h t))
    {t : ℝ} {x : M} (hx : f (arc g t) = f x) :
    x = arc g t ∨ ((t = 0 ∨ t = 1) ∧ x = arc h t) := by
  by_cases e : x = arc g t
  · exact Or.inl e
  have ht : t = 0 ∨ t = 1 := by
    rcases hg.2.2 (param t) trivial ⟨x,Ne.symm e,hx⟩ with h₀|h₁
    · exact Or.inl (congrFun h₀ 0)
    · exact Or.inr (congrFun h₁ 0)
  refine Or.inr ⟨ht,?_⟩
  rcases hf (f (arc g t)) with hh | ⟨u,v,hh⟩
  · exact hh hx.symm (he t ht).symm
  have h₁ := hh (arc g t) rfl
  have h₂ := hh (arc h t) (he t ht).symm
  have h₃ := hh x hx.symm
  have := ha t
  grind

theorem end_eq (t : ℝ) (ht : t = 0 ∨ t = 1) : alpha t = beta t := by
  rcases ht with rfl|rfl <;> simp [alpha,beta,height]

theorem hits_of_regular (hf : IsSmoothImmersion S T f) (ht : TripleFree f)
    (hg : Simple g (Bad f) univ) (hh : Simple h (Bad f) univ)
    (ha : Apart g h univ)
    (meet : ∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1))
    (r : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, regularAt T f g h ψ q) :
    ∀ p ∈ rim, ∀ x, ψ p = f x →
      ∀ᶠ z : Plane × M in 𝓝 (p,x), incidence f g h ψ z.1 z.2 := by
  have ne (t : ℝ) : arc g t ≠ arc h t := ha _ trivial _ trivial
  have eq (t : ℝ) (e : t = 0 ∨ t = 1) : f (arc g t) = f (arc h t) := by
    apply (meet _ _).mpr
    rcases e with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have A (t : ℝ) (hmem : t ∈ Icc 0 1) :
      ∀ᶠ z : Plane × M in 𝓝 (alpha t,arc g t), incidence f g h ψ z.1 z.2 := by
    have hr := r (alpha t) (Or.inl ⟨t,hmem,rfl⟩)
    have hd : HasDerivAt alpha (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
    exact (local_hit hd rfl (fun _ => rfl) hf hr.self_of_nhds.1 hr.self_of_nhds.2.1
      ((hd.continuousAt.eventually hr).mono fun _ hq => hq.2.2.1 rfl)).mono
        fun _ hz e => Or.inl (hz e)
  have B (t : ℝ) (hmem : t ∈ Icc 0 1) :
      ∀ᶠ z : Plane × M in 𝓝 (beta t,arc h t), incidence f g h ψ z.1 z.2 := by
    have hr := r (beta t) (Or.inr ⟨t,hmem,rfl⟩)
    have hd : HasDerivAt beta (1,1 * (t-1) + t * 1) t :=
      (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 1))
    exact (local_hit hd rfl (fun _ => rfl) hf hr.self_of_nhds.1 hr.self_of_nhds.2.1
      ((hd.continuousAt.eventually hr).mono fun _ hq => hq.2.2.2 rfl)).mono
        fun _ hz e => Or.inr (hz e)
  rintro _ (⟨t,hm,rfl⟩|⟨t,hm,rfl⟩) x ex
  · have hx := ((r (alpha t) (Or.inl ⟨t,hm,rfl⟩)).self_of_nhds.2.2.1 rfl).1
    rcases fiber_cases ht hg ne eq (t := t) (hx.symm.trans ex) with rfl|⟨e,rfl⟩
    · exact A t hm
    · rw [end_eq t e]
      exact B t hm
  · have hx := ((r (beta t) (Or.inr ⟨t,hm,rfl⟩)).self_of_nhds.2.2.2 rfl).1
    rcases fiber_cases ht hh (fun s => (ne s).symm) (fun s e => (eq s e).symm)
      (t := t) (hx.symm.trans ex) with rfl|⟨e,rfl⟩
    · exact B t hm
    · rw [← end_eq t e]
      exact A t hm


def strip (T : Ambient m) (f : M → World m) (g : SmoothMaps L S)
    (γ : ℝ → Plane) (ψ : Plane → World m) : Prop :=
  ∀ t ∈ Icc 0 1, (∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ ∞ ψ p) ∧
    Function.Injective (fderiv ℝ ψ (γ t)) ∧ ∀ᶠ s in 𝓝 t, clean T f g γ ψ s

theorem strip_congr {γ : ℝ → Plane} {φ : Plane → World m} (hc : Continuous γ)
    (h : strip T f g γ ψ) (he : ∀ t ∈ Icc 0 1, φ =ᶠ[𝓝 (γ t)] ψ) : strip T f g γ φ := by
  intro t ht
  obtain ⟨hd,hi,hg⟩ := h t ht
  have e := he t ht
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hd,e.eventuallyEq_nhds] with p hp ep using hp.congr_of_eventuallyEq ep
  · rwa [e.fderiv_eq]
  · filter_upwards [hg,hc.continuousAt.eventually e.eventuallyEq_nhds] with s hs es
    unfold clean at *
    rwa [es.eq_of_nhds,es.fderiv_eq]

theorem corner_congr {φ : Plane → World m} {r : ℝ} (hr : r = 0 ∨ r = 1)
    (hcorner : corner f g h ψ r) (he : φ =ᶠ[𝓝 (alpha r)] ψ) : corner f g h φ r := by
  obtain ⟨A,B,ha,hb,hc,hd,hi,hj,hp⟩ := hcorner
  refine ⟨A,B,ha,hb,hc,hd,hi,hj,?_⟩
  have hc' : Continuous (planar r) := by unfold planar alpha beta height; fun_prop
  have e : planar r (r,r) = alpha r := by simp [planar,← end_eq r hr]
  have ht := hc'.tendsto (r,r)
  rw [e] at ht
  filter_upwards [hp,ht.eventually he] with p hq hw using hw.trans hq

def glue (A B : Plane → World m) (p : Plane) :=
  if |p.2| ≤ |p.2 - height p.1| then A p else B p

theorem glue_eq {A B : Plane → World m}
    (h : ∀ r, r = 0 ∨ r = 1 → A =ᶠ[𝓝 (alpha r)] B) (t : ℝ) :
    glue A B =ᶠ[𝓝 (alpha t)] A ∧ glue A B =ᶠ[𝓝 (beta t)] B := by
  by_cases ht : t = 0 ∨ t = 1
  · rw [← end_eq t ht]
    have e : glue A B =ᶠ[𝓝 (alpha t)] A := by
      filter_upwards [h t ht] with p hp
      simp [glue,hp]
    exact ⟨e,e.trans (h t ht)⟩
  have hn : height t ≠ 0 := mul_ne_zero (mt Or.inl ht) (sub_ne_zero.mpr (mt Or.inr ht))
  have ha : Continuous (fun p : Plane => |p.2|) := by fun_prop
  have hb : Continuous (fun p : Plane => |p.2 - height p.1|) := by unfold height; fun_prop
  constructor
  · have e : |(alpha t).2| < |(alpha t).2 - height (alpha t).1| := by simp [alpha,hn]
    filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt e] with p hp
    exact ite_eq_left hp.le
  · have e : |(beta t).2 - height (beta t).1| < |(beta t).2| := by simp [beta,hn]
    filter_upwards [hb.continuousAt.eventually_lt ha.continuousAt e] with p hp
    exact ite_eq_right hp.not_ge

theorem regular_of_strips (a : strip T f g alpha ψ) (b : strip T f h beta ψ) :
    ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, regularAt T f g h ψ q := by
  intro p hp
  have hmem : p.1 ∈ Icc 0 1 := by
    rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩ <;> exact ht
  have hd : (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ ψ q) ∧ Function.Injective (fderiv ℝ ψ p) := by
    rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact ⟨(a t ht).1,(a t ht).2.1⟩
    · exact ⟨(b t ht).1,(b t ht).2.1⟩
  have hi : ∀ᶠ q in 𝓝 p, Function.Injective (fderiv ℝ ψ q) :=
    (hd.1.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hd.2)
  filter_upwards [hi,hd.1,(continuous_fst.tendsto p).eventually (a _ hmem).2.2,
    (continuous_fst.tendsto p).eventually (b _ hmem).2.2] with q hq hq' ha hb
  exact ⟨hq',hq,fun _ => ha,fun _ => hb⟩

theorem collar_of_strips [CompactSpace M] (hf : IsSmoothImmersion S T f)
    (ht : TripleFree f) (hg : Simple g (Bad f) univ) (hh : Simple h (Bad f) univ)
    (ha : Apart g h univ)
    (ig : Function.Injective (f ∘ g.val)) (ih : Function.Injective (f ∘ h.val))
    (meet : ∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1))
    {A B : Plane → World m} (sa : strip T f g alpha A) (sb : strip T f h beta B)
    (co : ∀ r, r = 0 ∨ r = 1 → corner f g h A r ∧ A =ᶠ[𝓝 (alpha r)] B) :
    ∃ U ψ, Collar T f g h U ψ := by
  have he := glue_eq (A := A) (B := B) (fun r hr => (co r hr).2)
  have r := regular_of_strips
    (strip_congr (by unfold alpha; fun_prop) sa (fun t _ => (he t).1))
    (strip_congr (by unfold beta height; fun_prop) sb (fun t _ => (he t).2))
  have c (t : ℝ) (ht' : t = 0 ∨ t = 1) :=
    corner_congr ht' (co t ht').1 (he t).1
  obtain ⟨U,hU⟩ := shrink (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1)
    ig ih meet r (hits_of_regular hf ht hg hh ha meet r)
    (c 0 (Or.inl rfl)) (c 1 (Or.inr rfl))
  exact ⟨U,_,hU⟩

open MeasureTheory DJetTest

/-- A constant ambient correction, multiplied by a prescribed weight, avoids
every moving tangent plane. The exceptional corrections are locally images
of dimension m+1 in dimension 2m. -/
theorem transverse_correction (hm : 3 ≤ m) (I : Set ℝ)
    (W : ℝ → World m) (ρ : ℝ → ℝ)
    (localData : ∀ t ∈ I, ρ t ≠ 0 →
      ∃ J : ℝ → Euclidean m →L[ℝ] World m, ∀ᶠ s in 𝓝 t,
        ContDiffAt ℝ ∞ J s ∧ ContDiffAt ℝ ∞ W s ∧ ContDiffAt ℝ ∞ ρ s ∧
        sheetRange S T f (arc g s) (LinearMap.range (J s).toLinearMap))
    (fixed : ∀ t ∈ I, ρ t = 0 → ∃ K, sheetRange S T f (arc g t) K ∧ W t ∉ K) :
    ∃ v : World m, ∀ t ∈ I, ∃ K, sheetRange S T f (arc g t) K ∧ W t + ρ t • v ∉ K := by
  let D : Set (World m × ℝ) := {z | z.2 ∈ I ∧ ρ z.2 ≠ 0 ∧
    ∀ K, sheetRange S T f (arc g z.2) K → W z.2 + ρ z.2 • z.1 ∈ K}
  let bad := (coord (World m) ∘ Prod.fst) '' D
  have hb : volume bad = 0 := by
    apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
    rintro ⟨v,t⟩ ⟨ht,hn,_⟩
    obtain ⟨J,hJ⟩ := localData t ht hn
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
      (hJ.and (hJ.self_of_nhds.2.2.1.continuousAt.eventually_ne hn))
    let H (z : ℝ × Euclidean m) := (ρ z.1)⁻¹ • (J z.1 z.2 - W z.1)
    have hH : ContDiffOn ℝ ∞ H (Prod.fst ⁻¹' U) := by
      intro z hz
      obtain ⟨⟨hj,hw,hr,_⟩,he⟩ := hU hz
      exact (((hr.inv he).comp z contDiffAt_fst).smul
        (((hj.comp z contDiffAt_fst).clm_apply contDiffAt_snd).sub
          (hw.comp z contDiffAt_fst))).contDiffWithinAt
    refine ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,
      measure_mono_null ?_ (critical_null (ho.preimage continuous_fst) hH)⟩
    rintro _ ⟨⟨w,s⟩,⟨⟨_,hs,hk⟩,he⟩,rfl⟩
    obtain ⟨u,hu'⟩ := hk _ (hU he).1.2.2.2
    change J s u = W s + ρ s • w at hu'
    refine ⟨(s,u),⟨he,?_⟩,?_⟩
    · intro surj
      have hd := LinearMap.finrank_le_finrank_of_surjective
        (f := (fderiv ℝ H (s,u)).toLinearMap) surj
      simp [Module.finrank_prod,World,ModelData.Euclidean] at hd
      omega
    · change coord (World m) ((ρ s)⁻¹ • (J s u - W s)) = coord (World m) w
      rw [hu',add_sub_cancel_left,inv_smul_smul₀ hs]
  obtain ⟨y,hy⟩ : ∃ y, y ∉ bad := by
    by_contra! he
    exact (volume.measure_pos_of_mem_nhds
      (show bad ∈ 𝓝 (coord (World m) 0) from Eventually.of_forall he)).ne' hb
  refine ⟨(coord (World m)).symm y,?_⟩
  intro t ht
  by_cases hρ : ρ t = 0
  · simpa [hρ] using fixed t ht hρ
  by_contra! hc
  exact hy ⟨(_,t),⟨ht,hρ,hc⟩,(coord (World m)).apply_symm_apply y⟩

open RegularLevelData

theorem moving_sheet (hl : HasStandardEuclideanChart L) (ht : HasStandardEuclideanChart T)
    (hf : IsSmooth S T f) (g : SmoothMaps L S) (t : ℝ) :
    ∃ J : ℝ → Euclidean m →L[ℝ] World m, ∀ᶠ s in 𝓝 t,
      ContDiffAt ℝ ∞ J s ∧ sheetRange S T f (arc g s) (LinearMap.range (J s).toLinearMap) := by
  obtain ⟨b,hb,hu,hb'⟩ := hl
  obtain ⟨d,hd,hv,hd'⟩ := ht
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (arc g t)
  let C := fun x => (c x).val
  obtain ⟨U,ho,hU,F,hF,eF⟩ := (hf (arc g t)).2 _ hc _ hd hx (by rw [hv]; trivial)
  obtain ⟨V,ho',hV,G,hG,eG⟩ := (g.property (param t)).2 _ hb _ hc (by rw [hu]; trivial) hx
  simp only [hb'] at hV
  have hp : ContDiff ℝ ∞ param := by unfold param; fun_prop
  have hC : ContinuousAt C (arc g t) :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have ex : ∀ᶠ s in 𝓝 t, G (param s) = C (arc g s) := by
    filter_upwards [hp.continuous.continuousAt.eventually eG] with s hs
    change G (b (param s)).val = _ at hs
    rwa [hb'] at hs
  refine ⟨fun s => fderiv ℝ F (G (param s)),?_⟩
  filter_upwards [ex,hp.continuous.continuousAt.eventually (ho'.eventually_mem hV),
    (arc_continuous g).continuousAt.eventually (c.open_source.eventually_mem hx),
    (arc_continuous g).continuousAt.eventually (hC.eventually (ho.eventually_mem hU)),
    (arc_continuous g).continuousAt.eventually eF.eventuallyEq_nhds] with s es hs hy hu' he
  have hfs : ContDiffAt ℝ ∞ F (C (arc g s)) := hF.contDiffAt (ho.mem_nhds hu')
  constructor
  · rw [← es] at hfs
    exact (hfs.fderiv_right (m := ∞) (by simp)).comp s
      ((hG.contDiffAt (ho'.mem_nhds hs)).comp s hp.contDiffAt)
  · refine ⟨c,hc,hy,d,hd,hv,hd',?_⟩
    have eq : FiniteRegularityData.chartDerivative c d f (arc g s) = fderiv ℝ F (C (arc g s)) :=
      FiniteRegularity.coordinateDerivative_eq c _ _ hy _
        ⟨F,(hfs.differentiableAt (by simp)).hasFDerivAt,he⟩
    rw [eq,es]


theorem vertical_criterion (D : Plane →L[ℝ] World m) (K : Submodule ℝ (World m))
    (u : Plane) (hu : u.1 = 1) (hn : D u ≠ 0) (hk : D u ∈ K) (hv : D (0,1) ∉ K) :
    Function.Injective D ∧ LinearMap.range D.toLinearMap ⊓ K = Submodule.span ℝ {D u} := by
  have line (p : Plane) (hp : D p ∈ K) : p = p.1 • u := by
    have he : p - p.1 • u = (p.2 - p.1*u.2) • ((0,1) : Plane) := by
      ext <;> simp [hu]
    have h := K.sub_mem hp (K.smul_mem p.1 hk)
    rw [← map_smul,← map_sub,he,map_smul] at h
    have hz : p.2 - p.1*u.2 = 0 := by
      by_contra e
      have h' := K.smul_mem (p.2 - p.1*u.2)⁻¹ h
      rw [inv_smul_smul₀ e] at h'
      exact hv h'
    rw [hz,zero_smul] at he
    exact sub_eq_zero.mp he
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have e := line p (hp.symm ▸ K.zero_mem)
    have hs : p.1 • D u = 0 := by rw [← map_smul,← e,hp]
    exact e.trans (by rw [(smul_eq_zero.mp hs).resolve_right hn,zero_smul])
  · apply le_antisymm
    · rintro _ ⟨⟨p,rfl⟩,hp⟩
      exact Submodule.mem_span_singleton.mpr ⟨p.1,by rw [← map_smul,← line p hp]; rfl⟩
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr ⟨⟨u,rfl⟩,hk⟩)


theorem image_curve (hl : HasStandardEuclideanChart L) (ht : HasStandardEuclideanChart T)
    (hi : IsSmoothImmersion L T (f ∘ g.val)) :
    ContDiff ℝ ∞ (f ∘ arc g) ∧ ∀ t, deriv (f ∘ arc g) t ≠ 0 ∧
      ∀ K, sheetRange S T f (arc g t) K → IsSmooth S T f → deriv (f ∘ arc g) t ∈ K := by
  obtain ⟨b,hb,hu,hb'⟩ := hl
  let A : ℝ →L[ℝ] Line := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have e (t : ℝ) (d : ModelData.ModelChart (m+m) .euclidean (World m))
      (hd : d ∈ T.smoothStructure.val) (hv : d.source = univ) (hd' : ∀ y, (d y).val = y) :
      ContDiffAt ℝ ∞ (f ∘ arc g) t ∧ deriv (f ∘ arc g) t =
      FiniteRegularityData.chartDerivative b d (f ∘ g.val) (param t) (param 1) := by
    have hx : param t ∈ b.source := by rw [hu]; trivial
    obtain ⟨U,ho,hU,F,hF,eF⟩ := (hi.1 (param t)).2 _ hb _ hd hx (by rw [hv]; trivial)
    have hp := hF.contDiffAt (ho.mem_nhds hU)
    have ed : FiniteRegularityData.chartDerivative b d (f ∘ g.val) (param t) =
        fderiv ℝ F (b (param t)).val :=
      FiniteRegularity.coordinateDerivative_eq b _ _ hx _
        ⟨F,(hp.differentiableAt (by simp)).hasFDerivAt,eF⟩
    simp only [hb',hd'] at eF hp ed
    have eg : f ∘ arc g =ᶠ[𝓝 t] F ∘ A :=
      (A.continuous.continuousAt.eventually eF).mono fun _ h => h.symm
    rw [ed]
    exact ⟨(hp.comp t A.contDiff.contDiffAt).congr_of_eventuallyEq eg,
      (((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        A.hasDerivAt).congr_of_eventuallyEq eg).deriv⟩
  obtain ⟨d,hd,hv,hd'⟩ := ht
  refine ⟨contDiff_iff_contDiffAt.mpr fun t => (e t d hd hv hd').1,?_⟩
  intro t
  have hx : param t ∈ b.source := by rw [hu]; trivial
  constructor
  · rw [(e t d hd hv hd').2]
    have hj := (MapClasses.chart_invariants L T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hi.1)
      _ b d hb hd hx (by rw [hv]; trivial)).2.1.mp (hi.2 _)
    intro hz
    have h : param 1 = 0 := hj (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrFun h 0 : (1:ℝ) = 0)
  · rintro _ ⟨c,hc,hy,d',hd₂,hv₂,he₂,rfl⟩ hf
    rw [(e t d' hd₂ hv₂ he₂).2,FiniteRegularity.chartDerivative_comp ⊤ (by simp)
      b c d' g.val f _ hx (g.property _).1 ((g.property _).2 _ hb _ hc hx hy)
      ((hf _).2 _ hc _ hd₂ hy (by rw [hv₂]; trivial))]
    exact ⟨_,rfl⟩


def adjust (ψ : Plane → World m) (b ρ : ℝ → ℝ) (v : World m) (p : Plane) :=
  ψ p + ((p.2 - b p.1) * ρ p.1) • v

theorem adjust_vertical {b ρ : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hr : ContDiff ℝ ∞ ρ)
    (v : World m) (t : ℝ) (hd : ContDiffAt ℝ ∞ ψ (t,b t)) :
    fderiv ℝ (adjust ψ b ρ v) (t,b t) (0,1) = fderiv ℝ ψ (t,b t) (0,1) + ρ t • v := by
  have e : HasDerivAt (fun s : ℝ => (t,s)) (0,1) (b t) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hs : ContDiffAt ℝ ∞ (adjust ψ b ρ v) (t,b t) := by unfold adjust; fun_prop
  have d := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (b t) e
  have h := ((((hasDerivAt_id' (b t)).sub_const (b t)).mul_const (ρ t)).smul_const v)
  rw [one_mul] at h
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (b t) e).unique (d.add h)

theorem improve_strip (hm : 3 ≤ m) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmooth S T f)
    (hi : IsSmoothImmersion L T (f ∘ g.val)) {b ρ : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hr : ContDiff ℝ ∞ ρ)
    (hd : ∀ t : ℝ, ∀ᶠ p in 𝓝 ((t,b t) : Plane), ContDiffAt ℝ ∞ ψ p)
    (he : ∀ t, ψ (t,b t) = f (arc g t))
    (fixing : ∀ t, ρ t = 0 → ∃ K, sheetRange S T f (arc g t) K ∧
      fderiv ℝ ψ (t,b t) (0,1) ∉ K) :
    ∃ v, strip T f g (fun t => (t,b t)) (adjust ψ b ρ v) := by
  let W := fun t => fderiv ℝ ψ (t,b t) (0,1)
  have hγ : ContDiff ℝ ∞ (fun t => (t,b t)) := contDiff_id.prodMk hb
  have hw (s : ℝ) : ContDiffAt ℝ ∞ W s :=
    (((hd s).self_of_nhds.fderiv_right (m := ∞) (by simp)).comp s hγ.contDiffAt).clm_apply
      contDiffAt_const
  obtain ⟨v,hv⟩ := transverse_correction (S := S) (T := T) (g := g) (f := f) hm univ W ρ
    (fun t _ _ => by
      obtain ⟨J,hJ⟩ := moving_sheet hl ht hf g t
      exact ⟨J,hJ.mono fun s hs => ⟨hs.1,hw s,hr.contDiffAt,hs.2⟩⟩)
    (fun t _ => fixing t)
  let φ := adjust ψ b ρ v
  have hs (t : ℝ) : ∀ᶠ p in 𝓝 ((t,b t) : Plane), ContDiffAt ℝ ∞ φ p := by
    filter_upwards [hd t] with p hp
    unfold φ adjust
    fun_prop
  have e (s : ℝ) : φ (s,b s) = f (arc g s) := by simp [φ,adjust,he]
  have H (t : ℝ) : Function.Injective (fderiv ℝ φ (t,b t)) ∧
      clean T f g (fun s => (s,b s)) φ t := by
    obtain ⟨K,hK,hv'⟩ := hv t trivial
    have hu : HasDerivAt (fun s => (s,b s)) (1,deriv b t) t :=
      (hasDerivAt_id' t).prodMk (hb.differentiable (by simp) t).hasDerivAt
    have hu' : deriv (f ∘ arc g) t = fderiv ℝ φ (t,b t) (1,deriv b t) :=
      ((((hs t).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hu).congr_of_eventuallyEq
        (show f ∘ arc g =ᶠ[𝓝 t] φ ∘ (fun s => (s,b s)) from Eventually.of_forall fun s => (e s).symm)).deriv
    obtain ⟨hn,hk⟩ := (image_curve hl ht hi).2 t
    have hh := vertical_criterion (fderiv ℝ φ (t,b t)) K (1,deriv b t) rfl
      (hu' ▸ hn) (hu' ▸ hk K hK hf) (by
        unfold φ
        rw [adjust_vertical hb hr v t (hd t).self_of_nhds]
        exact hv')
    exact ⟨hh.1,e t,hn,K,hK,by rw [hu']; exact hh.2⟩
  exact ⟨v,fun t _ => ⟨hs t,(H t).1,Eventually.of_forall fun s => (H s).2⟩⟩


theorem cutoff_ends {P : ℝ → Prop} (h : ∀ t, t = 0 ∨ t = 1 → ∀ᶠ s in 𝓝 t, P s) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t, t = 0 ∨ t = 1 → η =ᶠ[𝓝 t] 1) ∧
      ∀ t, P t ∨ η =ᶠ[𝓝 t] 0 := by
  have step (r : ℝ) (hr : r = 0 ∨ r = 1) : ∃ a : ContDiffBump r, tsupport a ⊆ {s | P s} := by
    obtain ⟨ε,he,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h r hr)
    let A : ContDiffBump r := ⟨ε/2,ε,half_pos he,half_lt_self he⟩
    exact ⟨A,by rw [A.tsupport_eq]; exact hs⟩
  obtain ⟨A,ha⟩ := step 0 (Or.inl rfl)
  obtain ⟨B,hb⟩ := step 1 (Or.inr rfl)
  refine ⟨fun s => 1 - (1 - A s)*(1 - B s),
    contDiff_const.sub ((contDiff_const.sub A.contDiff).mul (contDiff_const.sub B.contDiff)),?_,?_⟩
  · rintro _ (rfl|rfl)
    · filter_upwards [A.eventuallyEq_one] with s hs
      simp [hs]
    · filter_upwards [B.eventuallyEq_one] with s hs
      simp [hs]
  · intro t
    by_cases hp : P t
    · exact Or.inl hp
    right
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ha t) hp),
      notMem_tsupport_iff_eventuallyEq.mp (mt (@hb t) hp)] with s h₁ h₂
    simp [h₁,h₂]

def endData (T : Ambient m) (f : M → World m) (g : SmoothMaps L S)
    (b : ℝ → ℝ) (ψ : Plane → World m) (s : ℝ) : Prop :=
  (∀ᶠ p in 𝓝 ((s,b s) : Plane), ContDiffAt ℝ ∞ ψ p) ∧ ψ (s,b s) = f (arc g s) ∧
  ∃ K, sheetRange S T f (arc g s) K ∧ fderiv ℝ ψ (s,b s) (0,1) ∉ K

theorem extend_strip (hm : 3 ≤ m) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmooth S T f)
    (hi : IsSmoothImmersion L T (f ∘ g.val)) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b)
    (h : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, endData T f g b ψ t) :
    ∃ φ, strip T f g (fun t => (t,b t)) φ ∧
      ∀ r, r = 0 ∨ r = 1 → φ =ᶠ[𝓝 (r,b r)] ψ := by
  obtain ⟨η,hη,ho,he⟩ := cutoff_ends h
  let ρ := fun t => 1 - η t
  let c := f ∘ arc g
  have hc : ContDiff ℝ ∞ c := (image_curve hl ht hi).1
  let F := fun p : Plane => c p.1 + η p.1 • (ψ p - c p.1)
  have hd (t : ℝ) : ∀ᶠ p in 𝓝 ((t,b t) : Plane), ContDiffAt ℝ ∞ F p := by
    rcases he t with ht'|ht'
    · filter_upwards [ht'.1] with p hp
      unfold F
      fun_prop
    · have ez : F =ᶠ[𝓝 (t,b t)] c ∘ Prod.fst := by
        filter_upwards [(continuous_fst.tendsto (t,b t)).eventually ht'] with p hp
        simp [F,hp]
      filter_upwards [ez.eventuallyEq_nhds] with p hp
      exact (hc.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq hp
  have eq (t : ℝ) : F (t,b t) = f (arc g t) := by
    rcases he t with ht'|ht'
    · simp [F,c,ht'.2.1]
    · simp [F,c,ht'.eq_of_nhds]
  have fix (t : ℝ) (hr : ρ t = 0) :
      ∃ K, sheetRange S T f (arc g t) K ∧ fderiv ℝ F (t,b t) (0,1) ∉ K := by
    have ho' : η t = 1 := (sub_eq_zero.mp hr).symm
    have hh := (he t).resolve_right fun hh => one_ne_zero (ho'.symm.trans hh.eq_of_nhds)
    have e : HasDerivAt (fun s : ℝ => (t,s)) (0,1) (b t) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have de := ((hd t).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (b t) e
    have de' := (hh.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (b t) e
    have same : F ∘ (fun s : ℝ => (t,s)) = ψ ∘ (fun s => (t,s)) := by
      ext s
      simp [F,ho']
    rw [same] at de
    rw [de.unique de']
    exact hh.2.2
  obtain ⟨v,hv⟩ := improve_strip hm hl ht hf hi hb (contDiff_const.sub hη) hd eq fix
  refine ⟨_,hv,fun r hr => ?_⟩
  filter_upwards [(continuous_fst.tendsto (r,b r)).eventually (ho r hr)] with p hp
  simp [adjust,F,hp]


open DifferentialData

theorem sheet_transport {x : M} {K : Submodule ℝ (World m)} {z : World m}
    {A : TangentSpace S x →ₗ[ℝ] TangentSpace T z}
    (hf : IsSmooth S T f) (ha : AtValue S T f x z A) (hk : sheetRange S T f x K)
    {d : ModelData.ModelChart (m+m) .euclidean (World m)}
    (hd : d ∈ T.smoothStructure.val) (hv : d.source = univ) (hd' : ∀ y, (d y).val = y)
    {E : TangentSpace T z ≃ₗ[ℝ] World m} (he : IsChartCoordinates T z d E) :
    ∀ w, w ∈ K ↔ E.symm w ∈ LinearMap.range A := by
  obtain ⟨hz,ha⟩ := ha
  subst z
  obtain ⟨c,hc,hx,d',_,_,he',rfl⟩ := hk
  obtain ⟨u,_,B,hu,hB,_⟩ := coordinate_tangent_model S x c hc hx
  have hy : f x ∈ d.source := by rw [hv]; trivial
  obtain ⟨U,ho,hU,P,hP,ep⟩ := (hf x).2 _ hc _ hd hx hy
  have hp := (hP.contDiffAt (ho.mem_nhds hU)).differentiableAt (by simp)
  have eq : FiniteRegularityData.chartDerivative c d' f x = fderiv ℝ P (c x).val := by
    apply FiniteRegularity.coordinateDerivative_eq c _ x hx
    refine ⟨P,hp.hasFDerivAt,?_⟩
    simpa only [hd',he'] using ep
  have H := differential_jacobian S T f hf x A ha c d hc hd hx hy B E ⟨u,hu,hB⟩
    he U P ho hU hP ep
  rw [eq]
  intro w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨B.symm v, E.injective (by rw [H,B.apply_symm_apply,E.apply_symm_apply]; rfl)⟩
  · rintro ⟨v,hv⟩
    exact ⟨B v, (H v).symm.trans (by rw [hv,E.apply_symm_apply])⟩

theorem disjoint_sheets {x y : M} {K J : Submodule ℝ (World m)}
    (ht : HasStandardEuclideanChart T) (hf : IsSmooth S T f)
    (hd : TransverseDouble S T f x y)
    (hk : sheetRange S T f x K) (hj : sheetRange S T f y J) :
    Disjoint K J := by
  obtain ⟨_,A,B,ha,hb,hc⟩ := hd
  obtain ⟨d,hD,hu,he⟩ := ht
  obtain ⟨u,_,E,hU,hE,_⟩ := coordinate_tangent_model T (f x) d hD (by rw [hu]; trivial)
  have h : IsChartCoordinates T (f x) d E := ⟨u,hU,hE⟩
  apply Submodule.disjoint_def.mpr
  intro w hw hw'
  have e := Submodule.disjoint_def.mp hc.disjoint (E.symm w)
    ((sheet_transport hf ha hk hD hu he h w).mp hw)
    ((sheet_transport hf hb hj hD hu he h w).mp hw')
  exact E.symm.injective (e.trans (map_zero _).symm)


theorem sheet_inj {x : M} {J : Euclidean m →L[ℝ] World m}
    (hf : IsSmoothImmersion S T f) (hj : sheetRange S T f x (LinearMap.range J.toLinearMap)) :
    Function.Injective J := by
  obtain ⟨c,hc,hx,d,hd,hu,_,e⟩ := hj
  have hi := (MapClasses.chart_invariants S T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1)
    _ c d hc hd hx (by rw [hu]; trivial)).2.1.mp (hf.2 _)
  have dim := J.toLinearMap.finrank_range_add_finrank_ker
  rw [e,LinearMap.finrank_range_of_inj hi] at dim
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (dim.trans (Nat.add_zero _).symm)))

theorem transverse_near {J : ℝ → Euclidean m →L[ℝ] World m} {v : ℝ → World m} {t : ℝ}
    (hj : ContinuousAt J t) (hv : ContinuousAt v t) (hi : Function.Injective (J t))
    (hn : v t ∉ LinearMap.range (J t).toLinearMap) :
    ∀ᶠ s in 𝓝 t, v s ∉ LinearMap.range (J s).toLinearMap := by
  let A (s : ℝ) := ((ContinuousLinearMap.id ℝ ℝ).smulRight (v s)).coprod (J s)
  have ha : Function.Injective (A t) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r,x⟩ e
    change r • v t + J t x = 0 at e
    have hr : r = 0 := by
      by_contra h
      apply hn
      refine ⟨r⁻¹ • (-x),?_⟩
      change J t _ = _
      rw [map_smul,map_neg,← eq_neg_of_add_eq_zero_left e,inv_smul_smul₀ h]
    subst r
    rw [zero_smul,zero_add] at e
    exact Prod.ext rfl (hi (e.trans (map_zero _).symm))
  have hc : ContinuousAt A t := by
    change ContinuousAt (fun s => (smulRightL ℝ ℝ (World m) (ContinuousLinearMap.id ℝ ℝ) (v s)).coprod (J s)) t
    fun_prop
  filter_upwards [hc.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem ha)] with s hs
  rintro ⟨w,hw⟩
  change J s w = v s at hw
  have he : A s (1,0) = A s (0,w) := by
    change (1:ℝ) • v s + J s 0 = (0:ℝ) • v s + J s w
    simp [hw]
  exact one_ne_zero (congrArg Prod.fst (hs he) : (1:ℝ) = 0)


theorem end_near (hl : HasStandardEuclideanChart L) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) {r : ℝ} {b : ℝ → ℝ} (hb : Continuous b)
    (hd : ∀ᶠ p in 𝓝 ((r,b r) : Plane), ContDiffAt ℝ ∞ ψ p)
    (he : ∀ᶠ s in 𝓝 r, ψ (s,b s) = f (arc g s))
    (hv : ∀ K, sheetRange S T f (arc g r) K → fderiv ℝ ψ (r,b r) (0,1) ∉ K) :
    ∀ᶠ s in 𝓝 r, endData T f g b ψ s := by
  obtain ⟨J,hJ⟩ := moving_sheet hl ht hf.1 g r
  have hc : Continuous (fun s => (s,b s)) := continuous_id.prodMk hb
  have h : ContinuousAt (fun s => fderiv ℝ ψ (s,b s) (0,1)) r :=
    ((hd.self_of_nhds.continuousAt_fderiv (by simp)).comp
      (f := fun s => (s,b s)) hc.continuousAt).clm_apply continuousAt_const
  have hn := transverse_near hJ.self_of_nhds.1.continuousAt h
    (sheet_inj hf hJ.self_of_nhds.2) (hv _ hJ.self_of_nhds.2)
  filter_upwards [hc.continuousAt.eventually hd.eventually_nhds,he,hJ,hn] with s hs e hj hn'
  exact ⟨hs,e,_,hj.2,hn'⟩


open InteriorInverse
local notation "Blk" => DiskCollar.Block

theorem sum_inj {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E →L[ℝ] V} {B : F →L[ℝ] V} (ha : Function.Injective A) (hb : Function.Injective B)
    (h : Disjoint (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)) :
    Function.Injective (A.coprod B) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ e
  change A x + B y = 0 at e
  have hx : A x = 0 := Submodule.disjoint_def.mp h _ ⟨x,rfl⟩
    ⟨-y,(map_neg B y).trans (eq_neg_of_add_eq_zero_left e).symm⟩
  rw [hx,zero_add] at e
  exact Prod.ext (ha (hx.trans (map_zero _).symm)) (hb (e.trans (map_zero _).symm))

theorem axis_extend (hm : 3 ≤ m) {G : ℝ → Euclidean m} {r : ℝ}
    (hG : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ G t) (hi : Function.Injective (fderiv ℝ G r)) :
    ∃ A : OpenPartialHomeomorph (Blk m) (Euclidean m), (r,0) ∈ A.source ∧
      (∀ t, A (t,0) = G t) ∧ (∀ᶠ q in 𝓝 ((r,0) : Blk m), ContDiffAt ℝ ∞ A q) ∧
      Function.Bijective (fderiv ℝ A (r,0)) := by
  let D := fderiv ℝ G r
  obtain ⟨K,hK⟩ := (LinearMap.range D.toLinearMap).exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hK
  rw [LinearMap.finrank_range_of_inj hi] at hdim
  simp at hdim
  let E : Euclidean (m-1) ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (by
    simp; omega)
  let B := K.subtypeL.comp E.toContinuousLinearMap
  have hb : Function.Injective B := Subtype.val_injective.comp E.injective
  have hi' := sum_inj (A := D) (B := B) hi hb (hK.disjoint.mono_right (by
    rintro _ ⟨y,rfl⟩
    exact (E y).property))
  have bij : Function.Bijective (D.coprod B) :=
    ⟨hi',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D.coprod B).toLinearMap) (by
        simp [Module.finrank_prod]; omega)).mp hi'⟩
  let F : Blk m → Euclidean m := fun p => G p.1 + B p.2
  have hs : ∀ᶠ p in 𝓝 ((r,0) : Blk m), ContDiffAt ℝ ∞ F p := by
    filter_upwards [(continuous_fst.tendsto ((r,0) : Blk m)).eventually hG] with p hp
    exact (hp.comp p contDiffAt_fst).add (B.contDiff.contDiffAt.comp p contDiffAt_snd)
  have he : HasFDerivAt F (D.coprod B) (r,0) :=
    (((hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (r,0)
      (fst ℝ ℝ (Euclidean (m-1))).hasFDerivAt).add
      (B.hasFDerivAt.comp (r,0) (snd ℝ ℝ (Euclidean (m-1))).hasFDerivAt))
  let L := (LinearEquiv.ofBijective (D.coprod B).toLinearMap bij).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt F (L : Blk m →L[ℝ] Euclidean m) (r,0) :=
    hs.self_of_nhds.hasStrictFDerivAt' he (by simp)
  refine ⟨hL.toOpenPartialHomeomorph,hL.mem_toOpenPartialHomeomorph_source,?_,hs,?_⟩
  · intro t
    change G t + B 0 = G t
    simp
  · change Function.Bijective (fderiv ℝ F (r,0))
    rwa [he.fderiv]


set_option maxHeartbeats 800000
theorem sheet_chart (hm : 3 ≤ m) (hs : IsBoundaryless S) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (hg : IsSmoothImmersion L S g.val) (r : ℝ) :
    ∃ A : OpenPartialHomeomorph (Blk m) M, (r,0) ∈ A.source ∧
      (∀ᶠ t in 𝓝 r, A (t,0) = arc g t) ∧
      (∀ᶠ p in 𝓝 ((r,0) : Blk m), ContDiffAt ℝ ∞ (f ∘ A) p) ∧
      Function.Injective (fderiv ℝ (f ∘ A) (r,0)) ∧
      sheetRange S T f (arc g r) (LinearMap.range (fderiv ℝ (f ∘ A) (r,0)).toLinearMap) := by
  obtain ⟨b,hb,hu,hb'⟩ := hl
  obtain ⟨d,hd,hv,hd'⟩ := ht
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (arc g r)
  let C := ambientChart c
  have hx' : arc g r ∈ C.source := by
    refine ⟨hx,?_⟩
    change (c (arc g r)).val ∈ interior (ModelData.modelSet m a)
    by_contra hn
    have hh : arc g r ∈ boundary S := ⟨_,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
    rw [hs] at hh
    exact hh
  have hy : f (arc g r) ∈ d.source := by rw [hv]; trivial
  have hz : param r ∈ b.source := by rw [hu]; trivial
  obtain ⟨U,ho,hU,F,hF,eF⟩ := (hf.1 (arc g r)).2 _ hc _ hd hx hy
  obtain ⟨V,ho',hV,G,hG,eG⟩ := (hg.1 (param r)).2 _ hb _ hc hz hx
  have eD : FiniteRegularityData.chartDerivative b c g.val (param r) =
      fderiv ℝ G (b (param r)).val :=
    FiniteRegularity.coordinateDerivative_eq b _ _ hz _
      ⟨G,((hG.contDiffAt (ho'.mem_nhds hV)).differentiableAt (by simp)).hasFDerivAt,eG⟩
  have hj := (MapClasses.chart_invariants L S _ (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hg.1)
    _ b c hb hc hz hx).2.1.mp (hg.2 _)
  rw [eD,hb'] at hj
  simp only [hb'] at hV eG
  let P : ℝ →L[ℝ] Line := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hG' : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ (G ∘ P) t := by
    filter_upwards [P.continuous.continuousAt.eventually (ho'.eventually_mem hV)] with t ht
    exact (hG.contDiffAt (ho'.mem_nhds ht)).comp t P.contDiff.contDiffAt
  have inj : Function.Injective (fderiv ℝ (G ∘ P) r) := by
    change P r ∈ V at hV
    rw [fderiv_comp _ ((hG.contDiffAt (ho'.mem_nhds hV)).differentiableAt (by simp))
      P.differentiableAt,P.fderiv]
    exact hj.comp param_injective
  obtain ⟨A,ha,ea,sa,ia⟩ := axis_extend hm hG' inj
  have er : ∀ᶠ t in 𝓝 r, A (t,0) = C (arc g t) := by
    filter_upwards [P.continuous.continuousAt.eventually eG] with t ht
    rw [ea]
    exact ht
  have ey : A (r,0) ∈ C.target := er.self_of_nhds.symm ▸ C.map_source hx'
  let B := A.trans C.symm
  have eb : ∀ᶠ p in 𝓝 ((r,0) : Blk m), f (B p) = F (A p) := by
    have hbt : Tendsto B (𝓝 (r,0)) (𝓝 (arc g r)) := by
      have eq : B (r,0) = arc g r := by
        change C.symm (A (r,0)) = _
        rw [er.self_of_nhds,C.left_inv hx']
      exact eq ▸ (B.continuousAt ⟨ha,ey⟩).tendsto
    filter_upwards [hbt.eventually eF,(A.continuousAt ha).eventually
      (C.open_target.eventually_mem ey)] with p hp he
    change F (C (C.symm (A p))) = (d (f (B p))).val at hp
    rw [C.right_inv he,hd'] at hp
    exact hp.symm
  have hs' : ∀ᶠ p in 𝓝 ((r,0) : Blk m), ContDiffAt ℝ ∞ (f ∘ B) p := by
    have hU' : A (r,0) ∈ U := er.self_of_nhds.symm ▸ hU
    filter_upwards [sa,(A.continuousAt ha).eventually (ho.eventually_mem hU'),
      eb.eventually_nhds] with p hp hq e
    exact ((hF.contDiffAt (ho.mem_nhds hq)).comp p hp).congr_of_eventuallyEq e
  have ef : FiniteRegularityData.chartDerivative c d f (arc g r) =
      fderiv ℝ F (C (arc g r)) :=
    FiniteRegularity.coordinateDerivative_eq c _ _ hx _
      ⟨F,((hF.contDiffAt (ho.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt,eF⟩
  have eq : fderiv ℝ (f ∘ B) (r,0) =
      (FiniteRegularityData.chartDerivative c d f (arc g r)).comp (fderiv ℝ A (r,0)) := by
    have e : f ∘ B =ᶠ[𝓝 ((r,0) : Blk m)] F ∘ A := eb
    rw [e.fderiv_eq,fderiv_comp _ _ (sa.self_of_nhds.differentiableAt (by simp)),
      er.self_of_nhds,ef]
    rw [er.self_of_nhds]
    exact (hF.contDiffAt (ho.mem_nhds hU)).differentiableAt (by simp)
  refine ⟨B,⟨ha,ey⟩,?_,hs',?_,c,hc,hx,d,hd,hv,hd',?_⟩
  · filter_upwards [er,(arc_continuous g).continuousAt.eventually
      (C.open_source.eventually_mem hx')] with t ht hy'
    change C.symm (A (t,0)) = _
    rw [ht,C.left_inv hy']
  · rw [eq]
    exact ((MapClasses.chart_invariants S T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1)
      _ c d hc hd hx hy).2.1.mp (hf.2 _)).comp ia.1
  · rw [eq]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ia.2)


theorem planar_bij {r : ℝ} (hr : r = 0 ∨ r = 1) :
    Function.Bijective (fderiv ℝ (planar r) (r,r)) := by
  let k := 1*(r-1) + r*1
  have ha : HasDerivAt alpha (1,0) r := (hasDerivAt_id' r).prodMk (hasDerivAt_const r 0)
  have hb : HasDerivAt beta (1,k) r :=
    (hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const 1))
  have e := ((ha.hasFDerivAt.comp (r,r) (fst ℝ ℝ ℝ).hasFDerivAt).add
    (hb.hasFDerivAt.comp (r,r) (snd ℝ ℝ ℝ).hasFDerivAt)).sub_const (alpha r)
  have hi : Function.Injective (fderiv ℝ (planar r) (r,r)) := by
    erw [e.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨s,t⟩ h
    change s • ((1,0) : Plane) + t • ((1,k) : Plane) = 0 at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hk : k ≠ 0 := by rcases hr with rfl|rfl <;> norm_num [k]
    simp at h₁ h₂
    have ht := h₂.resolve_right hk
    subst t
    simp_all
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (planar r) (r,r)).toLinearMap) rfl).mp hi⟩

theorem planar_inverse {r : ℝ} (hr : r = 0 ∨ r = 1) :
    ∃ j : Plane → Plane, (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ j p) ∧
      ∀ᶠ q in 𝓝 ((r,r) : Plane), j (planar r q) = q := by
  have hd : ContDiff ℝ ∞ (planar r) := by unfold planar alpha beta height; fun_prop
  let D := fderiv ℝ (planar r) (r,r)
  let E := (LinearEquiv.ofBijective D.toLinearMap (planar_bij hr)).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (planar r) (E : Plane →L[ℝ] Plane) (r,r) :=
    hd.contDiffAt.hasStrictFDerivAt (by simp)
  let j := he.toOpenPartialHomeomorph
  have hx : (r,r) ∈ j.source := he.mem_toOpenPartialHomeomorph_source
  have eq : j (r,r) = alpha r := by
    change planar r (r,r) = _
    simp [planar,← end_eq r hr]
  have hn : ∀ᶠ q in 𝓝 ((r,r) : Plane), (fderiv ℝ (planar r) q).IsInvertible :=
    (hd.contDiffAt.continuousAt_fderiv (by simp)).eventually
      (show D.IsInvertible from ⟨E,rfl⟩).eventually_nhds
  refine ⟨j.symm,?_,he.eventually_left_inverse⟩
  rw [← eq]
  have ht : Tendsto j.symm (𝓝 (j (r,r))) (𝓝 (r,r)) := by
    simpa only [j.left_inv hx] using (j.continuousAt_symm (j.map_source hx)).tendsto
  filter_upwards [ht.eventually hn,j.open_target.eventually_mem (j.map_source hx)] with p hp hy
  obtain ⟨L,hL⟩ := hp
  apply j.contDiffAt_symm hy (f₀' := L) _ hd.contDiffAt
  rw [hL]
  exact (hd.differentiable (by simp) _).hasFDerivAt


theorem one_corner (hm : 3 ≤ m) (hs : IsBoundaryless S) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (hg : IsSmoothImmersion L S g.val) (hh : IsSmoothImmersion L S h.val)
    (ig : IsSmoothImmersion L T (f ∘ g.val)) (ih : IsSmoothImmersion L T (f ∘ h.val))
    {r : ℝ} (hr : r = 0 ∨ r = 1) (tr : TransverseDouble S T f (arc g r) (arc h r)) :
    ∃ ψ, corner f g h ψ r ∧ (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ ψ p) ∧
      (∀ᶠ t in 𝓝 r, ψ (alpha t) = f (arc g t)) ∧
      (∀ᶠ t in 𝓝 r, ψ (beta t) = f (arc h t)) := by
  obtain ⟨A,ha,ea,sa,ia,ka⟩ := sheet_chart hm hs hl ht hf hg r
  obtain ⟨B,hb,eb,sb,ib,kb⟩ := sheet_chart hm hs hl ht hf hh r
  obtain ⟨j,hj,ej⟩ := planar_inverse hr
  let z := f (arc g r)
  let ψ : Plane → World m := fun p => f (arc g (j p).1) + f (arc h (j p).2) - z
  have h₁ := (image_curve hl ht ig).1
  have h₂ := (image_curve hl ht ih).1
  refine ⟨ψ,⟨A,B,ha,hb,ea.and eb,?_,?_,planar_bij hr,?_⟩,?_,?_,?_⟩
  · filter_upwards [(continuous_fst.tendsto (((r,0),(r,0)) : Blk m × Blk m)).eventually sa,
      (continuous_snd.tendsto (((r,0),(r,0)) : Blk m × Blk m)).eventually sb] with p h₃ h₄
    exact ((h₃.comp p contDiffAt_fst).add (h₄.comp p contDiffAt_snd)).sub contDiffAt_const
  · let X := fderiv ℝ (f ∘ A) (r,0)
    let Y := fderiv ℝ (f ∘ B) (r,0)
    have inj := sum_inj (A := X) (B := Y) ia ib (disjoint_sheets ht hf.1 tr ka kb)
    have e : HasFDerivAt (productMap f A B z) (X.coprod Y) ((r,0),(r,0)) :=
      ((((sa.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑(fst ℝ (Blk m) (Blk m))) (g := f ∘ A) ((r,0),(r,0))
        (fst ℝ (Blk m) (Blk m)).hasFDerivAt).add
        ((sb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑(snd ℝ (Blk m) (Blk m))) (g := f ∘ B) ((r,0),(r,0))
        (snd ℝ (Blk m) (Blk m)).hasFDerivAt))).sub_const z
    rw [e.fderiv]
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (X.coprod Y).toLinearMap) (by
        simp [DiskCollar.Block,World,Module.finrank_prod]; omega)).mp inj⟩
  · filter_upwards [ej,(continuous_fst.tendsto (r,r)).eventually ea,
      (continuous_snd.tendsto (r,r)).eventually eb] with p hp he hf'
    simp [ψ,hp,productMap,he,hf',z]
  · filter_upwards [hj] with p hp
    exact ((h₁.contDiffAt.comp p (contDiffAt_fst.comp p hp)).add
      (h₂.contDiffAt.comp p (contDiffAt_snd.comp p hp))).sub contDiffAt_const
  · have hc : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
    filter_upwards [(hc.tendsto r).eventually ej] with t he
    have e : planar r (t,r) = alpha t := by simp [planar,← end_eq r hr]
    rw [e] at he
    simp [ψ,he,z,← tr.1.2]
  · have hc : Continuous (fun t : ℝ => (r,t)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto r).eventually ej] with t he
    have e : planar r (r,t) = beta t := by simp [planar]
    rw [e] at he
    simp [ψ,he,z]


theorem corner_strips (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (ig : IsSmoothImmersion L T (f ∘ g.val)) (ih : IsSmoothImmersion L T (f ∘ h.val))
    {r : ℝ} (hr : r = 0 ∨ r = 1) (tr : TransverseDouble S T f (arc g r) (arc h r))
    (hd : ∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ ψ p)
    (ea : ∀ᶠ t in 𝓝 r, ψ (alpha t) = f (arc g t))
    (eb : ∀ᶠ t in 𝓝 r, ψ (beta t) = f (arc h t)) :
    (∀ᶠ t in 𝓝 r, endData T f g (fun _ => 0) ψ t) ∧
      (∀ᶠ t in 𝓝 r, endData T f h height ψ t) := by
  let k := 1 * (r-1) + r*1
  have ha : HasDerivAt alpha (1,0) r := (hasDerivAt_id' r).prodMk (hasDerivAt_const r 0)
  have hb : HasDerivAt beta (1,k) r :=
    (hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const 1))
  have hd' : ∀ᶠ p in 𝓝 (beta r), ContDiffAt ℝ ∞ ψ p := by rwa [← end_eq r hr]
  let D := fderiv ℝ ψ (alpha r)
  have da : deriv (f ∘ arc g) r = D (1,0) :=
    (((hd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r ha).congr_of_eventuallyEq
      (show f ∘ arc g =ᶠ[𝓝 r] ψ ∘ alpha from ea.mono fun _ e => e.symm)).deriv
  have db : deriv (f ∘ arc h) r = fderiv ℝ ψ (beta r) (1,k) :=
    (((hd'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hb).congr_of_eventuallyEq
      (show f ∘ arc h =ᶠ[𝓝 r] ψ ∘ beta from eb.mono fun _ e => e.symm)).deriv
  rw [← end_eq r hr] at db
  have e : deriv (f ∘ arc h) r = deriv (f ∘ arc g) r + k • D (0,1) := by
    rw [da,db,← map_smul,← map_add]
    congr 1
    simp
  obtain ⟨na,ka⟩ := (image_curve hl ht ig).2 r
  obtain ⟨nb,kb⟩ := (image_curve hl ht ih).2 r
  obtain ⟨J,hJ⟩ := moving_sheet hl ht hf.1 g r
  obtain ⟨K,hK⟩ := moving_sheet hl ht hf.1 h r
  have hj := hJ.self_of_nhds.2
  have hk := hK.self_of_nhds.2
  constructor
  · apply end_near hl ht hf continuous_const hd ea
    intro V hV hv
    apply nb
    apply Submodule.disjoint_def.mp (disjoint_sheets ht hf.1 tr hV hk) _ _ (kb _ hk hf.1)
    rw [e]
    exact V.add_mem (ka _ hV hf.1) (V.smul_mem k hv)
  · apply end_near hl ht hf (by unfold height; fun_prop) hd' eb
    intro V hV hv
    change fderiv ℝ ψ (beta r) (0,1) ∈ V at hv
    rw [← end_eq r hr] at hv
    apply na
    apply Submodule.disjoint_def.mp (disjoint_sheets ht hf.1 tr hj hV) _ (ka _ hj hf.1)
    rw [eq_sub_of_add_eq e.symm]
    exact V.sub_mem (kb _ hV hf.1) (V.smul_mem k hv)


/-- The two crossing germs are prescribed before choosing the independent
transverse corrections on the two arcs. -/
theorem collar : collarType := by
  intro m a M _ S L T hs hm hl ht f hf _ htr htrans g h sg sh apart hg hh ig ih gi hi meet
  let := hs.1
  have tr (r : ℝ) (hr : r = 0 ∨ r = 1) : TransverseDouble S T f (arc g r) (arc h r) := by
    apply htrans
    refine ⟨apart _ trivial _ trivial,(meet _ _).mpr ?_⟩
    rcases hr with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have make := fun r hr => one_corner hm hs.2 hl ht hf hg hh ig ih hr (tr r hr)
  obtain ⟨P,hP⟩ := make 0 (Or.inl rfl)
  obtain ⟨Q,hQ⟩ := make 1 (Or.inr rfl)
  let ψ : Plane → World m := fun p => if p.1 < 1/2 then P p else Q p
  have ends (r : ℝ) (hr : r = 0 ∨ r = 1) :
      corner f g h ψ r ∧ (∀ᶠ t in 𝓝 r, endData T f g (fun _ => 0) ψ t) ∧
        (∀ᶠ t in 𝓝 r, endData T f h height ψ t) := by
    obtain ⟨φ,co,hd,ea,eb,eq⟩ : ∃ φ, corner f g h φ r ∧
        (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ φ p) ∧
        (∀ᶠ t in 𝓝 r, φ (alpha t) = f (arc g t)) ∧
        (∀ᶠ t in 𝓝 r, φ (beta t) = f (arc h t)) ∧ ψ =ᶠ[𝓝 (alpha r)] φ := by
      rcases hr with rfl|rfl
      · refine ⟨P,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2,?_⟩
        filter_upwards [(continuous_fst.tendsto (alpha 0)).eventually
          (Iio_mem_nhds (show (alpha 0).1 < 1/2 by norm_num [alpha]))] with p hp
        exact ite_eq_left (show p.1 < 1/2 from hp)
      · refine ⟨Q,hQ.1,hQ.2.1,hQ.2.2.1,hQ.2.2.2,?_⟩
        filter_upwards [(continuous_fst.tendsto (alpha 1)).eventually
          (lt_mem_nhds (show (1:ℝ)/2 < (alpha 1).1 by norm_num [alpha]))] with p hp
        exact ite_eq_right (not_lt.mpr (le_of_lt hp))
    refine ⟨corner_congr hr co eq,corner_strips hl ht hf ig ih hr (tr r hr) ?_ ?_ ?_⟩
    · filter_upwards [hd,eq.eventuallyEq_nhds] with p hp he using hp.congr_of_eventuallyEq he
    · have hc : Continuous alpha := by unfold alpha; fun_prop
      filter_upwards [ea,(hc.tendsto r).eventually eq] with s e e' using e'.trans e
    · have hc : Continuous beta := by unfold beta height; fun_prop
      rw [end_eq r hr] at eq
      filter_upwards [eb,(hc.tendsto r).eventually eq] with s e e' using e'.trans e
  obtain ⟨A,sa,ea⟩ := extend_strip hm hl ht hf.1 ig (b := fun _ => 0)
    contDiff_const (fun r hr => (ends r hr).2.1)
  obtain ⟨B,sb,eb⟩ := extend_strip hm hl ht hf.1 ih (b := height)
    (by unfold height; fun_prop) (fun r hr => (ends r hr).2.2)
  apply collar_of_strips hf htr sg sh apart gi hi meet sa sb
  intro r hr
  have e : B =ᶠ[𝓝 (beta r)] ψ := eb r hr
  rw [← end_eq r hr] at e
  exact ⟨corner_congr hr (ends r hr).1 (ea r hr),(ea r hr).trans e.symm⟩

end JointTopology.DDiskCollar
