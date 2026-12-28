import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHeightImmersion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DExhaustion

namespace JointTopology.HeightImmersion
open SmoothManifolds JetAtlas JetFamily DJetAtlas DJetFamily DJetTest MorseData
  Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {n m : ℕ}
abbrev Pair (n : ℕ) := Euclidean n × Euclidean n

theorem avoid {P : Pair n → ℝ × ℝ} {D : Pair n → Euclidean m} {K : Set (Pair n)}
    (hm : 2*n < 2+m)
    (h : ∀ z ∈ K, Local P z ∧ Local D z ∧ Function.Surjective (fderiv ℝ P z)) :
    ∃ᶠ t in 𝓝 (0 : Euclidean m), ∀ z ∈ K, P z = 0 → t + D z ≠ 0 := by
  let H : Euclidean m × Pair n → (ℝ × ℝ) × Euclidean m :=
    fun y => (P y.2,y.1 + D y.2)
  let A := {y : Euclidean m × Pair n | y.2 ∈ K ∧ H y = 0}
  let bad := (coord (Euclidean m) ∘ Prod.fst) '' A
  have hb : volume bad = 0 := by
    apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
    rintro ⟨p,x⟩ ⟨hx,h0⟩
    obtain ⟨hp,hd,hs⟩ := h x hx
    have hl : Local H (p,x) := by
      obtain ⟨U,hu,hx,hP⟩ := hp
      obtain ⟨V,hv,hy,hD⟩ := hd
      refine ⟨Prod.snd ⁻¹' (U ∩ V),(hu.inter hv).preimage continuous_snd,⟨hx,hy⟩,?_⟩
      exact (hP.comp contDiff_snd.contDiffOn (fun _ h => h.1)).prodMk
        (contDiffOn_fst.add (hD.comp contDiff_snd.contDiffOn (fun _ h => h.2)))
    have ho : Function.Surjective (fderiv ℝ H (p,x)) := by
      have da := (hp.atPoint.differentiableAt (by simp)).hasFDerivAt
      have db := (hd.atPoint.differentiableAt (by simp)).hasFDerivAt
      have hh := (da.comp (f := Prod.snd) (p,x) (hasFDerivAt_snd)).prodMk
        (hasFDerivAt_fst.add (db.comp (f := Prod.snd) (p,x) hasFDerivAt_snd))
      rw [show fderiv ℝ H (p,x) = _ from hh.fderiv]
      rintro ⟨a,b⟩
      obtain ⟨v,hv⟩ := hs a
      exact ⟨(b - fderiv ℝ D x v,v),Prod.ext hv (sub_add_cancel _ _)⟩
    obtain ⟨B,hB,he⟩ := slice_null hl h0 ho
    obtain ⟨W,hw,hw',ha⟩ := mem_nhds_iff.mp he
    refine ⟨W,hw',ha,measure_mono_null ?_ hB⟩
    rintro _ ⟨y,⟨⟨_,hy⟩,hyW⟩,rfl⟩
    by_contra hn
    have sur := (hw hyW hy hn).2
    have le := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun b => H (y.1,b)) y.2).toLinearMap) sur
    simp [Pair,Euclidean,ModelData.Euclidean,Module.finrank_prod] at le
    omega
  by_contra! he
  have hm' : bad ∈ 𝓝 (coord (Euclidean m) 0) := by
    change bad ∈ 𝓝 ((coord (Euclidean m)).toHomeomorph 0)
    rw [← (coord (Euclidean m)).toHomeomorph.map_nhds_eq 0]
    apply mem_map.mpr
    filter_upwards [he] with p hp
    obtain ⟨z,hz,hp,hd⟩ := hp
    exact ⟨(p,z),⟨hz,Prod.ext hp hd⟩,rfl⟩
  exact (volume.measure_pos_of_mem_nhds hm').ne' hb

def constraints (H : Euclidean n → ℝ) (i : Fin n) (z : Pair n) :=
  (fderiv ℝ H z.1 z.2,z.2 i - 1)

theorem local_eval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Euclidean n → V} {x : Euclidean n} (hg : Local G x) (v : Euclidean n) :
    Local (fun z : Pair n => fderiv ℝ G z.1 z.2) (x,v) := by
  obtain ⟨U,ho,hx,hg⟩ := hg
  refine ⟨Prod.fst ⁻¹' U,ho.preimage continuous_fst,hx,?_⟩
  exact ((hg.fderiv_of_isOpen ho (m := ∞) (by simp)).comp contDiff_fst.contDiffOn
    (mapsTo_preimage _ _)).clm_apply contDiffOn_snd

theorem constraint_onto {H : Euclidean n → ℝ} {x v : Euclidean n} {i : Fin n}
    (hl : Local H x) (hr : fderiv ℝ H x ≠ 0 ∨ Function.Surjective (chartHessian H x))
    (hz : constraints H i (x,v) = 0) :
    Function.Surjective (fderiv ℝ (constraints H i) (x,v)) := by
  have hv : v i = 1 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have he : fderiv ℝ H x v = 0 := congrArg Prod.fst hz
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have dh : HasFDerivAt (fderiv ℝ H) (chartHessian H x) x :=
    ((hl.atPoint.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ha := ((dh.comp (f := Prod.fst) (x,v) hasFDerivAt_fst).clm_apply hasFDerivAt_snd).prodMk
    ((L.hasFDerivAt.comp (f := Prod.snd) (x,v) hasFDerivAt_snd).sub_const (1:ℝ))
  rw [show fderiv ℝ (constraints H i) (x,v) = _ from ha.fderiv]
  rintro ⟨a,b⟩
  suffices ∃ u w, fderiv ℝ H x w + chartHessian H x u v = a ∧ L w = b by
    obtain ⟨u,w,h,k⟩ := this
    exact ⟨(u,w),Prod.ext h k⟩
  have lv : L v = 1 := hv
  rcases hr with hr|hr
  · obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ H x w ≠ 0 := by
      by_contra! h
      exact hr (ContinuousLinearMap.ext h)
    let t := a / fderiv ℝ H x w
    refine ⟨0,t • w + (b - t * L w) • v,?_,?_⟩
    · simp [he,t,div_mul_cancel₀ _ hw]
    · simp [lv]
  · obtain ⟨u,hu⟩ := hr (a • L)
    exact ⟨u,b • v,by simp [hu,he,lv],by simp [lv]⟩

variable {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n a M}
  {T : Manifold m .euclidean (Euclidean m)} {c : Chart S} {d : Chart T}
  {K : Set M}

theorem cutoff (hk : IsCompact K) (hc : K ⊆ c.val.source) (i : Fin n) :
    ∃ φ, IsSmoothReal S φ ∧ ∀ x ∈ K, φ =ᶠ[𝓝 x] fun y => (c.val y).val i := by
  obtain ⟨χ,hs,_,hu,V,ho,hv,he⟩ := Differential.fixedCutoff S K c.val.source hk c.val.open_source hc
  refine ⟨fun y => (χ y).val * (c.val y).val i,?_,?_⟩
  · intro x
    by_cases hx : x ∈ c.val.source
    · apply ScalarContDiffAt.mul (hs x)
      apply (scalarContDiffAt_iff _ _ _ _).mpr
      refine ⟨(continuous_apply i).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)),?_⟩
      intro e he hex
      obtain ⟨G,U,hU,hx',hg,eq⟩ := transition ⟨e,he⟩ c hex hx
      exact ⟨U,hU,hx',fun y => G y i,(contDiffOn_pi.mp hg) i,
        eq.mono fun y h => congrFun h i⟩
    · apply (ScalarContDiffAt.const _ _ 0 x).congr
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem (mt (@hu x) hx)] with y hy
      have h : (χ y).val = 0 := by_contra fun hn => hy (subset_closure hn)
      simp [h]
  · intro x hx
    filter_upwards [ho.eventually_mem (hv hx)] with y hy
    simp [he y hy]

local instance : TopologicalSpace (SmoothMaps S T) := smoothTopology S T

theorem perturb (hd : d.val.source = univ) (ed : ∀ y, (d.val y).val = y)
    (g : SmoothMaps S T) {φ : M → ℝ} (hs : IsSmoothReal S φ) :
    ∃ F : Euclidean m → SmoothMaps S T, Tendsto F (𝓝 0) (𝓝 g) ∧
      ∀ t x, (F t).val x = g.val x + φ x • t := by
  let A := fun (t : Euclidean m) (x : M) => g.val x + φ x • t
  have hA (t x) : SmoothAt S T A t x := by
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
    have hy : ∀ z, z ∈ d.val.source := by simp [hd]
    obtain ⟨U,hu,hu',G,hG,eG⟩ := (g.property x).2 e he d.val d.property hx (hy _)
    obtain ⟨hφ,h⟩ := (scalarContDiffAt_iff _ _ _ _).mp (hs x)
    obtain ⟨V,hv,hv',H,hH,eH⟩ := h e he hx
    apply smooth_one ⟨e,he⟩ d hx (hy _) (G := fun z : Euclidean m × Euclidean n =>
      G z.2 + H z.2 • z.1)
    · exact ((g.property x).1.comp continuousAt_snd).add
        ((hφ.comp (f := Prod.snd) (x := (t,x)) continuousAt_snd).smul continuousAt_fst)
    · refine ⟨Prod.snd ⁻¹' (U ∩ V),(hu.inter hv).preimage continuous_snd,⟨hu',hv'⟩,?_⟩
      exact (hG.comp contDiff_snd.contDiffOn (fun _ h => h.1)).add
        ((hH.comp contDiff_snd.contDiffOn (fun _ h => h.2)).smul contDiffOn_fst)
    · filter_upwards [eG.comp_tendsto (continuousAt_snd (p := (t,x))),
        eH.comp_tendsto (continuousAt_snd (p := (t,x)))] with z hg hh
      change G (e z.2).val = (d.val (g.val z.2)).val at hg
      change H (e z.2).val = φ z.2 at hh
      change G (e z.2).val + H (e z.2).val • z.1 = _
      rw [hg,hh,ed,ed]
  let F : Euclidean m → SmoothMaps S T := fun t => ⟨A t,slice_smooth (hA t)⟩
  have h0 : F 0 = g := Subtype.ext (funext fun x => by simp [F,A])
  refine ⟨F,?_,fun _ _ => rfl⟩
  exact h0 ▸ family_limit (F := F) (hA 0)

abbrev pos (c : Chart S) (x : M) := (c.val x).val

def diff (c : Chart S) (d : Chart T) (g : SmoothMaps S T) (x : M) :=
  fderiv ℝ (rep c d (g,x)) (pos c x)

theorem express (hS : IsBoundaryless S) (c : Chart S) (hd : d.val.source = univ)
    (ed : ∀ y, (d.val y).val = y) (g : SmoothMaps S T) :
    ∃ G : Euclidean n → Euclidean m, ∀ x ∈ c.val.source,
      Local G (pos c x) ∧ diff c d g x = fderiv ℝ G (pos c x) ∧ G (pos c x) = g.val x := by
  classical
  let G := fun z => if h : ∃ x ∈ c.val.source, pos c x = z then g.val h.choose else 0
  have eq (x) (hx : x ∈ c.val.source) : G (pos c x) = g.val x := by
    have ex : ∃ y ∈ c.val.source, pos c y = pos c x := ⟨x,hx,rfl⟩
    simp only [G,dite_eq_left ex]
    exact congrArg g.val (chart_inj (c := c) ex.choose_spec.1 hx ex.choose_spec.2)
  refine ⟨G,fun x hx => ?_⟩
  obtain ⟨⟨U,ho,hu,hg⟩,he⟩ := unpack (rep_ok (show Valid c d (g,x) from ⟨hx,by simp [hd]⟩))
  have e : rep c d (g,x) =ᶠ[𝓝 (pos c x)] G := by
    rw [← coord_nhds hS c hx]
    apply eventually_map.mpr
    filter_upwards [he,c.val.open_source.eventually_mem hx] with y hy h
    exact hy.trans ((ed _).trans (eq y h).symm)
  obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp e
  exact ⟨⟨U ∩ V,ho.inter hvo,⟨hu,hxv⟩,(hg.mono inter_subset_left).congr
    (fun _ h => (hv h.2).symm)⟩,e.fderiv_eq,eq x hx⟩

theorem shift_diff (hS : IsBoundaryless S) (hd : d.val.source = univ)
    (ed : ∀ y, (d.val y).val = y) {g f : SmoothMaps S T} {x : M} (hx : x ∈ c.val.source)
    (i : Fin n) (t : Euclidean m)
    (he : ∀ᶠ y in 𝓝 x, f.val y = g.val y + pos c y i • t) (v : Euclidean n) :
    diff c d f x v = diff c d g x v + v i • t := by
  obtain ⟨G,hg⟩ := express hS c hd ed g
  obtain ⟨F,hf⟩ := express hS c hd ed f
  let L : Euclidean n →L[ℝ] Euclidean m :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight t
  have e : F =ᶠ[𝓝 (pos c x)] fun z => G z + L z := by
    rw [← coord_nhds hS c hx]
    apply eventually_map.mpr
    filter_upwards [he,c.val.open_source.eventually_mem hx] with y hy h
    change F (pos c y) = G (pos c y) + _
    rw [(hf y h).2.2,(hg y h).2.2,hy]; rfl
  have ha := ((hg x hx).1.atPoint.differentiableAt (by simp)).hasFDerivAt.add L.hasFDerivAt
  rw [(hf x hx).2.1,(hg x hx).2.1,e.fderiv_eq]
  exact congrArg (fun A : Euclidean n →L[ℝ] Euclidean m => A v) ha.fderiv


def GoodHeight (H : Euclidean n → ℝ) (x : Euclidean n) :=
  Local H x ∧ (fderiv ℝ H x ≠ 0 ∨ Function.Surjective (chartHessian H x))

theorem local_constraints {H : Euclidean n → ℝ} {x : Euclidean n} (hl : Local H x)
    (i : Fin n) (v : Euclidean n) : Local (constraints H i) (x,v) := by
  apply Local.pair (local_eval hl v)
  exact ⟨univ,isOpen_univ,mem_univ _,by fun_prop⟩

def testSet (c : Chart S) (d : Chart T) (H : Euclidean n → ℝ)
    (K : Set M) (i : Fin n) (j : ℕ) : Set (SmoothMaps S T) :=
  {g | ∀ z ∈ K ×ˢ Metric.closedBall (0 : Euclidean n) (j : ℝ),
    constraints H i (pos c z.1,z.2) = 0 → diff c d g z.1 z.2 ≠ 0}

theorem open_test (hd : d.val.source = univ) (hk : IsCompact K) (hc : K ⊆ c.val.source)
    {H : Euclidean n → ℝ} (hh : ∀ x ∈ K, GoodHeight H (pos c x)) (i : Fin n) (j : ℕ) :
    IsOpen (testSet c d H K i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ∀ᶠ f in 𝓝 g, ∀ z ∈ K ×ˢ Metric.closedBall (0 : Euclidean n) (j : ℝ),
    constraints H i (pos c z.1,z.2) = 0 → diff c d f z.1 z.2 ≠ 0
  apply tube (hk.prod (isCompact_closedBall _ _))
  rintro ⟨x,v⟩ hz
  let Z := SmoothMaps S T × M × Euclidean n
  have hx := hc hz.1
  by_cases h : constraints H i (pos c x,v) = 0
  · have ha := first_cont (show Valid c d (g,x) from ⟨hx,by simp [hd]⟩)
    have hb : ContinuousAt (fun z : Z => diff c d z.1 z.2.1 z.2.2) (g,x,v) :=
      (ha.comp (f := fun z : Z => (z.1,z.2.1)) (x := (g,x,v))
        (continuous_fst.prodMk continuous_snd.fst).continuousAt).clm_apply
        continuous_snd.snd.continuousAt
    exact (hb.eventually (isOpen_ne.eventually_mem (hg (x,v) hz h))).mono fun _ h _ => h
  · have ha := (local_constraints (hh x hz.1).1 i v).atPoint.continuousAt
    have hb : ContinuousAt (fun z : Z => constraints H i (pos c z.2.1,z.2.2)) (g,x,v) :=
      ha.comp (g := constraints H i) (x := (g,x,v)) (f := fun z : Z => (pos c z.2.1,z.2.2))
        (((continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)).comp (f := fun z : Z => z.2.1) (x := (g,x,v))
          continuous_snd.fst.continuousAt).prodMk continuous_snd.snd.continuousAt)
    exact (hb.eventually (isOpen_ne.eventually_mem h)).mono fun _ hn he => (hn he).elim

theorem dense_test (hS : IsBoundaryless S) (hm : 2*n < 2+m)
    (hd : d.val.source = univ) (ed : ∀ y, (d.val y).val = y)
    (hk : IsCompact K) (hc : K ⊆ c.val.source)
    {H : Euclidean n → ℝ} (hh : ∀ x ∈ K, GoodHeight H (pos c x)) (i : Fin n) (j : ℕ) :
    Dense (testSet c d H K i j) := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨g,hg⟩
  obtain ⟨φ,hφ,eφ⟩ := cutoff hk hc i
  obtain ⟨F,hF,eF⟩ := perturb hd ed g hφ
  obtain ⟨G,hG⟩ := express hS c hd ed g
  let B := {z : Pair n | z.1 ∈ pos c '' K ∧ constraints H i z = 0}
  have ha := avoid (K := B) (P := constraints H i)
    (D := fun z => fderiv ℝ G z.1 z.2) hm (by
      rintro ⟨y,v⟩ ⟨⟨x,hx,rfl⟩,he⟩
      exact ⟨local_constraints (hh x hx).1 i v,local_eval (hG x (hc hx)).1 v,
        constraint_onto (hh x hx).1 (hh x hx).2 he⟩)
  obtain ⟨t,ht,hu⟩ := (ha.and_eventually (hF.eventually (hU.eventually_mem hg))).exists
  refine ⟨F t,hu,?_⟩
  rintro ⟨x,v⟩ hx he
  have hv : v i = 1 := sub_eq_zero.mp (congrArg Prod.snd he)
  have eq : ∀ᶠ y in 𝓝 x, (F t).val y = g.val y + pos c y i • t := by
    filter_upwards [eφ x hx.1] with y hy
    rw [eF,hy]
  change diff c d (F t) x v ≠ 0
  rw [shift_diff hS hd ed (hc hx.1) i t eq,hv,one_smul,add_comm,(hG x (hc hx.1)).2.1]
  exact ht (pos c x,v) ⟨⟨x,hx.1,rfl⟩,he⟩ he

theorem good_near {H : Euclidean n → ℝ} {x : Euclidean n} (h : GoodHeight H x) :
    ∀ᶠ y in 𝓝 x, GoodHeight H y := by
  refine h.1.eventually.and ?_
  rcases h.2 with hr|hr
  · exact ((h.1.atPoint.continuousAt_fderiv (by simp)).eventually_ne hr).mono
      fun _ hy => Or.inl hy
  · have ha : ContinuousAt (chartHessian H) x :=
      (h.1.atPoint.fderiv_right (m := 1) (by simp)).continuousAt_fderiv (by simp)
    exact (ha.eventually (onto_near hr)).mono fun _ hy => Or.inr hy

theorem choose_height {h : M → ℝ} (hm : IsMorse S h) (x : M) :
    ∃ (c : Chart S) (H : Euclidean n → ℝ), IsChartExtension S h x c.val H ∧
      GoodHeight H (pos c x) := by
  by_cases hc : IsCritical S h x
  · obtain ⟨c,H,A,⟨⟨he,_⟩,rfl⟩,ha⟩ := hm.2 x hc
    obtain ⟨U,ho,hx,hs,_⟩ := he.2.2
    refine ⟨⟨c,he.1⟩,H,he,⟨U,ho,hx,hs⟩,Or.inr ?_⟩
    let B := chartHessian H (c x).val
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Exhaustion.dualCoord n).toLinearEquiv.finrank_eq.symm (f := B.toLinearMap)).mp
    intro u v huv
    apply sub_eq_zero.mp
    apply ha
    intro t
    change B u = B v at huv
    change B (u-v) t = 0
    rw [map_sub,huv,sub_self]; rfl
  · obtain ⟨c,hc',hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨U,ho,hu,H,hs,he⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (hm.1 x)).2 c hc' hx
    have ext : IsChartExtension S h x c H := ⟨hc',hx,U,ho,hu,hs,he⟩
    exact ⟨⟨c,hc'⟩,H,ext,⟨U,ho,hu,hs⟩,Or.inl fun hz => hc ⟨c,H,ext,hz⟩⟩

theorem compact_height {h : M → ℝ} (hm : IsMorse S h) (x : M) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ (c : Chart S) (H : Euclidean n → ℝ),
      K ⊆ c.val.source ∧ ∀ y ∈ K, IsChartExtension S h y c.val H ∧ GoodHeight H (pos c y) := by
  let := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨c,H,⟨_,hx,U,ho,hu,hs,he⟩,hr⟩ := choose_height hm x
  have ha : ContinuousAt (pos c) x := continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)
  obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp
    ((c.val.open_source.eventually_mem hx).and
      (he.eventually_nhds.and (ha.eventually (good_near hr))))
  obtain ⟨K,hk,hxk,hsub⟩ := exists_compact_subset hvo hxv
  refine ⟨K,mem_interior_iff_mem_nhds.mp hxk,hk,c,H,fun _ h => (hv (hsub h)).1,?_⟩
  intro y hy
  obtain ⟨hc,he',hg⟩ := hv (hsub hy)
  obtain ⟨W,hw,hy',hs'⟩ := hg.1
  exact ⟨⟨c.property,hc,W,hw,hy',hs',he'⟩,hg⟩


theorem extract_tests {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (hp : ∀ᶠ x in residual X, P x) : ∃ A : Set X, IsResidual A ∧ ∀ x ∈ A, P x := by
  obtain ⟨B,ho,hd,hc,hs⟩ := mem_residual_iff.mp hp
  obtain ⟨U,hu⟩ := (hc.insert univ).exists_eq_range (insert_nonempty _ _)
  refine ⟨⋂ j, U j,⟨U,?_,rfl⟩,?_⟩
  · intro j
    have hj : U j ∈ insert univ B := hu.symm ▸ mem_range_self j
    rcases hj with hj|hj
    · rw [hj]; exact ⟨isOpen_univ,dense_univ⟩
    exact ⟨ho _ hj,hd _ hj⟩
  · intro x hx
    apply hs
    apply mem_sInter.mpr
    intro b hb
    have hb' : b ∈ range U := hu ▸ mem_insert_of_mem univ hb
    obtain ⟨j,rfl⟩ := hb'
    exact mem_iInter.mp hx j

theorem generic : genericType.{u} := by
  intro n a M inst S hS hn h hm _ _ _ _ T ht
  obtain ⟨d,hd,ed⟩ := ht
  let := S.topologicalManifold.secondCountable
  choose K hk hK c H hc hh using compact_height hm
  obtain ⟨I,hI,hi⟩ := countable_cover_nhds hk
  let := hI.to_subtype
  have tests : ∀ᶠ g : SmoothMaps S T in residual _, ∀ x : I, ∀ i : Fin n, ∀ j : ℕ,
      g ∈ testSet (c x) d (H x) (K x) i j := by
    apply eventually_countable_forall.mpr
    intro x
    apply eventually_countable_forall.mpr
    intro i
    apply eventually_countable_forall.mpr
    intro j
    have hr := fun y hy => (hh x y hy).2
    exact residual_of_dense_open (open_test hd (hK x) (hc x) hr i j)
      (dense_test hS (by omega) hd ed (hK x) (hc x) hr i j)
  apply extract_tests
  filter_upwards [tests] with g hg
  intro y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ x ∈ I, K x by rw [hi]; trivial)
  have hv : Valid (c x) d (g,y) := ⟨hc x hy,by simp [hd]⟩
  refine ⟨c x,d,H x,rep (c x) d (g,y),(hh x y hy).1,hv.2,rep_ok hv,?_⟩
  intro w hw hdw
  by_contra hnw
  obtain ⟨i,hw'⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hz
    exact hnw (funext hz)
  let v := (w i)⁻¹ • w
  obtain ⟨j,hj⟩ := exists_nat_gt (dist v 0)
  apply hg ⟨x,hx⟩ i j (y,v) ⟨hy,Metric.mem_closedBall.mpr hj.le⟩
  · change (fderiv ℝ (H x) ((c x).val y).val v,v i - 1) = (0,0)
    simp [v,hw,hw']
  · change fderiv ℝ (rep (c x) d (g,y)) ((c x).val y).val v = 0
    unfold v
    rw [map_smul,hdw,smul_zero]

end
end JointTopology.HeightImmersion
