import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitAtlas
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitPlaques
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Convex.PathConnected

set_option autoImplicit false

namespace Geo0702.Holonomy.OrbitAtlas

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.MapData
open Specs.Geo0702.Holonomy.OrbitAtlas Specs.Geo0702.Holonomy.OrbitPlaques
open OrbitData OrbitPlaques Set Filter Topology
open scoped Topology

universe u v
variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}

open private TangentParametersAt TangentParametersAt.timed TangentParametersAt.fixed
  plaque_param_tangent plaque_rank plaque_chart_injective_derivative projected_graph
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitPlaques

private theorem orbit_refl (X : ι → LocalField S) (p : P) : p ∈ orbit X p :=
  ⟨[], trivial, rfl⟩

private theorem word_mem_orbit (X : ι → LocalField S) {p q : P} {w : Word ι}
    (hq : q ∈ orbit X p) (hw : admissible X w q) : endpoint X w q ∈ orbit X p := by
  obtain ⟨v, hv, rfl⟩ := hq
  exact ⟨v ++ w, (admissible_append X _ _ _).mpr ⟨hv, hw⟩, endpoint_append X _ _ _⟩

private theorem plaque_mem_orbit (X : ι → LocalField S) {p q : P} {k : ℕ}
    (hq : q ∈ orbit X p) (A : Plaque X q k) {s : Euclidean k} (hs : s ∈ A.domain) :
    A.param X s ∈ orbit X p :=
  word_mem_orbit X hq (A.isAdmissible _ hs)

section Projection

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A parameter family with rank bounded by the rank of its transverse
slice factors smoothly through that slice near the base point. -/
private theorem factor_through_slice
    {U : Set (E × F)} (hU : IsOpen U)
    (H : E × F → G) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U)
    (a : E) (b : F) (hab : (a,b) ∈ U)
    (hr : ∀ z ∈ U, Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) ≤
      Module.finrank ℝ E)
    (hinj : Function.Injective (fderiv ℝ (fun x => H (x,b)) a)) :
    ∃ (g : F → E) (V : Set F), IsOpen V ∧ b ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧ g b = a ∧
      ∀ᶠ y in 𝓝 b, H (g y,b) = H (a,y) := by
  let f := fun x : E => H (x,b)
  let A := fderiv ℝ f a
  let C := A.toLinearMap.leftInverse.toContinuousLinearMap
  have hCA (x : E) : C (A x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) x
  have hHAt := hH.contDiffAt (hU.mem_nhds hab)
  have hD := (hHAt.differentiableAt (by simp)).hasFDerivAt
  have hA : A = (fderiv ℝ H (a,b)).comp (ContinuousLinearMap.inl ℝ E F) :=
    (hD.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))).fderiv
  have hLeft (x : E) : C (fderiv ℝ H (a,b) (x,0)) = x := by
    have h := hCA x
    rw [hA] at h
    exact h
  obtain ⟨K, hKf, hKy⟩ := projected_graph hU H hH a b hab hr C hLeft
  let cf := C ∘ f
  let cy := fun y : F => C (H (a,y))
  let V := (fun x : E => (x,b)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
  have ha : a ∈ V := hab
  have hcf : ContDiffOn ℝ (⊤ : ℕ∞) cf V := C.contDiff.comp_contDiffOn
    (hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => hx))
  have hfD : HasFDerivAt f A a := by
    rw [hA]
    exact hD.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))
  have hcfD : HasFDerivAt cf (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap a := by
    have heq : C.comp A = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hCA
    have hc := C.hasFDerivAt.comp a hfD
    rwa [heq] at hc
  obtain ⟨e, he, hes, _, _, hInv⟩ :=
    D04.ConstantRank.exists_inverse_chart (⊤ : ℕ∞) (by simp) V hV cf hcf a ha _ hcfD
  let g := e.symm ∘ cy
  have hEq : cy b = e a := (he a).symm
  have hg : g b = a := by
    change e.symm (cy b) = a
    rw [hEq, e.left_inv hes]
  have hcy : ContDiffAt ℝ (⊤ : ℕ∞) cy b :=
    C.contDiff.contDiffAt.comp b (hHAt.comp b (contDiffAt_const.prodMk contDiffAt_id))
  have ht : cy b ∈ e.target := hEq.symm ▸ e.map_source hes
  have hgSm : ContDiffAt ℝ (⊤ : ℕ∞) g b :=
    (hInv.contDiffAt (e.open_target.mem_nhds ht)).comp b hcy
  let W := (fun y : F => (a,y)) ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_const.prodMk continuous_id)
  have hcyOn : ContDiffOn ℝ (⊤ : ℕ∞) cy W := C.contDiff.comp_contDiffOn
    (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => hy))
  let V' := W ∩ cy ⁻¹' e.target
  have hV' : IsOpen V' := hcyOn.continuousOn.isOpen_inter_preimage hW e.open_target
  refine ⟨g, V', hV', ⟨hab, ht⟩, hInv.comp (hcyOn.mono inter_subset_left)
    (fun _ hy => hy.2), hg, ?_⟩
  have hgK : ∀ᶠ y in 𝓝 b, f (g y) = K (C (f (g y))) :=
    hgSm.continuousAt.eventually (hg.symm ▸ hKf)
  filter_upwards [hgK, hKy, hcy.continuousAt.eventually (e.open_target.eventually_mem ht)]
    with y hfK hyK hyt
  have hm : C (f (g y)) = C (H (a,y)) := by
    change cf (e.symm (cy y)) = cy y
    rw [← he, e.right_inv hyt]
  exact hfK.trans ((congrArg K hm).trans hyK.symm)

end Projection

/-- Fix real word times and a plaque parameter. This is the admissible
domain in the space of times and plaque coordinates. -/
private theorem plaque_word_domain (X : ι → LocalField S) (indices : List ι)
    {p : P} {k : ℕ} (A : Plaque X p k) :
    IsOpen {z : (Fin indices.length → ℝ) × Euclidean k |
      z.2 ∈ A.domain ∧ admissible X (timedWord indices z.1) (A.param X z.2)} := by
  let V : Set ((Fin indices.length → ℝ) × Euclidean k) := Prod.snd ⁻¹' A.domain
  have hV : IsOpen V := A.isOpen_domain.preimage continuous_snd
  let g := fun z : (Fin indices.length → ℝ) × Euclidean k => (z.1, A.param X z.2)
  have hg : ContinuousOn g V := by
    intro z hz
    exact (continuous_fst.continuousAt.prodMk
      (plaque_param_tangent X A (f := Prod.snd) contDiff_snd.contDiffAt hz).1).continuousWithinAt
  exact hg.isOpen_inter_preimage hV (timedEndpoint_continuous X indices).1

theorem word_local_coordinates : LocalWordCoordinates.{u,v} := by
  intro n P _ S ι _ X indices p q k l A B t a b ha hb ht heq
  let E := Euclidean l
  let F := (Fin indices.length → ℝ) × Euclidean k
  let w := timedWord A.indexWord (A.times a) ++ timedWord indices t
  have hw : admissible X w p :=
    (admissible_append X _ _ _).2 ⟨A.isAdmissible a ha, ht⟩
  have hwB : endpoint X w p = B.param X b := by
    rw [endpoint_append]
    exact heq
  obtain ⟨hInv, hBack⟩ := reverse_endpoint X w hw
  rw [hwB] at hInv hBack
  let pre : E → P := fun s => endpoint X (inverseWord w) (B.param X s)
  let mid : E × F → P := fun z =>
    endpoint X (timedWord A.indexWord (A.times z.2.2)) (pre z.1)
  let out : E × F → P := fun z =>
    endpoint X (timedWord indices z.2.1) (mid z)
  have hout (z : F) :
      out (b,z) = endpoint X (timedWord indices z.1) (A.param X z.2) := by
    change endpoint X _ (endpoint X _ (pre b)) = _
    rw [show pre b = p from hBack]
    rfl
  have hslice (s : E) (hs : admissible X (inverseWord w) (B.param X s)) :
      out (s,(t,a)) = B.param X s := by
    have h := (reverse_endpoint X (inverseWord w) hs).2
    rw [inverseWord_inverseWord] at h
    change endpoint X (timedWord indices t)
      (endpoint X (timedWord A.indexWord (A.times a)) (pre s)) = _
    rw [← endpoint_append]
    exact h
  have hmid₀ : mid (b,(t,a)) = A.param X a := by
    change endpoint X _ (pre b) = _
    rw [show pre b = p from hBack]
    rfl
  have hDom₀ : admissible X (timedWord A.indexWord (A.times a)) (pre b) := by
    rw [show pre b = p from hBack]
    exact A.isAdmissible _ ha
  have hOut₀ : admissible X (timedWord indices t) (mid (b,(t,a))) := hmid₀.symm ▸ ht
  have hPre (z : E × F) (hz : z.1 ∈ B.domain)
      (hi : admissible X (inverseWord w) (B.param X z.1)) :
      TangentParametersAt X (fun z : E × F => pre z.1) z :=
    TangentParametersAt.fixed X _ (plaque_param_tangent X B (f := Prod.fst) contDiff_fst.contDiffAt hz) hi
  have hAT (z : E × F) (hz : z.2.2 ∈ A.domain) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E × F => A.times z.2.2) z :=
    (A.smooth_times.contDiffAt (A.isOpen_domain.mem_nhds hz)).comp z
      (contDiff_snd.contDiffAt.comp z contDiff_snd.contDiffAt)
  have hMid (z : E × F) (hz : z.1 ∈ B.domain) (ha' : z.2.2 ∈ A.domain)
      (hi : admissible X (inverseWord w) (B.param X z.1))
      (hm : admissible X (timedWord A.indexWord (A.times z.2.2)) (pre z.1)) :
      TangentParametersAt X mid z :=
    TangentParametersAt.timed X A.indexWord (hPre z hz hi) _ (hAT z ha') hm
  have hOut (z : E × F) (hz : z.1 ∈ B.domain) (ha' : z.2.2 ∈ A.domain)
      (hi : admissible X (inverseWord w) (B.param X z.1))
      (hm : admissible X (timedWord A.indexWord (A.times z.2.2)) (pre z.1))
      (ho : admissible X (timedWord indices z.2.1) (mid z)) :
      TangentParametersAt X out z :=
    TangentParametersAt.timed X indices (hMid z hz ha' hi hm) _
      (contDiff_fst.contDiffAt.comp z contDiff_snd.contDiffAt) ho
  let d := B.chart
  let H := fun z => (d (out z)).val
  have hNearInv : ∀ᶠ s in 𝓝 b, admissible X (inverseWord w) (B.param X s) :=
    (plaque_param_tangent X B (f := id) contDiff_id.contDiffAt hb).1.eventually
      ((admissible_isOpen X (inverseWord w)).eventually_mem hInv)
  have hNearMid : ∀ᶠ z : E × F in 𝓝 (b,(t,a)),
      admissible X (timedWord A.indexWord (A.times z.2.2)) (pre z.1) :=
    ((hAT (b,(t,a)) ha).continuousAt.prodMk (hPre _ hb hInv).1).eventually
      ((timedEndpoint_continuous X A.indexWord).1.eventually_mem hDom₀)
  have hNearOut : ∀ᶠ z : E × F in 𝓝 (b,(t,a)),
      admissible X (timedWord indices z.2.1) (mid z) :=
    ((continuous_fst.comp continuous_snd).continuousAt.prodMk
      (hMid (b,(t,a)) hb ha hInv hDom₀).1).eventually
      ((timedEndpoint_continuous X indices).1.eventually_mem hOut₀)
  have hNearChart : ∀ᶠ z in 𝓝 (b,(t,a)), out z ∈ d.source :=
    (hOut _ hb ha hInv hDom₀ hOut₀).1.eventually
      (d.open_source.eventually_mem ((hslice b hInv).symm ▸ B.mapsTo_chart _ hb))
  have hAllowed : ∀ᶠ z : E × F in 𝓝 (b,(t,a)),
      z.1 ∈ B.domain ∧ z.2.2 ∈ A.domain ∧
        admissible X (inverseWord w) (B.param X z.1) ∧
        admissible X (timedWord A.indexWord (A.times z.2.2)) (pre z.1) ∧
        admissible X (timedWord indices z.2.1) (mid z) ∧ out z ∈ d.source := by
    filter_upwards [continuous_fst.continuousAt.eventually (B.isOpen_domain.eventually_mem hb),
      (continuous_snd.comp continuous_snd).continuousAt.eventually (A.isOpen_domain.eventually_mem ha),
      continuous_fst.continuousAt.eventually hNearInv, hNearMid, hNearOut, hNearChart] with z
      hb' ha' hi hm ho hd
    exact ⟨hb', ha', hi, hm, ho, hd⟩
  obtain ⟨U, hSub, hU, h₀⟩ := mem_nhds_iff.mp hAllowed
  have hRankQ : Module.finrank ℝ (distribution X q) = Module.finrank ℝ E :=
    (orbit_rank_constant X (plaque_mem_orbit X (orbit_refl X q) B hb)).trans
      (plaque_rank X B b hb)
  have hReg (z : E × F) (hz : z ∈ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) H z ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) ≤ Module.finrank ℝ E := by
    obtain ⟨hb', ha', hi, hm, ho, hd⟩ := hSub hz
    have h := (hOut z hb' ha' hi hm ho).2 d B.chart_mem hd
    obtain ⟨_, _, C, hC₁, hC₂, _, _⟩ :=
      SmoothManifolds.coordinate_tangent_model S (out z) d B.chart_mem hd
    have hReach : out z ∈ orbit X q :=
      word_mem_orbit X (word_mem_orbit X (word_mem_orbit X
        (plaque_mem_orbit X (orbit_refl X q) B hb') hi) hm) ho
    have hLe := Submodule.finrank_mono (h.2 C ⟨_, hC₁, hC₂⟩)
    refine ⟨h.1, ?_⟩
    rwa [LinearEquiv.finrank_map_eq, ← orbit_rank_constant X hReach, hRankQ] at hLe
  have hD : Function.Injective (fderiv ℝ (fun s => H (s,(t,a))) b) := by
    have hEq : (fun s => H (s,(t,a))) =ᶠ[𝓝 b] (fun s => (d (B.param X s)).val) :=
      hNearInv.mono fun s hs => congrArg (fun r : P => (d r).val) (hslice s hs)
    rw [hEq.fderiv_eq]
    exact plaque_chart_injective_derivative X B hb d B.chart_mem (B.mapsTo_chart _ hb)
  obtain ⟨g, W, hW, hzW, hgW, hgb, hEg⟩ := factor_through_slice hU H
    (fun z hz => (hReg z hz).1.contDiffWithinAt) b (t,a) h₀ (fun z hz => (hReg z hz).2) hD
  have hg := hgW.contDiffAt (hW.mem_nhds hzW)
  have hAgree : ∀ᶠ z : F in 𝓝 (t,a),
      z.2 ∈ A.domain ∧ admissible X (timedWord indices z.1) (A.param X z.2) ∧
      g z ∈ B.domain ∧ endpoint X (timedWord indices z.1) (A.param X z.2) = B.param X (g z) := by
    have hV := (plaque_word_domain X indices A).eventually_mem (show (t,a) ∈ _ from ⟨ha,ht⟩)
    have hB := hg.continuousAt.eventually (hgb.symm ▸ B.isOpen_domain.eventually_mem hb)
    have hI := hg.continuousAt.eventually (hgb.symm ▸ hNearInv)
    have hChart := (continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun z : F => (b,z)) (t,a)).eventually hNearChart
    filter_upwards [hV, hB, hI, hChart, hEg] with z hz hbz hiz hdz hez
    refine ⟨hz.1, hz.2, hbz, ?_⟩
    have hdEq : (d (B.param X (g z))).val = (d (out (b,z))).val := by
      simpa only [H, hslice (g z) hiz] using hez
    exact (hout z).symm.trans
      (d.injOn hdz (B.mapsTo_chart _ hbz) (Subtype.ext hdEq.symm))
  obtain ⟨V, hVSub, hV, hzV⟩ := mem_nhds_iff.mp
    (hAgree.and (hW.eventually_mem hzW))
  refine ⟨V, g, hV, hzV, ?_, hgb, fun z hz => (hVSub hz).1⟩
  exact hgW.mono (fun z hz => (hVSub hz).2)


section Charts

variable [Countable ι] (X : ι → LocalField S) (base : P)

local notation "Q" => orbit X base
local notation "r" => Module.finrank ℝ (distribution X base)
local notation "H" => ModelSpace r SmoothManifolds.ModelKind.euclidean

private def modelPoint (k : ℕ) (t : Euclidean k) : ModelSpace k .euclidean :=
  ⟨t, Set.mem_univ _⟩

private theorem continuous_modelPoint (k : ℕ) : Continuous (modelPoint k) :=
  continuous_id.subtype_mk _

private theorem exists_centered_plaque (q : Q) : Nonempty (Plaque X q.val r) := by
  obtain ⟨blocks, B, _⟩ := plaque_exists X q.val
  have h := (orbit_rank_constant X q.property).trans
    ((congrArg (fun y => Module.finrank ℝ (distribution X y)) B.center).symm.trans
      (plaque_rank X B 0 B.zero_mem))
  have he : r = blocks.length := h.trans (by simp [Euclidean])
  exact ⟨he.symm ▸ B⟩

private noncomputable def plaquePoint {q : Q} (B : Plaque X q.val r) (t : H) : Q := by
  classical
  exact if ht : t.val ∈ B.domain then
    ⟨B.param X t.val, plaque_mem_orbit X q.property B ht⟩ else q

omit [Countable ι] in
private theorem plaquePoint_val {q : Q} (B : Plaque X q.val r) {t : H}
    (ht : t.val ∈ B.domain) : (plaquePoint X base B t).val = B.param X t.val := by
  simp [plaquePoint, ht]

private noncomputable def plaquePartial {q : Q} (B : Plaque X q.val r) : PartialEquiv Q H := by
  letI : Nonempty H := ⟨modelPoint r 0⟩
  exact
    ((show InjOn (plaquePoint X base B) (Subtype.val ⁻¹' B.domain) by
        intro x hx y hy hxy
        apply Subtype.ext
        exact congrArg (fun z : B.domain => z.val) (B.embedded.injective
          (by simpa only [plaquePoint_val X base B hx, plaquePoint_val X base B hy] using
            congrArg Subtype.val hxy :
            (fun t : B.domain => B.param X t.val) ⟨x.val,hx⟩ =
              (fun t : B.domain => B.param X t.val) ⟨y.val,hy⟩))).toPartialEquiv).symm

omit [Countable ι] in
private theorem plaquePartial_center {q : Q} (B : Plaque X q.val r) :
    q ∈ (plaquePartial X base B).source := by
  refine ⟨modelPoint r 0, B.zero_mem, Subtype.ext ?_⟩
  exact (plaquePoint_val X base B B.zero_mem).trans B.center

private def plaquePartials : Set (PartialEquiv Q H) :=
  {c | ∃ (q : Q) (B : Plaque X q.val r), c = plaquePartial X base B}

private theorem transition_local {p q : Q} (A : Plaque X p.val r) (B : Plaque X q.val r)
    (s : H) (hs : s ∈ ((plaquePartial X base A).symm.trans (plaquePartial X base B)).source) :
    ∃ (V : Set (Euclidean r)) (g : Euclidean r → Euclidean r),
      IsOpen V ∧ s.val ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧
      ∀ z : H, z.val ∈ V →
        z ∈ ((plaquePartial X base A).symm.trans (plaquePartial X base B)).source ∧
        ((plaquePartial X base A).symm.trans (plaquePartial X base B) z).val = g z.val := by
  let e := plaquePartial X base A
  let d := plaquePartial X base B
  have hs' : s ∈ e.target ∧ e.symm s ∈ d.source := hs
  let t := d (e.symm s)
  have ht : t ∈ d.target := d.map_source hs'.2
  have heq : A.param X s.val = B.param X t.val := by
    rw [← plaquePoint_val X base A hs'.1, ← plaquePoint_val X base B ht]
    exact congrArg Subtype.val (d.left_inv hs'.2).symm
  obtain ⟨g, hgA, hgB, hgs, _, hg, _, hEq⟩ :=
    plaque_common_germ X A B (show s.val ∈ A.domain from hs'.1)
      (show t.val ∈ B.domain from ht) heq
  refine ⟨g.source, g, g.open_source, hgs, hg, ?_⟩
  intro z hz
  have hzA : z ∈ e.target := hgA hz
  let gz := modelPoint r (g z.val)
  have hzg : gz ∈ d.target := hgB (g.map_source hz)
  have he : e.symm z = d.symm gz :=
    Subtype.ext ((plaquePoint_val X base A hzA).trans
      ((hEq _ hz).trans (plaquePoint_val X base B hzg).symm))
  have hd : e.symm z ∈ d.source := he.symm ▸ d.map_target hzg
  refine ⟨⟨hzA, hd⟩, ?_⟩
  change (d (e.symm z)).val = _
  rw [he, d.right_inv hzg]
  rfl

private theorem transition_open (e d : PartialEquiv Q H)
    (he : e ∈ plaquePartials X base) (hd : d ∈ plaquePartials X base) :
    IsOpen (e.symm.trans d).source := by
  obtain ⟨p, A, rfl⟩ := he
  obtain ⟨q, B, rfl⟩ := hd
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  obtain ⟨V, _, hV, hxV, _, h⟩ := transition_local X base A B x hx
  exact mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hxV)
    (fun z hz => (h z hz).1)

private theorem transition_smooth (e d : PartialEquiv Q H)
    (he : e ∈ plaquePartials X base) (hd : d ∈ plaquePartials X base) :
    ContDiffOnModel (⊤ : ℕ∞) (e.symm.trans d) (e.symm.trans d).source := by
  obtain ⟨p, A, rfl⟩ := he
  obtain ⟨q, B, rfl⟩ := hd
  intro x hx
  obtain ⟨V, g, hV, hxV, hg, h⟩ := transition_local X base A B x hx
  exact ⟨V, hV, hxV, g, hg, fun y _ hy => (h y hy).2.symm⟩

private theorem transition_continuous (e d : PartialEquiv Q H)
    (he : e ∈ plaquePartials X base) (hd : d ∈ plaquePartials X base) :
    ContinuousOn (e.symm.trans d) (e.symm.trans d).source := by
  obtain ⟨p, A, rfl⟩ := he
  obtain ⟨q, B, rfl⟩ := hd
  intro x hx
  obtain ⟨V, g, hV, hxV, hg, h⟩ := transition_local X base A B x hx
  have hgAt : ContinuousAt (fun y : H => modelPoint r (g y.val)) x :=
    (continuous_modelPoint r).continuousAt.comp
      ((hg.contDiffAt (hV.mem_nhds hxV)).continuousAt.comp continuous_subtype_val.continuousAt)
  have hEq : (fun y : H => modelPoint r (g y.val)) =ᶠ[𝓝 x]
      (plaquePartial X base A).symm.trans (plaquePartial X base B) :=
    ((hV.preimage continuous_subtype_val).eventually_mem hxV).mono
      (fun y hy => Subtype.ext (h y hy).2.symm)
  exact (hgAt.congr hEq).continuousWithinAt

private noncomputable def plaqueCore : ParametrizationAtlas r .euclidean Q :=
  parametrizationAtlasOfCover (plaquePartials X base)
    (fun q => by
      obtain ⟨B⟩ := exists_centered_plaque X base q
      exact ⟨plaquePartial X base B, ⟨q,B,rfl⟩, plaquePartial_center X base B⟩)
    (fun e he d hd => transition_open X base e d he hd)
    (fun e he d hd => transition_continuous X base e d he hd)

noncomputable local instance plaqueTopology : TopologicalSpace Q := parametrizationTopology (plaqueCore X base)

private noncomputable def plaqueChart {q : Q} (B : Plaque X q.val r) :
    ModelChart r .euclidean Q :=
  (plaqueCore X base).openPartialHomeomorph (plaquePartial X base B) ⟨q,B,rfl⟩

private theorem plaqueChart_mem {q : Q} (B : Plaque X q.val r) :
    plaqueChart X base B ∈ parametrizationCharts (plaqueCore X base) := by
  change plaqueChart X base B ∈ ⋃ (e : PartialEquiv Q H) (he : e ∈ (plaqueCore X base).atlas),
    {(plaqueCore X base).openPartialHomeomorph e he}
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨q,B,rfl⟩, rfl⟩⟩

private theorem mem_plaqueCharts (c : ModelChart r .euclidean Q)
    (hc : c ∈ parametrizationCharts (plaqueCore X base)) :
    ∃ (q : Q) (B : Plaque X q.val r), c = plaqueChart X base B := by
  change c ∈ ⋃ (e : PartialEquiv Q H) (he : e ∈ (plaqueCore X base).atlas),
    {(plaqueCore X base).openPartialHomeomorph e he} at hc
  obtain ⟨e, he⟩ := mem_iUnion.mp hc
  obtain ⟨⟨q,B,rfl⟩, rfl⟩ := mem_iUnion.mp he
  exact ⟨q,B,rfl⟩

private theorem plaqueCharts_compatible :
    IsContDiffAtlas (⊤ : ℕ∞) (parametrizationCharts (plaqueCore X base)) := by
  refine ⟨SmoothManifolds.parametrizationCharts_cover _, ?_⟩
  intro c hc d hd
  obtain ⟨p,A,rfl⟩ := mem_plaqueCharts X base c hc
  obtain ⟨q,B,rfl⟩ := mem_plaqueCharts X base d hd
  exact ⟨transition_smooth X base _ _ ⟨p,A,rfl⟩ ⟨q,B,rfl⟩,
    transition_smooth X base _ _ ⟨q,B,rfl⟩ ⟨p,A,rfl⟩⟩


private theorem chart_inv_val {q : Q} (B : Plaque X q.val r) {t : H}
    (ht : t ∈ (plaqueChart X base B).target) :
    ((plaqueChart X base B).symm t).val = B.param X t.val :=
  plaquePoint_val X base B ht

private theorem chart_center {q : Q} (B : Plaque X q.val r) :
    q ∈ (plaqueChart X base B).source :=
  plaquePartial_center X base B

private theorem plaque_isOpen_iff (U : Set Q) :
    IsOpen U ↔ ∀ (q : Q) (B : Plaque X q.val r),
      IsOpen (B.domain ∩ B.param X ⁻¹' (Subtype.val '' U)) := by
  rw [SmoothManifolds.isOpen_parametrizationTopology_iff (plaqueCore X base)]
  have hImage (q : Q) (B : Plaque X q.val r) :
      let c := plaquePartial X base B
      c '' (U ∩ c.source) =
        (Subtype.val : H → Euclidean r) ⁻¹' (B.domain ∩ B.param X ⁻¹' (Subtype.val '' U)) := by
    intro c
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      have ht := c.map_source hyc
      have he := plaquePoint_val X base B ht
      change (c.symm (c y)).val = _ at he
      rw [c.left_inv hyc] at he
      exact ⟨ht, ⟨y,hy,he⟩⟩
    · rintro ⟨ht, y, hy, he⟩
      have ht' : x ∈ c.target := ht
      have hcy : c.symm x = y := Subtype.ext
        ((plaquePoint_val X base B ht').trans he.symm)
      exact ⟨c.symm x, ⟨hcy.symm ▸ hy, c.map_target ht'⟩, c.right_inv ht'⟩
  constructor
  · intro h q B
    have h' := h (plaquePartial X base B) ⟨q,B,rfl⟩
    rw [hImage q B] at h'
    exact h'.preimage (continuous_modelPoint r)
  · rintro h c ⟨q,B,rfl⟩
    rw [hImage q B]
    exact (h q B).preimage continuous_subtype_val

private theorem inclusion_continuous : Continuous (Subtype.val : Q → P) := by
  refine continuous_iff_continuousAt.mpr (fun q => ?_)
  obtain ⟨B⟩ := exists_centered_plaque X base q
  let c := plaqueChart X base B
  have hq : q ∈ c.source := chart_center X base B
  have hMem : (c q).val ∈ B.domain := c.map_source hq
  have hc : ContinuousAt (fun y : Q => (c y).val) q :=
    ContinuousAt.comp (f := (c : Q → H)) (x := q)
      continuous_subtype_val.continuousAt (c.continuousAt hq)
  have hParam : ContinuousAt (B.param X) (c q).val :=
    (plaque_param_tangent X B (f := id) contDiff_id.contDiffAt hMem).1
  exact (ContinuousAt.comp (f := fun y : Q => (c y).val) (x := q) hParam hc)
    |>.congr_of_eventuallyEq ((c.open_source.eventually_mem hq).mono (fun y hy => by
      change y.val = B.param X (c y).val
      rw [← chart_inv_val X base B (c.map_source hy), c.left_inv hy]))

private theorem admissible_in_orbit_open (indices : List ι) :
    IsOpen {z : (Fin indices.length → ℝ) × Q |
      admissible X (timedWord indices z.1) z.2.val} :=
  (timedEndpoint_continuous X indices).1.preimage
    (continuous_fst.prodMk ((inclusion_continuous X base).comp continuous_snd))

private def jointDomain (indices : List ι) :=
  {z : (Fin indices.length → ℝ) × Q |
    admissible X (timedWord indices z.1) z.2.val}

private noncomputable def jointWord (indices : List ι) (z : jointDomain X base indices) : Q :=
  ⟨endpoint X (timedWord indices z.val.1) z.val.2.val,
    word_mem_orbit X z.val.2.property z.property⟩

private theorem jointWord_local (indices : List ι) (z : jointDomain X base indices) :
    ContinuousAt (jointWord X base indices) z ∧
    ∃ c ∈ parametrizationCharts (plaqueCore X base),
      ∃ d ∈ parametrizationCharts (plaqueCore X base),
        z.val.2 ∈ c.source ∧ jointWord X base indices z ∈ d.source ∧
        ∃ U : Set ((Fin indices.length → ℝ) × Euclidean r),
          IsOpen U ∧ (z.val.1, (c z.val.2).val) ∈ U ∧
          ∃ g, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
            (fun w : jointDomain X base indices => g (w.val.1, (c w.val.2).val)) =ᶠ[𝓝 z]
              (fun w => (d (jointWord X base indices w)).val) := by
  let q := z.val.2
  let q' := jointWord X base indices z
  obtain ⟨A⟩ := exists_centered_plaque X base q
  obtain ⟨B⟩ := exists_centered_plaque X base q'
  let c := plaqueChart X base A
  let d := plaqueChart X base B
  have hc := chart_center X base A
  have hd := chart_center X base B
  let a := (c q).val
  let b := (d q').val
  have ha : a ∈ A.domain := c.map_source hc
  have hb : b ∈ B.domain := d.map_source hd
  have hA : A.param X a = q.val := by
    rw [← chart_inv_val X base A (c.map_source hc), c.left_inv hc]
  have hB : B.param X b = q'.val := by
    rw [← chart_inv_val X base B (d.map_source hd), d.left_inv hd]
  have hz' : admissible X (timedWord indices z.val.1) (A.param X a) := hA.symm ▸ z.property
  have hEq : endpoint X (timedWord indices z.val.1) (A.param X a) = B.param X b := by
    rw [hA, hB]
    rfl
  obtain ⟨U, g, hU, hzU, hg, hgb, hAgree⟩ :=
    word_local_coordinates X indices A B ha hb hz' hEq
  let coord : jointDomain X base indices → (Fin indices.length → ℝ) × Euclidean r :=
    fun z => (z.val.1, (c z.val.2).val)
  have hqCont : Continuous (fun z : jointDomain X base indices => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hCoord : ContinuousAt coord z :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hc).comp hqCont.continuousAt))
  have hzCoord : coord z ∈ U := hzU
  have hgCoord := (hg.contDiffAt (hU.mem_nhds hzCoord)).continuousAt.comp hCoord
  have hG : ContinuousAt (fun w => modelPoint r (g (coord w))) z :=
    (continuous_modelPoint r).continuousAt.comp hgCoord
  have hTarget : modelPoint r (g (coord z)) ∈ d.target := by
    change g (coord z) ∈ B.domain
    rw [show g (coord z) = b from hgb]
    exact hb
  have hCont : ContinuousAt (fun w => d.symm (modelPoint r (g (coord w)))) z :=
    ContinuousAt.comp (f := fun w => modelPoint r (g (coord w))) (x := z)
      (d.continuousAt_symm hTarget) hG
  have hLift : jointWord X base indices =ᶠ[𝓝 z] fun w => d.symm (modelPoint r (g (coord w))) := by
    filter_upwards [hqCont.continuousAt.eventually (c.open_source.eventually_mem hc),
      hCoord.eventually (hU.eventually_mem hzCoord)] with w hw hw'
    have h := hAgree (coord w) hw'
    have hd' : modelPoint r (g (coord w)) ∈ d.target := h.2.2.1
    have ha' : A.param X (coord w).2 = w.val.2.val := by
      change A.param X (c w.val.2).val = _
      rw [← chart_inv_val X base A (c.map_source hw), c.left_inv hw]
    apply Subtype.ext
    rw [chart_inv_val X base B hd']
    change endpoint X (timedWord indices w.val.1) w.val.2.val = B.param X (g (coord w))
    exact (congrArg (endpoint X (timedWord indices w.val.1)) ha').symm.trans h.2.2.2
  refine ⟨hCont.congr_of_eventuallyEq hLift, c, plaqueChart_mem X base A, d,
    plaqueChart_mem X base B, hc, hd, U, hU, hzU, g, hg, ?_⟩
  filter_upwards [hLift, hCoord.eventually (hU.eventually_mem hzCoord)] with w hw hwU
  have hd' : modelPoint r (g (coord w)) ∈ d.target := (hAgree (coord w) hwU).2.2.1
  change g (coord w) = (d (jointWord X base indices w)).val
  rw [show jointWord X base indices w = _ from hw, d.right_inv hd']
  rfl

private theorem jointWord_continuous (indices : List ι) :
    Continuous (jointWord X base indices) :=
  continuous_iff_continuousAt.mpr (fun z => (jointWord_local X base indices z).1)

private def liftTimes (indices : List ι) (q : Q)
    (t : {t : Fin indices.length → ℝ | admissible X (timedWord indices t) q.val}) :
    jointDomain X base indices := ⟨(t.val,q),t.property⟩

private theorem liftTimes_continuous (indices : List ι) (q : Q) :
    Continuous (liftTimes X base indices q) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

private theorem countable_plaque_cover :
    ∃ C : Set (PartialEquiv Q H), C.Countable ∧ C ⊆ (plaqueCore X base).atlas ∧
      ∀ q : Q, ∃ c ∈ C, q ∈ c.source := by
  classical
  let A := (plaqueCore X base).atlas
  let e : A → ModelChart r .euclidean Q :=
    fun c => (plaqueCore X base).openPartialHomeomorph c.val c.property
  let q₀ : Q := ⟨base, orbit_refl X base⟩
  let : Nonempty A :=
    ⟨⟨(plaqueCore X base).chartAt q₀, (plaqueCore X base).chart_mem_atlas q₀⟩⟩
  have hCover (indices : List ι) :
      ∃ f : ℕ → A, ∀ t : {t : Fin indices.length → ℝ | admissible X (timedWord indices t) base},
        ∃ i, jointWord X base indices (liftTimes X base indices q₀ t) ∈ (e (f i)).source := by
    let j := jointWord X base indices ∘ liftTimes X base indices q₀
    have hj := (jointWord_continuous X base indices).comp (liftTimes_continuous X base indices q₀)
    obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
      (fun c : A => j ⁻¹' (e c).source) (fun c => (e c).open_source.preimage hj)
      (fun t _ => mem_iUnion.mpr
        ⟨⟨(plaqueCore X base).chartAt (j t), (plaqueCore X base).chart_mem_atlas _⟩,
          (plaqueCore X base).mem_chart_source _⟩)
    refine ⟨f, fun t => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hf (mem_univ t))
    exact ⟨i, hi⟩
  choose f hf using hCover
  let C : Set (PartialEquiv Q H) := range (fun j : List ι × ℕ => (f j.1 j.2).val)
  refine ⟨C, countable_range _, ?_, ?_⟩
  · rintro c ⟨j,rfl⟩
    exact (f j.1 j.2).property
  · intro q
    obtain ⟨w, hw, hq⟩ := q.property
    let indices := w.map Prod.fst
    let t : Fin indices.length → ℝ := fun j => (w.get (Fin.cast (List.length_map _) j)).2
    have hTimed : timedWord indices t = w := by
      change List.ofFn (fun j => (indices.get j, t j)) = w
      have hget (j : Fin indices.length) : (indices.get j, t j) =
          w.get (Fin.cast (List.length_map _) j) := by
        simp [indices, t, List.get_eq_getElem]
      simp_rw [hget]
      rw [List.ofFn_congr (List.length_map _)]
      exact List.ofFn_get w
    let t' : {t : Fin indices.length → ℝ | admissible X (timedWord indices t) base} :=
      ⟨t, by change admissible X (timedWord indices t) base; rwa [hTimed]⟩
    have hEnd : jointWord X base indices (liftTimes X base indices q₀ t') = q :=
      Subtype.ext (show endpoint X (timedWord indices t) base = q.val by rwa [hTimed])
    obtain ⟨i, hi⟩ := hf indices t'
    rw [hEnd] at hi
    exact ⟨(f indices i).val, ⟨(indices,i),rfl⟩, hi⟩

private theorem orbitManifold_exists :
    ∃ T : SmoothManifold r .euclidean Q,
      T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (parametrizationCharts (plaqueCore X base)) := by
  let : T2Space P := S.topologicalManifold.hausdorff
  have hHaus : T2Space Q := T2Space.of_injective_continuous Subtype.val_injective
    (inclusion_continuous X base)
  let C := (countable_plaque_cover X base).choose
  have hC := (countable_plaque_cover X base).choose_spec
  obtain ⟨T, _, hT⟩ := SmoothManifolds.exists_smoothManifold_from_parametrizations (plaqueCore X base)
    hHaus C hC.1 hC.2.1 hC.2.2 (plaqueCharts_compatible X base).2
  exact ⟨T, hT⟩

private noncomputable def orbitManifold : SmoothManifold r .euclidean Q :=
  (orbitManifold_exists X base).choose

private theorem orbitManifold_atlas :
    (orbitManifold X base).smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (parametrizationCharts (plaqueCore X base)) := by
  exact (orbitManifold_exists X base).choose_spec

private theorem plaqueChart_smooth_mem {q : Q} (B : Plaque X q.val r) :
    plaqueChart X base B ∈ (orbitManifold X base).smoothStructure.val := by
  rw [orbitManifold_atlas]
  exact SmoothManifolds.subset_maximalExtension (plaqueCharts_compatible X base)
    (plaqueChart_mem X base B)


private theorem inclusion_chart_smooth {q : Q} (B : Plaque X q.val r)
    {y : Q} (hy : y ∈ (plaqueChart X base B).source) :
    ChartContDiffAt (⊤ : ℕ∞) (plaqueChart X base B) B.chart
      (Subtype.val : Q → P) y := by
  let c := plaqueChart X base B
  refine ⟨B.domain, B.isOpen_domain, c.map_source hy, _, B.smooth_coordinates, ?_⟩
  filter_upwards [c.open_source.eventually_mem hy] with z hz
  have he := chart_inv_val X base B (c.map_source hz)
  rw [c.left_inv hz] at he
  exact congrArg (fun x => (B.chart x).val) he.symm

private theorem inclusion_smooth :
    IsSmoothMap (orbitManifold X base) S (Subtype.val : Q → P) := by
  intro y
  obtain ⟨B⟩ := exists_centered_plaque X base y
  let c := plaqueChart X base B
  have hy : y ∈ c.source := chart_center X base B
  have hChart := B.mapsTo_chart 0 B.zero_mem
  change B.param X 0 ∈ B.chart.source at hChart
  rw [show B.param X 0 = y.val from B.center] at hChart
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    (orbitManifold X base).smoothStructure.property.1 S.smoothStructure.property.1 _ _).mpr
    ⟨(inclusion_continuous X base).continuousAt, c, plaqueChart_smooth_mem X base B,
      B.chart, B.chart_mem, hy, hChart, inclusion_chart_smooth X base B hy⟩

private theorem inclusion_tangent (y : Q) :
    let L := SmoothManifolds.differential (orbitManifold X base) S Subtype.val
      (inclusion_smooth X base) y
    Function.Injective L ∧ LinearMap.range L = distribution X y.val := by
  let T := orbitManifold X base
  let L := SmoothManifolds.differential T S Subtype.val (inclusion_smooth X base) y
  obtain ⟨B⟩ := exists_centered_plaque X base y
  let c := plaqueChart X base B
  let d := B.chart
  have hy : y ∈ c.source := chart_center X base B
  let s := (c y).val
  have hs : s ∈ B.domain := c.map_source hy
  have hys : B.param X s = y.val := by
    rw [← chart_inv_val X base B (c.map_source hy), c.left_inv hy]
  have hd : y.val ∈ d.source := hys ▸ B.mapsTo_chart s hs
  obtain ⟨_, _, E, hE₁, hE₂, _, _⟩ :=
    SmoothManifolds.coordinate_tangent_model T y c (plaqueChart_smooth_mem X base B) hy
  let F := fun t => (d (B.param X t)).val
  obtain ⟨D, hD, hInj, hRange⟩ := B.tangent_image s hs
  have ht :
      ∃ D : TangentSpace S y.val ≃ₗ[ℝ] Euclidean n,
        IsChartCoordinates S y.val d D ∧
        Function.Injective (fderiv ℝ F s) ∧
        LinearMap.range (fderiv ℝ F s).toLinearMap =
          Submodule.map D.toLinearMap (distribution X y.val) := by
    rw [← hys]
    exact ⟨D, hD, hInj, hRange⟩
  obtain ⟨D', hD', hInjective, hImage⟩ := ht
  have hGerm : (fun z : Q => F (c z).val) =ᶠ[𝓝 y] (fun z => (d z.val).val) := by
    filter_upwards [c.open_source.eventually_mem hy] with z hz
    have he := chart_inv_val X base B (c.map_source hz)
    rw [c.left_inv hz] at he
    exact congrArg (fun x => (d x).val) he.symm
  have hJac := SmoothManifolds.differential_jacobian T S _ (inclusion_smooth X base) y L
    (SmoothManifolds.differential_spec T S _ (inclusion_smooth X base) y)
    c d (plaqueChart_smooth_mem X base B) B.chart_mem hy hd E D' ⟨_,hE₁,hE₂⟩ hD'
    B.domain F B.isOpen_domain hs B.smooth_coordinates hGerm
  change Function.Injective L ∧ LinearMap.range L = _
  refine ⟨fun x z h => E.injective (hInjective ?_), ?_⟩
  · rw [← hJac x, ← hJac z, h]
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      have hv : D' (L x) ∈ LinearMap.range (fderiv ℝ F s).toLinearMap :=
        ⟨E x, (hJac x).symm⟩
      rw [hImage] at hv
      obtain ⟨v, hv, hvEq⟩ := hv
      exact (D'.injective hvEq) ▸ hv
    · intro hv
      have hv' : D' v ∈ Submodule.map D'.toLinearMap (distribution X y.val) :=
        ⟨v,hv,rfl⟩
      rw [← hImage] at hv'
      obtain ⟨x, hx⟩ := hv'
      refine ⟨E.symm x, D'.injective ?_⟩
      rw [hJac, E.apply_symm_apply]
      exact hx

private theorem single_flow_joined (q : Q) (i : ι) (t : ℝ)
    (ht : (t,q.val) ∈ flowDomain (X i)) :
    Joined q (⟨flowValue (X i) t q.val, word_mem_orbit X q.property
      (w := [(i,t)]) ⟨ht,trivial⟩⟩ : Q) := by
  obtain ⟨⟨s,p⟩, hs, heq⟩ := ht
  change (s,p.val) = (t,q.val) at heq
  have hst : s = t := congrArg Prod.fst heq
  subst s
  have hp : p.val = q.val := congrArg Prod.snd heq
  let I := ((Specs.Geo0702.Holonomy.OrbitData.maximalFlow (X i)).interval p).carrier
  have h0 : 0 ∈ I := (Specs.Geo0702.Holonomy.OrbitData.maximalFlow_isMaximal (X i) p).1
  have ht' : t ∈ I := hs
  have hI : IsPathConnected I :=
    (convex_iff_ordConnected.mpr
      ((Specs.Geo0702.Holonomy.OrbitData.maximalFlow (X i)).interval p).ordConnected).isPathConnected
      ⟨0,h0⟩
  have hJoined := ((isPathConnected_iff.mp hI).2 0 h0 t ht').joined_subtype
  let time (s : I) : {u : Fin [i].length → ℝ | admissible X (timedWord [i] u) q.val} :=
    ⟨fun _ => s.val, by
      change admissible X (timedWord [i] (fun _ => s.val)) q.val
      rw [timedWord_cons, timedWord_nil]
      exact ⟨⟨(s.val,p), s.property, Prod.ext rfl hp⟩, trivial⟩⟩
  let f := jointWord X base [i] ∘ liftTimes X base [i] q ∘ time
  have hTime : Continuous time :=
    (continuous_pi (fun _ => continuous_subtype_val)).subtype_mk _
  have hf : Continuous f := (jointWord_continuous X base [i]).comp
    ((liftTimes_continuous X base [i] q).comp hTime)
  have hfEval (x : I) : (f x).val = flowValue (X i) x.val q.val := by
    change endpoint X (timedWord [i] (fun _ => x.val)) q.val = _
    rw [timedWord_cons, timedWord_nil]
    rfl
  have hf0 : f ⟨0,h0⟩ = q := Subtype.ext (by
    rw [hfEval]
    exact hp ▸ (flow_at_zero (X i) p).2)
  have hPath := hJoined.map hf
  rw [hf0] at hPath
  exact hPath

private theorem orbit_connected : ConnectedSpace Q := by
  let q₀ : Q := ⟨base, orbit_refl X base⟩
  have hWord (w : Word ι) (q : Q) (h : admissible X w q.val) :
      Joined q (⟨endpoint X w q.val, word_mem_orbit X q.property h⟩ : Q) := by
    induction w generalizing q with
    | nil => exact Joined.refl q
    | cons it w ih =>
      obtain ⟨i,t⟩ := it
      exact (single_flow_joined X base q i t h.1).trans
        (ih _ h.2)
  have hQ : PathConnectedSpace Q := by
    refine pathConnectedSpace_iff_eq.mpr ⟨q₀, eq_univ_of_forall (fun q => ?_)⟩
    obtain ⟨w, hw, hEnd⟩ := q.property
    exact (show (⟨endpoint X w base, word_mem_orbit X q₀.property hw⟩ : Q) = q from
      Subtype.ext hEnd) ▸ hWord w q₀ hw
  let := hQ
  infer_instance

end Charts

theorem orbit_atlas_exists : OrbitAtlasExists.{u,v} := by
  intro n P _ S ι _ X base
  let : TopologicalSpace (orbit X base) := plaqueTopology X base
  refine ⟨{
    topology := plaqueTopology X base
    open_iff := plaque_isOpen_iff X base
    manifold := orbitManifold X base
    connected := orbit_connected X base
    inclusion_smooth := inclusion_smooth X base
    inclusion_tangent := inclusion_tangent X base
    plaque_chart := fun q B => ⟨plaqueChart X base B, plaqueChart_smooth_mem X base B,
      rfl, fun _ ht => chart_inv_val X base B ht⟩
    centered_chart := fun q => ?_
    word_domain_open := admissible_in_orbit_open X base
    word_smooth := fun indices => ?_ }⟩
  · obtain ⟨B⟩ := exists_centered_plaque X base q
    exact ⟨B,B.center⟩
  · refine ⟨jointWord X base indices, fun _ => rfl, jointWord_continuous X base indices, ?_⟩
    intro z
    obtain ⟨c,hc,d,hd,h⟩ := (jointWord_local X base indices z).2
    have hSub : parametrizationCharts (plaqueCore X base) ⊆
        (orbitManifold X base).smoothStructure.val := by
      rw [orbitManifold_atlas]
      exact SmoothManifolds.subset_maximalExtension (plaqueCharts_compatible X base)
    exact ⟨c,hSub hc,d,hSub hd,h⟩

end Geo0702.Holonomy.OrbitAtlas
