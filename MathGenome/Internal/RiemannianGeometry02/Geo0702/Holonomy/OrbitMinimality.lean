import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitMinimality
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitAtlas
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.LeafStructures
import Mathlib.Analysis.Real.Cardinality

set_option autoImplicit false
noncomputable section

namespace Geo0702.Holonomy.OrbitMinimality

open SmoothManifolds (differential differential_spec differential_jacobian)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.MapData
  SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
  SmoothManifolds.FrobeniusData SmoothManifolds.LeafData
open Specs.Geo0702.Holonomy.OrbitAtlas (Atlas)
open Specs.Geo0702.Holonomy.OrbitData
open Geo0702.Holonomy.OrbitPlaques (ambientFieldValue flow_at_zero flow_hasDerivAt)
open Set Filter
open scoped Topology

set_option linter.style.haveILetI false

universe u v

private theorem transition_extension {m : ℕ} {M : Type u} [TopologicalSpace M]
    (T : SmoothManifold m .euclidean M) (c e : ModelChart m .euclidean M)
    (hc : c ∈ T.smoothStructure.val) (he : e ∈ T.smoothStructure.val)
    {q : M} (hqc : q ∈ c.source) (hqe : q ∈ e.source) :
    ∃ U : Set (Euclidean m), IsOpen U ∧ (c q).val ∈ U ∧
      ∃ g, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        (fun x => g (c x).val) =ᶠ[𝓝 q] (fun x => (e x).val) := by
  have h : c q ∈ (c.symm.trans e).source := by
    refine ⟨c.map_source hqc, ?_⟩
    change c.symm (c q) ∈ e.source
    rwa [c.left_inv hqc]
  obtain ⟨U, hU, hqU, g, hg, hrep⟩ := (T.smoothStructure.property.1.2 c hc e he).1 _ h
  refine ⟨U, hU, hqU, g, hg, ?_⟩
  have hcont := continuous_subtype_val.continuousAt.comp (c.continuousAt hqc)
  filter_upwards [c.open_source.eventually_mem hqc, e.open_source.eventually_mem hqe,
    hcont.eventually (hU.eventually_mem hqU)] with x hxc hxe hxU
  have hx : c x ∈ (c.symm.trans e).source := by
    refine ⟨c.map_source hxc, ?_⟩
    change c.symm (c x) ∈ e.source
    rwa [c.left_inv hxc]
  simpa only [OpenPartialHomeomorph.trans_apply, c.left_inv hxc] using hrep (c x) hx hxU

section Flow

variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}
  {X : ι → LocalField S} {base : P} (A : Atlas X base)

/-- The single-letter word gives an intrinsic trajectory in the orbit atlas. -/
private theorem single_flow_coordinates (i : ι) (q : orbit X base) :
    letI := A.topology
    let J := {s : ℝ | (s, q.val) ∈ flowDomain (X i)}
    ∃ f : J → orbit X base, (∀ s, (f s).val = flowValue (X i) s.val q.val) ∧
      Continuous f ∧
      ∀ (s : J) (e : ModelChart _ .euclidean (orbit X base)),
        e ∈ A.manifold.smoothStructure.val → f s ∈ e.source →
        ∃ g : ℝ → Euclidean _, DifferentiableAt ℝ g s.val ∧
          (fun t : J => g t.val) =ᶠ[𝓝 s] (fun t : J => (e (f t)).val) := by
  letI := A.topology
  let J := {s : ℝ | (s, q.val) ∈ flowDomain (X i)}
  obtain ⟨F, hF, hFc, hFs⟩ := A.word_smooth [i]
  let z : J → {z : (Fin [i].length → ℝ) × orbit X base |
      admissible X (timedWord [i] z.1) z.2.val} :=
    fun s => ⟨(fun _ => s.val, q), by
      change admissible X (timedWord [i] (fun _ => s.val)) q.val
      change admissible X [(i, s.val)] q.val
      exact ⟨s.property, trivial⟩⟩
  have hz : Continuous z :=
    ((continuous_pi fun _ => continuous_subtype_val).prodMk continuous_const).subtype_mk _
  let f := F ∘ z
  have hf : Continuous f := hFc.comp hz
  refine ⟨f, ?_, hf, ?_⟩
  · intro s
    change (F (z s)).val = _
    rw [hF]
    change endpoint X (timedWord [i] (fun _ => s.val)) q.val = _
    change endpoint X [(i, s.val)] q.val = _
    rfl
  intro s e he hse
  obtain ⟨c, _, d, hd, _, hsd, U, hU, hsU, g, hg, hrep⟩ := hFs (z s)
  let time : ℝ → (Fin [i].length → ℝ) × Euclidean _ := fun t => (fun _ => t, (c q).val)
  have htime : ContDiff ℝ (⊤ : ℕ∞) time :=
    (contDiff_pi.mpr fun _ => contDiff_id).prodMk contDiff_const
  have hgtime := (hg.contDiffAt (hU.mem_nhds hsU)).comp s.val htime.contDiffAt
  have hgt : (fun t : J => g (time t.val)) =ᶠ[𝓝 s] (fun t : J => (d (f t)).val) :=
    hz.continuousAt.eventually hrep
  obtain ⟨V, hV, hsV, H, hH, htrans⟩ := transition_extension A.manifold d e hd he hsd hse
  have hval := hgt.eq_of_nhds
  have hsV' : g (time s.val) ∈ V := hval.symm ▸ hsV
  have hcomp := (hH.contDiffAt (hV.mem_nhds hsV')).comp s.val hgtime
  refine ⟨H ∘ g ∘ time, hcomp.differentiableAt (by simp), ?_⟩
  filter_upwards [hgt, hf.continuousAt.eventually htrans] with t ht ht'
  exact (congrArg H ht).trans ht'

/-- The ambient flow equation determines the intrinsic velocity by injectivity
of the orbit inclusion differential. -/
private theorem flow_velocity_in_chart :
    letI := A.topology
    ∀ {k : ℕ} {C : CotangentBundle A.manifold} (D : SmoothDistribution C k)
    (_hD : ∀ (i : ι) (q : orbit X base) (hq : q.val ∈ (X i).domain),
      ambientFieldValue (X i) ⟨q.val, hq⟩ ∈
        Submodule.map (differential A.manifold S Subtype.val A.inclusion_smooth q) (D.fiber q))
    (i : ι) {p : P} {t : ℝ} (_ht : (t, p) ∈ flowDomain (X i))
    (f : ℝ → orbit X base), ContinuousAt f t →
    ((fun s => (f s).val) =ᶠ[𝓝 t] (fun s => flowValue (X i) s p)) →
    ∀ (e : ModelChart _ .euclidean (orbit X base)) (he : e ∈ A.manifold.smoothStructure.val)
    (hte : f t ∈ e.source), DifferentiableAt ℝ (fun s => (e (f s)).val) t →
    deriv (fun s => (e (f s)).val) t ∈
      Submodule.map (C.tangent.fiberCoordinates.equiv e he (f t) hte).toLinearMap
        (D.fiber (f t)) := by
  letI := A.topology
  intro k C D hD i p t ht f hf hval e he hte hg
  let q := f t
  let E := C.tangent.fiberCoordinates.equiv e he q hte
  let L := differential A.manifold S Subtype.val A.inclusion_smooth q
  obtain ⟨d, hd, hqd⟩ := S.smoothStructure.property.1.1 q.val
  obtain ⟨_, _, G, hG₁, hG₂, _, _⟩ := SmoothManifolds.coordinate_tangent_model S q.val d hd hqd
  have hG : IsChartCoordinates S q.val d G := ⟨_, hG₁, hG₂⟩
  obtain ⟨U, hU, hqU, F, hF, hrep⟩ :=
    (A.inclusion_smooth q).2 e he d hd hte hqd
  have hJac := differential_jacobian A.manifold S Subtype.val A.inclusion_smooth q L
    (differential_spec A.manifold S Subtype.val A.inclusion_smooth q)
    e d he hd hte hqd E G (C.tangent.fiberCoordinates.isCoordinates e he q hte) hG
    U F hU hqU hF hrep
  have hFD := ((hF.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt
  have hder := hFD.comp_hasDerivAt t hg.hasDerivAt
  have hEq : (fun s => F (e (f s)).val) =ᶠ[𝓝 t]
      (fun s => (d (flowValue (X i) s p)).val) := by
    filter_upwards [hf.eventually hrep, hval] with s hs hs'
    rw [hs, hs']
  have hder' := hder.congr_of_eventuallyEq hEq.symm
  have hActual {r : P} (hr : flowValue (X i) t p = r) (hrs : r ∈ d.source)
      {B : TangentSpace S r ≃ₗ[ℝ] Euclidean n} (hB : IsChartCoordinates S r d B) :
      ∃ z : (X i).domain, ∃ hz : z.val = r,
        HasDerivAt (fun s => (d (flowValue (X i) s p)).val)
          (B (hz ▸ ambientFieldValue (X i) z)) t := by
    subst r
    exact flow_hasDerivAt (X i) ht d hd hrs hB
  obtain ⟨z, hz, hzDeriv⟩ := hActual hval.eq_of_nhds.symm hqd hG
  have hzMem : (hz ▸ ambientFieldValue (X i) z : TangentSpace S q.val) ∈
      Submodule.map L (D.fiber q) := by
    have hcast {r : P} (h : z.val = r) :
        (h ▸ ambientFieldValue (X i) z : TangentSpace S r) =
          ambientFieldValue (X i) ⟨r, h ▸ z.property⟩ := by
      cases h
      rfl
    rw [hcast hz]
    exact hD i q _
  obtain ⟨w, hw, hLw⟩ := hzMem
  refine ⟨w, hw, ?_⟩
  change E w = _
  rw [← E.apply_symm_apply (deriv (fun s => (e (f s)).val) t)]
  apply congrArg E
  apply (A.inclusion_tangent q).1
  apply G.injective
  rw [hLw, hJac, E.apply_symm_apply]
  exact hzDeriv.unique hder'

/-- The transverse coordinates are locally constant on the flow lifespan, so
the trajectory stays in a single class of the adapted plaque relation. -/
private theorem generator_stays_in_leaf :
    letI := A.topology
    ∀ {k : ℕ} {C : CotangentBundle A.manifold} (D : SmoothDistribution C k)
    (_hD : ∀ (i : ι) (q : orbit X base) (hq : q.val ∈ (X i).domain),
      ambientFieldValue (X i) ⟨q.val, hq⟩ ∈
        Submodule.map (differential A.manifold S Subtype.val A.inclusion_smooth q) (D.fiber q))
    {B : Set (ModelChart _ .euclidean (orbit X base))},
    IsCountableAdaptedAtlas D B →
    ∀ (i : ι) (q : orbit X base) (t : ℝ),
      (t, q.val) ∈ flowDomain (X i) →
      ∃ r : orbit X base, r.val = flowValue (X i) t q.val ∧ LeafRelation B k q r := by
  classical
  letI := A.topology
  intro k C D hD B hB i q t ht
  let J := {s : ℝ | (s, q.val) ∈ flowDomain (X i)}
  have hJ : IsOpen J := (Geo0702.Holonomy.OrbitData.flowDomain_isOpen (X i)).preimage
    (continuous_id.prodMk continuous_const)
  have hex := ht
  obtain ⟨⟨a, x⟩, _, hax⟩ := hex
  have hx : x.val = q.val := congrArg Prod.snd hax
  have hInterval : J = ((maximalFlow (X i)).interval x).carrier := by
    ext s
    constructor
    · rintro ⟨⟨b, y⟩, hb, hy⟩
      have hbs : b = s := congrArg Prod.fst hy
      have hyx : y = x := Subtype.ext ((congrArg Prod.snd hy).trans hx.symm)
      change b ∈ ((maximalFlow (X i)).interval y).carrier at hb
      simpa only [hbs, hyx] using hb
    · intro hs
      exact ⟨(s, x), hs, Prod.ext rfl hx⟩
  have h0 : 0 ∈ J := by
    rw [hInterval]
    exact (maximalFlow_isMaximal (X i) x).1
  have hJconn : IsPreconnected J := by
    rw [hInterval]
    exact (convex_iff_ordConnected.mpr ((maximalFlow (X i)).interval x).ordConnected).isPreconnected
  obtain ⟨f, hval, hfc, hfs⟩ := single_flow_coordinates A i q
  let g : ℝ → orbit X base := fun s => if hs : s ∈ J then f ⟨s, hs⟩ else q
  have hg (s : J) : g s.val = f s := dite_eq_left s.property
  have hmap (s : J) : Filter.map (Subtype.val : J → ℝ) (𝓝 s) = 𝓝 s.val :=
    map_nhds_subtype_coe_eq_nhds s.property (hJ.mem_nhds s.property)
  have hgC (s : J) : ContinuousAt g s.val := by
    rw [ContinuousAt, ← hmap s, tendsto_map'_iff, hg]
    have hcomp : g ∘ (Subtype.val : J → ℝ) = f := funext hg
    rw [hcomp]
    exact hfc.continuousAt
  have hgVal (s : J) : (fun a => (g a).val) =ᶠ[𝓝 s.val] (fun a => flowValue (X i) a q.val) := by
    rw [← hmap s]
    change ∀ᶠ a : J in 𝓝 s, (g a.val).val = flowValue (X i) a.val q.val
    exact Filter.Eventually.of_forall (fun a : J => (congrArg Subtype.val (hg a)).trans (hval a))
  have hgDiff (s : J) (e : ModelChart _ .euclidean (orbit X base))
      (he : e ∈ A.manifold.smoothStructure.val) (hs : g s.val ∈ e.source) :
      DifferentiableAt ℝ (fun a => (e (g a)).val) s.val := by
    obtain ⟨F, hF, hEq⟩ := hfs s e he (hg s ▸ hs)
    apply hF.congr_of_eventuallyEq
    rw [← hmap s]
    exact hEq.mono (fun a ha => ((congrArg (fun y => (e y).val) (hg a)).trans ha.symm))
  have hlocal (s : J) : ∃ V : Set ℝ, IsOpen V ∧ s.val ∈ V ∧ V ⊆ J ∧
      ∀ a ∈ V, SamePlaque B k (g s.val) (g a) := by
    obtain ⟨e, he, hse⟩ := hB.2.1 (g s.val)
    obtain ⟨heS, heD, _⟩ := hB.2.2 e he
    have hgood : ∀ᶠ a in 𝓝 s.val, a ∈ J ∧ g a ∈ e.source :=
      (hJ.eventually_mem s.property).and ((hgC s).eventually (e.open_source.eventually_mem hse))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
    let V := Metric.ball s.val r
    let π := SmoothManifolds.PlaqueOverlap.transverseProjection
      (n := Module.finrank ℝ (distribution X base)) k
    let G := fun a => π (e (g a)).val
    have hd (a : ℝ) (ha : a ∈ V) : HasDerivAt G 0 a := by
      have haj : a ∈ J := (hball ha).1
      have hae : g a ∈ e.source := (hball ha).2
      have hda := hgDiff ⟨a, haj⟩ e heS hae
      have hv := flow_velocity_in_chart A D hD i haj g (hgC ⟨a, haj⟩)
        (hgVal ⟨a, haj⟩) e heS hae hda
      obtain ⟨w, hw, hw'⟩ := hv
      have hplane := (heD (g a) hae w).mp hw
      have hz : π (deriv (fun b => (e (g b)).val) a) = 0 := by
        rw [← hw']
        ext j
        exact hplane ⟨k + j.val, by omega⟩ (by change k ≤ k + j.val; omega)
      have h := π.hasFDerivAt.comp_hasDerivAt a hda.hasDerivAt
      rwa [hz] at h
    have hcenter : s.val ∈ V := Metric.mem_ball_self hr
    refine ⟨V, Metric.isOpen_ball, hcenter, fun a ha => (hball ha).1, ?_⟩
    intro a ha
    have hEq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball s.val r).isPreconnected
      (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (hd a ha).deriv) ha hcenter
    exact ⟨e, he, G s.val, ⟨hse, rfl⟩, ⟨(hball ha).2, hEq⟩⟩
  let R := {a : J | LeafRelation B k (g 0) (g a.val)}
  have hR : IsClopen R := by
    have hmem (s : J) : ∀ᶠ a : J in 𝓝 s, LeafRelation B k (g s.val) (g a.val) := by
      obtain ⟨V, hV, hsV, _, hloc⟩ := hlocal s
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hV.eventually_mem hsV)]
        with a ha
      exact Relation.EqvGen.rel _ _ (hloc a.val ha)
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro s hs
      exact (hmem s).mono fun a ha hRa =>
        hs (Relation.EqvGen.trans _ _ _ hRa (Relation.EqvGen.symm _ _ ha))
    · apply isOpen_iff_mem_nhds.mpr
      intro s hs
      exact (hmem s).mono fun a ha => Relation.EqvGen.trans _ _ _ hs ha
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJconn
  have hRall : R = univ := hR.eq_univ ⟨⟨0, h0⟩, Relation.EqvGen.refl _⟩
  have hrel : LeafRelation B k (g 0) (g t) := by
    have : (⟨t, ht⟩ : J) ∈ R := hRall.symm ▸ mem_univ _
    exact this
  have hg0 : g 0 = q := Subtype.ext
    ((hgVal ⟨0, h0⟩).eq_of_nhds.trans (hx ▸ (flow_at_zero (X i) x).2))
  have hgt : (g t).val = flowValue (X i) t q.val := (hgVal ⟨t, ht⟩).eq_of_nhds
  exact ⟨g t, hgt, hg0 ▸ hrel⟩

end Flow

/-- In a second-countable leaf, the nonempty plaques of a fixed adapted chart
are disjoint open sets. Positive codimension would make that family uncountable
if the leaf covers the whole manifold. -/
private theorem rank_of_full_leaf {m k : ℕ} {M : Type u} [TopologicalSpace M]
    {T : SmoothManifold m .euclidean M} {C : CotangentBundle T}
    (D : SmoothDistribution C k) {B : Set (ModelChart m .euclidean M)}
    (hB : IsCountableAdaptedAtlas D B) (p : M) (hfull : leafSet B k p = univ) : k = m := by
  classical
  obtain ⟨e, he, _⟩ := hB.2.1 p
  obtain ⟨_, _, hk, a, b, r, s, hr, hs, htarget⟩ := hB.2.2 e he
  obtain ⟨L, _, _, hcharts, _⟩ := SmoothManifolds.LeafStructures.leaf_structures D B hB p
  letI := leafTopology B k p
  letI := L.topologicalManifold.secondCountable
  let W : Euclidean (m - k) → Set (leafSet B k p) := fun z =>
    {q | q.val ∈ coordinateSlice e k z}
  let Z := {z | (W z).Nonempty}
  have hZ : Z.Countable := by
    apply Set.PairwiseDisjoint.countable_of_isOpen (s := W)
    · intro z _ w _ hne
      exact Set.disjoint_left.mpr fun q hqz hqw => hne (hqz.2.symm.trans hqw.2)
    · intro z _
      obtain ⟨_, c, _, hc, _⟩ := hcharts e he z (fun q _ => hfull.symm ▸ mem_univ q)
      rw [show W z = c.source from hc.symm]
      exact c.open_source
    · exact fun _ hz => hz
  have hball : Metric.ball b s ⊆ Z := by
    intro z hz
    let y : ModelSpace m .euclidean := ⟨SmoothManifolds.Frobenius.sliceInsertion hk z a, mem_univ _⟩
    have htr : transverseCoordinates k y.val = z :=
      SmoothManifolds.Frobenius.transverseCoordinates_sliceInsertion hk z a
    have hlo : longitudinalCoordinates hk y.val = a :=
      SmoothManifolds.Frobenius.longitudinalProjection_sliceInsertion hk z a
    have hy : y ∈ e.target := by
      rw [htarget]
      exact ⟨hlo.symm ▸ Metric.mem_ball_self hr, htr.symm ▸ hz⟩
    have hleaf : e.symm y ∈ leafSet B k p := hfull.symm ▸ mem_univ _
    refine ⟨⟨e.symm y, hleaf⟩, e.map_target hy, ?_⟩
    change transverseCoordinates k (e (e.symm y)).val = z
    rw [e.right_inv hy, htr]
  by_contra hne
  let j : Fin (m - k) := ⟨0, by omega⟩
  let line : ℝ → Euclidean (m - k) := fun t => b + t • Pi.single j 1
  have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : line 0 = b := by simp [line]
  have hJ : line ⁻¹' Metric.ball b s ∈ 𝓝 (0 : ℝ) :=
    hline.continuousAt.preimage_mem_nhds (by rw [hline0]; exact Metric.ball_mem_nhds _ hs)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp hJ
  have hinj : Function.Injective line := by
    intro x y hxy
    have h := congrFun hxy j
    simpa [line, Pi.add_apply, Pi.smul_apply] using h
  have hcount : (Ioo (-δ) δ).Countable := by
    apply (hZ.preimage hinj).mono
    intro x hx
    exact hball (hδJ (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add]))
  exact (not_le.mpr (by linarith : -δ < δ)) (Cardinal.Real.Ioo_countable_iff.mp hcount)

theorem orbit_minimality : Specs.Geo0702.Holonomy.OrbitMinimality.Minimality.{u,v} := by
  classical
  intro n P _ S ι _ X base A
  letI := A.topology
  intro k C D hInv hD
  obtain ⟨B, hB⟩ := SmoothManifolds.LeafStructures.countable_adapted_atlas D hInv
  let q₀ : orbit X base := ⟨base, [], trivial, rfl⟩
  have hword (w : Word ι) (q : orbit X base) (hw : admissible X w q.val) :
      ∃ r : orbit X base, r.val = endpoint X w q.val ∧ LeafRelation B k q r := by
    induction w generalizing q with
    | nil => exact ⟨q, rfl, Relation.EqvGen.refl q⟩
    | cons letter w ih =>
      obtain ⟨i, t⟩ := letter
      change (t, q.val) ∈ flowDomain (X i) ∧ admissible X w (flowValue (X i) t q.val) at hw
      obtain ⟨r, hr, hqr⟩ := generator_stays_in_leaf A D hD hB i q t hw.1
      obtain ⟨y, hy, hry⟩ := ih r (hr.symm ▸ hw.2)
      exact ⟨y, hy.trans (congrArg (endpoint X w) hr), Relation.EqvGen.trans _ _ _ hqr hry⟩
  have hfull : leafSet B k q₀ = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨w, hw, hq⟩ := q.property
    obtain ⟨r, hr, hrel⟩ := hword w q₀ hw
    exact (Subtype.ext (hr.trans hq)) ▸ hrel
  have hk := rank_of_full_leaf D hB q₀ hfull
  cases hk
  exact SmoothManifolds.DistributionTests.full_rank_fiber D

end Geo0702.Holonomy.OrbitMinimality
