import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerDepth
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry
import Batteries.Tactic.OpenPrivate

namespace Geo06.CornerDepth

open Set Filter
open scoped Topology ContDiff
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open Specs.Geo06.CornerDepth
open Specs.Geo06.CornerManifolds (IsCornerAtlas CornerCompatibleAt transitionDerivative)

universe u

noncomputable abbrev depth := @Specs.Geo06.CornerDepth.depth
abbrev Stratum := @Specs.Geo06.CornerDepth.Stratum
abbrev inactivePositive := @Specs.Geo06.CornerDepth.inactivePositive
abbrev IsStratumChart := @Specs.Geo06.CornerDepth.IsStratumChart

theorem model_velocity_cone : model_velocity_coneType :=
  SmoothManifolds.Corners.model_velocity_cone

theorem model_lineality : model_linealityType :=
  SmoothManifolds.Corners.model_lineality

theorem model_lineality_codimension : model_lineality_codimensionType :=
  SmoothManifolds.Corners.model_lineality_codimension

open private cone_equiv_depth from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry
open private transition_source_mem transition_apply from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds

private theorem orthantDerivative_mapsCone {r : ℕ∞} (hr : 1 ≤ r)
    {n : ℕ} {k l : Fin (n + 1)}
    (e : OpenPartialHomeomorph (Orthant n k) (Orthant n l))
    (he : OrthantMapContDiffOn r e.source (fun y => e y.val))
    {x : Orthant n k} (hx : x ∈ e.source) :
    MapsTo (Specs.Geo06.CornerManifolds.orthantDerivative e.source (fun y => (e y).val) x)
      (modelCone x) (modelCone (e x)) := by
  intro v hv
  obtain ⟨U, hU, hxU, f, hf, hEq⟩ := he ⟨x, hx⟩
  have hr' : 1 ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hd : DifferentiableAt ℝ f x.val :=
    (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hr'))
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv e.open_source hx hU hxU hd
    (fun y hy => hEq ⟨y, hy⟩)]
  obtain ⟨a, ha0, _, ha, hstay⟩ :=
    (model_velocity_cone e.source e.open_source x hx v).2.mpr hv
  apply (model_velocity_cone e.target e.open_target (e x) (e.map_source hx) _).1.mp
  have hda : HasFDerivAt f (fderiv ℝ f x.val) (a 0) := ha0 ▸ hd.hasFDerivAt
  refine ⟨f ∘ a, ?_, (hda.comp_hasDerivAt 0 ha).hasDerivWithinAt, ?_⟩
  · simpa only [Function.comp_apply, ha0] using hEq ⟨x, hx⟩ hxU
  · have haU : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ U :=
      ha.continuousAt.eventually (by
        rw [ha0]
        exact hU.mem_nhds hxU)
    filter_upwards [hstay, haU.filter_mono nhdsWithin_le_nhds] with t ht htU
    obtain ⟨y, hy, hyEq⟩ := ht
    refine ⟨e y, e.map_source hy, ?_⟩
    change (e y).val = f (a t)
    rw [← hyEq]
    exact (hEq ⟨y, hy⟩ (by change y.val ∈ U; rwa [hyEq])).symm

theorem transition_cone : transition_coneType.{u} := by
  intro r n M _ hr A hA c d hc hd p hp hq
  have hcd := hA.2 c hc d hd
  have hdc := hA.2 d hd c hc
  have hdc_cd := (Geo06.CornerManifolds.transitionDerivative_comp hr c d c p hp hq hp
    hcd hdc (hA.2 c hc c hc)).trans (Geo06.CornerManifolds.transitionDerivative_id c p hp)
  have hcd_dc := (Geo06.CornerManifolds.transitionDerivative_comp hr d c d p hq hp hq
    hdc hcd (hA.2 d hd d hd)).trans (Geo06.CornerManifolds.transitionDerivative_id d p hq)
  let E : Euclidean n ≃L[ℝ] Euclidean n := {
    toLinearEquiv := {
      toLinearMap := (transitionDerivative c d p).toLinearMap
      invFun := transitionDerivative d c p
      left_inv := fun v => DFunLike.congr_fun hdc_cd v
      right_inv := fun v => DFunLike.congr_fun hcd_dc v }
    continuous_toFun := (transitionDerivative c d p).continuous
    continuous_invFun := (transitionDerivative d c p).continuous }
  have hmaps {a b : CornerChart n M} (ha : a ∈ A) (hb : b ∈ A)
      (hpa : p ∈ a.2.source) (hpb : p ∈ b.2.source) :
      MapsTo (transitionDerivative a b p) (modelCone (a.2 p)) (modelCone (b.2 p)) := by
    intro v hv
    have h := orthantDerivative_mapsCone hr (a.2.symm.trans b.2) (hA.2 a ha b hb).1
      (transition_source_mem a b hpa hpb) hv
    rwa [transition_apply a b hpa] at h
  refine ⟨E, rfl, ?_, ?_⟩
  · ext v
    rfl
  · apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hmaps hc hd hp hq hv
    · intro w hw
      exact ⟨E.symm w, hmaps hd hc hq hp hw, E.apply_symm_apply w⟩

theorem depth_eq_chart : depth_eq_chartType.{u} := by
  intro r n M _ hr A hA c hc p hp
  change sInf {j | ∃ d ∈ A, p ∈ d.2.source ∧ modelDepth (d.2 p) = j} = modelDepth (c.2 p)
  have heq : {j | ∃ d ∈ A, p ∈ d.2.source ∧ modelDepth (d.2 p) = j} =
      {modelDepth (c.2 p)} := by
    ext j
    constructor
    · rintro ⟨d, hd, hq, rfl⟩
      obtain ⟨E, _, _, hE⟩ := transition_cone hr hA hd hc hq hp
      exact cone_equiv_depth (d.2 p) (c.2 p) E.toLinearEquiv hE
    · rintro (rfl : j = _)
      exact ⟨c, hc, hp, rfl⟩
  rw [heq, csInf_singleton]

theorem depth_le : depth_leType.{u} := by
  intro r n M _ hr A hA p
  obtain ⟨c, hc, hp⟩ := hA.1 p
  rw [depth_eq_chart hr hA hc hp]
  simpa [modelDepth] using Finset.card_le_univ (activeCoordinates (c.2 p))

private theorem mem_active {n : ℕ} {k : Fin (n + 1)}
    (x : Orthant n k) (i : Fin n) :
    i ∈ activeCoordinates x ↔ i.val < k.val ∧ x.val i = 0 := by
  classical
  simp [activeCoordinates]

private theorem active_subset {n : ℕ} {k : Fin (n + 1)} {x y : Orthant n k}
    (h : Specs.Geo06.CornerDepth.inactivePositive x y) :
    activeCoordinates y ⊆ activeCoordinates x := by
  intro i hi
  by_contra hn
  obtain ⟨hi, h0⟩ := (mem_active y i).mp hi
  exact (ne_of_gt (h i hi hn)) h0

private theorem center_positive {n : ℕ} {k : Fin (n + 1)} (x : Orthant n k) :
    Specs.Geo06.CornerDepth.inactivePositive x x := by
  intro i hi hni
  exact lt_of_le_of_ne (x.property i hi) (fun he => hni ((mem_active x i).mpr ⟨hi, he.symm⟩))

private theorem isOpen_positive {n : ℕ} (k : Fin (n + 1)) (I : Finset (Fin n)) :
    IsOpen {z : Euclidean n | ∀ i : Fin n, i.val < k.val → i ∉ I → 0 < z i} := by
  classical
  rw [show {z : Euclidean n | ∀ i : Fin n, i.val < k.val → i ∉ I → 0 < z i} =
      ⋂ i : {i : Fin n // i.val < k.val ∧ i ∉ I}, (fun z : Euclidean n => z i.val) ⁻¹' Ioi 0 by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi, Subtype.forall]
        exact ⟨fun h i hi => h i hi.1 hi.2, fun h i hi hn => h i ⟨hi, hn⟩⟩]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (continuous_apply i.val))

private def deleteCoords {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) (v : Euclidean n) : Euclidean m :=
  fun i => v (e i).val

private noncomputable def insertZeros {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) (w : Euclidean m) : Euclidean n := by
  classical
  exact fun i => if hi : i ∉ I then w (e.symm ⟨i, hi⟩) else 0

private theorem contDiff_delete {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) (r : ℕ∞ω) :
    ContDiff ℝ r (deleteCoords e) :=
  contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => ℝ) (e i).val)

private theorem contDiff_insert {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) (r : ℕ∞ω) :
    ContDiff ℝ r (insertZeros e) := by
  classical
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∉ I
  · simpa [insertZeros, hi] using (contDiff_apply ℝ (fun _ => ℝ) (e.symm ⟨i, hi⟩) :
      ContDiff ℝ r (fun w : Euclidean m => w (e.symm ⟨i, hi⟩)))
  · simpa [insertZeros, hi] using (contDiff_const : ContDiff ℝ r (fun _ : Euclidean m => (0 : ℝ)))

private theorem delete_insert {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) (w : Euclidean m) :
    deleteCoords e (insertZeros e w) = w := by
  classical
  funext i
  simp [deleteCoords, insertZeros, (e i).property]

private theorem insert_delete {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) {v : Euclidean n} (h : ∀ i ∈ I, v i = 0) :
    insertZeros e (deleteCoords e v) = v := by
  classical
  funext i
  by_cases hi : i ∈ I
  · simp [insertZeros, hi, h i hi]
  · simp [insertZeros, deleteCoords, hi]

private theorem slice_active {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    {j : ℕ} {c : CornerChart n M} (hc : c ∈ A) {p q : Stratum A j}
    (hp : p.val ∈ c.2.source) (hq : q.val ∈ c.2.source)
    (h : Specs.Geo06.CornerDepth.inactivePositive (c.2 p.val) (c.2 q.val)) :
    activeCoordinates (c.2 q.val) = activeCoordinates (c.2 p.val) := by
  apply Finset.eq_of_subset_of_card_le (active_subset h)
  change modelDepth (c.2 p.val) ≤ modelDepth (c.2 q.val)
  rw [← depth_eq_chart hr hA hc hp, ← depth_eq_chart hr hA hc hq, p.property, q.property]

theorem exists_stratumChart : exists_stratumChartType.{u} := by
  classical
  intro r n M _ hr A hA j c hc p hp e
  let I := activeCoordinates (c.2 p.val)
  let P : Set (Euclidean n) := {z | ∀ i : Fin n, i.val < c.1.val → i ∉ I → 0 < z i}
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp c.2.open_target
  let S : Set (Stratum A j) :=
    {q | q.val ∈ c.2.source ∧ Specs.Geo06.CornerDepth.inactivePositive (c.2 p.val) (c.2 q.val)}
  let T : Set (Orthant (n - j) 0) := {y | insertZeros e y.val ∈ W ∩ P}
  have hS : IsOpen S := by
    exact (c.2.continuousOn.isOpen_inter_preimage c.2.open_source
      ((isOpen_positive c.1 I).preimage continuous_subtype_val)).preimage continuous_subtype_val
  have hT : IsOpen T :=
    (hW.inter (isOpen_positive c.1 I)).preimage
      ((contDiff_insert e (0 : ℕ∞ω)).continuous.comp continuous_subtype_val)
  let f (q : Stratum A j) : Orthant (n - j) 0 :=
    ⟨deleteCoords e (c.2 q.val).val, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  have hIns (q : Stratum A j) (hq : q ∈ S) :
      insertZeros e (f q).val = (c.2 q.val).val :=
    insert_delete e (fun i hi => ((mem_active (c.2 q.val) i).mp
      (slice_active hr hA hc hp hq.1 hq.2 ▸ hi)).2)
  have hf : MapsTo f S T := by
    intro q hq
    change insertZeros e (f q).val ∈ W ∩ P
    rw [hIns q hq]
    exact ⟨(Set.ext_iff.mp hWeq (c.2 q.val)).mpr (c.2.map_source hq.1), hq.2⟩
  have hOrth (y : T) : insertZeros e y.val.val ∈ orthantSet n c.1 := by
    intro i hi
    by_cases h : i ∈ I
    · have h' : i ∈ activeCoordinates (c.2 p.val) := h
      simp [insertZeros, h']
    · exact le_of_lt (y.property.2 i hi h)
  let ins (y : T) : Orthant n c.1 := ⟨insertZeros e y.val.val, hOrth y⟩
  have hinsTarget (y : T) : ins y ∈ c.2.target :=
    (Set.ext_iff.mp hWeq (ins y)).mp y.property.1
  have hinsActive (y : T) : activeCoordinates (ins y) = I := by
    apply Finset.Subset.antisymm (active_subset (x := c.2 p.val) (y := ins y) y.property.2)
    intro i hi
    exact (mem_active (ins y) i).mpr ⟨((mem_active (c.2 p.val) i).mp hi).1, by
      simp [ins, insertZeros, hi]⟩
  let g (y : T) : Stratum A j :=
    ⟨c.2.symm (ins y), by
      rw [depth_eq_chart hr hA hc (c.2.map_target (hinsTarget y)), c.2.right_inv (hinsTarget y)]
      change (activeCoordinates (ins y)).card = j
      rw [hinsActive]
      exact (depth_eq_chart hr hA hc hp).symm.trans p.property⟩
  have hg (y : T) : g y ∈ S := by
    refine ⟨c.2.map_target (hinsTarget y), ?_⟩
    change Specs.Geo06.CornerDepth.inactivePositive (c.2 p.val) (c.2 (c.2.symm (ins y)))
    rw [c.2.right_inv (hinsTarget y)]
    exact y.property.2
  let gTotal (y : Orthant (n - j) 0) : Stratum A j := if hy : y ∈ T then g ⟨y, hy⟩ else p
  have hgTotal (y : T) : gTotal y.val = g y := dite_eq_left y.property
  have hfCont : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    exact (contDiff_delete e (0 : ℕ∞ω)).continuous.comp (continuous_subtype_val.comp
      (c.2.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx.1)).domRestrict)
  have hgCont : ContinuousOn gTotal T := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun y : T => gTotal y.val)
    simp only [hgTotal]
    apply Continuous.subtype_mk
    apply c.2.continuousOn_symm.comp_continuous (f := ins) _ hinsTarget
    exact ((contDiff_insert e (0 : ℕ∞ω)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hOrth
  let b : CornerChart (n - j) (Stratum A j) := ⟨0, {
    toFun := f
    invFun := gTotal
    source := S
    target := T
    map_source' := hf
    map_target' := fun y hy => by rw [hgTotal ⟨y, hy⟩]; exact hg ⟨y, hy⟩
    left_inv' := fun q hq => by
      rw [hgTotal ⟨f q, hf hq⟩]
      apply Subtype.ext
      have heq : ins ⟨f q, hf hq⟩ = c.2 q.val := Subtype.ext (hIns q hq)
      change c.2.symm (ins ⟨f q, hf hq⟩) = q.val
      rw [heq, c.2.left_inv hq.1]
    right_inv' := fun y hy => by
      rw [hgTotal ⟨y, hy⟩]
      apply Subtype.ext
      change deleteCoords e (c.2 (c.2.symm (ins ⟨y, hy⟩))).val = y.val
      rw [c.2.right_inv (hinsTarget ⟨y, hy⟩)]
      exact delete_insert e y.val
    open_source := hS
    open_target := hT
    continuousOn_toFun := hfCont
    continuousOn_invFun := hgCont }⟩
  exact ⟨b, rfl, rfl, ⟨hp, center_positive (c.2 p.val)⟩, fun _ _ _ => rfl⟩

private theorem stratum_transition {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    {j : ℕ} {b b' : CornerChart (n - j) (Stratum A j)}
    (hb : IsStratumChart A j b) (hb' : IsStratumChart A j b') :
    let t := b.2.symm.trans b'.2
    OrthantMapContDiffOn r t.source (fun z => t z.val) := by
  obtain ⟨_, c, p, hc, hp, e, hSource, hCoords⟩ := hb
  obtain ⟨_, d, _, hd, _, e', hSource', hCoords'⟩ := hb'
  let t := b.2.symm.trans b'.2
  let s := c.2.symm.trans d.2
  have sourceData {z : Orthant (n - j) b.1} (hz : z ∈ t.source) :
      (b.2.symm z).val ∈ c.2.source ∧ (b.2.symm z).val ∈ d.2.source ∧
      insertZeros e z.val = (c.2 (b.2.symm z).val).val := by
    let q := b.2.symm z
    have hq : q ∈ b.2.source := b.2.map_target hz.1
    have hq' : q ∈ b'.2.source := hz.2
    have hs : q.val ∈ c.2.source ∧
        Specs.Geo06.CornerDepth.inactivePositive (c.2 p.val) (c.2 q.val) := by
      rwa [hSource] at hq
    have hs' : q.val ∈ d.2.source := by
      rw [hSource'] at hq'
      exact hq'.1
    refine ⟨hs.1, hs', ?_⟩
    have hzEq : z.val = deleteCoords e (c.2 q.val).val := by
      funext i
      have h := hCoords q hq i
      change (b.2 (b.2.symm z)).val i = _ at h
      simpa only [b.2.right_inv hz.1, deleteCoords] using h
    have hActive := slice_active hr hA hc hp hs.1 hs.2
    rw [hzEq]
    exact insert_delete e (fun i hi => ((mem_active (c.2 q.val) i).mp (hActive ▸ hi)).2)
  change OrthantMapContDiffOn r t.source (fun z => t z.val)
  intro z
  have hz := sourceData z.property
  obtain ⟨U, hU, hzU, F, hF, hEq⟩ :=
    (hA.2 c hc d hd).1 ⟨c.2 (b.2.symm z.val).val, transition_source_mem c d hz.1 hz.2.1⟩
  have hI := contDiff_insert e (r : ℕ∞ω)
  have hD := contDiff_delete e' (r : ℕ∞ω)
  refine ⟨insertZeros e ⁻¹' U, hU.preimage hI.continuous, ?_,
    deleteCoords e' ∘ F ∘ insertZeros e, ?_, ?_⟩
  · change insertZeros e z.val.val ∈ U
    rwa [hz.2.2]
  · exact hD.comp_contDiffOn (hF.comp hI.contDiffOn (fun _ hy => hy))
  · intro w hw
    have hs := sourceData w.property
    change insertZeros e w.val.val ∈ U at hw
    rw [hs.2.2] at hw
    have hval := hEq ⟨c.2 (b.2.symm w.val).val, transition_source_mem c d hs.1 hs.2.1⟩ hw
    change F (c.2 (b.2.symm w.val).val).val = (s (c.2 (b.2.symm w.val).val)).val at hval
    rw [transition_apply c d hs.1] at hval
    change deleteCoords e' (F (insertZeros e w.val.val)) = (b'.2 (b.2.symm w.val)).val
    rw [hs.2.2, hval]
    funext i
    exact (hCoords' (b.2.symm w.val) w.property.2 i).symm

open private symm_transition from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds

theorem isCornerAtlas_stratum : isCornerAtlas_stratumType.{u} := by
  classical
  intro r n M _ hr A hA j
  constructor
  · intro p
    obtain ⟨c, hc, hp⟩ := hA.1 p.val
    let I := activeCoordinates (c.2 p.val)
    have hcard : I.card = j := (depth_eq_chart hr hA hc hp).symm.trans p.property
    have hcompl : Fintype.card {i : Fin n // i ∉ I} = n - j := by
      calc
        Fintype.card {i : Fin n // i ∉ I} = Iᶜ.card :=
          Fintype.card_of_subtype (Iᶜ) (by simp)
        _ = n - j := by simp [Finset.card_compl, hcard]
    let e : Fin (n - j) ≃ {i : Fin n // i ∉ I} := (Fintype.equivFinOfCardEq hcompl).symm
    obtain ⟨b, h0, hsource, hmem, hcoords⟩ := exists_stratumChart hr hA hc p hp e
    exact ⟨b, ⟨h0, c, p, hc, hp, e, hsource, hcoords⟩, hmem⟩
  · intro b hb b' hb'
    refine ⟨stratum_transition hr hA hb hb', ?_⟩
    rw [symm_transition]
    exact stratum_transition hr hA hb' hb

theorem stratum_manifold : stratum_manifoldType.{u} := by
  intro r n M _ _ _ hr A hA j
  obtain ⟨hm, hsub⟩ :=
    Geo06.CornerManifolds.maximalExtensionAt_isMaximal (isCornerAtlas_stratum hr hA j)
  have hsc : SecondCountableTopology (Stratum A j) :=
    TopologicalSpace.Subtype.secondCountableTopology {p | depth A p = j}
  exact ⟨⟨inferInstance, hsc, _, hm⟩, rfl, hsub⟩

end Geo06.CornerDepth
