import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import Mathlib.Analysis.Convex.Topology
import Batteries.Tactic.OpenPrivate

namespace Geo06.CornerInverseFunction

open Set Filter
open scoped Topology ContDiff
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open Specs.Geo06.CornerManifolds (orthantDerivative)

open private euclidean_inverse from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
open private orthantDerivative_mapsCone from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth
open private cone_equiv_depth from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry

private theorem convex_orthant (n : ℕ) (k : Fin (n + 1)) :
    Convex ℝ (orthantSet n k) := by
  change Convex ℝ (Set.pi {i : Fin n | i.val < k.val} (fun _ => Ici (0 : ℝ)))
  exact convex_pi (fun _ _ => convex_Ici 0)

private theorem mem_interior_orthant {n : ℕ} {k : Fin (n + 1)} {z : Euclidean n} :
    z ∈ interior (orthantSet n k) ↔ ∀ i : Fin n, i.val < k.val → 0 < z i := by
  change z ∈ interior (Set.pi {i : Fin n | i.val < k.val} (fun _ => Ici (0 : ℝ))) ↔ _
  rw [interior_pi_set (Set.toFinite _)]
  simp [Set.pi]

private theorem orthant_subset_closure_interior (n : ℕ) (k : Fin (n + 1)) :
    orthantSet n k ⊆ closure (interior (orthantSet n k)) := by
  have h : (interior (orthantSet n k)).Nonempty :=
    ⟨fun _ => 1, mem_interior_orthant.mpr (fun _ _ => zero_lt_one)⟩
  rw [(convex_orthant n k).closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

private theorem zero_depth_iff {n : ℕ} {k : Fin (n + 1)} (z : Orthant n k) :
    modelDepth z = 0 ↔ z.val ∈ interior (orthantSet n k) := by
  classical
  rw [modelDepth, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_interior_orthant]
  simp only [activeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  exact forall_congr' fun i => by
    constructor
    · intro h hi
      exact lt_of_le_of_ne (z.property i hi) (Ne.symm (h hi))
    · exact fun h hi => (h hi).ne'

/-- The interior image is relatively closed in the target interior because the
source boundary is sent into the target boundary. It fills the connected
interior of a small target ball, and the closed sector follows by density. -/
private theorem inverse_maps_orthant {n : ℕ} {k l : Fin (n + 1)}
    (j : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    {x : Euclidean n} (hx : x ∈ j.source) (hxK : x ∈ orthantSet n k)
    {B : Set (Euclidean n)} (hB : IsOpen B) (hcB : Convex ℝ B)
    (hBx : j x ∈ B) (hBsub : B ⊆ j.target)
    (hmap : ∀ w ∈ j.source, w ∈ orthantSet n k → j w ∈ orthantSet n l)
    (hbd : ∀ w ∈ j.source, w ∈ orthantSet n k →
      j w ∈ interior (orthantSet n l) → w ∈ interior (orthantSet n k)) :
    ∀ y ∈ B, y ∈ orthantSet n l → j.symm y ∈ orthantSet n k := by
  let K := orthantSet n k
  let L := orthantSet n l
  let W := B ∩ j.symm ⁻¹' interior K
  let P := B ∩ interior L
  have hW : IsOpen W :=
    (j.symm.continuousOn.mono hBsub).isOpen_inter_preimage hB isOpen_interior
  have hWL : W ⊆ L := by
    rintro y ⟨hyB, hyK⟩
    have hy := hBsub hyB
    simpa only [j.right_inv hy] using
      hmap (j.symm y) (j.map_target hy) (interior_subset hyK)
  have hWP : W ⊆ P := fun y hy => ⟨hy.1, interior_maximal hWL hW hy⟩
  have hWne : W.Nonempty := by
    have hs := j.isOpen_inter_preimage hB
    obtain ⟨w, hw, hwK⟩ := mem_closure_iff.mp (orthant_subset_closure_interior n k hxK)
      _ hs ⟨hx, hBx⟩
    exact ⟨j w, hw.2, by simpa only [mem_preimage, j.left_inv hw.1] using hwK⟩
  have hclosed : ∀ {y}, y ∈ B → y ∈ closure W → j.symm y ∈ K := by
    intro y hy hyW
    have ht := (j.symm.continuousAt (hBsub hy)).continuousWithinAt (s := W)
    have : (𝓝[W] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyW
    apply (SmoothManifolds.Corners.isClosed_orthantSet n k).mem_of_tendsto ht
    exact Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => interior_subset hz.2)
  have hPW : P ⊆ W := by
    apply (hcB.inter (convex_orthant n l).interior).isPreconnected.subset_of_closure_inter_subset hW
    · obtain ⟨y, hy⟩ := hWne
      exact ⟨y, hWP hy, hy⟩
    · rintro y ⟨hyW, hyB, hyL⟩
      have hyt := hBsub hyB
      refine ⟨hyB, hbd (j.symm y) (j.map_target hyt) (hclosed hyB hyW) ?_⟩
      simpa only [j.right_inv hyt] using hyL
  intro y hy hyL
  apply hclosed hy
  apply closure_mono hPW
  have hyn := hB.closure_inter (s := interior L)
    ⟨orthant_subset_closure_interior n l hyL, hy⟩
  simpa only [P, inter_comm] using hyn

/-- The derivatives of agreeing local ambient inverses are inverse cone
isomorphisms. The codimension of the cone lineality gives the depth. -/
private theorem depth_of_ambient_inverse {n : ℕ} {k l : Fin (n + 1)}
    {s : ℕ∞} (hs : 1 ≤ s)
    (j : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    (e : OpenPartialHomeomorph (Orthant n k) (Orthant n l))
    (hf : ContDiffOn ℝ s j j.source) (hg : ContDiffOn ℝ s j.symm j.target)
    (hfsub : ∀ z ∈ e.source, z.val ∈ j.source)
    (hgsub : ∀ z ∈ e.target, z.val ∈ j.target)
    (hfeq : ∀ z ∈ e.source, j z.val = (e z).val)
    (hgeq : ∀ z ∈ e.target, j.symm z.val = (e.symm z).val)
    (he : OrthantMapContDiffOn s e.source fun z => e z.val)
    (he' : OrthantMapContDiffOn s e.target fun z => e.symm z.val)
    {z : Orthant n k} (hz : z ∈ e.source) :
    modelDepth (e z) = modelDepth z := by
  have hs' : 1 ≤ (s : ℕ∞ω) := by exact_mod_cast hs
  have hs0 : (s : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hs').ne'
  have hzj := hfsub z hz
  have hzj' := j.map_source hzj
  let D := fderiv ℝ j z.val
  let D' := fderiv ℝ j.symm (j z.val)
  have hd := ((hf.contDiffAt (j.open_source.mem_nhds hzj)).differentiableAt hs0).hasFDerivAt
  have hd' := ((hg.contDiffAt (j.open_target.mem_nhds hzj')).differentiableAt hs0).hasFDerivAt
  have hleft : ∀ v, D' (D v) = v := by
    have heq : j.symm ∘ j =ᶠ[𝓝 z.val] (id : Euclidean n → Euclidean n) :=
      by
        filter_upwards [j.open_source.mem_nhds hzj] with w hw
        exact j.left_inv hw
    have hh := (hd'.comp z.val hd).congr_of_eventuallyEq heq.symm
    have hh' := hh.unique (hasFDerivAt_id z.val)
    exact fun v => DFunLike.congr_fun hh' v
  have hright : ∀ v, D (D' v) = v := by
    have heq : j ∘ j.symm =ᶠ[𝓝 (j z.val)] (id : Euclidean n → Euclidean n) :=
      by
        filter_upwards [j.open_target.mem_nhds hzj'] with w hw
        exact j.right_inv hw
    have hd₀ : HasFDerivAt (j : Euclidean n → Euclidean n) D (j.symm (j z.val)) :=
      (j.left_inv hzj).symm ▸ hd
    have hh := (hd₀.comp (j z.val) hd').congr_of_eventuallyEq heq.symm
    have hh' := hh.unique (hasFDerivAt_id (j z.val))
    exact fun v => DFunLike.congr_fun hh' v
  let E : Euclidean n ≃ₗ[ℝ] Euclidean n :=
    { D.toLinearMap with invFun := D', left_inv := hleft, right_inv := hright }
  have hcone := orthantDerivative_mapsCone hs e he hz
  have hcone' := orthantDerivative_mapsCone hs e.symm he' (e.map_source hz)
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv e.open_source hz
    j.open_source hzj hd.differentiableAt (fun w hw _ => hfeq w hw)] at hcone
  have hyj : (e z).val ∈ j.target := hgsub _ (e.map_source hz)
  have hdy : DifferentiableAt ℝ j.symm (e z).val := (hfeq z hz) ▸ hd'.differentiableAt
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv e.symm.open_source (e.map_source hz)
    j.open_target hyj hdy (fun w hw _ => hgeq w hw), ← hfeq z hz, e.left_inv hz] at hcone'
  symm
  apply cone_equiv_depth z (e z) E
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hcone hv
  · intro v hv
    exact ⟨D' v, hcone' hv, hright v⟩

theorem relative_inverse : Specs.Geo06.CornerInverseFunction.relative_inverseType := by
  classical
  intro n k l s hs U V hU hV f hf hfd x hx hb hJ
  have hs' : 1 ≤ (s : ℕ∞ω) := by exact_mod_cast hs
  have hs0 : (s : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hs').ne'
  rw [hU.nhdsWithin_eq hx] at hb
  obtain ⟨W₀, hW₀, hxW₀, g, hg, heq⟩ := hfd ⟨x, hx⟩
  obtain ⟨W₁, hW₁, hW₁x⟩ := mem_nhds_subtype (orthantSet n k) x _ |>.mp
    (hb.and (hU.mem_nhds hx))
  obtain ⟨W₂, hW₂sub, hW₂, hxW₂⟩ := mem_nhds_iff.mp hW₁
  have hlocal : ∀ z : Orthant n k, z.val ∈ W₂ →
      (0 < modelDepth z → 0 < modelDepth (f z)) ∧ z ∈ U :=
    fun z hz => hW₁x (hW₂sub hz)
  have hd := ((hg.contDiffAt (hW₀.mem_nhds hxW₀)).differentiableAt hs0).hasFDerivAt
  have hD : orthantDerivative U (fun z => (f z).val) x = fderiv ℝ g x.val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hU hx hW₀ hxW₀
      hd.differentiableAt (fun z hz hzW => heq ⟨z, hz⟩ hzW)
  obtain ⟨j₀, hxj₀, hj₀, hj₀'⟩ :=
    euclidean_inverse s hs g W₀ hW₀ hg x.val hxW₀ _ hd (hD ▸ hJ)
  let j := j₀.restrOpen (W₀ ∩ W₂) (hW₀.inter hW₂)
  have hxj : x.val ∈ j.source := ⟨hxj₀, hxW₀, hxW₂⟩
  have hj : (j : Euclidean n → Euclidean n) = g := hj₀
  have hjd : ContDiffOn ℝ s j j.source := by
    rw [hj]
    exact hg.mono (fun _ hz => hz.2.1)
  have hjd' : ContDiffOn ℝ s j.symm j.target := hj₀'.mono (fun _ hz => hz.1)
  have hju {z : Orthant n k} (hz : z.val ∈ j.source) : z ∈ U :=
    (hlocal z hz.2.2).2
  have hjeq {z : Orthant n k} (hz : z.val ∈ j.source) : j z.val = (f z).val := by
    rw [hj]
    exact heq ⟨z, hju hz⟩ hz.2.1
  have hjmap : ∀ w ∈ j.source, w ∈ orthantSet n k → j w ∈ orthantSet n l := by
    intro w hw hwK
    rw [hjeq (z := ⟨w, hwK⟩) hw]
    exact (f ⟨w, hwK⟩).property
  have hjbd : ∀ w ∈ j.source, w ∈ orthantSet n k →
      j w ∈ interior (orthantSet n l) → w ∈ interior (orthantSet n k) := by
    intro w hw hwK hwL
    let z : Orthant n k := ⟨w, hwK⟩
    rw [hjeq (z := z) hw, ← zero_depth_iff] at hwL
    apply (zero_depth_iff z).mp
    exact Nat.eq_zero_of_not_pos (fun h => (Nat.ne_of_gt ((hlocal z hw.2.2).1 h)) hwL)
  obtain ⟨T, hT, hTV⟩ := isOpen_induced_iff.mp hV
  have hfxT : (f x).val ∈ T := by
    change f x ∈ Subtype.val ⁻¹' T
    rw [hTV]
    exact hf hx
  have hxjT : j x.val ∈ j.target ∩ T := ⟨j.map_source hxj, hjeq hxj ▸ hfxT⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (j.open_target.inter hT) _ hxjT
  let B := Metric.ball (j x.val) r
  have hBx : j x.val ∈ B := Metric.mem_ball_self hr
  have hBtarget : B ⊆ j.target := fun _ hy => (hrsub hy).1
  have hinv := inverse_maps_orthant j hxj x.property Metric.isOpen_ball (convex_ball _ _)
    hBx hBtarget hjmap hjbd
  let inv : Orthant n l → Orthant n k := fun y =>
    if hy : y.val ∈ B then ⟨j.symm y.val, hinv y.val hy y.property⟩ else x
  have hinv_eq {y : Orthant n l} (hy : y.val ∈ B) :
      (inv y).val = j.symm y.val := by simp [inv, hy]
  let A := j.source ∩ j ⁻¹' B
  let e : OpenPartialHomeomorph (Orthant n k) (Orthant n l) :=
    { toFun := f
      invFun := inv
      source := Subtype.val ⁻¹' A
      target := Subtype.val ⁻¹' B
      map_source' := by
        intro z hz
        change (f z).val ∈ B
        rw [← hjeq hz.1]
        exact hz.2
      map_target' := by
        intro y hy
        change (inv y).val ∈ A
        rw [hinv_eq hy]
        exact ⟨j.map_target (hBtarget hy), by
          simpa only [mem_preimage, j.right_inv (hBtarget hy)] using hy⟩
      left_inv' := by
        intro z hz
        have hy : (f z).val ∈ B := hjeq hz.1 ▸ hz.2
        apply Subtype.ext
        rw [hinv_eq hy, ← hjeq hz.1, j.left_inv hz.1]
      right_inv' := by
        intro y hy
        apply Subtype.ext
        have hz : (inv y).val ∈ j.source := hinv_eq hy ▸ j.map_target (hBtarget hy)
        rw [← hjeq hz, hinv_eq hy, j.right_inv (hBtarget hy)]
      open_source := (j.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val
      open_target := Metric.isOpen_ball.preimage continuous_subtype_val
      continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        ((j.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h.1)).congr
          (fun _ h => (hjeq h.1).symm))
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        ((j.symm.continuousOn.comp continuous_subtype_val.continuousOn
          (fun _ h => hBtarget h)).congr (fun _ h => hinv_eq h)) }
  have hes {z : Orthant n k} (hz : z ∈ e.source) : z.val ∈ j.source := hz.1
  have het {y : Orthant n l} (hy : y ∈ e.target) : y.val ∈ j.target := hBtarget hy
  have hFeq : ∀ z ∈ e.source, j z.val = (e z).val := fun _ hz => hjeq (hes hz)
  have hGeq : ∀ y ∈ e.target, j.symm y.val = (e.symm y).val :=
    fun _ hy => (hinv_eq hy).symm
  have hF : OrthantMapContDiffOn s e.source (fun z => e z.val) := fun z =>
    ⟨j.source, j.open_source, hes z.property, j, hjd, fun w _ => hFeq w.val w.property⟩
  have hG : OrthantMapContDiffOn s e.target (fun z => e.symm z.val) := fun y =>
    ⟨j.target, j.open_target, het y.property, j.symm, hjd', fun w _ => hGeq w.val w.property⟩
  have hxe : x ∈ e.source := ⟨hxj, hBx⟩
  refine ⟨e, hxe, e.map_source hxe, fun _ hz => hju (hes hz), ?_, fun _ _ => rfl, hF, hG, ?_⟩
  · intro y hy
    rw [← hTV]
    exact (hrsub (show y.val ∈ B from hy)).2
  · intro z hz
    exact depth_of_ambient_inverse hs j e hjd hjd' (fun _ => hes) (fun _ => het)
      hFeq hGeq hF hG hz

end Geo06.CornerInverseFunction
