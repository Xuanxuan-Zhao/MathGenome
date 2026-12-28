import Mathlib.Topology.Connected.TotallyDisconnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Connected.LocallyConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandGlobal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPants
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCollarLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCrosscapJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSingleLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapStages

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCollarLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCrosscapJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandPants
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandSingleLocal
/-! Capping a smooth surface after attachment of a band (TOP02-5.10-A2).
First commute all unaffected disks past the attachment. The two resulting
surfaces are then related by a band meeting every boundary component of
its source. The final argument uses local models only at these components.
-/
noncomputable section
namespace JointTopology.Bands.Localization
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology
universe u
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}
  {P : Pushout W Y a} (R : Rounding P)

def touched (W : Body.{u} 2) (a : Wall 1 1 → W.X) : Set W.X :=
  {x | ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty}

abbrev Box := Rim 1 1 × Icc (0:ℝ) R.support × Icc (-R.support) R.support

def patch (p : Box R) : Rim 1 1 × leftHalf R.radius :=
  (p.1, ⟨(p.2.1.val,p.2.2.val),
    ⟨by rw [abs_of_nonneg p.2.1.property.1]; exact p.2.1.property.2.trans_lt R.small,
     (abs_le.mpr p.2.2.property).trans_lt R.small⟩, p.2.1.property.1⟩)

theorem patch_cont : Continuous (R.left ∘ patch R) := by
  apply R.leftProduct.1.continuous.comp
  unfold patch
  fun_prop

theorem patch_closed : IsClosed (range (R.left ∘ patch R)) := by
  let := W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  exact (isCompact_range (patch_cont R)).isClosed

lemma ray_boundary {a : Wall 1 1 → W.X} {P : Pushout W Y a} (R : Rounding P)
    {p : Rim 1 1 × leftHalf R.radius} (hp : R.left p ∈ boundary W.smooth) :
    R.left p ∈ touched W a := by
  have hr := R.pos.trans R.small
  let V := Ioo (-R.radius) R.radius
  let t : V := ⟨0,neg_neg_of_pos hr,hr⟩
  let g := fun s : V => (p.1,(⟨(0,s.val),⟨by simpa using hr,abs_lt.mpr s.property⟩,le_rfl⟩ :
    leftHalf R.radius))
  have co : Continuous g := by unfold g; fun_prop
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  refine ⟨range (R.left ∘ g),isPreconnected_range (R.leftProduct.1.continuous.comp co),
    ?_,?_,R.left (g t),mem_range_self t,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (R.leftFace _).mpr rfl
  · refine ⟨⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩,congrArg R.left ?_⟩
    exact Prod.ext rfl (Subtype.ext (Prod.ext ((R.leftFace p).mp hp).symm rfl))
  · let q : Rim 1 1 × quadrant R.radius :=
      (p.1,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩)
    have eq : P.old (R.left (g t)) = P.block (R.right q) :=
      (R.oldChart (g t)).trans (R.blockChart q).symm
    obtain ⟨v,hv,_⟩ := (P.meet _ _).mp eq
    exact ⟨v,hv⟩

theorem zone_subset {x : W.X} (hx : P.old x ∈ R.zone) :
    x ∈ range (R.left ∘ patch R) ∪ range a := by
  obtain ⟨⟨z,v⟩,hv,he⟩ := hx
  let p := R.change.symm v
  change p.val ∈ square R.support at hv
  have eq : R.chart (z,R.change p) = P.old x := by
    simpa [p] using he
  rcases le_or_gt 0 p.val.1 with h|h
  · let b : Box R := (z,⟨p.val.1,h,(le_abs_self _).trans hv.1.le⟩,
      ⟨p.val.2,abs_le.mp hv.2.le⟩)
    exact Or.inl ⟨b,P.oldEmb.injective ((R.oldChart (patch R b)).trans eq)⟩
  · let q : Rim 1 1 × quadrant R.radius :=
      (z,⟨p.val,p.property.1,h.le,p.property.2.resolve_left (not_le.mpr h)⟩)
    obtain ⟨w,hw,_⟩ := (P.meet x (R.right q)).mp (eq.symm.trans (R.blockChart q).symm)
    exact Or.inr ⟨w,hw⟩

variable (A : Attachment W Y a)

/-- An open region containing all unaffected boundary circles, with the original
smooth structure on its image under the pushout inclusion. -/
theorem unaffected_open :
    ∃ U : Set W.X, IsOpen U ∧ boundary W.smooth \ touched W a ⊆ U ∧
      Disjoint U (range a) ∧ Disjoint (A.old '' U) A.rounding.zone ∧
      ∀ x ∈ U, matchesAt (charts W.smooth) (charts Y.smooth) A.old x := by
  let K := range (A.rounding.left ∘ patch A.rounding)
  have := W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  have hc := (isCompact_range A.foot.2.2.1.continuous).isClosed
  refine ⟨(K ∪ range a)ᶜ, ((patch_closed A.rounding).union hc).isOpen_compl, ?_,
    disjoint_left.mpr (fun _ h h' => h (Or.inr h')), ?_, ?_⟩
  · rintro x ⟨hx,h⟩ (⟨p,rfl⟩|ha)
    · exact h (ray_boundary A.rounding hx)
    · exact h ⟨{x},isPreconnected_singleton,singleton_subset_iff.mpr hx,rfl,x,rfl,ha⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hz
    exact hx (zone_subset A.rounding hz)
  · exact fun x hx => A.original x (fun h => hx (zone_subset A.rounding h))
      (fun h => hx (Or.inr h))

theorem old_isOpen {U : Set W.X} (ho : IsOpen U) (ha : Disjoint U (range a)) :
    IsOpen (A.old '' U) := by
  rw [← A.quotientMap.isCoinducing.isOpen_preimage, isOpen_sum_iff]
  change IsOpen (A.old ⁻¹' (A.old '' U)) ∧ IsOpen (A.block ⁻¹' (A.old '' U))
  rw [preimage_image_eq _ A.oldEmb.injective]
  have he : A.block ⁻¹' (A.old '' U) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro p ⟨x,hx,he⟩
    obtain ⟨z,hz,_⟩ := (A.meet x p).mp he
    exact disjoint_left.mp ha hx ⟨z,hz⟩
  exact ⟨ho, he.symm ▸ isOpen_empty⟩

/-- The test for twisting only depends on the components containing the feet.
An embedding on these components suffices, even when the two ambient surfaces
have unrelated topology. -/
theorem untwisted_transfer {b : Wall 1 1 → Y.X} (ha : framed W a)
    (f : W.X → Y.X) (hf : ContinuousOn f (touched W a))
    (hi : InjOn f (touched W a)) (hb : MapsTo f (touched W a) (boundary Y.smooth))
    (he : ∀ z, f (a z) = b z) (h : Untwisted (W := W) a) :
    Untwisted (W := Y) b := by
  obtain ⟨y,s,hs,hbdy,hr⟩ := h
  let e : Sphere 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  have sub : s ⊆ touched W a := fun x hx =>
    ⟨s,hs,fun _ hm => (hbdy hm).1,hx,_,hr e,mem_range_self _⟩
  refine ⟨y,f '' s,hs.image _ (hf.mono sub),?_,fun x => ⟨_,hr x,he _⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨hb (sub hx),?_⟩
  rintro ⟨z,hz,hzx⟩
  have hz' : a z ∈ touched W a :=
    ⟨{a z},isPreconnected_singleton,singleton_subset_iff.mpr (ha.2.1 (mem_range_self z)),
      rfl,_,rfl,mem_range_self z⟩
  exact (hbdy hx).2 ⟨z,hz,hi hz' (sub hx) ((he z).trans hzx)⟩

variable {C D : Input.{u} 1}

theorem replacement (L : Joined C) (M : Joined D) (hc : Full C) (hd : Full D)
    (h : D.M = C.M) (hr : Disks C.N 2) (ha : Annuli D.N 1) :
    AnnulusReplacement D C L M := by
  obtain ⟨g,hg,bg⟩ := ha
  let E := Sphere 2 × unitInterval
  let f : E ≃ₜ Fin 1 × E :=
    ⟨⟨fun x => (0,x),Prod.snd,fun _ => rfl,fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩,
      continuous_const.prodMk continuous_id, continuous_snd⟩
  exact ⟨hc,hr,h,hd,f.trans g,hg 0,bg 0⟩

/-- It suffices to present the shared complement and identify the marked
disks. Any separation of the original markings is inherited by the new
presentation, with no restriction on the other components. -/
theorem replace_of_gluings {s : Set W.X}
    (L : Joined C) (M : Joined D) (hc : Full C) (hd : Full D)
    (h : D.M = C.M) (hr : Disks C.N 2) (ha : Annuli D.N 1)
    (e : W.X ≃ₜ L.space.Y) (he : IsDiffeomorphism W.smooth L.smooth e)
    (mark : e '' s = range L.space.j)
    (hy : Unchanged Y (resultBody M)) : Replace W Y s := by
  have H := replacement L M hc hd h hr ha
  refine ⟨C,D,L,M,e,he,mark,H,hy,?_⟩
  rintro ⟨x,hx,y,hy',hn⟩
  obtain ⟨v,hv⟩ := mark.subset (mem_image_of_mem e hx)
  obtain ⟨w,hw⟩ := mark.subset (mem_image_of_mem e hy')
  refine ⟨H,v,w,?_⟩
  rw [hv,hw]
  intro hm
  apply hn
  simpa using e.symm.continuous.mapsTo_connectedComponent _ hm

end JointTopology.Bands.Localization

namespace JointTopology.Bands.Localization
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1
open private recoverPlot diffeoOpen pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u

section Selection
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

/-- The clopen disk family whose image is definitionally the prescribed mark. -/
def incident : Stages.Choice C := by
  let s := {y | ∃ z x, L.space.i (b z) = L.space.j x ∧ y ∈ connectedComponent x}
  refine ⟨s,?_⟩
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace
    C.N.smooth.topologicalManifold
  have stable {x y : C.N.X} (hx : x ∈ s) (hy : y ∈ connectedComponent x) : y ∈ s := by
    obtain ⟨z,t,he,hm⟩ := hx
    exact ⟨z,t,he,by rwa [connectedComponent_eq hm]⟩
  rw [IsClopen, and_comm]
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (fun _ hy => stable hx hy)
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds
      (mem_connectedComponent (x := x))) ?_
    exact fun y hy h => hx (stable h (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent))

end Selection

section BandFamilies
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

/-- The complementary surface retains all the unaffected disks. -/
abbrev retained := Stages.retained L (incident L b)
abbrev oldInclusion := Stages.oldInclusion L (incident L b)
abbrev exposed := Stages.exposed L (incident L b)
abbrev OtherBase := Stages.OtherBase L (incident L b)
abbrev OtherDisks := Stages.OtherDisks L (incident L b)
abbrev otherLeft := Stages.otherLeft L (incident L b)
abbrev otherRight := Stages.otherRight L (incident L b)
abbrev otherInclusion := Stages.otherInclusion L (incident L b)

end BandFamilies

open Stages (diskPreconnected rimCoordinates restrictSmooth fullFace
  unionFace liftProduct product_restrict composeProduct)

section Count
open Cap.Polar
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)
  {n : ℕ} (M : Family C.N n)

lemma sameLabel {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {X : Type*} [TopologicalSpace X] (e : (Fin n × Z) ≃ₜ X) (x y : X) :
    y ∈ connectedComponent x ↔ (e.symm y).1 = (e.symm x).1 := by
  have iff : y ∈ connectedComponent x ↔ e.symm y ∈ connectedComponent (e.symm x) :=
    ⟨fun h => e.symm.continuous.mapsTo_connectedComponent x h,fun h => by
      simpa using e.continuous.mapsTo_connectedComponent _ h⟩
  rw [iff,← Prod.eta (e.symm x),connectedComponent_prod,
    connectedComponent_eq_singleton,PreconnectedSpace.connectedComponent_eq_univ]
  simp

lemma selected_labels (ha : framed C.M b)
    (e : (Fin n × U) ≃ₜ boundary C.M.smooth)
    (he : ∀ i z, L.space.i (e (i,z)).val = L.space.j (M.d (i,rimPoint z))) :
    ∃ l : Wall 1 1 → Fin n, Continuous l ∧
      (Same (W := C.M) b ↔ ∀ p q, l p = l q) ∧
      ∀ y, y ∈ Stages.selected L (incident L b) ↔ (M.d.symm y).1 ∈ range l := by
  let a : Wall 1 1 → boundary C.M.smooth :=
    codRestrict b _ (fun z => ha.2.1 (mem_range_self z))
  let l := Prod.fst ∘ e.symm ∘ a
  have ca : Continuous a := ha.2.2.1.continuous.codRestrict _
  refine ⟨l,continuous_fst.comp (e.symm.continuous.comp ca),?_,?_⟩
  · constructor
    · rintro ⟨s,hs,hb,hr⟩ p q
      have h : IsPreconnected (Subtype.val ⁻¹' s : Set (boundary C.M.smooth)) := by
        apply IsInducing.subtypeVal.isPreconnected_image.mp
        rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
      exact (sameLabel e (a q) (a p)).mp
        (h.subset_connectedComponent (hr (mem_range_self q)) (hr (mem_range_self p)))
    · intro h
      let p : Wall 1 1 := (⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,⟨0,by simp⟩)
      refine ⟨Subtype.val '' connectedComponent (a p),
        isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
        fun _ ⟨x,_,hx⟩ => hx ▸ x.property,?_⟩
      rintro _ ⟨z,rfl⟩
      exact ⟨a z,(sameLabel e _ _).mpr (h z p),rfl⟩
  · intro y
    let D := fun p => M.d (l p,rimPoint (e.symm (a p)).2)
    have meet (p) : L.space.i (b p) = L.space.j (D p) := by
      have h := he (e.symm (a p)).1 (e.symm (a p)).2
      rw [Prod.eta,e.apply_symm_apply] at h
      exact h
    have := diskPreconnected 2
    have label (p) : (M.d.symm (D p)).1 = l p := by simp [D]
    constructor
    · rintro ⟨w,⟨z,t,hz,hw⟩,heq⟩
      have ey : w = y := L.space.right.injective heq
      have et := L.space.right.injective (hz.symm.trans (meet z))
      subst w t
      exact ⟨z,(label z).symm.trans ((sameLabel M.d _ _).mp hw).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨y,⟨z,D z,meet z,(sameLabel M.d _ _).mpr (hz.symm.trans (label z).symm)⟩,rfl⟩
end Count

section Enumeration
open Cap.Polar Classical
variable {n : ℕ} {C : Input.{u} 1} (b : Wall 1 1 → C.M.X)

lemma labelEnumeration (l : Wall 1 1 → Fin n) (hl : Continuous l)
    (h : Same (W := C.M) b ↔ ∀ p q, l p = l q) :
    ∃ k : Fin (if Same (W := C.M) b then 1 else 2) → Fin n,
      Function.Injective k ∧ range k = range l := by
  let sign (a : ℝ) (ha : |a| = 1) : Sphere 1 :=
    ⟨EuclideanSpace.single 0 a,by simpa [Real.norm_eq_abs] using ha⟩
  let north := sign 1 (by simp)
  let south := sign (-1) (by simp)
  let o : Disk 1 := ⟨0,by simp⟩
  have cover (p : Wall 1 1) : l p = l (north,o) ∨ l p = l (south,o) := by
    have hv : EuclideanSpace.single 0 (p.1.val 0) = p.1.val := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hn : |p.1.val 0| = 1 := by
      simpa [Real.norm_eq_abs] using (congrArg norm hv).trans p.1.property
    have c : Continuous (fun t => l (p.1,t)) :=
      hl.comp (continuous_const.prodMk continuous_id)
    have eq : l p = l (p.1,o) := (diskPreconnected 1).constant c (x := p.2) (y := o)
    rw [eq]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with hp|hp
    · left
      have e : p.1 = north := Subtype.ext (hv.symm.trans (by rw [hp]))
      rw [e]
    · right
      have e : p.1 = south := Subtype.ext (hv.symm.trans (by rw [hp]))
      rw [e]
  by_cases hs : Same (W := C.M) b
  · rw [ite_eq_left hs]
    refine ⟨fun _ => l (north,o),fun _ _ _ => Subsingleton.elim _ _,?_⟩
    exact Subset.antisymm (range_subset_iff.mpr fun _ => mem_range_self _)
      (range_subset_iff.mpr fun p => ⟨0,h.mp hs _ p⟩)
  · rw [ite_eq_right hs]
    have hd := hs
    have ne : l (north,o) ≠ l (south,o) := by
      intro he
      apply hd
      apply h.mpr
      intro p q
      have H (z) : l z = l (south,o) := (cover z).elim (·.trans he) id
      exact (H p).trans (H q).symm
    let k := fun j : Fin 2 => if j = 0 then l (north,o) else l (south,o)
    refine ⟨k,?_,Subset.antisymm (range_subset_iff.mpr ?_) (range_subset_iff.mpr ?_)⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [k,ne,ne.symm]
    · intro j
      unfold k
      split <;> exact mem_range_self _
    · intro p
      rcases cover p with hp|hp
      · exact ⟨0,hp.symm⟩
      · exact ⟨1,hp.symm⟩

end Enumeration

open Classical Cap.Polar Stages in
/-- Split off just the affected caps. The old surface is realized with the
specified markings and a complement carrying exactly the old ambient plots. -/
theorem isolateCaps {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)
    (hc : Caps C) (ha : framed C.M b) :
    ∃ (S : Manifold 2 .halfSpace (retained L b)) (D : Input.{u} 1)
      (M : Joined D) (e : L.space.Y ≃ₜ M.space.Y),
      boundary S = exposed L b ∧
      (∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x) ∧
      IsSmoothEmbedding C.M.smooth S (oldInclusion L b) ∧
      Full D ∧ D.M = ⟨_,_,S⟩ ∧ Disks D.N (if Same (W := C.M) b then 1 else 2) ∧
      IsDiffeomorphism L.smooth M.smooth e ∧ e '' affected L b = range M.space.j := by
  obtain ⟨full,n,d,plots,bd⟩ := hc
  let F : Family C.N n := ⟨d,plots,bd⟩
  obtain ⟨v,hv⟩ := rimCoordinates L F full
  obtain ⟨l,hl,he,hm⟩ := selected_labels L b F ha v hv
  obtain ⟨k,hk,hkl⟩ := labelEnumeration b l hl he
  let c := incident L b
  obtain ⟨T,bt,ht,et⟩ := restrictSmooth C.A.smooth (bases_clopen L c).2
  obtain ⟨R,br,hr,er⟩ := restrictSmooth C.N.smooth (selected_clopen L c).2
  obtain ⟨S,bs,ms,es,hs⟩ := retained_smooth L c full (emptyRight L ⟨full,n,d,plots,bd⟩)
  have count := selectedFamily (selected L c) F k hk (by rw [hkl]; exact hm) br hr
  -- Both faces use the original left base restricted to the affected circles.
  let A : HandleData.Closed 1 := ⟨⟨_,_,T⟩,bases_closed L c bt⟩
  let W : Body 2 := ⟨_,_,S⟩
  let N : Body 2 := ⟨_,_,R⟩
  have leftRange := (cutLeft_range L c).trans bs.symm
  have rightRange := (cutRight_range L c full).trans br.symm
  obtain ⟨left,hl⟩ := fullFace (W := W) (A := A) (f := cutLeft L c)
    (((paramEmb et).comp (faceParam C.F)).comp (paramEmb hs)) leftRange
  obtain ⟨right,hg⟩ := fullFace (W := N) (A := A) (rightParam L c ht er) rightRange
  let J : Collar T W left.map :=
    ⟨C.L.width,C.L.pos,leftHalfCollar L c,
      fun x => by rw [hl]; exact congrArg (oldInclusion L b) (C.L.base x.val),
      fun p => by
        change leftHalfCollar L c p ∈ boundary S ↔ _
        rw [bs]
        exact (exposed_iff L c full _ (leftHalf_near L c p)).trans (C.L.inward _),
      leftProduct L c ht hs⟩
  let K : Collar T N right.map :=
    ⟨C.R.width,C.R.pos,rightHalfCollar L c,
      fun x => by rw [hg]; exact Subtype.ext (C.R.base (C.h x.val)),
      fun p => by
        change rightHalfCollar L c p ∈ boundary R ↔ _
        rw [br]
        exact C.R.inward (C.h p.1.val,p.2),
      rightProduct L c ht hr⟩
  have := L.space.compact
  have := C.cn
  have cn := isCompact_iff_compactSpace.mp (selected_clopen L c).1.isCompact
  let D : Input 1 := ⟨W,N,isCompact_iff_compactSpace.mp (retained_partition L c).1.isCompact,
    cn,A,A,left,right,J,K,id,identitySmooth T,id,identitySmooth T,fun _ => rfl,fun _ => rfl⟩
  -- Retain the actual inclusion of the disks, so its range is exactly the mark.
  have seam := seamProduct L c ht
  let Z : Space D := {
    Y := L.space.Y
    compact := L.space.compact
    hausdorff := L.space.hausdorff
    countable := L.space.countable
    i := Subtype.val
    j := diskInclusion L c
    left := IsEmbedding.subtypeVal
    right := L.space.right.comp IsEmbedding.subtypeVal
    meet := by
      intro x y
      change _ ↔ ∃ z, left.map z = x ∧ right.map z = y
      rw [hl,hg]
      exact cutMeet L c x y
    quotient := retained_quotient L c
    seam := L.space.seam ∘ Prod.map Subtype.val id
    patch := seam.1
    minus := fun z hz => L.space.minus (z.1.val,z.2) hz
    plus := fun z hz => L.space.plus (z.1.val,z.2) hz }
  let M : Joined D := ⟨Z,L.kind,L.smooth,L.closed,es,
    ((paramEmb er).comp (paramEmb L.right)).embedding,seam⟩
  exact ⟨S,D,M,Homeomorph.refl _,bs,ms,hs,
    ⟨(congrArg range hl).trans leftRange,(congrArg range hg).trans rightRange⟩,rfl,count,
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩,
    (image_id _).trans (disk_range L c).symm⟩

section Markings
open Cap.Polar
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

/-- Two old boundary points lie on one circle exactly when their incident
cap points lie in one component of the disk family. -/
lemma rimComponents (hc : Caps C) :
    ∃ r : boundary C.M.smooth → C.N.X,
      (∀ x, L.space.i x.val = L.space.j (r x)) ∧
      ∀ x y, y ∈ connectedComponent x ↔ r y ∈ connectedComponent (r x) := by
  obtain ⟨full,n,d,plots,bd⟩ := hc
  let F : Family C.N n := ⟨d,plots,bd⟩
  obtain ⟨e,he⟩ := rimCoordinates L F full
  let r := fun x => d ((e.symm x).1,rimPoint (e.symm x).2)
  refine ⟨r,?_,?_⟩
  · intro x
    have h := he (e.symm x).1 (e.symm x).2
    rw [Prod.eta,e.apply_symm_apply] at h
    exact h
  · intro x y
    have := diskPreconnected 2
    rw [sameLabel e x y,sameLabel d (r x) (r y)]
    simp [r]

lemma exposed_old (hc : Caps C) (ha : framed C.M b) :
    oldInclusion L b ⁻¹' exposed L b = touched C.M b := by
  obtain ⟨r,hr,eq⟩ := rimComponents L hc
  let a : Wall 1 1 → boundary C.M.smooth :=
    codRestrict b _ (fun z => ha.2.1 (mem_range_self z))
  ext x
  change L.space.i x ∈ affected L b ↔ _
  constructor
  · rintro ⟨y,⟨p,z,hz,hy⟩,he⟩
    obtain ⟨t,ht,_⟩ := (L.space.meet x y).mp he.symm
    let w : boundary C.M.smooth := ⟨x,hc.1.1.subset ⟨t,ht⟩⟩
    have hw : y = r w := L.space.right.injective (he.trans (hr w))
    have hp : z = r (a p) := L.space.right.injective (hz.symm.trans (hr (a p)))
    rw [hw,hp] at hy
    exact ⟨Subtype.val '' connectedComponent (a p),
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      fun _ ⟨v,_,hv⟩ => hv ▸ v.property,⟨w,(eq _ _).mpr hy,rfl⟩,b p,
      ⟨a p,mem_connectedComponent,rfl⟩,mem_range_self _⟩
  · rintro ⟨s,hs,hb,hx,_,hp,p,rfl⟩
    have h : IsPreconnected (Subtype.val ⁻¹' s : Set (boundary C.M.smooth)) := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
    let w : boundary C.M.smooth := ⟨x,hb hx⟩
    have hw : w ∈ connectedComponent (a p) := h.subset_connectedComponent hp hx
    exact ⟨r w,⟨p,r (a p),hr (a p),(eq _ _).mp hw⟩,(hr w).symm⟩

lemma exposed_image (hc : Caps C) (ha : framed C.M b) :
    oldInclusion L b '' touched C.M b = exposed L b := by
  rw [← exposed_old L b hc ha]
  exact image_preimage_eq_of_subset ((Stages.exposed_subset L (incident L b)).trans (Stages.nearOld_subset L (incident L b)))

variable {S : Manifold 2 .halfSpace (retained L b)}

lemma retained_framed (hc : Caps C) (ha : framed C.M b) (bs : boundary S = exposed L b)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b)) :
    framed (⟨_,_,S⟩ : Body 2) (oldInclusion L b ∘ b) := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  refine ⟨ha.1,?_,hi.comp ha.2.2.1,?_⟩
  · change range (oldInclusion L b ∘ b) ⊆ boundary S
    rw [bs,← exposed_image L b hc ha,range_comp]
    apply image_mono
    exact fun x hx => ⟨{x},isPreconnected_singleton,singleton_subset_iff.mpr
      (ha.2.1 hx),rfl,x,rfl,hx⟩
  · intro z k s g x hx
    exact (ha.2.2.2 _ k s g x hx).trans ⟨smoothPlots hs.1,recoverPlot hi hs⟩

lemma retained_same (hc : Caps C) (ha : framed C.M b) (bs : boundary S = exposed L b) :
    Same (W := ⟨_,_,S⟩) (oldInclusion L b ∘ b) ↔ Same (W := C.M) b := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  constructor
  · rintro ⟨s,hs,hb,hr⟩
    have sub : s ⊆ exposed L b := hb.trans bs.subset
    have h := sub.trans ((Stages.exposed_subset L (incident L b)).trans (Stages.nearOld_subset L (incident L b)))
    refine ⟨oldInclusion L b ⁻¹' s,hi.isInducing.isPreconnected_image.mp
      (by rwa [image_preimage_eq_of_subset h]),?_,?_⟩
    · intro x hx
      exact (Stages.exposed_iff L (incident L b) hc.1 x (Stages.exposed_subset L (incident L b) (sub hx))).mp (sub hx)
    · rintro _ ⟨p,rfl⟩
      exact hr (mem_range_self p)
  · rintro ⟨s,hs,hb,hr⟩
    refine ⟨oldInclusion L b '' s,hs.image _ hi.continuous.continuousOn,?_,?_⟩
    · change _ ⊆ boundary S
      rw [bs,← exposed_image L b hc ha]
      apply image_mono
      let p : Wall 1 1 := (⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,⟨0,by simp⟩)
      exact fun x hx => ⟨s,hs,hb,hx,b p,hr (mem_range_self _),mem_range_self _⟩
    · rw [range_comp]
      exact image_mono hr

lemma retained_untwisted (hc : Caps C) (ha : framed C.M b) (bs : boundary S = exposed L b) :
    Untwisted (W := ⟨_,_,S⟩) (oldInclusion L b ∘ b) ↔ Untwisted (W := C.M) b := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  constructor
  · rintro ⟨y,s,hs,hb,hr⟩
    have sub : s ⊆ exposed L b := fun _ hx => bs.subset (hb hx).1
    have h := sub.trans ((Stages.exposed_subset L (incident L b)).trans (Stages.nearOld_subset L (incident L b)))
    refine ⟨y,oldInclusion L b ⁻¹' s,hi.isInducing.isPreconnected_image.mp
      (by rwa [image_preimage_eq_of_subset h]),?_,hr⟩
    intro x hx
    refine ⟨(Stages.exposed_iff L (incident L b) hc.1 x (Stages.exposed_subset L (incident L b) (sub hx))).mp (sub hx),?_⟩
    rintro ⟨p,hp,rfl⟩
    exact (hb hx).2 ⟨p,hp,rfl⟩
  · apply untwisted_transfer ha _ hi.continuous.continuousOn hi.injective.injOn _ (fun _ => rfl)
    exact mapsTo_iff_image_subset.mpr ((exposed_image L b hc ha).trans bs.symm).subset
end Markings

section Boundary
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

/-- An embedding that identifies the plots on an open region respects
the intrinsic boundary there. Both open restrictions have induced plots. -/
lemma open_boundary {f : W.X → Y.X} (hf : IsEmbedding f) {U : Set W.X}
    (hu : IsOpen U) (hv : IsOpen (f '' U))
    (hm : ∀ x ∈ U, matchesAt (charts W.smooth) (charts Y.smooth) f x)
    {x : W.X} (hx : x ∈ U) :
    f x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  obtain ⟨S,bs,hs,_⟩ := restrictSmooth W.smooth hu
  obtain ⟨T,bt,ht,_⟩ := restrictSmooth Y.smooth hv
  let g : U → (f '' U) := fun y => ⟨f y.val,mem_image_of_mem _ y.property⟩
  have eg : IsEmbedding g := (hf.comp IsEmbedding.subtypeVal).codRestrict _ _
  have sur : Function.Surjective g := by
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  let e := eg.isOpenEmbedding_of_surjective sur
  let H : U ≃ₜ (f '' U) := (Equiv.ofBijective g ⟨eg.injective,sur⟩).toHomeomorphOfContinuousOpen eg.continuous e.isOpenMap
  have m : ∀ y, matchesAt (charts S) (charts T) H y := by
    intro y k s p z _
    exact (hs _ k s p z rfl).trans ((hm _ (p z).property k s (Subtype.val ∘ p) z rfl).trans
      (ht _ k s (H ∘ p) z rfl).symm)
  have mi : ∀ y, matchesAt (charts T) (charts S) H.symm y := by
    intro y k s p z _
    have h := m _ k s (H.symm ∘ p) z rfl
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
    exact h.symm
  have h := diffeomorph_boundary_iff S T ⟨H.toEquiv,smoothOfMatches H.continuous m,
    smoothOfMatches H.symm.continuous mi⟩ ⟨x,hx⟩
  change H ⟨x,hx⟩ ∈ boundary T ↔ (⟨x,hx⟩ : U) ∈ boundary S at h
  rw [bs,bt] at h
  exact h

theorem unaffected_boundary (A : Attachment W Y a)
    {x : W.X} (hx : x ∈ boundary W.smooth) (hn : x ∉ touched W a) :
    A.old x ∈ boundary Y.smooth := by
  obtain ⟨U,ho,hs,hd,_,hm⟩ := unaffected_open A
  exact (open_boundary (W := W) (Y := Y) A.oldEmb ho (old_isOpen A ho hd) hm
    (hs ⟨hx,hn⟩)).mpr hx
end Boundary

section Outgoing
variable {C D : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

include L in
/-- The other incoming circles are transported onto a clopen part of the
outgoing boundary, so they can be filled independently of the local surgery. -/
theorem untouched_clopen (hc : Caps C) (A : Attachment C.M D.M b) :
    IsClopen (Subtype.val ⁻¹' (A.old '' (boundary C.M.smooth \ touched C.M b))
      : Set (boundary D.M.smooth)) := by
  have ht := C.M.smooth.topologicalManifold.hausdorff
  have ht' := D.M.smooth.topologicalManifold.hausdorff
  have := C.cn
  have := L.space.hausdorff
  have ex : boundary C.M.smooth \ touched C.M b =
      L.space.i ⁻¹' (L.space.j '' (Stages.selected L (incident L b))ᶜ) := by
    ext x
    rw [← exposed_old L b hc A.foot]
    constructor
    · rintro ⟨hx,hn⟩
      obtain ⟨z,rfl⟩ := hc.1.1.symm.subset hx
      have eq := (L.space.meet _ _).mpr ⟨z,rfl,rfl⟩
      exact ⟨_,fun h => hn (show L.space.i (C.F.map z) ∈ affected L b by rw [eq]; exact h),eq.symm⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨z,hz,_⟩ := (L.space.meet _ _).mp h.symm
      refine ⟨hc.1.1.subset ⟨z,hz⟩,?_⟩
      change L.space.i x ∉ affected L b
      rw [← h]; exact hy
  obtain ⟨U,ho,hs,hd,_,hm⟩ := unaffected_open A
  let V := U ∩ (L.space.i ⁻¹' affected L b)ᶜ
  have hv : IsOpen V := ho.inter
    (((Stages.retained_partition L (incident L b)).2.1.preimage L.space.left.continuous).isOpen_compl)
  have dv := hd.mono_left (show V ⊆ U from inter_subset_left)
  have eq : (Subtype.val ⁻¹' (A.old '' (boundary C.M.smooth \ touched C.M b))
      : Set (boundary D.M.smooth)) = Subtype.val ⁻¹' (A.old '' V) := by
    ext y
    constructor
    · refine fun h => image_mono (show boundary C.M.smooth \ touched C.M b ⊆ V from ?_) h
      intro x hx
      exact ⟨hs hx,fun h => hx.2 ((exposed_old L b hc A.foot).subset h)⟩
    · rintro ⟨x,hx,hxy⟩
      have hbd := (open_boundary (W := C.M) (Y := D.M) A.oldEmb ho
        (old_isOpen A ho hd) hm hx.1).mp (hxy.symm ▸ y.property)
      refine ⟨x,⟨hbd,?_⟩,hxy⟩
      exact fun h => hx.2 ((exposed_old L b hc A.foot).symm.subset h)
  constructor
  · have := C.cm
    rw [ex]
    have hcl := ((Stages.selected_clopen L (incident L b)).2.isClosed_compl.isCompact.image
      L.space.right.continuous).isClosed.preimage L.space.left.continuous
    exact (hcl.isCompact.image A.oldEmb.continuous).isClosed.preimage continuous_subtype_val
  · rw [eq]
    exact (old_isOpen A hv dv).preimage continuous_subtype_val
end Outgoing

section Transport
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}
    (A : Attachment W Y a) {B : HandleData.Closed.{u} 1} {i : B.X → W.X}

lemma pushFaceParam (hi : Param B.smooth W.smooth i)
    (hu : range i ⊆ boundary W.smooth \ touched W a) :
    Param B.smooth Y.smooth (A.old ∘ i) := by
  obtain ⟨U,ho,hs,_,_,hm⟩ := unaffected_open A
  obtain ⟨T,_,ht,et⟩ := restrictSmooth W.smooth ho
  let j := codRestrict i U (fun x => hs (hu (mem_range_self x)))
  have cj : Continuous j :=
    (continuous_iff_continuousAt.mpr fun x => (hi.sm x).1).codRestrict _
  have h := (paramEmb et).lift (f := j) hi cj
  have emb := A.oldEmb.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ U))
  have m : ∀ x, matchesAt (charts T) (charts Y.smooth) (A.old ∘ Subtype.val) x := by
    intro x k s p z _
    exact (ht _ k s p z rfl).trans (hm _ (p z).property k s (Subtype.val ∘ p) z rfl)
  exact h.comp (paramEmb (embeddingOfMatches emb (smoothOfMatches emb.continuous m) m))

/-- Use a common shortened collar on all the untouched circles, with
literally the same time variable on the old and new surfaces. -/
lemma pushCollar (J : Collar B.smooth W i)
    (hu : range i ⊆ boundary W.smooth \ touched W a) :
    ∃ K : Collar B.smooth W i,
      (∀ p, ∃ q : Ico (0:ℝ) J.width, q.val = p.2.val ∧ K.j p = J.j (p.1,q)) ∧
      (∀ p, A.old (K.j p) ∈ boundary Y.smooth ↔ p.2.val = 0) ∧
      openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts Y.smooth)
        (A.old ∘ K.j) := by
  have := B.closed.1
  obtain ⟨U,ho,hs,hd,_,hm⟩ := unaffected_open A
  obtain ⟨r,hr,h⟩ := DCollar.shorten (X := B.toBody) J ho (hu.trans hs)
  obtain ⟨K,_,hk,eq⟩ := h r hr le_rfl
  refine ⟨K,eq,fun p => (open_boundary (W := W) (Y := Y) A.oldEmb ho
    (old_isOpen A ho hd) hm (hk (mem_range_self p))).trans (K.inward _),
    ⟨A.oldEmb.comp K.product.1.isEmbedding,?_⟩,?_⟩
  · rw [range_comp]
    exact old_isOpen A K.product.1.isOpen_range (hd.mono_left hk)
  · intro x k s f z _
    exact (K.product.2 _ k s f z rfl).trans
      (hm _ (hk (mem_range_self (f z))) k s (K.j ∘ f) z rfl)

end Transport

section Other
variable {C D : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

lemma otherLeft_range (hc : Caps C) (ha : framed C.M b) :
    range (otherLeft L b) = boundary C.M.smooth \ touched C.M b := by
  rw [← exposed_old L b hc ha,← hc.1.1]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨mem_range_self z.val,?_⟩
    change L.space.i (C.F.map z.val) ∉ affected L b
    rw [(L.space.meet _ _).mpr ⟨z.val,rfl,rfl⟩]
    exact z.property
  · rintro ⟨⟨z,rfl⟩,hz⟩
    change L.space.i (C.F.map z) ∉ affected L b at hz
    rw [(L.space.meet _ _).mpr ⟨z,rfl,rfl⟩] at hz
    exact ⟨⟨z,hz⟩,rfl⟩

/-- Data of a partial capping after attachment, with prescribed old maps
on the base and both collar halves. -/
structure OtherCaps (A : Attachment C.M D.M b) where
  T : Manifold 1 C.A.kind (OtherBase L b)
  closed : IsClosedManifold T
  plots : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x
  R : Manifold 2 C.N.kind (OtherDisks L b)
  disks : ∀ x, matchesAt (charts R) (charts C.N.smooth) Subtype.val x
  bd : boundary R = Subtype.val ⁻¹' boundary C.N.smooth
  left : Face D.M ⟨⟨_,_,T⟩,closed⟩
  right : Face ⟨_,_,R⟩ ⟨⟨_,_,T⟩,closed⟩
  onLeft : left.map = A.old ∘ otherLeft L b
  onRight : right.map = otherRight L b
  J : Collar T C.M (otherLeft L b)
  germ : ∀ p, ∃ q : Ico (0:ℝ) C.L.width, q.val = p.2.val ∧ J.j p = C.L.j (p.1.val,q)
  inward : ∀ p, A.old (J.j p) ∈ boundary D.M.smooth ↔ p.2.val = 0
  product : openProduct (pair (charts T) (ambient Subtype.val)) (charts D.M.smooth) (A.old ∘ J.j)
  capProduct : openProduct (pair (charts T) (ambient Subtype.val)) (charts R) (Stages.otherCollar L (incident L b))

theorem otherCaps (hc : Caps C) (A : Attachment C.M D.M b) :
    Nonempty (OtherCaps L b A) := by
  have := C.A.closed.1
  obtain ⟨T,bt,ht,et⟩ := restrictSmooth C.A.smooth (Stages.bases_clopen L (incident L b)).compl.2
  obtain ⟨R,br,hr,er⟩ := restrictSmooth C.N.smooth (Stages.selected_clopen L (incident L b)).compl.2
  have ct : IsClosedManifold T := by
    refine ⟨isCompact_iff_compactSpace.mp (Stages.bases_clopen L (incident L b)).compl.1.isCompact,?_⟩
    unfold IsBoundaryless
    rw [bt,C.A.closed.2]
    rfl
  let B : HandleData.Closed 1 := ⟨⟨_,_,T⟩,ct⟩
  have p : openProduct (charts T) (charts C.A.smooth) Subtype.val :=
    ⟨(Stages.bases_clopen L (incident L b)).compl.2.isOpenEmbedding_subtypeVal,ht⟩
  have q : openProduct (charts T) (charts C.B.smooth) (C.h ∘ Subtype.val) :=
    composeProduct p ⟨diffeoOpen C.diffeo,fun _ _ _ g x _ => diffeoPlots C.diffeo g x⟩
  have pf : Param T C.M.smooth (otherLeft L b) := (paramEmb et).comp (faceParam C.F)
  have rg := otherLeft_range L b hc A.foot
  have pj := pushFaceParam (B := B) A pf rg.subset
  obtain ⟨F,hF⟩ := unionFace (B := B) (W := D.M) pj (by
    rw [range_comp,rg]
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
    exact unaffected_boundary A hx hn) (by rw [range_comp,rg]; exact untouched_clopen L b hc A)
  have hp := (paramEmb (embeddingOfMatches q.1.isEmbedding
    (smoothOfMatches q.1.continuous q.2) q.2)).comp (faceParam C.G)
  have pg : Param T R (otherRight L b) := (paramEmb er).lift (f := otherRight L b) hp
    (IsInducing.subtypeVal.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x => (hp.sm x).1))
  obtain ⟨G,hG⟩ := fullFace (W := ⟨_,_,R⟩) (A := B) pg ((Stages.otherRight_range L (incident L b) hc.1).trans br.symm)
  let J : Collar T C.M (otherLeft L b) :=
    ⟨C.L.width,C.L.pos,C.L.j ∘ Prod.map Subtype.val id,fun x => C.L.base x.val,
      fun x => C.L.inward _,product_restrict (B := C.A) p C.L⟩
  obtain ⟨K,hK,hb,hp'⟩ := pushCollar (B := B) A J rg.subset
  exact ⟨⟨T,ct,ht,R,hr,br,F,G,hF,hG,K,hK,hb,hp',
    liftProduct (V := ⟨_,_,R⟩) (W := C.N) (g := Stages.otherCollar L (incident L b))
      IsEmbedding.subtypeVal hr (product_restrict (B := C.B) q C.R)⟩⟩
end Other

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A)

def input : Input.{u} 1 := by
  have := C.cn
  let cn : CompactSpace (OtherDisks L b) :=
    isCompact_iff_compactSpace.mp (Stages.selected_clopen L (incident L b)).compl.1.isCompact
  let B : HandleData.Closed 1 := ⟨⟨_,_,H.T⟩,H.closed⟩
  let N : Body 2 := ⟨_,_,H.R⟩
  let J : Collar B.smooth D.M H.left.map := {
    width := H.J.width
    pos := H.J.pos
    j := A.old ∘ H.J.j
    base := by
      intro z
      rw [H.onLeft]
      exact congrArg A.old (H.J.base z)
    inward := H.inward
    product := H.product }
  let K : Collar B.smooth N H.right.map := {
    width := C.R.width
    pos := C.R.pos
    j := Stages.otherCollar L (incident L b)
    base := by
      intro z
      rw [H.onRight]
      exact Subtype.ext (C.R.base (C.h z.val))
    inward := by
      intro p
      change Stages.otherCollar L (incident L b) p ∈ boundary H.R ↔ _
      rw [H.bd]
      exact C.R.inward (C.h p.1.val,p.2)
    product := H.capProduct }
  exact ⟨D.M,N,D.cm,cn,B,B,H.left,H.right,J,K,id,identitySmooth H.T,id,
    identitySmooth H.T,fun _ => rfl,fun _ => rfl⟩

/-- The unused disks form a partial capping of the output, including
when the clopen family of unused disks is empty. -/
theorem outgoing (hc : Caps C) (Z : Space H.input) :
    ∃ (k : ModelKind) (S : Manifold 2 k Z.Y),
      PartialCap H.input Z S ∧
      boundary S = Z.i '' (boundary D.M.smooth \
        A.old '' (boundary C.M.smooth \ touched C.M b)) := by
  obtain ⟨k,S,hi,hj,_,_,hz,bd,_⟩ := DGlue.glue H.input Z
  obtain ⟨n,hn⟩ := hc.2
  have disks := disksOfClopen C.N n hn _ (Stages.selected_clopen L (incident L b)).compl
    H.R H.disks H.bd
  have hl : range H.input.F.map = A.old '' (boundary C.M.smooth \ touched C.M b) := by
    change range H.left.map = _
    rw [H.onLeft,range_comp,otherLeft_range L b hc A.foot]
  have hr : range H.input.G.map = boundary H.input.N.smooth := by
    change range H.right.map = boundary H.R
    rw [H.onRight,Stages.otherRight_range L (incident L b) hc.1,H.bd]
  rw [hr,sdiff_self,image_empty,union_empty] at bd
  refine ⟨k,S,⟨disks,hr,hi,hj,hz,bd⟩,?_⟩
  rw [hl] at bd
  exact bd

end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b}

variable (H : OtherCaps L b A) (Z : Space H.input)

lemma newMeet (x : D.M.X) (y : OtherDisks L b) :
    Z.i x = Z.j y ↔ ∃ z, A.old (otherLeft L b z) = x ∧ otherRight L b z = y := by
  refine (Z.meet x y).trans ?_
  change (∃ z, H.left.map z = x ∧ H.right.map z = y) ↔ _
  rw [H.onLeft,H.onRight]
  rfl

lemma descend :
    ∃ f : retained L b → Z.Y, IsEmbedding f ∧
      (∀ x, f (oldInclusion L b x) = Z.i (A.old x)) ∧
      (∀ y, f (otherInclusion L b y) = Z.j y) := by
  let q := Sum.elim (oldInclusion L b) (otherInclusion L b)
  let p : C.M.X ⊕ OtherDisks L b → Z.Y := Sum.elim (Z.i ∘ A.old) Z.j
  have hq : IsQuotientMap q := Stages.otherQuotient L (incident L b)
  have hp : Continuous p := (Z.left.continuous.comp A.oldEmb.continuous).sumElim Z.right.continuous
  have cross (x : C.M.X) (y : OtherDisks L b) :
      q (Sum.inl x) = q (Sum.inr y) ↔ p (Sum.inl x) = p (Sum.inr y) := by
    change oldInclusion L b x = otherInclusion L b y ↔ Z.i (A.old x) = Z.j y
    rw [Stages.otherMeet L (incident L b),newMeet]
    simp only [A.oldEmb.injective.eq_iff]
  have eq (x y) : q x = q y ↔ p x = p y := by
    rcases x with x|x <;> rcases y with y|y
    · have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
      exact hi.injective.eq_iff.trans (Z.left.injective.comp A.oldEmb.injective).eq_iff.symm
    · exact cross x y
    · exact eq_comm.trans ((cross y x).trans eq_comm)
    · have hi : Function.Injective (otherInclusion L b) := fun _ _ h =>
        Subtype.ext (L.space.right.injective (congrArg Subtype.val h))
      exact hi.eq_iff.trans Z.right.injective.eq_iff.symm
  let f := p ∘ Function.surjInv hq.surjective
  have comp (x) : f (q x) = p x := (eq _ _).mp (Function.surjInv_eq hq.surjective (q x))
  have co : Continuous f := hq.continuous_iff.mpr (by
    rw [show f ∘ q = p from funext comp]; exact hp)
  have inj : Function.Injective f := by
    intro x y
    obtain ⟨v,rfl⟩ := hq.surjective x
    obtain ⟨w,rfl⟩ := hq.surjective y
    rw [comp,comp]
    exact (eq _ _).mpr
  have := Z.hausdorff
  have := L.space.compact
  have : CompactSpace (retained L b) :=
    isCompact_iff_compactSpace.mp (Stages.retained_partition L (incident L b)).1.isCompact
  exact ⟨f,(co.isClosedEmbedding inj).isEmbedding,fun x => comp (.inl x),fun y => comp (.inr y)⟩

end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)

/-- Attaching the band and filling the unaffected circles commute as
topological pushouts, with both inclusions fixed on their summands. -/
theorem pushout {S : Manifold 2 .halfSpace (retained L b)}
    {k : ModelKind} {T : Manifold 2 k Z.Y} :
    ∃ P : Pushout ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b),
      (∀ x, P.old (oldInclusion L b x) = Z.i (A.old x)) ∧
      (∀ y, P.old (otherInclusion L b y) = Z.j y) ∧ P.block = Z.i ∘ A.block := by
  obtain ⟨f,hf,hl,hr⟩ := descend H Z
  have meet (x : retained L b) (p : Handle 1 1) :
      f x = Z.i (A.block p) ↔ ∃ z, oldInclusion L b (b z) = x ∧ wall z = p := by
    constructor
    · intro h
      obtain ⟨y|y,rfl⟩ := (Stages.otherQuotient L (incident L b)).surjective x
      · change f (oldInclusion L b y) = _ at h
        rw [hl] at h
        obtain ⟨z,hz,hp⟩ := (A.meet y p).mp (Z.left.injective h)
        exact ⟨z,congrArg (oldInclusion L b) hz,hp⟩
      · change f (otherInclusion L b y) = _ at h
        rw [hr] at h
        obtain ⟨z,hz,hzy⟩ := (newMeet H Z (A.block p) y).mp h.symm
        obtain ⟨w,hw,hp⟩ := (A.meet _ _).mp hz
        exact ⟨w,(Stages.otherMeet L (incident L b) _ _).mpr ⟨z,hw.symm,hzy⟩,hp⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (hl _).trans (congrArg Z.i ((A.meet _ _).mpr ⟨z,rfl,rfl⟩))
  have := L.space.compact
  have := Z.hausdorff
  have : CompactSpace (retained L b) :=
    isCompact_iff_compactSpace.mp (Stages.retained_partition L (incident L b)).1.isCompact
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  have emb : IsEmbedding (Z.i ∘ A.block) := Z.left.comp A.blockEmb
  have co := hf.continuous.sumElim emb.continuous
  have sur : Function.Surjective (Sum.elim f (Z.i ∘ A.block)) := by
    intro y
    obtain ⟨x|x,rfl⟩ := Z.quotient.surjective y
    · obtain ⟨v|p,rfl⟩ := A.quotientMap.surjective x
      · exact ⟨.inl (oldInclusion L b v),hl v⟩
      · exact ⟨.inr p,rfl⟩
    · exact ⟨.inl (otherInclusion L b x),hr x⟩
  exact ⟨⟨f,Z.i ∘ A.block,hf,emb,meet,co.isClosedMap.isQuotientMap co sur⟩,hl,hr,rfl⟩
end OtherCaps

section Extension
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {W Y : Body.{u} 2}

/-- An ambient smooth embedding acts as an open chart on a product patch
contained in the interior of its image. -/
lemma mapProduct {P : Plots X} {f : X → W.X} {i : W.X → Y.X}
    (hf : openProduct P (charts W.smooth) f)
    (hi : IsEmbedding i) (hs : IsSmoothEmbedding W.smooth Y.smooth i)
    {U : Set Y.X} (hu : IsOpen U) (hU : U ⊆ range i)
    (hr : ∀ x, i (f x) ∈ U) :
    openProduct P (charts Y.smooth) (i ∘ f) := by
  refine ⟨⟨hi.comp hf.1.isEmbedding,?_⟩,?_⟩
  · obtain ⟨V,hv,he⟩ := hi.isInducing.isOpen_iff.mp hf.1.isOpen_range
    have eq : range (i ∘ f) = V ∩ U := by
      rw [range_comp,← he,image_preimage_eq_inter_range]
      refine Subset.antisymm (subset_inter inter_subset_left ?_) (inter_subset_inter_right _ hU)
      rintro _ ⟨hy,x,rfl⟩
      obtain ⟨z,rfl⟩ := he.subset hy
      exact hr z
    rw [eq]
    exact hv.inter hu
  · intro x d s g z _
    exact (hf.2 _ d s g z rfl).trans ⟨smoothPlots hs.1,recoverPlot hi hs⟩

lemma chart_sides {a : Wall 1 1 → W.X} {P : Pushout W Y a} (R : Rounding P)
    (p : Rim 1 1 × R.domain) :
    R.chart p ∈ range (P.old ∘ R.left) ∪ range P.block := by
  let v := R.change.symm p.2
  have he : R.chart (p.1,R.change v) = R.chart p := by simp [v]
  by_cases h : 0 ≤ v.val.1
  · exact Or.inl ⟨(p.1,⟨v.val,v.property.1,h⟩),(R.oldChart _).trans he⟩
  · let q : Rim 1 1 × quadrant R.radius :=
      (p.1,⟨v.val,v.property.1,le_of_not_ge h,v.property.2.resolve_left h⟩)
    exact Or.inr ⟨R.right q,(R.blockChart q).trans he⟩
end Extension

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)

lemma near_old_iff (hc : Caps C) (ha : framed C.M b) (x : C.M.X) :
    oldInclusion L b x ∈ Stages.nearOld L (incident L b) ↔ x ∉ boundary C.M.smooth \ touched C.M b := by
  constructor
  · rintro hx ⟨h,h'⟩
    exact h' ((exposed_old L b hc ha).subset ((Stages.exposed_iff L (incident L b) hc.1 x hx).mpr h))
  · intro hx
    rintro ⟨y,hy,he⟩
    obtain ⟨z,hz,hzy⟩ := (L.space.meet x y).mp he.symm
    apply hx
    refine ⟨hc.1.1.subset ⟨z,hz⟩,fun ht => hy ?_⟩
    change L.space.j y ∈ affected L b
    rw [he]
    exact (exposed_old L b hc ha).symm.subset ht

lemma block_away (hc : Caps C) (p : Handle 1 1) :
    Z.i (A.block p) ∉ range Z.j := by
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := (newMeet H Z _ _).mp hy.symm
  obtain ⟨w,hw,_⟩ := (A.meet _ _).mp hz
  have hn := (otherLeft_range L b hc A.foot).subset (mem_range_self z)
  exact hn.2 ⟨{otherLeft L b z},isPreconnected_singleton,singleton_subset_iff.mpr hn.1,
    rfl,_,rfl,w,hw⟩

lemma old_away (hc : Caps C) {x : C.M.X} (hx : x ∉ boundary C.M.smooth \ touched C.M b) :
    Z.i (A.old x) ∉ range Z.j := by
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := (newMeet H Z _ _).mp hy.symm
  exact hx ((otherLeft_range L b hc A.foot).subset ⟨z,A.oldEmb.injective hz⟩)

lemma chart_away (hc : Caps C) (p : Rim 1 1 × A.rounding.domain) :
    Z.i (A.rounding.chart p) ∉ range Z.j := by
  rcases chart_sides A.rounding p with ⟨q,hq⟩|⟨q,hq⟩
  · rw [← hq]
    exact old_away H Z hc (fun h => h.2 (ray_boundary A.rounding h.1))
  · rw [← hq]
    exact block_away H Z hc q
end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)
    {S : Manifold 2 .halfSpace (retained L b)} {k : ModelKind} {T : Manifold 2 k Z.Y}
    (P : Pushout ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b))

lemma patchOld {X : Type*} [TopologicalSpace X] {Q : Plots X} {g : X → C.M.X}
    (hc : Caps C) (ha : framed C.M b)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (hg : openProduct Q (charts C.M.smooth) g)
    (away : ∀ x, g x ∉ boundary C.M.smooth \ touched C.M b) :
    openProduct Q (charts S) (oldInclusion L b ∘ g) :=
  mapProduct (W := C.M) (Y := ⟨_,_,S⟩) hg (L.space.left.codRestrict _ _) hs
    (Stages.nearOld_open L (incident L b)) (Stages.nearOld_subset L (incident L b)) fun x => (near_old_iff hc ha _).mpr (away x)

lemma patchNew {X : Type*} [TopologicalSpace X] {Q : Plots X} {g : X → D.M.X}
    (ht : IsSmoothEmbedding D.M.smooth T Z.i)
    (hg : openProduct Q (charts D.M.smooth) g)
    (away : ∀ x, Z.i (g x) ∉ range Z.j) :
    openProduct Q (charts T) (Z.i ∘ g) :=
  mapProduct (W := D.M) (Y := ⟨_,_,T⟩) hg Z.left ht (openLeft Z)
    (fun y h => (allSides Z y).resolve_right h) away

lemma rounding (hc : Caps C) (bs : boundary S = exposed L b)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (ht : IsSmoothEmbedding D.M.smooth T Z.i)
    (hl : ∀ x, P.old (oldInclusion L b x) = Z.i (A.old x))
    (hb : P.block = Z.i ∘ A.block) :
    ∃ R : Rounding P, R.zone = Z.i '' A.rounding.zone := by
  let r := A.rounding
  have away (x) : r.left x ∉ boundary C.M.smooth \ touched C.M b :=
    fun h => h.2 (ray_boundary r h.1)
  let R : Rounding P := {
    radius := r.radius
    support := r.support
    pos := r.pos
    small := r.small
    graph := r.graph
    smooth := r.smooth
    domain := r.domain
    shape := r.shape
    change := r.change
    fixed := r.fixed
    chart := Z.i ∘ r.chart
    product := patchNew H Z ht r.product (chart_away H Z hc)
    left := oldInclusion L b ∘ r.left
    right := r.right
    leftProduct := patchOld hc A.foot hs r.leftProduct away
    rightProduct := r.rightProduct
    leftFace := by
      intro p
      change oldInclusion L b (r.left p) ∈ boundary S ↔ _
      rw [bs]
      exact (Stages.exposed_iff L (incident L b) hc.1 _ ((near_old_iff hc A.foot _).mpr (away p))).trans
        (r.leftFace p)
    rightWall := r.rightWall
    rightFree := r.rightFree
    center := r.center
    oldChart := fun p => (hl _).trans (congrArg Z.i (r.oldChart p))
    blockChart := fun p => (congrFun hb _).trans (congrArg Z.i (r.blockChart p)) }
  exact ⟨R,image_comp Z.i r.chart {p | (r.change.symm p.2).val ∈ square r.support}⟩
end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)
    {S : Manifold 2 .halfSpace (retained L b)} {k : ModelKind} {T : Manifold 2 k Z.Y}
    (P : Pushout ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b))

lemma narrowStrip {U : Set (Wall 1 1)} {z : Wall 1 1} (ho : IsOpen U) (hz : z ∈ U)
    {r : ℝ} (hr : 0 < r) {G : Set (U × Ico (0:ℝ) r)} (hg : IsOpen G)
    (hm : (⟨z,hz⟩,⟨0,le_rfl,hr⟩) ∈ G) :
    ∃ (V : Set (Wall 1 1)) (d : ℝ) (hv : V ⊆ U) (hd : d ≤ r),
      IsOpen V ∧ z ∈ V ∧ 0 < d ∧
      ∀ p : V × Ico (0:ℝ) d, (inclusion hv p.1,inclusion (Ico_subset_Ico_right hd) p.2) ∈ G := by
  obtain ⟨W,I,hw,hz',hi,h0,sub⟩ := mem_nhds_prod_iff'.mp (hg.mem_nhds hm)
  obtain ⟨J,hj,rfl⟩ := isOpen_induced_iff.mp hi
  obtain ⟨s,hs,hsub⟩ : ∃ s, 0 < s ∧ Ico 0 s ⊆ J :=
    exists_Ico_subset_of_mem_nhds (hj.mem_nhds (show (0:ℝ) ∈ J from h0)) ⟨r,hr⟩
  refine ⟨Subtype.val '' W,min s r,fun _ ⟨y,_,e⟩ => e ▸ y.property,min_le_right _ _,
    ho.isOpenMap_subtype_val _ hw,⟨_,hz',rfl⟩,lt_min hs hr,?_⟩
  intro p
  obtain ⟨w,hw',he⟩ := p.1.property
  apply sub
  exact ⟨(congrArg (· ∈ W) (show w = (⟨p.1.val, he ▸ w.property⟩ : U) from Subtype.ext he)).mp hw',
    hsub ⟨p.2.property.1,p.2.property.2.trans_le (min_le_left _ _)⟩⟩

lemma signed (hc : Caps C) (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (ht : IsSmoothEmbedding D.M.smooth T Z.i)
    (hl : ∀ x, P.old (oldInclusion L b x) = Z.i (A.old x))
    (hb : P.block = Z.i ∘ A.block) (z : Wall 1 1)
    (hz : signedPatch A.toPushout z) : signedPatch P z := by
  obtain ⟨U,r,ho,hz,hr,hu,j,l,h,hj,hL,hh,base,eq⟩ := hz
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  have hm : (⟨z,hz⟩,⟨0,le_rfl,hr⟩) ∈ (oldInclusion L b ∘ l) ⁻¹' Stages.nearOld L (incident L b) := by
    change oldInclusion L b (l (⟨z,hz⟩,⟨0,le_rfl,hr⟩)) ∈ Stages.nearOld L (incident L b)
    rw [(base _ rfl).1]
    apply (near_old_iff hc A.foot _).mpr
    exact fun t => t.2 ⟨{b z},isPreconnected_singleton,singleton_subset_iff.mpr t.1,
      rfl,_,rfl,mem_range_self _⟩
  obtain ⟨V,d,hv,hd,ov,zv,dp,hsub⟩ := narrowStrip ho hz hr
    ((Stages.nearOld_open L (incident L b)).preimage (hi.continuous.comp hL.1.continuous)) hm
  let u := inclusion hv
  let v := inclusion (show Ico (0:ℝ) d ⊆ Ico 0 r from Ico_subset_Ico_right hd)
  let w := inclusion (show Ioo (-d) d ⊆ Ioo (-r) r from Ioo_subset_Ioo (neg_le_neg hd) hd)
  have ou : IsOpenEmbedding u := .inclusion _ (ov.preimage continuous_subtype_val)
  have ov' : IsOpenEmbedding v := by
    apply IsOpenEmbedding.inclusion
    have e : ((Subtype.val : Ico (0:ℝ) r → ℝ) ⁻¹' Ico 0 d) = Subtype.val ⁻¹' Iio d := by
      ext t
      exact and_iff_right t.property.1
    change IsOpen ((Subtype.val : Ico (0:ℝ) r → ℝ) ⁻¹' Ico 0 d)
    rw [e]
    exact isOpen_Iio.preimage continuous_subtype_val
  have ow : IsOpenEmbedding w := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  let a := Prod.map u v
  let c := Prod.map u w
  have oa : IsOpenEmbedding a := ou.prodMap ov'
  have oc : IsOpenEmbedding c := ou.prodMap ow
  refine ⟨V,d,ov,zv,dp,hv.trans hu,Z.i ∘ j ∘ c,oldInclusion L b ∘ l ∘ a,h ∘ a,
    patchNew H Z ht ⟨hj.1.comp oc,fun _ _ _ f x _ => hj.2 _ _ _ (c ∘ f) x rfl⟩ ?_,
    patchOld hc A.foot hs ⟨hL.1.comp oa,fun _ _ _ f x _ => hL.2 _ _ _ (a ∘ f) x rfl⟩ ?_,
    ⟨hh.1.comp oa,fun _ _ _ f x _ => hh.2 _ _ _ (a ∘ f) x rfl⟩,?_,?_⟩
  · intro p
    change Z.i (j (u p.1,w p.2)) ∉ range Z.j
    rcases le_total 0 p.2.val with hpos|hneg
    · let t : Ico (0:ℝ) d := ⟨p.2.val,hpos,p.2.property.2⟩
      have e := (eq (a (p.1,t)) (w p.2) rfl).1
      exact fun h' => old_away H Z hc ((near_old_iff hc A.foot _).mp (hsub (p.1,t))) ((congrArg Z.i e) ▸ h')
    · let t : Ico (0:ℝ) d :=
        ⟨-p.2.val,neg_nonneg.mpr hneg,by simpa using! neg_lt_neg p.2.property.1⟩
      let s : Ioo (-r) r := ⟨t.val,(neg_neg_of_pos hr).trans_le t.property.1,
        t.property.2.trans_le hd⟩
      have e := (eq (a (p.1,t)) s rfl).2 (w p.2) (neg_neg _).symm
      exact fun h' => block_away H Z hc _ ((congrArg Z.i e) ▸ h')
  · exact fun p => (near_old_iff hc A.foot _).mp (hsub p)
  · intro p hp
    exact ⟨congrArg (oldInclusion L b) (base (a p) hp).1,(base (a p) hp).2⟩
  · intro p t he
    obtain ⟨j1,j2⟩ := eq (a p) (w t) he
    exact ⟨(congrArg Z.i j1).trans (hl _).symm,
      fun s e => (congrArg Z.i (j2 (w s) e)).trans (congrFun hb _).symm⟩
end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)
    {S : Manifold 2 .halfSpace (retained L b)} {k : ModelKind} {T : Manifold 2 k Z.Y}
    (P : Pushout ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b))

/-- Shortened strip coordinates have the identical real parameter. -/
lemma seamCoordinates
    (hl : ∀ x, P.old (oldInclusion L b x) = Z.i (A.old x))
    (hr : ∀ y, P.old (otherInclusion L b y) = Z.j y) :
    ∃ g : Strip H.input → Strip C,
      (∀ p, (g p).1 = p.1.val ∧ (g p).2.val = p.2.val) ∧
      ∀ p, ∃ x : retained L b, P.old x = Z.seam p ∧ x.val = L.space.seam (g p) := by
  have ex (p : Strip H.input) : ∃ t : Ioo (-C.L.width) C.R.width, t.val = p.2.val ∧
      ∃ x : retained L b, P.old x = Z.seam p ∧ x.val = L.space.seam (p.1.val,t) := by
    rcases le_total p.2.val 0 with h|h
    · let s : Ico (0:ℝ) H.J.width := ⟨-p.2.val,neg_nonneg.mpr h,
        by simpa using! neg_lt_neg p.2.property.1⟩
      obtain ⟨q,hq,hj⟩ := H.germ (p.1,s)
      change q.val = -p.2.val at hq
      let t : Ioo (-C.L.width) C.R.width := ⟨p.2.val,by
        have ht := q.property.2
        linarith, p.2.property.2⟩
      refine ⟨t,rfl,oldInclusion L b (H.J.j (p.1,s)),(hl _).trans (Z.minus p h).symm,?_⟩
      rw [L.space.minus (p.1.val,t) (show t.val ≤ 0 from h)]
      exact congrArg L.space.i (hj.trans (congrArg (fun a => C.L.j (p.1.val,a))
        (Subtype.ext hq)))
    · let t : Ioo (-C.L.width) C.R.width := ⟨p.2.val,(neg_neg_of_pos C.L.pos).trans_le h,
        p.2.property.2⟩
      let s : Ico (0:ℝ) C.R.width := ⟨p.2.val,h,p.2.property.2⟩
      refine ⟨t,rfl,otherInclusion L b (Stages.otherCollar L (incident L b) (p.1,s)),
        (hr _).trans (Z.plus p h).symm,(L.space.plus (p.1.val,t) h).symm⟩
  choose t ht hx using ex
  exact ⟨fun p => (p.1.val,t p),fun p => ⟨rfl,ht p⟩,hx⟩

lemma seamMatches
    (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x)
    (hz : openProduct (pair (charts H.T) (ambient Subtype.val)) (charts T) Z.seam)
    (hl : ∀ x, P.old (oldInclusion L b x) = Z.i (A.old x))
    (hr : ∀ y, P.old (otherInclusion L b y) = Z.j y)
    {x : retained L b} (hx : P.old x ∈ range Z.seam) :
    matchesAt (charts S) (charts T) P.old x := by
  obtain ⟨g,hg,hp⟩ := seamCoordinates H Z P hl hr
  intro d s f z he
  have aux (hf : ContinuousAt (P.old ∘ f) z) :
      charts S s f z ↔ charts T s (P.old ∘ f) z := by
    have mem : (P.old ∘ f) z ∈ range Z.seam := by rw [Function.comp_apply,he]; exact hx
    obtain ⟨u,hu⟩ := pullLocal hf (hz.1.isOpen_range.mem_nhds mem)
    have eq : L.space.seam ∘ g ∘ u =ᶠ[𝓝 z] Subtype.val ∘ f := by
      filter_upwards [hu] with y hy
      obtain ⟨w,hw,hw'⟩ := hp (u y)
      exact hw'.symm.trans (congrArg Subtype.val (P.oldEmb.injective (hw.trans hy)))
    refine (ms _ d s f z rfl).trans ((chartsCongr L.smooth eq).symm.trans
      ((L.seam.2 _ d s (g ∘ u) z rfl).symm.trans (Iff.trans ?_
        ((hz.2 _ d s u z rfl).trans (chartsCongr T hu)))))
    apply and_congr
    · have e : Prod.fst ∘ g ∘ u = Subtype.val ∘ Prod.fst ∘ u :=
        funext fun y => (hg (u y)).1
      exact (iff_of_eq (congrArg (fun f => charts C.A.smooth s f z) e)).trans
        (H.plots _ d s (Prod.fst ∘ u) z rfl).symm
    · have e : Subtype.val ∘ Prod.snd ∘ g ∘ u = Subtype.val ∘ Prod.snd ∘ u :=
        funext fun y => (hg (u y)).2
      constructor
      · rintro ⟨V,ho,hv,F,hF,heq⟩
        exact ⟨V,ho,hv,F,hF,heq.trans (EventuallyEq.of_eq e)⟩
      · rintro ⟨V,ho,hv,F,hF,heq⟩
        exact ⟨V,ho,hv,F,hF,heq.trans (EventuallyEq.of_eq e.symm)⟩
  exact ⟨fun h => (aux (P.oldEmb.continuous.continuousAt.comp h.1)).mp h,
    fun h => (aux h.1).mpr h⟩
end OtherCaps

section Through
variable {X W Y : Body.{u} 2} {f : W.X → Y.X} {j : X.X → W.X}

lemma through_embedding (hf : IsEmbedding f) (hj : IsEmbedding j)
    (he : IsSmoothEmbedding X.smooth W.smooth j)
    (x : X.X) (ho : range j ∈ 𝓝 (j x))
    (hm : matchesAt (charts X.smooth) (charts Y.smooth) (f ∘ j) x) :
    matchesAt (charts W.smooth) (charts Y.smooth) f (j x) := by
  intro d s p z hz
  have aux (hp : ContinuousAt p z) : charts W.smooth s p z ↔ charts Y.smooth s (f ∘ p) z := by
    obtain ⟨g,hg⟩ := pullLocal hp (hz.symm ▸ ho)
    have eq : g z = x := hj.injective (hg.eq_of_nhds.trans hz)
    refine (chartsCongr W.smooth hg).symm.trans (Iff.trans
      ⟨recoverPlot hj he,smoothPlots he.1⟩ ?_)
    exact (hm d s g z eq).trans (chartsCongr Y.smooth (hg.fun_comp f))
  exact ⟨fun h => (aux h.1).mp h,fun h => (aux (hf.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
end Through

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A) (Z : Space H.input)
    {S : Manifold 2 .halfSpace (retained L b)} {k : ModelKind} {T : Manifold 2 k Z.Y}
    (P : Pushout ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b))

lemma seamAt (z : OtherBase L b) : Z.i (A.old (otherLeft L b z)) ∈ range Z.seam := by
  let t : Strip H.input := (z,⟨0,neg_lt_zero.mpr H.J.pos,C.R.pos⟩)
  refine ⟨t,(Z.minus t le_rfl).trans (congrArg Z.i ?_)⟩
  exact congrArg A.old ((congrArg (fun s => H.J.j (z,s))
    (Subtype.ext (show -(0:ℝ) = 0 from neg_zero))).trans (H.J.base z))

lemma original (hc : Caps C) (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (ht : IsSmoothEmbedding D.M.smooth T Z.i) (hj : IsSmoothEmbedding H.R T Z.j)
    (hz : openProduct (pair (charts H.T) (ambient Subtype.val)) (charts T) Z.seam)
    (hl : ∀ x, P.old (oldInclusion L b x) = Z.i (A.old x))
    (hr : ∀ y, P.old (otherInclusion L b y) = Z.j y)
    (x : retained L b) (hx : P.old x ∉ Z.i '' A.rounding.zone)
    (hn : x ∉ range (oldInclusion L b ∘ b)) :
    matchesAt (charts S) (charts T) P.old x := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  by_cases h : x ∈ range (oldInclusion L b)
  · obtain ⟨y,rfl⟩ := h
    by_cases hnear : oldInclusion L b y ∈ Stages.nearOld L (incident L b)
    · have ho := Filter.mem_of_superset ((Stages.nearOld_open L (incident L b)).mem_nhds hnear) (Stages.nearOld_subset L (incident L b))
      apply through_embedding (W := ⟨_,_,S⟩) (X := C.M) (Y := ⟨_,_,T⟩) P.oldEmb hi hs y ho
      have hzone : A.old y ∉ A.rounding.zone := fun h => hx ⟨_,h,(hl y).symm⟩
      have hfoot : y ∉ range b := by
        rintro ⟨w,rfl⟩
        exact hn (mem_range_self w)
      intro d s p z he
      have e : (P.old ∘ oldInclusion L b) ∘ p = Z.i ∘ A.old ∘ p := funext fun i => hl _
      exact (A.original _ hzone hfoot d s p z he).trans (Iff.trans
        ⟨smoothPlots ht.1,recoverPlot Z.left ht⟩ (chartsCongr T (EventuallyEq.of_eq e.symm)))
    · have hm := not_not.mp (mt (near_old_iff hc A.foot y).mpr hnear)
      obtain ⟨z,rfl⟩ := (otherLeft_range L b hc A.foot).symm.subset hm
      apply seamMatches H Z P ms hz hl hr
      exact (hl _).symm ▸ seamAt H Z z
  · have := L.space.hausdorff
    have := C.cm
    have oo := (isCompact_range hi.continuous).isClosed.isOpen_compl
    have sub : (range (oldInclusion L b))ᶜ ⊆ range (otherInclusion L b) := by
      intro y hy
      obtain ⟨u|v,rfl⟩ := (Stages.otherQuotient L (incident L b)).surjective y
      · exact (hy (mem_range_self u)).elim
      · exact mem_range_self v
    obtain ⟨y,rfl⟩ := sub h
    have e : IsEmbedding (otherInclusion L b) :=
      (L.space.right.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ (Stages.selected L (incident L b))ᶜ))).codRestrict (retained L b) (fun y => (otherInclusion L b y).property)
    apply through_embedding (W := ⟨_,_,S⟩) (X := ⟨_,_,H.R⟩) (Y := ⟨_,_,T⟩)
      P.oldEmb e (Stages.capEmbedding L (incident L b) H.disks ms) y (Filter.mem_of_superset (oo.mem_nhds h) sub)
    intro d s p z _
    have eq : (P.old ∘ otherInclusion L b) ∘ p = Z.j ∘ p := funext fun i => hr _
    exact Iff.trans ⟨smoothPlots hj.1,recoverPlot Z.right hj⟩
      (chartsCongr T (EventuallyEq.of_eq eq.symm))

theorem extend (hc : Caps C) (bs : boundary S = exposed L b)
    (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (ht : IsSmoothEmbedding D.M.smooth T Z.i) (hj : IsSmoothEmbedding H.R T Z.j)
    (hz : openProduct (pair (charts H.T) (ambient Subtype.val)) (charts T) Z.seam) :
    ∃ B : Attachment ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b),
      (∀ x, B.old (oldInclusion L b x) = Z.i (A.old x)) ∧
      (∀ y, B.old (otherInclusion L b y) = Z.j y) ∧ B.block = Z.i ∘ A.block ∧
      B.rounding.zone = Z.i '' A.rounding.zone := by
  obtain ⟨P,hl,hr,hb⟩ := pushout H Z (S := S) (T := T)
  obtain ⟨R,hR⟩ := rounding H Z P hc bs hs ht hl hb
  have o := original H Z P hc ms hs ht hj hz hl hr
  have r : ∀ x, P.old x ∉ R.zone → x ∉ range (oldInclusion L b ∘ b) →
      matchesAt (charts S) (charts T) P.old x := by rw [hR]; exact o
  have a : ∀ p, P.block p ∉ R.zone → p ∉ range wall →
      matchesAt (handlePlots 1 1) (charts T) P.block p := by
    rw [hR,hb]
    intro p hu hw d s f z he
    have hn : A.block p ∉ A.rounding.zone := fun h => hu ⟨_,h,rfl⟩
    exact (A.added p hn hw d s f z he).trans ⟨smoothPlots ht.1,recoverPlot Z.left ht⟩
  have g : ∀ z, P.old (oldInclusion L b (b z)) ∉ R.zone → signedPatch P z := by
    intro z hu
    exact signed H Z P hc hs ht hl hb z (A.glue z fun h => hu
      (hR.symm.subset ⟨_,h,(hl _).symm⟩))
  exact ⟨⟨P,retained_framed L b hc A.foot bs hs,R,r,a,g⟩,hl,hr,hb,hR⟩
end OtherCaps

theorem retained_touched {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)
    (hc : Caps C) (ha : framed C.M b)
    {S : Manifold 2 .halfSpace (retained L b)} (bs : boundary S = exposed L b) :
    touched ⟨_,_,S⟩ (oldInclusion L b ∘ b) = boundary S := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨s,_,hs,hx,_⟩
    exact hs hx
  · rw [bs,← exposed_image L b hc ha]
    rintro _ ⟨x,⟨s,hs,hb,hx,y,hy,hz⟩,rfl⟩
    refine ⟨oldInclusion L b '' s,hs.image _ hi.continuous.continuousOn,?_,
      mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
    · change _ ⊆ boundary S
      rw [bs,← exposed_image L b hc ha]
      exact image_mono (fun _ hw => ⟨s,hs,hb,hw,y,hy,hz⟩)
    · rw [range_comp]
      exact mem_image_of_mem _ hz

open Classical in
/-- Fill all unaffected circles first. The remaining attachment carries the
original band, the same twist test, and a boundary consisting entirely of
the affected circles. The old capped surface is marked by exactly one or
two disks. The partially capped output has only the new outgoing circles. -/
theorem fillUnaffected {C D : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)
    (hc : Caps C) (A : Attachment C.M D.M b) :
    ∃ (S : Manifold 2 .halfSpace (retained L b))
      (E : Input.{u} 1) (M : Joined E) (e : L.space.Y ≃ₜ M.space.Y)
      (H : OtherCaps L b A) (Z : Space H.input) (k : ModelKind) (T : Manifold 2 k Z.Y)
      (B : Attachment ⟨_,_,S⟩ ⟨_,_,T⟩ (oldInclusion L b ∘ b)),
      Full E ∧ E.M = ⟨_,_,S⟩ ∧ Disks E.N (if Same (W := C.M) b then 1 else 2) ∧
      IsDiffeomorphism L.smooth M.smooth e ∧ e '' affected L b = range M.space.j ∧
      boundary S = exposed L b ∧
      touched ⟨_,_,S⟩ (oldInclusion L b ∘ b) = boundary S ∧
      (Same (W := ⟨_,_,S⟩) (oldInclusion L b ∘ b) ↔ Same (W := C.M) b) ∧
      (Untwisted (W := ⟨_,_,S⟩) (oldInclusion L b ∘ b) ↔ Untwisted (W := C.M) b) ∧
      PartialCap H.input Z T ∧
      boundary T = Z.i '' (boundary D.M.smooth \
        A.old '' (boundary C.M.smooth \ touched C.M b)) ∧
      (∀ x, B.old (oldInclusion L b x) = Z.i (A.old x)) ∧
      (∀ y, B.old (otherInclusion L b y) = Z.j y) ∧
      B.block = Z.i ∘ A.block ∧ B.rounding.zone = Z.i '' A.rounding.zone := by
  obtain ⟨S,E,M,e,bs,ms,hs,fe,em,dn,de,mark⟩ := isolateCaps L b hc A.foot
  obtain ⟨H⟩ := otherCaps L b hc A
  obtain ⟨Z⟩ := DGlue.topology H.input
  obtain ⟨k,T,partialCap,bt⟩ := H.outgoing hc Z
  obtain ⟨hi,hj,hz,_⟩ := partialCap.2.2
  obtain ⟨B,hB⟩ := H.extend Z hc bs ms hs hi hj hz
  exact ⟨S,E,M,e,H,Z,k,T,B,fe,em,dn,de,mark,bs,retained_touched L b hc A.foot bs,
    retained_same L b hc A.foot bs,retained_untwisted L b hc A.foot bs,partialCap,bt,hB⟩

end JointTopology.Bands.Localization

namespace JointTopology.Bands
open HandleData GlueData Cap Set Classical JointTopology.Bands.Localization
universe u

private theorem composeUnchanged {X Y Z : Body.{u} 2}
    (h : Unchanged X Y) (k : Unchanged Y Z) : Unchanged X Z := by
  obtain ⟨_,f⟩ := h
  obtain ⟨_,g⟩ := k
  exact ⟨_,CapComparison.trans f g⟩

/-- On the retained body, the incoming marking is the entire family of caps.
The local models supply the piece on the other side of this same body. -/
private theorem effectOnRetained
    (localize : localizeBandType.{u}) (crosscap : crosscapJoinType.{u})
    (pants : classifyPantsType.{u}) (single : singleLocalPieceType.{u})
    (disk : diskModelType.{u})
    (X Y : Body.{u} 2) (s : Set X.X)
    (W V : Body.{u} 2) (b : Wall 1 1 → W.X) (B : Attachment W V b)
    (all : touched W b = boundary W.smooth)
    (C : Input.{u} 1) (P : Joined C) (cm : C.M = W) (hc : Full C)
    (dn : Disks C.N (if Same (W := W) b then 1 else 2))
    (e : X.X ≃ₜ P.space.Y) (de : IsDiffeomorphism X.smooth P.smooth e)
    (mark : e '' s = range P.space.j)
    (D : Input.{u} 1) (Q : Joined D) (dm : D.M = V) (hd : Caps D)
    (out : Unchanged Y (resultBody Q)) :
    if Same (W := W) b then
      if Untwisted (W := W) b then Unchanged X Y else AddCrosscap X Y s
    else Replace X Y s := by
  obtain ⟨U,R,a,A,ann,same,twist,separate,attach⟩ :=
    localize W V b B (fun _ hx => all.symm.subset hx) C P cm hc dn D Q dm hd
  by_cases hs : Same (W := W) b
  · rw [ite_eq_left hs] at dn ann ⊢
    obtain ⟨F,f,df,face,disks,right,Z,k,T,hi,hj,seam,bd,model⟩ :=
      single disk U R a A ann (same.mpr hs)
    obtain ⟨J,M,hjFull,jm,jn,comp⟩ :=
      attach F f df face Z k T ⟨⟨_,disks⟩,right,hi,hj,seam,bd⟩
    have output := composeUnchanged out comp
    by_cases hu : Untwisted (W := W) b
    · rw [ite_eq_left hu]
      rw [ite_eq_left (twist.mpr hu)] at model
      have caps : Caps J := ⟨hjFull,1,by rw [jn]; exact model⟩
      have common : Unchanged C.M J.M := by
        rw [cm,jm]
        exact ⟨id,C3_1.identitySmooth _,id,C3_1.identitySmooth _,fun _ => rfl,fun _ => rfl⟩
      have capped := compareFullCaps C J P M ⟨hc,1,dn⟩ caps common
      obtain ⟨_,dy⟩ := output
      obtain ⟨g,dg,_,_⟩ := CapComparison.inv dy
      exact composeUnchanged (X := X) (Y := resultBody P) ⟨e,de⟩
        (composeUnchanged capped ⟨g,dg⟩)
    · rw [ite_eq_right hu]
      rw [ite_eq_right (mt twist.mp hu)] at model
      obtain ⟨I,N,fi,im,di,rp⟩ := model
      exact crosscap X Y s C I P N hc fi dn di e de mark rp
        J M hjFull (jm.trans cm.symm) (jn.trans im.symm) output
  · rw [ite_eq_right hs] at dn ann ⊢
    obtain ⟨F,f,df,face,disks,right,Z,k,T,hi,hj,seam,bd,model⟩ :=
      pants U R a A ann (separate hs)
    obtain ⟨J,M,hjFull,jm,jn,comp⟩ :=
      attach F f df face Z k T ⟨⟨1,disks⟩,right,hi,hj,seam,bd⟩
    exact replace_of_gluings P M hc hjFull (jm.trans cm.symm) dn (by rw [jn]; exact model)
      e de mark (composeUnchanged out comp)

/-- Global effect of the band, conditional on collar localization, the
marked crosscap construction and the two local filling theorems. -/
theorem globalBandEffect_conditional
    (localize : localizeBandType.{u}) (crosscap : crosscapJoinType.{u})
    (pants : classifyPantsType.{u}) (single : singleLocalPieceType.{u}) :
    globalBandEffectType.{u} := by
  intro disk C D P Q a hc hd A
  obtain ⟨S,E,L,e,H,Z,k,T,B,fe,em,dn,de,mark,_,all,same,twist,hp,_⟩ :=
    fillUnaffected P a hc A
  obtain ⟨F,N,fm,hf,out⟩ := capInStages D Q hd H.input Z T rfl hp
  have result := effectOnRetained localize crosscap pants single disk
    (resultBody P) (resultBody Q) (affected P a)
    ⟨_,_,S⟩ ⟨_,_,T⟩ _ B all E L em fe (by simpa only [same] using dn)
    e de mark F N fm hf out
  simpa only [same,twist] using result

end JointTopology.Bands

universe v8_closure_8c35b6f522043593_u0
theorem _root_.«JointTopology».«Bands».«globalBandEffect» : _root_.«JointTopology».«Bands».«globalBandEffectType».{v8_closure_8c35b6f522043593_u0} :=
  @_root_.«JointTopology».«Bands».«globalBandEffect_conditional».{v8_closure_8c35b6f522043593_u0} (@_root_.«JointTopology».«Bands».«localizeBand».{v8_closure_8c35b6f522043593_u0}) (@_root_.«JointTopology».«Bands».«crosscapJoin».{v8_closure_8c35b6f522043593_u0}) (@_root_.«JointTopology».«Bands».«classifyPants».{v8_closure_8c35b6f522043593_u0}) (@_root_.«JointTopology».«Bands».«singleLocalPiece».{v8_closure_8c35b6f522043593_u0})
