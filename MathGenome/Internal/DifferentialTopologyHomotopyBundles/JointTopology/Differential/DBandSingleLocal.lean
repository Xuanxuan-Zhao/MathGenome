import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Connected.LocallyConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSingleLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCapStages
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSphereDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapCompare

/- Adapted from the supplied split draft. Restrict the full cap to the
untouched disks and extend the rounded attachment over that restriction. -/

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapStages
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandSphereDisk
noncomputable section
namespace JointTopology.Bands.SingleCollar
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

theorem patch_boundary {p : Box R}
    (hp : R.left (patch R p) ∈ boundary W.smooth) :
    R.left (patch R p) ∈ touched W a := by
  let z : Icc (0:ℝ) R.support := ⟨0, le_rfl, R.pos.le⟩
  let t : Icc (-R.support) R.support := ⟨0, neg_nonpos.mpr R.pos.le, R.pos.le⟩
  let f := fun v : Icc (-R.support) R.support => R.left (patch R (p.1,z,v))
  have hf : Continuous f := (patch_cont R).comp
    (show Continuous (fun v : Icc (-R.support) R.support => (p.1,z,v)) by fun_prop)
  have : PreconnectedSpace (Icc (-R.support) R.support) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine ⟨range f, isPreconnected_range hf, ?_, ?_, f t, mem_range_self t, ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact (R.leftFace _).mpr rfl
  · have he : p.2.1 = z := Subtype.ext ((R.leftFace _).mp hp)
    exact ⟨p.2.2, by unfold f; rw [← he]⟩
  · let q : Rim 1 1 × quadrant R.radius :=
      (p.1,⟨(0,0), ⟨by simpa using R.pos.trans R.small,
        by simpa using R.pos.trans R.small⟩, le_rfl, le_rfl⟩)
    have eq : P.old (f t) = P.block (R.right q) :=
      (R.oldChart (patch R (p.1,z,t))).trans (R.blockChart q).symm
    obtain ⟨v,hv,_⟩ := (P.meet _ _).mp eq
    exact ⟨v,hv⟩

theorem zone_subset {x : W.X} (hx : P.old x ∈ R.zone) :
    x ∈ range (R.left ∘ patch R) ∪ range a := by
  obtain ⟨⟨z,v⟩,hv,he⟩ := hx
  let p := R.change.symm v
  change p.val ∈ square R.support at hv
  have eq : R.chart (z,R.change p) = P.old x := by
    simpa [p] using he
  rcases le_total 0 p.val.1 with h|h
  · let b : Box R := (z,⟨p.val.1,h,(le_abs_self _).trans hv.1.le⟩,
      ⟨p.val.2,abs_le.mp hv.2.le⟩)
    exact Or.inl ⟨b,P.oldEmb.injective ((R.oldChart (patch R b)).trans eq)⟩
  · by_cases h0 : p.val.1 = 0
    · let b : Box R := (z,⟨p.val.1,h0.ge,(le_abs_self _).trans hv.1.le⟩,
        ⟨p.val.2,abs_le.mp hv.2.le⟩)
      exact Or.inl ⟨b,P.oldEmb.injective ((R.oldChart (patch R b)).trans eq)⟩
    have h2 := p.property.2.resolve_left (not_le.mpr (lt_of_le_of_ne h h0))
    let q : Rim 1 1 × quadrant R.radius := (z,⟨p.val,p.property.1,h,h2⟩)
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
    · exact h (patch_boundary A.rounding hx)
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
variable (L : Joined C) (b : Wall 1 1 → C.M.X)

/-- Select entire cap components by their incidence with the feet. -/
def selected : Set C.N.X := L.space.j ⁻¹' affected L b

theorem selected_clopen : IsClopen (selected L b) := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace
    C.N.smooth.topologicalManifold
  have stable {x y : C.N.X} (hx : x ∈ selected L b) (hy : y ∈ connectedComponent x) :
      y ∈ selected L b := by
    obtain ⟨w,⟨z,t,he,hm⟩,hw⟩ := hx
    have h : w = x := L.space.right.injective hw
    subst w
    exact ⟨y,⟨z,t,he,by rwa [connectedComponent_eq hm]⟩,rfl⟩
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

/-- Keep all other caps in place and expose precisely the seams along which
the selected disks meet the old surface. -/
def retained : Set L.space.Y := range L.space.i ∪ L.space.j '' (selected L b)ᶜ

theorem retained_partition :
    IsClosed (retained L b) ∧ IsClosed (affected L b) ∧
    retained L b ∪ affected L b = univ ∧
    retained L b ∩ affected L b = L.space.i '' {x | ∃ y ∈ selected L b,
      L.space.i x = L.space.j y} := by
  have := L.space.hausdorff
  have := C.cm
  have := C.cn
  have eq : affected L b = L.space.j '' selected L b := by
    refine Subset.antisymm ?_ (image_preimage_subset _ _)
    rintro _ ⟨y,h,rfl⟩
    exact ⟨y,⟨y,h,rfl⟩,rfl⟩
  refine ⟨(isCompact_range L.space.left.continuous).isClosed.union
    (((selected_clopen L b).2.isClosed_compl.isCompact.image
      L.space.right.continuous).isClosed),?_,?_,?_⟩
  · rw [eq]
    exact ((selected_clopen L b).1.isCompact.image L.space.right.continuous).isClosed
  · apply eq_univ_of_forall
    intro p
    obtain ⟨x|y,rfl⟩ := L.space.quotient.surjective p
    · exact Or.inl (Or.inl (mem_range_self x))
    · by_cases hy : y ∈ selected L b
      · exact Or.inr hy
      · exact Or.inl (Or.inr ⟨y,hy,rfl⟩)
  · ext p
    constructor
    · rintro ⟨⟨x,rfl⟩|⟨y,hy,rfl⟩,hp⟩
      · rw [eq] at hp
        obtain ⟨y,hy,he⟩ := hp
        exact ⟨x,⟨y,hy,he.symm⟩,rfl⟩
      · exact (hy hp).elim
    · rintro ⟨x,⟨y,hy,he⟩,rfl⟩
      exact ⟨Or.inl (mem_range_self x),he.symm ▸ (show L.space.j y ∈ affected L b from hy)⟩

end JointTopology.Bands.SingleCollar

namespace JointTopology.Bands.SingleCollar
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u

section Cut
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- On the part of an embedded subspace that is open in the ambient space,
the forward map can be used without changing its values elsewhere. -/
lemma openPart {i : X → Z} (hi : IsEmbedding i) {U : Set X} (hu : IsOpen U)
    (hv : IsOpen (i '' U)) [Nonempty X] :
    ∃ e : OpenPartialHomeomorph X Z, ⇑e = i ∧ e.source = U ∧ e.target = i '' U := by
  have hmap : IsOpenMap (U.domRestrict i) := by
    apply (hi.comp IsEmbedding.subtypeVal).isInducing.isOpenMap
    simpa only [range_comp, Subtype.range_val] using hv
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i U) hi.continuous.continuousOn hmap hu,rfl,rfl,rfl⟩

variable {W Y : Body.{u} 2} {j : X → Y.X} {i : W.X → X}

def inducedPlots (Y : Body.{u} 2) (j : X → Y.X) : Plots X :=
  fun s f x => charts Y.smooth s (j ∘ f) x

lemma boundaryTest (hj : IsEmbedding j)
    (hi : IsSmoothEmbedding W.smooth Y.smooth (j ∘ i))
    (he : IsEmbedding i) (e : OpenPartialHomeomorph W.X X) (ei : ⇑e = i)
    {c : HalfChart 1 W.X} (hc : Tests (charts W.smooth) c) :
    Tests (inducedPlots Y j) (e.symm.trans c) := by
  intro k s f x hx
  have h₁ : f x ∈ e.target := hx.1
  have h₂ : e.symm (f x) ∈ c.source := hx.2
  have equiv (hf : ContinuousAt f x) :
      inducedPlots Y j s f x ↔ charts W.smooth s (e.symm ∘ f) x := by
    have eq : (j ∘ i) ∘ e.symm ∘ f =ᶠ[𝓝 x] j ∘ f := by
      filter_upwards [hf.eventually (e.open_target.eventually_mem h₁)] with y hy
      rw [← ei]
      exact congrArg j (e.right_inv hy)
    exact (chartsCongr Y.smooth eq).symm.trans
      ⟨recoverPlot (hj.comp he) hi,smoothPlots hi.1⟩
  constructor
  · intro h
    have hf := hj.isInducing.continuousAt_iff.mpr h.1
    exact ⟨hf,((hc s _ x h₂).mp ((equiv hf).mp h)).2⟩
  · rintro ⟨hf,h⟩
    exact (equiv hf).mpr ((hc s _ x h₂).mpr ⟨(e.symm.continuousAt h₁).comp hf,h⟩)

def CutChart (Y : Body.{u} 2) (j : X → Y.X) (W : Body.{u} 2)
    (e : OpenPartialHomeomorph W.X X) (B : Set X) (d : HalfChart 1 X) : Prop :=
  Tests (inducedPlots Y j) d ∧
  (∀ y ∈ d.source, y ∈ B ↔ (d y).val ∈ BoundaryData.modelFace 2 .halfSpace) ∧
  ∀ y ∈ B, y ∈ d.source → ∃ c ∈ W.smooth.smoothStructure.val,
    e.symm y ∈ c.source ∧
      (fun z => (d z).val) =ᶠ[𝓝 y] fun z => (c (e.symm z)).val

lemma cutTransition {B : Set X} {e : OpenPartialHomeomorph W.X X}
    (hb : B ⊆ e.target) {c d : HalfChart 1 X}
    (hc : CutChart Y j W e B c) (hd : CutChart Y j W e B d)
    {x : X} (hx : x ∈ B) (cx : x ∈ c.source) (dx : x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  obtain ⟨p,hp,hpx,ep⟩ := hc.2.2 x hx cx
  obtain ⟨q,hq,hqx,eq⟩ := hd.2.2 x hx dx
  obtain ⟨U,hU,hu,F,hF,hf⟩ :=
    chartContDiffAt_of_compatible (W.smooth.smoothStructure.property.1.2 p hp q hq) hpx hqx
  refine ⟨U,hU,by change (c x).val ∈ U; rw [ep.eq_of_nhds]; exact hu,F,hF,?_⟩
  filter_upwards [ep,eq,(e.symm.continuousAt (hb hx)).eventually hf] with y hy hy' h
  exact (congrArg F hy).trans (h.trans hy'.symm)

/-- A closed ambient surface supplies the interior charts. A single smooth
embedding from a surface with boundary supplies all exposed boundary charts.
The constructed atlas tests exactly the ambient plots, also at the cut. -/
theorem cutAtlas [T2Space X] [SecondCountableTopology X] [Nonempty W.X]
    (closed : IsBoundaryless Y.smooth) (hj : IsEmbedding j) (he : IsEmbedding i)
    (hi : IsSmoothEmbedding W.smooth Y.smooth (j ∘ i))
    {B U : Set X} (ho : IsOpen U) (bu : B ⊆ U) (hu : U ⊆ range i)
    (bd : ∀ x, i x ∈ U → (i x ∈ B ↔ x ∈ boundary W.smooth))
    (op : IsOpen (j '' Bᶜ)) :
    ∃ S : Manifold 2 .halfSpace X, boundary S = B ∧
      (∀ x, matchesAt (charts S) (charts Y.smooth) j x) ∧
      IsSmoothEmbedding S Y.smooth j ∧ IsSmoothEmbedding W.smooth S i := by
  have : Nonempty X := Nonempty.map i ‹Nonempty W.X›
  have eu := image_preimage_eq_of_subset hu
  obtain ⟨e,ei,_,et⟩ := openPart he (ho.preimage he.continuous) (by rwa [eu])
  have et' := et.trans eu
  have bt : B ⊆ e.target := et'.symm ▸ bu
  let A := {d | CutChart Y j W e B d}
  have cover : AtlasData.IsAtlas A := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨c,hc,tc,bc,oc⟩ := standard W.smooth (e.symm x)
      have marks (y : X) (hy : y ∈ e.target) :
          y ∈ B ↔ e.symm y ∈ boundary W.smooth := by
        have eq : i (e.symm y) = y := by rw [← ei]; exact e.right_inv hy
        have hu' : i (e.symm y) ∈ U := by rw [eq,← et']; exact hy
        exact (iff_of_eq (congrArg (· ∈ B) eq.symm)).trans (bd _ hu')
      refine ⟨e.symm.trans c,⟨boundaryTest hj hi he e ei tc,?_,?_⟩,bt hx,hc⟩
      · exact fun y hy => (marks y hy.1).trans (bc _ hy.2)
      · intro y hby hy
        obtain ⟨d,hd,hdy,ed⟩ := oc _ hy.2 ((marks y hy.1).mp hby)
        exact ⟨d,hd,hdy,(e.symm.continuousAt hy.1).eventually ed⟩
    · have oc : IsOpen Bᶜ := by
        exact (preimage_image_eq Bᶜ hj.injective) ▸ op.preimage hj.continuous
      obtain ⟨f,ef,fs,_⟩ := openPart hj oc op
      obtain ⟨c,hc,tc,bc,_⟩ := standard Y.smooth (f x)
      refine ⟨f.trans c,⟨?_,?_,?_⟩,by change x ∈ f.source; rw [fs]; exact hx,hc⟩
      · intro k s g z hz
        have test := tc s (f ∘ g) z hz.2
        rw [ef] at test
        unfold inducedPlots
        rw [test, ← hj.isInducing.continuousAt_iff]
        change (_ ∧ _) ↔ ContinuousAt g z ∧ ambient (fun y => (c (f y)).val) s g z
        rw [ef]
        rfl
      · intro y hy
        have hn : y ∉ B := by change y ∈ Bᶜ; rw [← fs]; exact hy.1
        exact iff_of_false hn (fun h => (show f y ∉ boundary Y.smooth by rw [closed]; simp)
          ((bc _ hy.2).mpr h))
      · intro y hy h
        exact (show y ∉ B by change y ∈ Bᶜ; rw [← fs]; exact h.1) hy |>.elim
  obtain ⟨S,_,bs,ps⟩ := assemble (inducedPlots Y j) B cover
    (fun _ h => h.1) (fun _ h => h.2.1)
    (fun _ hc _ hd _ hx => cutTransition bt hc hd hx)
  have mj : ∀ x, matchesAt (charts S) (charts Y.smooth) j x :=
    fun _ _ s g z _ => ps s g z
  have mi : ∀ x, matchesAt (charts W.smooth) (charts S) i x := by
    intro x k s g z _
    exact Iff.trans ⟨smoothPlots hi.1,recoverPlot (hj.comp he) hi⟩ (ps s (i ∘ g) z).symm
  exact ⟨S,bs,mj,embeddingOfMatches hj (smoothOfMatches hj.continuous mj) mj,
    embeddingOfMatches he (smoothOfMatches he.continuous mi) mi⟩
end Cut

section Retained
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

def oldInclusion : C.M.X → retained L b :=
  Set.codRestrict L.space.i _ (fun x => Or.inl (mem_range_self x))

def exposed : Set (retained L b) := Subtype.val ⁻¹' affected L b

def nearOld : Set (retained L b) :=
  Subtype.val ⁻¹' (L.space.j '' (selected L b)ᶜ)ᶜ

lemma nearOld_open : IsOpen (nearOld L b) := by
  have := L.space.hausdorff
  have := C.cn
  exact (((selected_clopen L b).2.isClosed_compl.isCompact.image
    L.space.right.continuous).isClosed.isOpen_compl).preimage continuous_subtype_val

lemma exposed_subset : exposed L b ⊆ nearOld L b := by
  intro x hx
  rintro ⟨y,hy,h⟩
  exact hy (show L.space.j y ∈ affected L b by rw [h]; exact hx)

lemma nearOld_subset : nearOld L b ⊆ range (oldInclusion L b) := by
  intro x hx
  obtain ⟨y,hy⟩ := x.property.resolve_right hx
  exact ⟨y,Subtype.ext hy⟩

lemma exposed_iff (hc : Full C) (x : C.M.X) (hx : oldInclusion L b x ∈ nearOld L b) :
    oldInclusion L b x ∈ exposed L b ↔ x ∈ boundary C.M.smooth := by
  rw [← hc.1]
  constructor
  · rintro ⟨y,_,he⟩
    obtain ⟨z,hz,_⟩ := (L.space.meet x y).mp he.symm
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    have eq := (L.space.meet _ _).mpr ⟨z,rfl,rfl⟩
    change L.space.i (C.F.map z) ∈ affected L b
    rw [eq]
    by_contra h
    exact hx ⟨_,h,eq.symm⟩

lemma interior_range :
    Subtype.val '' (exposed L b)ᶜ = (affected L b)ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    have h := (retained_partition L b).2.2.1.symm.subset (mem_univ y)
    exact ⟨⟨y,h.resolve_right hy⟩,hy,rfl⟩

theorem retained_smooth (hc : Full C) :
    ∃ S : Manifold 2 .halfSpace (retained L b), boundary S = exposed L b ∧
      (∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x) ∧
      IsSmoothEmbedding S L.smooth Subtype.val ∧
      IsSmoothEmbedding C.M.smooth S (oldInclusion L b) := by
  have ht : T2Space L.space.Y := L.space.hausdorff
  have hct : SecondCountableTopology L.space.Y := L.space.countable
  have htR : T2Space (retained L b) := inferInstance
  have hcR : SecondCountableTopology (retained L b) := inferInstance
  have : Nonempty C.M.X :=
    ⟨b (⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,⟨0,by simp⟩)⟩
  have he : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  apply @cutAtlas (retained L b) _ C.M (resultBody L) Subtype.val (oldInclusion L b) htR hcR
    ‹Nonempty C.M.X› L.closed.2 IsEmbedding.subtypeVal he L.left (exposed L b) (nearOld L b)
    (nearOld_open L b) (exposed_subset L b) (nearOld_subset L b) (exposed_iff L b hc)
  change IsOpen (Subtype.val '' (exposed L b)ᶜ : Set L.space.Y)
  rw [interior_range]
  exact (retained_partition L b).2.1.isOpen_compl
end Retained

section Restrict
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ModelKind}

/-- Smooth structure and intrinsic boundary on an open subfamily. -/
theorem restrictSmooth (S : Manifold n a X) {s : Set X} (ho : IsOpen s) :
    ∃ T : Manifold n a s, boundary T = Subtype.val ⁻¹' boundary S ∧
      (∀ x, matchesAt (charts T) (charts S) Subtype.val x) ∧
      IsSmoothEmbedding T S Subtype.val := by
  obtain ⟨T,_,eq,_⟩ := exists_openSubset_smoothManifold S s ho
  have test (x : s) : (x ∈ boundary T ↔ x.val ∈ boundary S) ∧
      matchesAt (charts T) (charts S) Subtype.val x := by
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
    let d := c.subtypeRestr (s := ⟨s,ho⟩) ⟨x⟩
    have hd : d ∈ T.smoothStructure.val := by
      rw [eq]
      exact subset_maximalExtension
        (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ S.smoothStructure.property.1 s ho)
        ⟨⟨x⟩,c,hc,rfl⟩
    have hy : x ∈ d.source := by simpa [d] using hx
    refine ⟨(intrinsicBoundary_iff_chart T d hd x hy).trans
      (intrinsicBoundary_iff_chart S c hc x.val hx).symm,?_⟩
    rintro k t f z rfl
    rw [testChart T hd t f z hy,testChart S hc t _ z hx]
    exact and_congr IsInducing.subtypeVal.continuousAt_iff Iff.rfl
  have m := fun x => (test x).2
  exact ⟨T,Set.ext fun x => (test x).1,m,embeddingOfMatches IsEmbedding.subtypeVal
    (smoothOfMatches continuous_subtype_val m) m⟩
end Restrict


open C3_1
section FaceConstruction
variable {A : HandleData.Closed.{u} 1} {W : Body.{u} 2}

lemma fullFace {f : A.X → W.X} (hf : Param A.smooth W.smooth f)
    (hb : range f = boundary W.smooth) :
    ∃ F : Face W A, F.map = f := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let i : A.X → boundary W.smooth := codRestrict f _ (fun x => hb ▸ mem_range_self x)
  have hi : Continuous i := (continuous_iff_continuousAt.mpr fun x => (hf.sm x).1).codRestrict _
  have r : range i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨z,hz⟩ := hb.symm.subset x.property
    exact ⟨z,Subtype.ext hz⟩
  have := A.closed.1
  exact ⟨⟨i,T,hT,((boundaryParam (W := W) hT).lift (f := i) hf hi).embedding,
    by rw [r]; exact isClopen_univ⟩,rfl⟩

lemma product_restrict {X : Type u} [TopologicalSpace X] {a : ModelKind} {T : Manifold 1 a X} {B : HandleData.Closed.{u} 1} {f : B.X → W.X}
    {k : X → B.X} (hk : openProduct (charts T) (charts B.smooth) k)
    (J : Collar B.smooth W f) :
    openProduct (pair (charts T) (ambient Subtype.val)) (charts W.smooth)
      (J.j ∘ Prod.map k (id : Ico (0:ℝ) J.width → _)) := by
  refine ⟨J.product.1.comp (hk.1.prodMap IsOpenEmbedding.id),?_⟩
  intro z d s p x _
  exact (and_congr_left' (hk.2 _ d s (Prod.fst ∘ p) x rfl)).trans
    (J.product.2 _ d s (Prod.map k id ∘ p) x rfl)

lemma liftProduct {V : Body.{u} 2} {j : V.X → W.X} (hj : IsEmbedding j)
    (hp : ∀ x, matchesAt (charts V.smooth) (charts W.smooth) j x)
    {Z : Type u} [TopologicalSpace Z] {P : Plots Z} {g : Z → V.X}
    (h : openProduct P (charts W.smooth) (j ∘ g)) :
    openProduct P (charts V.smooth) g := by
  have co : Continuous g := hj.isInducing.continuous_iff.mpr h.1.continuous
  refine ⟨⟨IsEmbedding.of_comp co hj.continuous h.1.isEmbedding,?_⟩,?_⟩
  · have ht := h.1.isOpen_range.preimage hj.continuous
    rwa [range_comp, preimage_image_eq _ hj.injective] at ht
  · intro z d s f x _
    exact (h.2 _ d s f x rfl).trans (hp _ d s (g ∘ f) x rfl).symm
end FaceConstruction

open private diffeoOpen from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
section Split
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

def bases : Set C.A.X := (C.G.map ∘ C.h) ⁻¹' selected L b

lemma bases_clopen : IsClopen (bases L b) :=
  (selected_clopen L b).preimage
    ((continuous_iff_continuousAt.mpr fun x => ((faceParam C.G).sm x).1).comp
      (diffeoOpen C.diffeo).continuous)

end Split
lemma composeProduct {X Z K : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace K] {f : X → Z} {g : Z → K} {P : Plots X} {Q : Plots Z} {H : Plots K}
    (hf : openProduct P Q f) (hg : openProduct Q H g) :
    openProduct P H (g ∘ f) := by
  refine ⟨hg.1.comp hf.1,?_⟩
  intro x d s p z _
  exact (hf.2 _ d s p z rfl).trans (hg.2 _ d s (f ∘ p) z rfl)

section Count
open Cap.Polar
variable {C : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)
  {n : ℕ} (M : Family C.N n)

lemma rimCoordinates (hc : Full C) :
    ∃ e : (Fin n × U) ≃ₜ boundary C.M.smooth, ∀ i z,
      L.space.i (e (i,z)).val = L.space.j (M.d (i,rimPoint z)) := by
  obtain ⟨w,hw⟩ := rimEquiv C.G hc.2 M
  have := C.A.closed.1
  have := C.M.smooth.topologicalManifold.hausdorff
  have co := continuous_iff_continuousAt.mpr fun x => ((faceParam C.F).sm x).1
  have bij : Function.Bijective C.F.incl := by
    refine ⟨fun x y h => (faceParam C.F).inj (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨z,hz⟩ := hc.1.symm.subset x.property
    exact ⟨z,Subtype.ext hz⟩
  let v : C.A.X ≃ₜ boundary C.M.smooth :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective C.F.incl bij)
      (IsInducing.subtypeVal.continuous_iff.mpr co)
  obtain ⟨ch,g,cg,hg,gh⟩ := C.diffeo
  let H : C.B.X ≃ₜ C.A.X := ⟨⟨g,C.h,gh,hg⟩,continuous_iff_continuousAt.mpr
    fun x => (cg x).1,continuous_iff_continuousAt.mpr fun x => (ch x).1⟩
  refine ⟨w.trans (H.trans v),fun i z => (L.space.meet _ _).mpr ⟨g (w (i,z)),rfl,?_⟩⟩
  rw [gh _,hw]

lemma diskPreconnected (m : ℕ) : PreconnectedSpace (Disk m) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  simpa [Metric.closedBall] using!
    (convex_closedBall (0 : V m) (1 : ℝ)).isPreconnected

lemma sameLabel {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {X : Type*} [TopologicalSpace X] (e : (Fin n × Z) ≃ₜ X) (x y : X) :
    y ∈ connectedComponent x ↔ (e.symm y).1 = (e.symm x).1 := by
  have iff : y ∈ connectedComponent x ↔ e.symm y ∈ connectedComponent (e.symm x) :=
    ⟨fun h => e.symm.continuous.mapsTo_connectedComponent x h,fun h => by
      simpa using e.continuous.mapsTo_connectedComponent _ h⟩
  rw [iff,← Prod.eta (e.symm x),connectedComponent_prod,
    connectedComponent_eq_singleton,PreconnectedSpace.connectedComponent_eq_univ]
  simp

end Count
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
  exact image_preimage_eq_of_subset ((exposed_subset L b).trans (nearOld_subset L b))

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

lemma retained_untwisted (hc : Caps C) (ha : framed C.M b) (bs : boundary S = exposed L b) :
    Untwisted (W := ⟨_,_,S⟩) (oldInclusion L b ∘ b) ↔ Untwisted (W := C.M) b := by
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  constructor
  · rintro ⟨y,s,hs,hb,hr⟩
    have sub : s ⊆ exposed L b := fun _ hx => bs.subset (hb hx).1
    have h := sub.trans ((exposed_subset L b).trans (nearOld_subset L b))
    refine ⟨y,oldInclusion L b ⁻¹' s,hi.isInducing.isPreconnected_image.mp
      (by rwa [image_preimage_eq_of_subset h]),?_,hr⟩
    intro x hx
    refine ⟨(exposed_iff L b hc.1 x (exposed_subset L b (sub hx))).mp (sub hx),?_⟩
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
      L.space.i ⁻¹' (L.space.j '' (selected L b)ᶜ) := by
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
    (((retained_partition L b).2.1.preimage L.space.left.continuous).isOpen_compl)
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
    have hcl := ((selected_clopen L b).2.isClosed_compl.isCompact.image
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

lemma unionFace (hi : Param B.smooth W.smooth i)
    (hb : range i ⊆ boundary W.smooth)
    (hc : IsClopen (Subtype.val ⁻¹' range i : Set (boundary W.smooth))) :
    ∃ F : Face W B, F.map = i := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let j := codRestrict i _ (fun x => hb (mem_range_self x))
  have cj : Continuous j :=
    (continuous_iff_continuousAt.mpr fun x => (hi.sm x).1).codRestrict _
  have := B.closed.1
  have eq : range j = (Subtype.val ⁻¹' range i : Set (boundary W.smooth)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_range_self z
    · rintro ⟨z,hz⟩
      exact ⟨z,Subtype.ext hz⟩
  exact ⟨⟨j,T,hT,((boundaryParam (W := W) hT).lift (f := j) hi cj).embedding,
    by rw [eq]; exact hc⟩,rfl⟩
end Transport

section Other
variable {C D : Input.{u} 1} (L : Joined C) (b : Wall 1 1 → C.M.X)

abbrev OtherBase := ↥((bases L b)ᶜ : Set C.A.X)
abbrev OtherDisks := ↥((selected L b)ᶜ : Set C.N.X)

def otherLeft (z : OtherBase L b) := C.F.map z.val

def otherRight (z : OtherBase L b) : OtherDisks L b :=
  ⟨C.G.map (C.h z.val),z.property⟩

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

lemma otherRight_range (hc : Full C) :
    range (otherRight L b) = (Subtype.val ⁻¹' boundary C.N.smooth : Set (OtherDisks L b)) := by
  ext x
  rw [← hc.2]
  constructor
  · rintro ⟨z,rfl⟩
    exact mem_range_self (C.h z.val)
  · rintro ⟨z,hz⟩
    obtain ⟨_,_,_,_,hi⟩ := C.diffeo
    obtain ⟨w,rfl⟩ := hi.surjective z
    have hw : C.G.map (C.h w) ∉ selected L b := hz.symm ▸ x.property
    exact ⟨⟨w,hw⟩,Subtype.ext hz⟩

lemma otherIn (p : OtherBase L b × Ico (0:ℝ) C.R.width) :
    C.R.j (C.h p.1.val,p.2) ∈ (selected L b)ᶜ := by
  let f := fun t : Ico (0:ℝ) C.R.width => C.R.j (C.h p.1.val,t)
  have co : Continuous f := C.R.product.1.continuous.comp (continuous_const.prodMk continuous_id)
  have : PreconnectedSpace (Ico (0:ℝ) C.R.width) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  exact (isPreconnected_range co).subset_isClopen (selected_clopen L b).compl
    ⟨_,⟨_,C.R.base (C.h p.1.val)⟩,p.1.property⟩ (mem_range_self p.2)

def otherCollar (p : OtherBase L b × Ico (0:ℝ) C.R.width) : OtherDisks L b :=
  ⟨_,otherIn L b p⟩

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
  capProduct : openProduct (pair (charts T) (ambient Subtype.val)) (charts R) (otherCollar L b)

theorem otherCaps (hc : Caps C) (A : Attachment C.M D.M b) :
    Nonempty (OtherCaps L b A) := by
  have := C.A.closed.1
  obtain ⟨T,bt,ht,et⟩ := restrictSmooth C.A.smooth (bases_clopen L b).compl.2
  obtain ⟨R,br,hr,er⟩ := restrictSmooth C.N.smooth (selected_clopen L b).compl.2
  have ct : IsClosedManifold T := by
    refine ⟨isCompact_iff_compactSpace.mp (bases_clopen L b).compl.1.isCompact,?_⟩
    unfold IsBoundaryless
    rw [bt,C.A.closed.2]
    rfl
  let B : HandleData.Closed 1 := ⟨⟨_,_,T⟩,ct⟩
  have p : openProduct (charts T) (charts C.A.smooth) Subtype.val :=
    ⟨(bases_clopen L b).compl.2.isOpenEmbedding_subtypeVal,ht⟩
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
  obtain ⟨G,hG⟩ := fullFace (W := ⟨_,_,R⟩) (A := B) pg ((otherRight_range L b hc.1).trans br.symm)
  let J : Collar T C.M (otherLeft L b) :=
    ⟨C.L.width,C.L.pos,C.L.j ∘ Prod.map Subtype.val id,fun x => C.L.base x.val,
      fun x => C.L.inward _,product_restrict (B := C.A) p C.L⟩
  obtain ⟨K,hK,hb,hp'⟩ := pushCollar (B := B) A J rg.subset
  exact ⟨⟨T,ct,ht,R,hr,br,F,G,hF,hG,K,hK,hb,hp',
    liftProduct (V := ⟨_,_,R⟩) (W := C.N) (g := otherCollar L b)
      IsEmbedding.subtypeVal hr (product_restrict (B := C.B) q C.R)⟩⟩
end Other

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A)

def input : Input.{u} 1 := by
  have := C.cn
  let cn : CompactSpace (OtherDisks L b) :=
    isCompact_iff_compactSpace.mp (selected_clopen L b).compl.1.isCompact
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
    j := otherCollar L b
    base := by
      intro z
      rw [H.onRight]
      exact Subtype.ext (C.R.base (C.h z.val))
    inward := by
      intro p
      change otherCollar L b p ∈ boundary H.R ↔ _
      rw [H.bd]
      exact C.R.inward (C.h p.1.val,p.2)
    product := H.capProduct }
  exact ⟨D.M,N,D.cm,cn,B,B,H.left,H.right,J,K,id,identitySmooth H.T,id,
    identitySmooth H.T,fun _ => rfl,fun _ => rfl⟩

theorem outgoing (hc : Caps C) (Z : Space H.input) :
    ∃ (k : ModelKind) (S : Manifold 2 k Z.Y),
      IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding H.R S Z.j ∧
      openProduct (pair (charts H.T) (ambient Subtype.val)) (charts S) Z.seam ∧
      boundary S = Z.i '' (boundary D.M.smooth \
        A.old '' (boundary C.M.smooth \ touched C.M b)) := by
  obtain ⟨k,S,hi,hj,_,_,hz,bd,_⟩ := DGlue.glue H.input Z
  refine ⟨k,S,hi,hj,hz,bd.trans ?_⟩
  have hl : range H.input.F.map = A.old '' (boundary C.M.smooth \ touched C.M b) := by
    change range H.left.map = _
    rw [H.onLeft,range_comp,otherLeft_range L b hc A.foot]
  have hr : range H.input.G.map = boundary H.input.N.smooth := by
    change range H.right.map = boundary H.R
    rw [H.onRight,otherRight_range L b hc.1,H.bd]
  rw [hr,sdiff_self,image_empty,union_empty]
  exact congrArg (Z.i '' ·) (congrArg (boundary D.M.smooth \ ·) hl)

end OtherCaps

namespace OtherCaps
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b}

def otherInclusion (L : Joined C) (b : Wall 1 1 → C.M.X)
    (y : OtherDisks L b) : retained L b :=
  ⟨L.space.j y.val,Or.inr ⟨y.val,y.property,rfl⟩⟩

lemma otherMeet (x : C.M.X) (y : OtherDisks L b) :
    oldInclusion L b x = otherInclusion L b y ↔
      ∃ z, otherLeft L b z = x ∧ otherRight L b z = y := by
  rw [Subtype.ext_iff]
  change L.space.i x = L.space.j y.val ↔ _
  rw [L.space.meet]
  constructor
  · rintro ⟨z,hz,hy⟩
    have h : C.G.map (C.h z) ∉ selected L b := hy.symm ▸ y.property
    exact ⟨⟨z,h⟩,hz,Subtype.ext hy⟩
  · rintro ⟨z,hz,hy⟩
    exact ⟨z.val,hz,congrArg Subtype.val hy⟩

lemma otherQuotient (L : Joined C) (b : Wall 1 1 → C.M.X) :
    IsQuotientMap (Sum.elim (oldInclusion L b) (otherInclusion L b)) := by
  have := L.space.hausdorff
  have := C.cm
  have := C.cn
  have : CompactSpace (OtherDisks L b) :=
    isCompact_iff_compactSpace.mp (selected_clopen L b).compl.1.isCompact
  have co : Continuous (Sum.elim (oldInclusion L b) (otherInclusion L b)) :=
    (L.space.left.continuous.codRestrict _).sumElim
      ((L.space.right.continuous.comp continuous_subtype_val).subtype_mk _)
  apply co.isClosedMap.isQuotientMap co
  intro x
  rcases x.property with ⟨y,h⟩|⟨y,hy,h⟩
  · exact ⟨Sum.inl y,Subtype.ext h⟩
  · exact ⟨Sum.inr ⟨y,hy⟩,Subtype.ext h⟩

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
  have hq : IsQuotientMap q := otherQuotient L b
  have hp : Continuous p := (Z.left.continuous.comp A.oldEmb.continuous).sumElim Z.right.continuous
  have cross (x : C.M.X) (y : OtherDisks L b) :
      q (Sum.inl x) = q (Sum.inr y) ↔ p (Sum.inl x) = p (Sum.inr y) := by
    change oldInclusion L b x = otherInclusion L b y ↔ Z.i (A.old x) = Z.j y
    rw [otherMeet,newMeet]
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
    isCompact_iff_compactSpace.mp (retained_partition L b).1.isCompact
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
      obtain ⟨y|y,rfl⟩ := (otherQuotient L b).surjective x
      · change f (oldInclusion L b y) = _ at h
        rw [hl] at h
        obtain ⟨z,hz,hp⟩ := (A.meet y p).mp (Z.left.injective h)
        exact ⟨z,congrArg (oldInclusion L b) hz,hp⟩
      · change f (otherInclusion L b y) = _ at h
        rw [hr] at h
        obtain ⟨z,hz,hzy⟩ := (newMeet H Z (A.block p) y).mp h.symm
        obtain ⟨w,hw,hp⟩ := (A.meet _ _).mp hz
        exact ⟨w,(otherMeet _ _).mpr ⟨z,hw.symm,hzy⟩,hp⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (hl _).trans (congrArg Z.i ((A.meet _ _).mpr ⟨z,rfl,rfl⟩))
  have := L.space.compact
  have := Z.hausdorff
  have : CompactSpace (retained L b) :=
    isCompact_iff_compactSpace.mp (retained_partition L b).1.isCompact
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
    oldInclusion L b x ∈ nearOld L b ↔ x ∉ boundary C.M.smooth \ touched C.M b := by
  constructor
  · rintro hx ⟨h,h'⟩
    exact h' ((exposed_old L b hc ha).subset ((exposed_iff L b hc.1 x hx).mpr h))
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
    (nearOld_open L b) (nearOld_subset L b) fun x => (near_old_iff hc ha _).mpr (away x)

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
      exact (exposed_iff L b hc.1 _ ((near_old_iff hc A.foot _).mpr (away p))).trans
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
  have hm : (⟨z,hz⟩,⟨0,le_rfl,hr⟩) ∈ (oldInclusion L b ∘ l) ⁻¹' nearOld L b := by
    change oldInclusion L b (l (⟨z,hz⟩,⟨0,le_rfl,hr⟩)) ∈ nearOld L b
    rw [(base _ rfl).1]
    apply (near_old_iff hc A.foot _).mpr
    exact fun t => t.2 ⟨{b z},isPreconnected_singleton,singleton_subset_iff.mpr t.1,
      rfl,_,rfl,mem_range_self _⟩
  obtain ⟨V,d,hv,hd,ov,zv,dp,hsub⟩ := narrowStrip ho hz hr
    ((nearOld_open L b).preimage (hi.continuous.comp hL.1.continuous)) hm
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

open private pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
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
      refine ⟨t,rfl,otherInclusion L b (otherCollar L b (p.1,s)),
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

lemma capEmbedding (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x) :
    IsSmoothEmbedding H.R S (otherInclusion L b) := by
  have e : IsEmbedding (otherInclusion L b) :=
    (L.space.right.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ (selected L b)ᶜ))).codRestrict (retained L b) (fun y => (otherInclusion L b y).property)
  have m : ∀ x, matchesAt (charts H.R) (charts S) (otherInclusion L b) x := by
    intro x d s p z _
    exact (H.disks _ d s p z rfl).trans (Iff.trans
      ⟨smoothPlots L.right.1,recoverPlot L.space.right L.right⟩
      (ms _ d s (otherInclusion L b ∘ p) z rfl).symm)
  exact embeddingOfMatches e (smoothOfMatches e.continuous m) m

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
    by_cases hnear : oldInclusion L b y ∈ nearOld L b
    · have ho := Filter.mem_of_superset ((nearOld_open L b).mem_nhds hnear) (nearOld_subset L b)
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
      obtain ⟨u|v,rfl⟩ := (otherQuotient L b).surjective y
      · exact (hy (mem_range_self u)).elim
      · exact mem_range_self v
    obtain ⟨y,rfl⟩ := sub h
    have e : IsEmbedding (otherInclusion L b) :=
      (L.space.right.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ (selected L b)ᶜ))).codRestrict (retained L b) (fun y => (otherInclusion L b y).property)
    apply through_embedding (W := ⟨_,_,S⟩) (X := ⟨_,_,H.R⟩) (Y := ⟨_,_,T⟩)
      P.oldEmb e (capEmbedding H ms) y (Filter.mem_of_superset (oo.mem_nhds h) sub)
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

open CapComparison Classical
section Exchange
variable {W Y : Body.{u} 2}

lemma idDiff (W : Body.{u} 2) : IsDiffeomorphism W.smooth W.smooth id :=
  ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩

lemma disksAlong {n : ℕ} (d : Disks Y n) (h : Unchanged W Y) : Disks W n := by
  obtain ⟨e,p,b⟩ := d
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg,_⟩ := inv hf
  obtain ⟨a,rfl⟩ := homeo hg
  refine ⟨e.trans a,fun i z k s q x hx => (p i z k s q x hx).trans
    (diffeoPlots hg ((fun t => e (i,t)) ∘ q) x),fun i z => (bd hg _).trans (b i z)⟩

lemma modelAlong (h : Unchanged W Y) :
    (RoundSphere W → RoundSphere Y) ∧ (RP W → RP Y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨e,rfl⟩ := homeo hf
  constructor
  · rintro ⟨a,p⟩
    exact ⟨a.trans e,fun z k s q x hx => (p z k s q x hx).trans (diffeoPlots hf (a ∘ q) x)⟩
  · rintro ⟨G,a,p⟩
    exact ⟨G,a.trans e,fun z k s q x hx => (p z k s q x hx).trans (diffeoPlots hf (a ∘ q) x)⟩

lemma pullCap (E : Input.{u} 1) (he : Full E) (cw : CompactSpace W.X)
    {j : W.X → E.M.X} (hj : IsEmbedding j) (sj : IsSmoothEmbedding W.smooth E.M.smooth j)
    {s : Set W.X} (hs : s ⊆ boundary W.smooth)
    (cs : IsClopen (Subtype.val ⁻¹' s : Set (boundary W.smooth)))
    (eq : boundary E.M.smooth = j '' s) :
    ∃ D : Input.{u} 1, ∃ e : W.X ≃ₜ D.M.X, IsDiffeomorphism W.smooth D.M.smooth e ∧
      range D.F.map = e '' s ∧ D.N = E.N ∧ range D.G.map = boundary D.N.smooth := by
  choose i hi hi' using fun x => eq.subset (he.1.subset (mem_range_self x))
  have ji : j ∘ i = E.F.map := funext hi'
  have pi := (paramEmb sj).lift (f := i) (by rw [ji]; exact faceParam E.F)
    (hj.isInducing.continuous_iff.mpr (by rw [ji]; exact (faceEmb E.F).continuous))
  have ri : range i = s := by
    apply Set.image_injective.mpr hj.injective
    rw [← range_comp,ji,he.1,eq]
  obtain ⟨F,hF⟩ := unionFace (W := W) (B := E.A) pi (ri.subset.trans hs) (by rwa [ri])
  obtain ⟨T,nt,K,_⟩ := DCollar.full W
  have ci : Continuous F.incl := IsInducing.subtypeVal.continuous_iff.mpr (faceEmb F).continuous
  have := E.A.closed.1
  have fi := ((boundaryParam (W := W) nt).lift (f := F.incl) (faceParam F) ci).embedding
  obtain ⟨J,_⟩ := DCollar.restrict K E.A.toBody F.incl fi F.components.2
  exact ⟨⟨W,E.N,cw,E.cn,E.A,E.B,F,E.G,J,E.R,E.h,E.diffeo⟩,Homeomorph.refl _,idDiff W,
    (congrArg range hF).trans (ri.trans (image_id _).symm),rfl,he.2⟩
end Exchange
end JointTopology.Bands.SingleCollar
namespace JointTopology.Bands
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1 CapComparison Classical
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u
open private Maps Maps.mk seam patch minus plus from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

def makeSpace (I : Input.{u} 1) (W : Body.{u} 2) (cw : CompactSpace W.X)
    (i : I.M.X → W.X) (j : I.N.X → W.X) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (me : ∀ x y, i x = j y ↔ ∃ a, I.F.map a = x ∧ I.G.map (I.h a) = y)
    (q : IsQuotientMap (Sum.elim i j)) :
    Space I := by
  let P : Maps I W.X := Maps.mk i j hi hj me q
  exact ⟨W.X,cw,W.smooth.topologicalManifold.hausdorff,
    W.smooth.topologicalManifold.secondCountable,i,j,hi,hj,me,q,seam P,patch P,
    minus P,plus P⟩
namespace SingleCollar
section
variable {C D : Input.{u} 1} {L : Joined C} {b : Wall 1 1 → C.M.X}
    {A : Attachment C.M D.M b} (H : OtherCaps L b A)
    {S : Manifold 2 .halfSpace (retained L b)}

lemma innerPartial (hc : Caps C) (bs : boundary S = exposed L b)
    (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (dis : ∃ n, Disks H.input.N n) :
    ∃ (I : Input.{u} 1) (Z : Space I) (k : ModelKind) (T : Manifold 2 k Z.Y),
      PartialCap I Z T ∧ (⟨Z.Y,k,T⟩ : Body 2) = ⟨_,_,S⟩ ∧
      ∃ e : C.M.X ≃ₜ I.M.X, IsDiffeomorphism C.M.smooth I.M.smooth e ∧
        range I.F.map = e '' (boundary C.M.smooth \ touched C.M b) := by
  let B : HandleData.Closed 1 := ⟨⟨_,_,H.T⟩,H.closed⟩
  have op : openProduct (charts H.T) (charts C.A.smooth) Subtype.val :=
    ⟨(bases_clopen L b).compl.2.isOpenEmbedding_subtypeVal,H.plots⟩
  have et := embeddingOfMatches op.1.isEmbedding (smoothOfMatches op.1.continuous op.2) op.2
  have pf : Param H.T C.M.smooth (otherLeft L b) := (paramEmb et).comp (faceParam C.F)
  have rg := otherLeft_range L b hc A.foot
  have cl : IsClopen (Subtype.val ⁻¹' range (otherLeft L b) : Set (boundary C.M.smooth)) := by
    have eq : (Subtype.val ⁻¹' range (otherLeft L b) : Set (boundary C.M.smooth)) =
        C.F.incl '' (bases L b)ᶜ := by
      ext x
      constructor
      · rintro ⟨z,hz⟩; exact ⟨z.val,z.property,Subtype.ext hz⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
    rw [eq]
    have := C.A.closed.1
    have := C.M.smooth.topologicalManifold.hausdorff
    have e : IsEmbedding C.F.incl := IsEmbedding.of_comp (IsInducing.subtypeVal.continuous_iff.mpr (faceEmb C.F).continuous) continuous_subtype_val (faceEmb C.F)
    exact ⟨((bases_clopen L b).compl.1.isCompact.image e.continuous).isClosed,
      (show IsOpenEmbedding C.F.incl from ⟨e,C.F.components.2⟩).isOpenMap _ (bases_clopen L b).compl.2⟩
  obtain ⟨F,hF⟩ := unionFace (W := C.M) (B := B) pf (rg.subset.trans sdiff_subset) cl
  let J : Collar B.smooth C.M F.map :=
    ⟨C.L.width,C.L.pos,C.L.j ∘ Prod.map Subtype.val id,
      fun x => (C.L.base x.val).trans (congrFun hF x).symm,
      fun x => C.L.inward _,product_restrict (B := C.A) op C.L⟩
  let I : Input.{u} 1 := ⟨C.M,H.input.N,C.cm,H.input.cn,B,B,F,H.right,J,H.input.R,
    id,⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩⟩
  have := L.space.compact
  have := L.space.hausdorff
  have := L.space.countable
  have cw : CompactSpace (retained L b) := isCompact_iff_compactSpace.mp (retained_partition L b).1.isCompact
  have hi : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  have hj : IsEmbedding (OtherCaps.otherInclusion L b) :=
    (L.space.right.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ (selected L b)ᶜ))).codRestrict (retained L b) (fun y => (OtherCaps.otherInclusion L b y).property)
  have me (x : C.M.X) (y : OtherDisks L b) :
      oldInclusion L b x = OtherCaps.otherInclusion L b y ↔
        ∃ a, F.map a = x ∧ H.right.map a = y := by
    rw [hF,H.onRight]; exact OtherCaps.otherMeet x y
  let Z := makeSpace I ⟨_,_,S⟩ cw _ _ hi hj me (OtherCaps.otherQuotient L b)
  have gr : range I.G.map = boundary I.N.smooth := by
    change range H.right.map = boundary H.R
    rw [H.onRight,otherRight_range L b hc.1,H.bd]
  refine ⟨I,Z,_,S,⟨dis,gr,hs,H.capEmbedding ms,⟨Z.patch,?_⟩,?_⟩,rfl,
    Homeomorph.refl _,idDiff C.M,?_⟩
  · let g : Strip I → Strip C := fun p => (p.1.val,p.2)
    have eq (p : Strip I) : (Z.seam p : retained L b).val = L.space.seam (g p) := by
      rcases le_total p.2.val 0 with h|h
      · rw [Z.minus p h,L.space.minus (g p) h]; rfl
      · rw [Z.plus p h,L.space.plus (g p) h]; rfl
    intro z d s p x _
    have e : Subtype.val ∘ (Z.seam ∘ p : s → retained L b) = L.space.seam ∘ g ∘ p :=
      funext fun y => eq _
    refine (and_congr_left' (H.plots _ d s (Prod.fst ∘ p) x rfl)).trans
      ((L.seam.2 _ d s (g ∘ p) x rfl).trans ?_)
    rw [← e]
    exact (ms _ d s (Z.seam ∘ p) x rfl).symm
  · change boundary S = oldInclusion L b '' (boundary C.M.smooth \ range F.map)
    rw [hF,rg,sdiff_sdiff_cancel_left (show touched C.M b ⊆ boundary C.M.smooth from
      fun _ ⟨_,_,hs,hx,_⟩ => hs hx),bs,exposed_image L b hc A.foot]
  · exact (congrArg range hF).trans (rg.trans (image_id _).symm)
end
section Exchange

lemma oneOfConnected (E : Input.{u} 1) (N : Joined E) (hc : Caps E)
    (h : IsConnected (boundary E.M.smooth)) : Disks E.N 1 := by
  obtain ⟨full,n,d,p,b⟩ := hc
  obtain ⟨e,_⟩ := rimCoordinates N (n := n) ⟨d,p,b⟩ full
  have := isConnected_iff_connectedSpace.mp h
  let i := (e.symm (Classical.arbitrary _)).1
  have const : ∀ x, (e.symm x).1 = i := fun x =>
    PreconnectedSpace.constant inferInstance e.symm.continuous.fst
  have sub : Subsingleton (Fin n) := ⟨fun a b => by
    have h1 := const (e (a,1))
    have h2 := const (e (b,1))
    simpa using h1.trans h2.symm⟩
  have hn : n = 1 := by
    have : Nonempty (Fin n) := ⟨i⟩
    simpa using (Fintype.card_eq_one_iff (α := Fin n)).mpr ⟨i,fun _ => Subsingleton.elim _ _⟩
  subst n
  exact ⟨d,p,b⟩

lemma finish (stages : capInStagesType.{u}) (sphere : sphereComplementType.{u})
    (D : Input.{u} 1) (Q : Joined D) (cd : Caps D)
    (I : Input.{u} 1) (Z : Space I) {k : ModelKind} (T : Manifold 2 k Z.Y)
    (im : I.M = D.M) (pi : PartialCap I Z T) (ci : IsConnected (range I.F.map))
    (p : Prop) (model : ∀ E : Input.{u} 1, ∀ N : Joined E,
      E.M = (⟨Z.Y,k,T⟩ : Body 2) → Caps E →
      if p then Disks E.N 2 ∧ RoundSphere (resultBody N)
      else Disks E.N 1 ∧ RP (resultBody N)) :
    ∃ (O : Input.{u} 1) (e : I.M.X ≃ₜ O.M.X),
      IsDiffeomorphism I.M.smooth O.M.smooth e ∧
      range O.F.map = boundary O.M.smooth \ e '' range I.F.map ∧
      Disks O.N (if p then 2 else 1) ∧ range O.G.map = boundary O.N.smooth ∧
      ∃ (V : Space O) (l : ModelKind) (S : Manifold 2 l V.Y),
        IsSmoothEmbedding O.M.smooth S V.i ∧ IsSmoothEmbedding O.N.smooth S V.j ∧
        openProduct (pair (charts O.A.smooth) (ambient Subtype.val)) (charts S) V.seam ∧
        boundary S = V.i '' (boundary O.M.smooth \ range O.F.map) ∧
        if p then Disks ⟨V.Y,l,S⟩ 1
        else ∃ (J : Input.{u} 1) (M : Joined J), Full J ∧
          J.M = (⟨V.Y,l,S⟩ : Body 2) ∧ Disks J.N 1 ∧ RP (resultBody M) := by
  obtain ⟨E,N,em,ce,un⟩ := stages D Q cd I Z T im pi
  have h := model E N em ce
  have de : Disks E.N (if p then 2 else 1) := by
    by_cases hp : p <;> simp only [hp,ite_true,ite_false] at h ⊢
    all_goals exact h.1
  obtain ⟨_,_,hi,_,_,bt⟩ := pi
  let s := boundary I.M.smooth \ range I.F.map
  have cs : IsClopen (Subtype.val ⁻¹' s : Set (boundary I.M.smooth)) := by
    have eq : (Subtype.val ⁻¹' s : Set (boundary I.M.smooth)) = (range I.F.incl)ᶜ := by
      ext x
      simp [s,Face.map,Subtype.val_inj]
    rw [eq]; exact I.F.components.compl
  have aux (U : Body.{u} 2) (hu : U = (⟨Z.Y,k,T⟩ : Body 2)) :
      ∃ j : I.M.X → U.X, IsEmbedding j ∧ IsSmoothEmbedding I.M.smooth U.smooth j ∧
        boundary U.smooth = j '' s := by
    subst U; exact ⟨Z.i,Z.left,hi,bt⟩
  obtain ⟨j,hj,sj,bj⟩ := aux _ em
  obtain ⟨O,e,he,fo,no,go⟩ := pullCap E ce.1 I.cm hj sj sdiff_subset cs bj
  have do' : Disks O.N (if p then 2 else 1) := no.symm ▸ de
  have eb : e '' boundary I.M.smooth = boundary O.M.smooth := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact e.injective.mem_set_image.trans (bd he x).symm
  have eq : range O.F.map = boundary O.M.smooth \ e '' range I.F.map := by
    rw [fo,← eb]; exact Set.image_sdiff e.injective _ _
  obtain ⟨V⟩ := DGlue.topology O
  obtain ⟨l,S,il,ir,_,_,se,bs,_⟩ := DGlue.glue O V
  rw [go,sdiff_self,image_empty,union_empty] at bs
  refine ⟨O,e,he,eq,do',go,V,l,S,il,ir,se,bs,?_⟩
  obtain ⟨C,cm,fc,dc,⟨L⟩⟩ := Cap.cap O.M O.cm
  obtain ⟨K,P,km,ck,⟨f,hf⟩⟩ := stages C L ⟨fc,dc⟩ O V S cm.symm ⟨⟨_,do'⟩,go,il,ir,se,bs⟩
  have ud : Unchanged D.M C.M := by rw [← im,cm]; exact ⟨e,he⟩
  obtain ⟨g,hg⟩ := compareFullCaps D C Q L cd ⟨fc,dc⟩ ud
  obtain ⟨a,ha⟩ := un
  obtain ⟨r,hr,_⟩ := inv ha
  have u : Unchanged (resultBody N) (resultBody P) :=
    ⟨_,CapComparison.trans hr (CapComparison.trans hg hf)⟩
  have sub : range I.F.map ⊆ boundary I.M.smooth := by
    rintro _ ⟨x,rfl⟩; exact (I.F.incl x).property
  have co : IsConnected (boundary K.M.smooth) := by
    rw [km]
    change IsConnected (boundary S)
    rw [bs,eq,sdiff_sdiff_cancel_left (show e '' range I.F.map ⊆ boundary O.M.smooth by
      rw [← eb]; exact image_mono sub)]
    exact (ci.image _ e.continuous.continuousOn).image _ V.left.continuous.continuousOn
  have one := oneOfConnected K P ck co
  by_cases hp : p
  · rw [ite_eq_left hp] at h ⊢
    rw [← km]
    exact sphere K P ck.1 one ((modelAlong u).1 h.2)
  · rw [ite_eq_right hp] at h ⊢
    exact ⟨K,P,ck.1,km,one,(modelAlong u).2 h.2⟩
end Exchange
end SingleCollar
end JointTopology.Bands
namespace JointTopology.Bands.SingleCollar
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1 CapComparison Classical
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u
open scoped ContDiff

abbrev Cylinder := Sphere 2 × unitInterval
abbrev cylPlots : Plots Cylinder := pair (ambient Subtype.val) (ambient Subtype.val)
structure Tube (W : Body.{u} 2) where
  e : Cylinder ≃ₜ W.X
  plots : ∀ p, matchesAt cylPlots (charts W.smooth) e p
  edge : ∀ p, e p ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1

variable {W : Body.{u} 2}

lemma flipTest {d : ℕ} {s : Set (ModelData.Euclidean d)} (p : s → unitInterval) (x : s)
    (h : ambient Subtype.val s p x) :
    ambient Subtype.val s (unitInterval.symm ∘ p) x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  refine ⟨U,ho,hx,fun y => 1-g y,contDiffOn_const.sub hg,?_⟩
  exact he.fun_comp (fun y => 1-y)

def Tube.flip (t : Tube W) : Tube W where
  e := ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph).trans t.e
  plots := by
    intro z d s f x _
    let g : s → Cylinder := fun y => ((f y).1,unitInterval.symm (f y).2)
    refine Iff.trans ?_ (t.plots _ d s g x rfl)
    apply and_congr_right'
    exact ⟨flipTest _ x,fun h => by
      have a := flipTest (Prod.snd ∘ g) x h
      simpa only [g,Function.comp_def,unitInterval.symm_symm] using a⟩
  edge := by
    intro z
    change t.e (z.1,unitInterval.symm z.2) ∈ boundary W.smooth ↔ _
    rw [t.edge]
    simp [or_comm]

def Tube.rim0 (t : Tube W) (z : Sphere 2) := t.e (z,0)

lemma circleConnected : ConnectedSpace (Sphere 2) := by
  apply isConnected_iff_connectedSpace.mp
  simpa [Metric.sphere] using! isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (M := V 2) (R := ℝ) (by simp [V]))
      (0 : V 2) (show (0:ℝ) ≤ 1 by norm_num)

lemma Tube.rimConnected (t : Tube W) : IsConnected (range t.rim0) := by
  have := circleConnected
  exact isConnected_range (t.e.continuous.comp (continuous_id.prodMk continuous_const))

lemma normalize (an : Annuli W 1) {a : Wall 1 1 → W.X} (same : Same (W := W) a) :
    ∃ t : Tube W, boundary W.smooth \ touched W a = range t.rim0 := by
  obtain ⟨e,p,b⟩ := an
  let t : Tube W := ⟨(Homeomorph.uniqueProd (Fin 1) Cylinder).symm.trans e,p 0,b 0⟩
  obtain ⟨s,hs,hb,ha⟩ := same
  let z : Wall 1 1 := (⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,⟨0,by simp⟩)
  have m : a z ∈ s := ha (mem_range_self _)
  have ex : ∃ v : Tube W, (v.e.symm (a z)).2 = 1 := by
    have r := (t.edge (t.e.symm (a z))).mp (by simpa using hb m)
    rcases r with h|h
    · exact ⟨t.flip,show unitInterval.symm (t.e.symm (a z)).2 = 1 by rw [h,unitInterval.symm_zero]⟩
    · exact ⟨t,h⟩
  obtain ⟨v,hv⟩ := ex
  have far {x} (hx : x ∈ touched W a) : (v.e.symm x).2 ≠ 0 := by
    obtain ⟨r,hr,br,mx,y,hy,ay⟩ := hx
    have cr := hr.union y hy (ha ay) hs
    let f : W.X → ℝ := fun w => (v.e.symm w).2.val
    have cf : Continuous f := continuous_subtype_val.comp v.e.symm.continuous.snd
    intro h
    obtain ⟨w,hw,he⟩ := cr.intermediate_value (mem_union_left _ mx) (mem_union_right _ m)
      cf.continuousOn (show (1/2:ℝ) ∈ Icc (f x) (f (a z)) by simp [f,h,hv]; norm_num)
    have bw := (v.edge (v.e.symm w)).mp (by rw [v.e.apply_symm_apply]; exact union_subset br hb hw)
    rcases bw with h|h <;> norm_num [f,h] at he
  refine ⟨v,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    rcases (v.edge (v.e.symm x)).mp (by simpa using hx) with h|h
    · exact ⟨(v.e.symm x).1,by unfold Tube.rim0; rw [← h,Prod.eta,v.e.apply_symm_apply]⟩
    · have := circleConnected
      let f := fun w : Sphere 2 => v.e (w,1)
      have cf : Continuous f := v.e.continuous.comp (continuous_id.prodMk continuous_const)
      exact (hn ⟨range f,isPreconnected_range cf,by
        rintro _ ⟨w,rfl⟩; exact (v.edge _).mpr (.inr rfl),
        ⟨(v.e.symm x).1,by unfold f; rw [← h,Prod.eta,v.e.apply_symm_apply]⟩,
        a z,⟨(v.e.symm (a z)).1,by unfold f; rw [← hv,Prod.eta,v.e.apply_symm_apply]⟩,
        mem_range_self _⟩).elim
  · rintro ⟨w,rfl⟩
    exact ⟨(v.edge _).mpr (.inl rfl),fun h => far h (by simp [Tube.rim0])⟩

section Radial
abbrev Vec := V 2
variable {X : Type*} {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → X} {x : s}
lemma affinePlot {i : X → ℝ} (h : ambient i s f x) (a b : ℝ) :
    ambient (fun z => a + b * i z) s f x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  exact ⟨U,ho,hx,fun y => a+b*g y,contDiffOn_const.add (contDiffOn_const.mul hg),
    he.fun_comp (fun y => a+b*y)⟩

lemma smulPlot {i : X → Vec} {j : X → ℝ} (h : ambient i s f x) (k : ambient j s f x) :
    ambient (fun z => j z • i z) s f x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  obtain ⟨V,vo,vx,t,ht,te⟩ := k
  refine ⟨U ∩ V,ho.inter vo,⟨hx,vx⟩,t • g,
    (ht.mono inter_subset_right).smul (hg.mono inter_subset_left),?_⟩
  exact te.smul he

lemma polarPlot {i : X → Vec} {r : X → ℝ} (hi : ∀ z, ‖i z‖ = 1)
    (hr : ∀ z, 0 < r z) :
    ambient (fun z => r z • i z) s f x ↔ ambient i s f x ∧ ambient r s f x := by
  refine ⟨fun h => ?_,fun h => smulPlot h.1 h.2⟩
  have eq (z) : ‖r z • i z‖ = r z := by rw [norm_smul,hi,Real.norm_of_nonneg (hr z).le,mul_one]
  have m : r (f x) • i (f x) ∈ ({0}ᶜ : Set Vec) := norm_pos_iff.mp ((eq _).symm ▸ hr _)
  have sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec => ‖z‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ (fun _ hz => hz)
  have o : IsOpen ({0}ᶜ : Set Vec) := isClosed_singleton.isOpen_compl
  refine ⟨DiskAtlas.post h o m ((sm.inv (fun _ hz => norm_ne_zero_iff.mpr hz)).smul
    contDiffOn_id) ?_,DiskAtlas.post h o m sm (Eventually.of_forall fun _ => eq _)⟩
  exact Eventually.of_forall fun y => by
    change ‖r (f y) • i (f y)‖⁻¹ • (r (f y) • i (f y)) = _
    rw [eq,inv_smul_smul₀ (hr _).ne']

lemma radialTest {i : X → Vec} {t : X → ℝ} {a b : ℝ} (hi : ∀ z, ‖i z‖ = 1)
    (hr : ∀ z, 0 < a + b * t z) (hb : b ≠ 0) :
    ambient (fun z => (a+b*t z) • i z) s f x ↔ ambient i s f x ∧ ambient t s f x := by
  rw [polarPlot hi hr]
  apply and_congr_right'
  refine ⟨fun h => ?_,fun h => affinePlot h a b⟩
  have eq : (fun z => -a/b + b⁻¹ * (a+b*t z)) = t := by
    ext z; field_simp; ring
  exact eq ▸ affinePlot h (-a/b) b⁻¹

def ray (z : Sphere 2) (r : ℝ) (hr : 0 < r) (h : r ≤ 1) : Disk 2 :=
  ⟨r • z.val,by rw [norm_smul,Real.norm_of_nonneg hr.le,z.property,mul_one]; exact h⟩
@[simp] lemma ray_norm (z r hr h) : ‖(ray z r hr h).val‖ = r := by
  simp [ray,norm_smul,Real.norm_of_nonneg hr.le,z.property]

lemma ray_inj {z w r s hr hs h k} (e : ray z r hr h = ray w s hs k) : z = w ∧ r = s := by
  have eq := congrArg (fun x : Disk 2 => ‖x.val‖) e
  simp only [ray_norm] at eq
  subst s
  exact ⟨Subtype.ext (show z.val = w.val by
    have h' : r • z.val = r • w.val := congrArg Subtype.val e
    simpa only [inv_smul_smul₀ hr.ne'] using congrArg (r⁻¹ • ·) h'),rfl⟩

lemma ray_sur (x : Disk 2) (hx : 0 < ‖x.val‖) : ∃ z, ray z _ hx x.property = x := by
  exact ⟨⟨‖x.val‖⁻¹ • x.val,by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,
    inv_mul_cancel₀ hx.ne']⟩,Subtype.ext (smul_inv_smul₀ hx.ne' _)⟩
end Radial

structure Ball (N : Body.{u} 2) where
  e : Disk 2 ≃ₜ N.X
  plots : ∀ p, matchesAt (ambient Subtype.val) (charts N.smooth) e p
  edge : ∀ p, e p ∈ boundary N.smooth ↔ ‖p.val‖ = 1

lemma ballExists : ∃ N : Body.{u} 2, CompactSpace N.X ∧ Disks N 1 ∧ Nonempty (Ball N) := by
  obtain ⟨N,c,⟨d,p,b⟩⟩ := DiskAtlas.diskBody.{u} 1
  exact ⟨N,c,⟨d,p,b⟩,⟨⟨(Homeomorph.uniqueProd (Fin 1) (Disk 2)).symm.trans d,p 0,b 0⟩⟩⟩

structure Base (B : HandleData.Closed.{u} 1) where
  e : Sphere 2 ≃ₜ B.X
  plots : ∀ p, matchesAt (ambient Subtype.val) (charts B.smooth) e p

def unitPt (z : Sphere 2) : Disk 2 := ⟨z.val,z.property.le⟩

variable {N : Body.{u} 2} {B : HandleData.Closed.{u} 1}

lemma baseExists (d : Ball N) (cn : CompactSpace N.X) :
    ∃ (B : HandleData.Closed.{u} 1) (a : Base B) (G : Face N B),
      ∀ z, G.map (a.e z) = d.e (unitPt z) := by
  obtain ⟨T,nt,_⟩ := DCollar.full N
  have ct : CompactSpace (boundary N.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary N.smooth).isCompact
  let B : HandleData.Closed 1 := ⟨⟨_,_,T⟩,ct,intrinsicBoundary_euclidean T⟩
  have p := boundaryParam (W := N) nt
  let G : Face N B := ⟨id,T,nt,(p.lift (f := id) p continuous_id).embedding,
    by simpa using (isClopen_univ (X := boundary N.smooth))⟩
  let f : Sphere 2 → B.X := fun z => ⟨d.e (unitPt z),(d.edge _).mpr z.property⟩
  have hu : IsEmbedding unitPt := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp (d.e.isEmbedding.comp hu)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := d.e.surjective y.val
    have r := (d.edge x).mp (hx.symm ▸ y.property)
    exact ⟨⟨x.val,r⟩,Subtype.ext hx⟩
  let e := (Equiv.ofBijective f ⟨hf.injective,sur⟩).toHomeomorphOfContinuousOpen
    hf.continuous (hf.isOpenEmbedding_of_surjective sur).isOpenMap
  refine ⟨B,⟨e,?_⟩,G,fun _ => rfl⟩
  intro z k s q x _
  have h : charts N.smooth s (G.map ∘ (e ∘ q)) x ↔ charts B.smooth s (e ∘ q) x :=
    ⟨recoverPlot (faceEmb G) (faceParam G).embedding,smoothPlots (faceParam G).sm⟩
  exact (d.plots _ k s (unitPt ∘ q) x rfl).trans h

lemma Base.test (a : Base B) (z : B.X) :
    matchesAt (charts B.smooth) (ambient Subtype.val) a.e.symm z := by
  intro k s p x _
  have h := a.plots _ k s (a.e.symm ∘ p) x rfl
  rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
  exact h.symm

abbrev HalfTime := Ico (0:ℝ) (1/2)
def inc (t : HalfTime) : unitInterval := ⟨t.val,t.property.1,by linarith [t.property.2]⟩
lemma incEmb : IsOpenEmbedding inc := by
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal,?_⟩
  have eq : range inc = {t : unitInterval | t.val < 1/2} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact y.property.2
    · intro h; exact ⟨⟨x.val,x.property.1,h⟩,rfl⟩
  rw [eq]; exact isOpen_lt continuous_subtype_val continuous_const

def outer (a : Base B) (t : Tube W) (p : B.X × HalfTime) :=
  t.e (a.e.symm p.1,inc p.2)

lemma outerProd (a : Base B) (t : Tube W) :
    openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts W.smooth) (outer a t) := by
  refine ⟨t.e.isOpenEmbedding.comp (a.e.symm.isOpenEmbedding.prodMap incEmb),?_⟩
  intro z k s p x _
  exact (and_congr_left' (a.test _ k s (Prod.fst ∘ p) x rfl)).trans
    (t.plots _ k s (Prod.map a.e.symm inc ∘ p) x rfl)

def inner (a : Base B) (d : Ball N) (p : B.X × HalfTime) :=
  d.e (ray (a.e.symm p.1) (1-p.2.val) (by linarith [p.2.property.2]) (by linarith [p.2.property.1]))

lemma innerProd (a : Base B) (d : Ball N) :
    openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts N.smooth) (inner a d) := by
  let g : B.X × Icc (0:ℝ) (1/2) → Disk 2 := fun p =>
    ray (a.e.symm p.1) (1-p.2.val) (by linarith [p.2.property.2]) (by linarith [p.2.property.1])
  have cg : Continuous g := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp (a.e.symm.continuous.comp continuous_fst))
  have := B.closed.1
  have ig : Function.Injective g := by
    intro p q h
    obtain ⟨e,r⟩ := ray_inj h
    exact Prod.ext (a.e.symm.injective e) (Subtype.ext (by linarith))
  let i : HalfTime → Icc (0:ℝ) (1/2) := fun x => ⟨x.val,x.property.1,x.property.2.le⟩
  have ei : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨⟨d.e.isEmbedding.comp ((cg.isClosedEmbedding ig).isEmbedding.comp
    (IsEmbedding.id.prodMap ei)),?_⟩,?_⟩
  · have eq : range (inner a d) = {x | 1/2 < ‖(d.e.symm x).val‖} := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩
        simp only [inner,mem_ofPred_eq,Homeomorph.symm_apply_apply,ray_norm]
        linarith [p.2.property.2]
      · obtain ⟨x,rfl⟩ := d.e.surjective y
        simp only [mem_ofPred_eq,Homeomorph.symm_apply_apply]
        intro hx
        obtain ⟨z,hz⟩ := ray_sur x (by linarith)
        -- use the radial representation
        refine ⟨(a.e z,⟨1-‖x.val‖,by linarith [x.property],by linarith⟩),?_⟩
        apply congrArg d.e; apply Subtype.ext; simpa [inner,ray] using congrArg Subtype.val hz
    rw [eq]; exact isOpen_lt continuous_const (continuous_subtype_val.comp d.e.symm.continuous).norm
  · intro z k s p x _
    let f := fun y : B.X × HalfTime =>
      ray (a.e.symm y.1) (1-y.2.val) (by linarith [y.2.property.2]) (by linarith [y.2.property.1])
    refine Iff.trans ?_ (d.plots _ k s (f ∘ p) x rfl)
    refine (and_congr_left' (a.test _ k s (Prod.fst ∘ p) x rfl)).trans ?_
    have h := radialTest (f := p) (x := x) (i := fun y => (a.e.symm y.1).val)
      (t := fun y => y.2.val) (a := 1) (b := -1) (fun y => (a.e.symm y.1).property)
      (fun y => by linarith [y.2.property.2]) (by norm_num)
    simp only [neg_one_mul,← sub_eq_add_neg] at h
    exact h.symm
end JointTopology.Bands.SingleCollar
namespace JointTopology.Bands.SingleCollar
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1 CapComparison Classical
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u
variable {W N : Body.{u} 2} {B : HandleData.Closed.{u} 1}
    (t : Tube W) (d : Ball N) (a : Base B)

lemma rimFace : ∃ F : Face W B, F.map = t.rim0 ∘ a.e.symm := by
  let i := t.rim0 ∘ a.e.symm
  have ci : Continuous i := t.e.continuous.comp (a.e.symm.continuous.prodMk continuous_const)
  have := B.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have ei : IsEmbedding i := (ci.isClosedEmbedding (fun _ _ h =>
    a.e.symm.injective (congrArg Prod.fst (t.e.injective h)))).isEmbedding
  have m : ∀ z, matchesAt (charts B.smooth) (charts W.smooth) i z := by
    intro z k s p x _
    let f := fun y => (a.e.symm (p y),(0:unitInterval))
    have zt : ambient Subtype.val s (Prod.snd ∘ f) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
    exact (a.test _ k s p x rfl).trans ((and_iff_left zt).symm.trans (t.plots _ k s f x rfl))
  obtain ⟨T,nt,_⟩ := DCollar.full W
  let j : B.X → boundary W.smooth := fun x => ⟨i x,(t.edge _).mpr (.inl rfl)⟩
  have ej : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp ei
  have bt := boundaryParam (W := W) nt
  have mj : ∀ z, matchesAt (charts B.smooth) (charts T) j z := by
    intro z k s p x hx
    have h : charts T s (j ∘ p) x ↔ charts W.smooth s (Subtype.val ∘ j ∘ p) x := by
      exact ⟨smoothPlots bt.sm,recoverPlot IsEmbedding.subtypeVal
        (TransversePreimage.natural_boundary_embedding W.smooth T nt)⟩
    exact (m z k s p x hx).trans h.symm
  have ej' : IsSmoothEmbedding B.smooth T j := embeddingOfMatches ej (smoothOfMatches ej.continuous mj) mj
  have emb : IsSmoothEmbedding B.smooth W.smooth i := ((paramEmb ej').comp bt).embedding
  apply unionFace (W := W) (B := B) (paramEmb emb)
  · rintro _ ⟨x,rfl⟩; exact (t.edge _).mpr (.inl rfl)
  · have eq (x : boundary W.smooth) : x.val ∈ range i ↔ (t.e.symm x.val).2 = 0 := by
      constructor
      · rintro ⟨z,h⟩; rw [← h]; simp [i,Tube.rim0]
      · intro h
        refine ⟨a.e (t.e.symm x.val).1,?_⟩
        simp only [i,Function.comp_apply,Homeomorph.symm_apply_apply,Tube.rim0]
        rw [← h,Prod.eta,t.e.apply_symm_apply]
    have cf := ((t.e.symm.continuous.comp
      (continuous_subtype_val (p := fun x => x ∈ boundary W.smooth))).snd)
    have eq0 : (Subtype.val ⁻¹' range i : Set (boundary W.smooth)) =
        {x | (t.e.symm x.val).2 = 0} := Set.ext eq
    have eq1 : (Subtype.val ⁻¹' range i : Set (boundary W.smooth)) =
        {x | (t.e.symm x.val).2 = 1}ᶜ := by
      ext x
      rw [mem_preimage,eq]
      change _ ↔ ¬ _ = _
      rcases (t.edge (t.e.symm x.val)).mp (by rw [t.e.apply_symm_apply]; exact x.property)
        with h|h <;> simp [h]
    exact ⟨eq0.symm ▸ isClosed_eq cf continuous_const,eq1.symm ▸
      (isClosed_eq cf continuous_const).isOpen_compl⟩

def shellPt (p : Cylinder) : Disk 2 :=
  ray p.1 (1/2 + (1/2)*p.2.val) (by linarith [p.2.property.1]) (by linarith [p.2.property.2])
def corePt (x : Disk 2) : Disk 2 :=
  ⟨(1/2:ℝ) • x.val,by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
                      linarith [x.property]⟩
def shell := d.e ∘ shellPt ∘ t.e.symm
def center := d.e ∘ corePt ∘ d.e.symm

lemma shellEmbed (cw : CompactSpace W.X) :
    IsEmbedding (shell t d) ∧ IsSmoothEmbedding W.smooth N.smooth (shell t d) := by
  have c : Continuous shellPt := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
      (continuous_subtype_val.comp continuous_fst)
  have inj : Function.Injective shellPt := by
    intro x y h
    obtain ⟨e,r⟩ := ray_inj h
    exact Prod.ext e (Subtype.ext (by linarith))
  have := N.smooth.topologicalManifold.hausdorff
  have he : IsEmbedding (shell t d) := ((d.e.continuous.comp (c.comp t.e.symm.continuous)).isClosedEmbedding
    (d.e.injective.comp (inj.comp t.e.symm.injective))).isEmbedding
  have m : ∀ z, matchesAt (charts W.smooth) (charts N.smooth) (shell t d) z := by
    intro z k s p x _
    let q := t.e.symm ∘ p
    have h := t.plots _ k s (t.e.symm ∘ p) x rfl
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
    exact h.symm.trans ((radialTest (f := q) (x := x) (i := fun y => y.1.val)
      (t := fun y => y.2.val) (a := 1/2) (b := 1/2) (fun y => y.1.property)
      (fun y => by linarith [y.2.property.1]) (by norm_num)).symm.trans
      (d.plots _ k s (shellPt ∘ q) x rfl))
  exact ⟨he,embeddingOfMatches he (smoothOfMatches he.continuous m) m⟩

lemma centerEmbed (cn : CompactSpace N.X) :
    IsEmbedding (center d) ∧ IsSmoothEmbedding N.smooth N.smooth (center d) := by
  have c : Continuous corePt := IsInducing.subtypeVal.continuous_iff.mpr
    ((continuous_const (y := (1/2:ℝ))).smul (continuous_subtype_val (p := fun x : Vec => ‖x‖ ≤ 1)))
  have eq (y : Disk 2) : (2:ℝ) • (corePt y).val = y.val := by
    simp [corePt,smul_smul]
  have inj : Function.Injective corePt := by
    intro x y h
    apply Subtype.ext
    rw [← eq x,h,eq]
  have := N.smooth.topologicalManifold.hausdorff
  have he : IsEmbedding (center d) := ((d.e.continuous.comp (c.comp d.e.symm.continuous)).isClosedEmbedding
    (d.e.injective.comp (inj.comp d.e.symm.injective))).isEmbedding
  have m : ∀ z, matchesAt (charts N.smooth) (charts N.smooth) (center d) z := by
    intro z k s p x _
    let q := d.e.symm ∘ p
    have h := d.plots _ k s (d.e.symm ∘ p) x rfl
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
    refine h.symm.trans (Iff.trans ?_ (d.plots _ k s (corePt ∘ q) x rfl))
    constructor
    · rintro ⟨U,o,m,g,c,e⟩
      exact ⟨U,o,m,fun v => (1/2:ℝ) • g v,(contDiffOn_const (c := (1/2:ℝ))).smul c,e.fun_comp (fun v => (1/2:ℝ) • v)⟩
    · rintro ⟨U,o,m,g,c,e⟩
      exact ⟨U,o,m,fun v => (2:ℝ) • g v,(contDiffOn_const (c := (2:ℝ))).smul c,(e.fun_comp (fun v => (2:ℝ) • v)).trans
        (Eventually.of_forall fun y => eq (q y))⟩
  exact ⟨he,embeddingOfMatches he (smoothOfMatches he.continuous m) m⟩

lemma shellMeet (x : W.X) (y : N.X) :
    shell t d x = center d y ↔ ∃ z, t.rim0 z = x ∧ d.e (unitPt z) = y := by
  obtain ⟨⟨z,r⟩,rfl⟩ := t.e.surjective x
  obtain ⟨v,rfl⟩ := d.e.surjective y
  simp only [shell,center,Function.comp_apply,Homeomorph.symm_apply_apply,d.e.injective.eq_iff,t.e.injective.eq_iff,
    Tube.rim0]
  constructor
  · intro h
    have hn := congrArg (fun x : Disk 2 => ‖x.val‖) h
    simp only [shellPt,ray_norm,corePt,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hn
    have hr : r = 0 := Subtype.ext (show r.val = 0 by linarith [r.property.1,v.property])
    subst r
    have eq : shellPt (z,0) = corePt (unitPt z) := by apply Subtype.ext; simp [shellPt,ray,corePt,unitPt]
    refine ⟨z,rfl,?_⟩
    have hv : (1/2:ℝ) • (unitPt z).val = (1/2:ℝ) • v.val := congrArg Subtype.val (eq.symm.trans h)
    apply Subtype.ext
    simpa only [inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0)] using congrArg ((1/2:ℝ)⁻¹ • ·) hv
  · rintro ⟨w,h,rfl⟩
    cases h
    apply Subtype.ext
    simp [shellPt,corePt,ray,unitPt]

lemma shellSur : Function.Surjective (Sum.elim (shell t d) (center d)) := by
  intro y
  obtain ⟨x,rfl⟩ := d.e.surjective y
  by_cases h : ‖x.val‖ ≤ 1/2
  · let v : Disk 2 := ⟨(2:ℝ) • x.val,by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith⟩
    refine ⟨.inr (d.e v),?_⟩
    simp only [Sum.elim_inr,center,Function.comp_apply,Homeomorph.symm_apply_apply]
    apply congrArg d.e; apply Subtype.ext; simp [corePt,v,smul_smul]
  · obtain ⟨z,hz⟩ := ray_sur x (by linarith)
    let r : unitInterval := ⟨2*‖x.val‖-1,by constructor <;> linarith [x.property]⟩
    refine ⟨.inl (t.e (z,r)),?_⟩
    simp only [Sum.elim_inl,shell,Function.comp_apply,Homeomorph.symm_apply_apply]
    apply congrArg d.e
    refine Eq.trans ?_ hz
    apply Subtype.ext
    change (1/2 + (1/2)*(2*‖x.val‖-1)) • z.val = ‖x.val‖ • z.val
    congr 1; ring

lemma shellBoundary : boundary N.smooth = shell t d '' (boundary W.smooth \ range t.rim0) := by
  ext y
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := d.e.surjective y
    have norm := (d.edge _).mp h
    let z : Sphere 2 := ⟨x.val,norm⟩
    refine ⟨t.e (z,1),⟨(t.edge _).mpr (.inr rfl),?_⟩,?_⟩
    · rintro ⟨w,hw⟩
      exact zero_ne_one (congrArg Prod.snd (t.e.injective hw) : (0:unitInterval) = 1)
    · simp only [shell,Function.comp_apply,Homeomorph.symm_apply_apply]
      apply congrArg d.e; apply Subtype.ext
      norm_num [shellPt,ray,z]
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    obtain ⟨⟨z,r⟩,rfl⟩ := t.e.surjective x
    rcases (t.edge _).mp hx with h|h
    · change r = 0 at h; subst r; exact (hn ⟨z,rfl⟩).elim
    · change r = 1 at h; subst r
      simp only [shell,Function.comp_apply,Homeomorph.symm_apply_apply]
      apply (d.edge _).mpr; norm_num [shellPt]

set_option maxHeartbeats 1200000 in
lemma filledDisk (cw : CompactSpace W.X) (I : Input.{u} 1) (Z : Space I)
    {k : ModelKind} (T : Manifold 2 k Z.Y) (pi : PartialCap I Z T)
    (e : W.X ≃ₜ I.M.X) (he : IsDiffeomorphism W.smooth I.M.smooth e)
    (fe : range I.F.map = e '' range t.rim0) : Disks ⟨_,_,T⟩ 1 := by
  obtain ⟨N,cn,dn,⟨d⟩⟩ := ballExists.{u}
  obtain ⟨B,a,G,hG⟩ := baseExists d cn
  obtain ⟨F,hF⟩ := rimFace t a
  have fg (x) : G.map x = d.e (unitPt (a.e.symm x)) := by
    rw [← hG,Homeomorph.apply_symm_apply]
  have gr : range G.map = boundary N.smooth := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact (G.incl x).property
    · obtain ⟨x,rfl⟩ := d.e.surjective y
      intro hx
      exact ⟨_,hG ⟨x.val,(d.edge _).mp hx⟩⟩
  have fr : range F.map = range t.rim0 := by rw [hF,range_comp,a.e.symm.surjective.range_eq,image_univ]
  let J : Collar B.smooth W F.map := {
    width := 1/2
    pos := by norm_num
    j := outer a t
    base := fun x => (congrFun hF x).symm
    inward := by
      intro p
      rw [outer,t.edge]
      change inc p.2 = 0 ∨ inc p.2 = 1 ↔ _
      have hn : inc p.2 ≠ 1 := by
        intro h
        have r : p.2.val = 1 := congrArg Subtype.val h
        linarith [p.2.property.2]
      rw [or_iff_left hn,Subtype.ext_iff]; rfl
    product := outerProd a t }
  let K : Collar B.smooth N G.map := {
    width := 1/2
    pos := by norm_num
    j := inner a d
    base := by
      intro x
      rw [fg,inner]
      apply congrArg d.e; apply Subtype.ext; simp [ray,unitPt]
    inward := by
      intro p
      rw [inner,d.edge,ray_norm]; constructor <;> intro h <;> linarith
    product := innerProd a d }
  let C : Input 1 := ⟨W,N,cw,cn,B,B,F,G,J,K,id,
    identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨hi,si⟩ := shellEmbed t d cw
  obtain ⟨hj,sj⟩ := centerEmbed d cn
  have m (x y) : shell t d x = center d y ↔ ∃ z, F.map z = x ∧ G.map z = y := by
    rw [shellMeet,hF]
    constructor
    · rintro ⟨z,rfl,rfl⟩; exact ⟨a.e z,by simp,hG _⟩
    · rintro ⟨z,rfl,rfl⟩; exact ⟨a.e.symm z,rfl,(fg _).symm⟩
  have := N.smooth.topologicalManifold.hausdorff
  have cont := hi.continuous.sumElim hj.continuous
  let Q := makeSpace C N cn _ _ hi hj m (cont.isClosedMap.isQuotientMap cont (shellSur t d))
  let r : Strip C → ℝ := fun p => 1/2 + (-1/2)*p.2.val
  have lo (p : Strip C) : 0 < r p := by
    have h : p.2.val < 1/2 := p.2.property.2
    unfold r; linarith
  have up (p : Strip C) : r p ≤ 1 := by
    have h : -(1/2:ℝ) < p.2.val := p.2.property.1
    unfold r; linarith
  let f : Strip C → Disk 2 := fun p => ray (a.e.symm p.1) (r p) (lo p) (up p)
  have eq : Q.seam = d.e ∘ f := by
    funext p
    rcases le_total p.2.val 0 with h|h
    · rw [Q.minus p h]
      change shell t d (outer a t (p.1,⟨-p.2.val,neg_nonneg.mpr h,by simpa only [neg_neg] using neg_lt_neg p.2.property.1⟩)) = d.e (f p)
      simp only [shell,outer,Function.comp_apply,Homeomorph.symm_apply_apply]
      apply congrArg d.e; apply Subtype.ext
      simp only [shellPt,ray,inc,f,r]; congr 1; ring
    · rw [Q.plus p h]
      change center d (inner a d (p.1,⟨p.2.val,h,p.2.property.2⟩)) = d.e (f p)
      simp only [center,inner,Function.comp_apply,Homeomorph.symm_apply_apply]
      apply congrArg d.e; apply Subtype.ext
      simp only [corePt,ray,f,r,smul_smul]; congr 1; ring
  have pc : PartialCap C Q N.smooth := by
    refine ⟨⟨1,dn⟩,gr,si,sj,⟨Q.patch,?_⟩,?_⟩
    · intro z l s p x _
      rw [eq]
      exact (and_congr_left' (a.test _ l s (Prod.fst ∘ p) x rfl)).trans
        ((radialTest (f := p) (x := x) (i := fun y => (a.e.symm y.1).val)
          (t := fun y => y.2.val) (a := 1/2) (b := -1/2) (fun y => (a.e.symm y.1).property)
          lo (by norm_num)).symm.trans (d.plots _ l s (f ∘ p) x rfl))
    · change boundary N.smooth = shell t d '' (boundary W.smooth \ range F.map)
      rw [fr,shellBoundary]
  obtain ⟨g,hg⟩ := compareCaps C I Q Z N.smooth T pc pi e he
    (by change e '' range F.map = _; rw [fr,fe])
  obtain ⟨j,hj,_⟩ := inv hg
  exact disksAlong dn ⟨j,hj⟩
end JointTopology.Bands.SingleCollar
namespace JointTopology.Bands
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology Filter DGlue C3_1 CapComparison Classical SingleCollar
universe u

set_option maxHeartbeats 1500000 in
theorem singleLocalPiece_conditional :
    capInStagesType.{u} → disksOfClopenType.{u} → sphereComplementType.{u} →
      singleLocalPieceType.{u} := by
  intro stages restrictDisks sphere model W Y a A an same
  have cw : CompactSpace W.X := by
    obtain ⟨e,_⟩ := an
    have : CompactSpace (Sphere 2) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
    exact ⟨e.surjective.range_eq ▸ isCompact_range e.continuous⟩
  have cy : CompactSpace Y.X := by
    have : CompactSpace (Disk 1) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
    exact ⟨A.quotientMap.surjective.range_eq ▸ isCompact_range A.quotientMap.continuous⟩
  obtain ⟨C,cm,fc,dc,⟨L⟩⟩ := Cap.cap W cw
  obtain ⟨D,dm,fd,dd,⟨Q⟩⟩ := Cap.cap Y cy
  subst W Y
  have hc : Caps C := ⟨fc,dc⟩
  obtain ⟨t,rt⟩ := normalize an same
  obtain ⟨S,bs,ms,_,hs⟩ := retained_smooth L a fc
  obtain ⟨H⟩ := otherCaps L a hc A
  have dis : ∃ n, Disks H.input.N n := by
    obtain ⟨n,dn⟩ := dc
    exact restrictDisks C.N n dn _ (selected_clopen L a).compl H.R H.disks H.bd
  obtain ⟨I,U,k,T,pi,et,e,he,fe⟩ := innerPartial H hc bs ms hs dis
  rw [rt] at fe
  have disk := filledDisk t cw I U T pi e he fe
  rw [et] at disk
  obtain ⟨Z⟩ := DGlue.topology H.input
  obtain ⟨l,V,hi,hj,hz,bv⟩ := H.outgoing hc Z
  obtain ⟨B,_⟩ := H.extend Z hc bs ms hs hi hj hz
  have tw := retained_untwisted L a hc A.foot bs
  have f : range H.input.F.map = A.old '' (boundary C.M.smooth \ touched C.M a) := by
    change range H.left.map = _
    rw [H.onLeft,range_comp,otherLeft_range L a hc A.foot]
  have g : range H.input.G.map = boundary H.input.N.smooth := by
    change range H.right.map = boundary H.R
    rw [H.onRight,otherRight_range L a hc.1,H.bd]
  have pv : PartialCap H.input Z V := by
    refine ⟨dis,g,hi,hj,hz,?_⟩
    rw [f]; exact bv
  have ci : IsConnected (range H.input.F.map) := by
    rw [f,rt]
    exact t.rimConnected.image _ A.oldEmb.continuous.continuousOn
  have h := finish stages sphere D Q ⟨fd,dd⟩ H.input Z V rfl pv ci (Untwisted (W := C.M) a)
    (by
      intro E N em ce
      have q := (model _ _ _ disk B).2 E N em ce
      simp only [tw] at q
      exact q)
  rw [f] at h
  exact h
end JointTopology.Bands

universe v8_closure_9a8bf7a92dac1ce2_u0
theorem _root_.«JointTopology».«Bands».«singleLocalPiece» : _root_.«JointTopology».«Bands».«singleLocalPieceType».{v8_closure_9a8bf7a92dac1ce2_u0} :=
  @_root_.«JointTopology».«Bands».«singleLocalPiece_conditional».{v8_closure_9a8bf7a92dac1ce2_u0} (@_root_.«JointTopology».«Bands».«capInStages».{v8_closure_9a8bf7a92dac1ce2_u0}) (@_root_.«JointTopology».«Bands».«disksOfClopen».{v8_closure_9a8bf7a92dac1ce2_u0}) (@_root_.«JointTopology».«Bands».«sphereComplement».{v8_closure_9a8bf7a92dac1ce2_u0})
