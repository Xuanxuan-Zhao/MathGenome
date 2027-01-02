import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseSweep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleRimLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePlaneExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseProfiles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseForwardChart

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseForwardChart
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts
open SmoothManifolds.CornerData
open scoped unitInterval
open Classical

variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Trace.Middle
open RimPlane

namespace Original

/-- The forward parametrizations after the change, with a single smooth
punctured angle across the joining line near the vertex. -/
structure Forward (C : AttachmentCharts T) (E : T.Enlargement) (i : Fin m) where
  patch : Patch C E i
  plane : patch.ReplacementPlane
  correction : Correction E i
  onChart : ∀ z p, correction.map ((C.rimChart i).chart (z,(C.rimChart i).change p)) =
    (C.rimChart i).chart (z,plane.map p)
  off : ∀ x ∉ patch.zone, correction.map x = x
  left : ∀ p : T.N.X × I, p.1 ∈ E.footprint i → (∀ z, p ≠ (T.foot i (rim z),1)) →
    matchesAt T.cylPlots (tests A) (correction.map ∘ T.cyl) p
  right : ∀ p, (∀ z, p ≠ wall (rim z)) →
    matchesAt (handlePlots k q) (tests A) (correction.map ∘ T.disk i) p
  vertex : ∃ r V, VertexModel (C.rimChart i) r V ∧
    ∀ (p : angle r) (u : angle (C.rimChart i).radius), u.val = p.val → plane.map u = V p

lemma forward_exists (W : CornerManifold (d+1) X) {Y : Set X}
    (cut : JointCut A S T.low Y T.region) (sub : E.footprint i ⊆ C.tube i)
    (h : NormalizedPlane C E i) : Nonempty (Forward C E i) := by
  obtain ⟨K,J,⟨hc,hr,hi⟩,out,edge,l,r,v⟩ := h
  let L : Patch C E i := ⟨K,hc,by rw [support_eq]; exact hr,hi⟩
  let P : L.ReplacementPlane := ⟨J,out,edge,l,r⟩
  obtain ⟨G,a,b,c,e⟩ := L.transfer W cut sub P
  exact ⟨⟨L,P,G,a,b,c,e,v⟩⟩

lemma Forward.across (F : Forward C E i) :
    ∃ r : ℝ, 0 < r ∧ ∃ j : angle r → angle (C.rimChart i).radius,
      (∀ u, (j u).val = u.val) ∧ ∀ p : Rim k q × angle r, p.2.val ≠ 0 →
      matchesAt (seamPlots k q _) (tests A)
        (F.correction.map ∘ (C.rimChart i).chart ∘
          Prod.map id ((C.rimChart i).change ∘ j)) p := by
  obtain ⟨r,V,model,eq⟩ := F.vertex
  have lt := model.2.1.trans (C.rimChart i).small
  let j : angle r → angle (C.rimChart i).radius := Set.inclusion (by
    intro x h
    exact ⟨⟨h.1.1.trans lt,h.1.2.trans lt⟩,h.2⟩)
  refine ⟨r,model.1,j,fun _ => rfl,?_⟩
  intro p ne
  have e : F.correction.map ∘ (C.rimChart i).chart ∘
      Prod.map id ((C.rimChart i).change ∘ j) =
      (C.rimChart i).chart ∘ Prod.map id V := by
    funext y
    exact (F.onChart y.1 (j y.2)).trans
      (congrArg (fun v => (C.rimChart i).chart (y.1,v)) (eq y.2 _ rfl))
  rw [e]
  exact chart_plot _ _ _ (model.2.2.2.2.1 _ ne)

end Original

namespace Correction
variable (G H : Correction E i)

def compose : Correction E i where
  map := G.map ∘ H.map
  cont := G.cont.comp H.cont (by
    intro x hx
    by_cases h : x ∈ E.block i
    · apply Block.block_in E i
      rw [← H.onto]
      exact mem_image_of_mem _ h
    simpa only [H.fixed x h] using hx)
  inj := G.inj.comp H.inj
  onto := by rw [image_comp,H.onto,G.onto]
  fixed x hx := by rw [Function.comp_apply,H.fixed x hx,G.fixed x hx]
  ends x hx := by rw [Function.comp_apply,H.ends x hx,G.ends x hx]

lemma reverse_embedding (C : AttachmentCharts T) :
    IsEmbedding (G.map ∘ (RadialTurn.pieces C).cyl) := by
  let := C.H.compact
  let P := RadialTurn.pieces C
  have h : range P.cyl ⊆ T.region := by
    rw [← RadialTurn.region C E]
    exact subset_union_left
  exact ((G.cont.comp_continuous P.cylinder.continuous
    (fun z => h (mem_range_self z))).isClosedEmbedding (G.inj.comp P.cylinder.injective)).isEmbedding

lemma through_cylinder (C : AttachmentCharts T) {Y : Type} [TopologicalSpace Y]
    {P : Plots Y} {j : Y → C.H.M.X × I}
    (ej : IsEmbedding j) (mj : ∀ z, matchesAt P (RadialTurn.pieces C).reverse.cylPlots j z)
    (y : Y) (ho : range j ∈ 𝓝 (j y))
    (test : matchesAt P (tests A) ((G.map ∘ (RadialTurn.pieces C).cyl) ∘ j) y) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) (j y) := by
  refine throughPatch ej mj (G.reverse_embedding C) ?_ ?_ y ho test
  · intro n s f g a e
    have e₁ := e.fun_comp Prod.fst
    have e₂ := (e.fun_comp Prod.snd).fun_comp Subtype.val
    refine and_congr ⟨fun h => CollarComparison.charts_congr h e₁,
      fun h => CollarComparison.charts_congr h e₁.symm⟩ ?_
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => e₂.congr_right
  · intro n s f a hf
    exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont hf.2))

/-- Outside the attaching face, it suffices to check the old cylinder
parametrization, even if the correction moves the retained lines. -/
lemma retained_plot (C : AttachmentCharts T) (x : ↥T.keptSet) (t : I)
    (hx : x.val ∉ ⋃ j, range (T.foot j))
    (sm : matchesAt T.cylPlots (tests A) (G.map ∘ T.cyl) (x.val,unitInterval.symm t)) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) (C.H.keep x,t) := by
  have h : C.H.keep x ∉ ⋃ j, range (C.H.insert j) := by
    intro bad
    obtain ⟨j,w,e⟩ := mem_iUnion.mp bad
    obtain ⟨z,eq,_⟩ := (C.H.meet x j w).mp e.symm
    exact hx (mem_iUnion.mpr ⟨j,_,eq.symm⟩)
  let j := Prod.map C.H.keep (id : I → I)
  let P : Plots (↥T.keptSet × I) :=
    pair (fun s f a => charts T.N.smooth s (Subtype.val ∘ f) a) (ambient Subtype.val)
  have ej : IsEmbedding j := C.H.kept.prodMap .id
  have mj : ∀ z, matchesAt P (RadialTurn.pieces C).reverse.cylPlots j z := by
    intro z n s f a _
    exact and_congr (C.H.keepSmooth _ n s (Prod.fst ∘ f) a rfl) Iff.rfl
  have ho : range j ∈ 𝓝 (j (x,t)) := by
    let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
    have o := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (C.H.inserted i).continuous).isClosed).isOpen_compl
    apply mem_of_superset ((o.preimage (continuous_fst (Y := I))).mem_nhds
      (show j (x,t) ∈ _ from h))
    rintro ⟨v,u⟩ hv
    rcases Tubes.cover C v with ⟨z,rfl⟩|⟨i,w,rfl⟩
    · exact ⟨(z,u),rfl⟩
    exact (hv (mem_iUnion.mpr ⟨i,w,rfl⟩)).elim
  apply G.through_cylinder C ej mj (x,t) ho
  · intro n s f a ha
    let v := Prod.snd ∘ f
    have time : ambient Subtype.val s v a ↔ ambient Subtype.val s (unitInterval.symm ∘ v) a :=
      ⟨ProductRegion.symm_plot,fun hv => by simpa [Function.comp_def] using ProductRegion.symm_plot hv⟩
    let g := fun z => ((f z).1.val,unitInterval.symm (v z))
    have e : ((G.map ∘ (RadialTurn.pieces C).cyl) ∘ j) ∘ f = (G.map ∘ T.cyl) ∘ g :=
      funext fun z => congrArg G.map (RadialTurn.keep C _ _)
    rw [e]
    exact (and_congr Iff.rfl time).trans (sm n s g a (by simp [g,v,ha]))

end Correction

namespace Original.Forward
variable (F : Forward C E i)

/-- A local factorization before applying the forward correction.
The parameter chart may cross the original joining wall. -/
def Factors {Y : Type} [TopologicalSpace Y] (P : Plots Y) (f : Y → X) (y : Y) : Prop :=
  ∃ (Z : Type) (Q : Plots Z) (a : Z → X) (b : Y → Z),
    f =ᶠ[𝓝 y] a ∘ b ∧ matchesAt P Q b y ∧
      matchesAt Q (tests A) (F.correction.map ∘ a) (b y)

lemma Factors.matches {F : Forward C E i} {Y : Type} [TopologicalSpace Y]
    {P : Plots Y} {f : Y → X} {y : Y}
    (h : F.Factors P f y)
    (cont : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (g : s → Y) x,
      P s g x → ContinuousAt g x)
    (emb : IsEmbedding (F.correction.map ∘ f)) :
    matchesAt P (tests A) (F.correction.map ∘ f) y := by
  obtain ⟨Z,Q,a,b,e,hb,ha⟩ := h
  intro n s g x hx
  by_cases c : ContinuousAt g x
  · refine ((hb n s g x hx).trans (ha n s (b ∘ g) x (congrArg b hx))).trans ?_
    have eq : (F.correction.map ∘ a) ∘ b ∘ g =ᶠ[𝓝 x] (F.correction.map ∘ f) ∘ g :=
      (e.symm.fun_comp F.correction.map).comp_tendsto (hx ▸ c : Tendsto g (𝓝 x) (𝓝 y))
    simp only [tests]
    rw [eq.eq_of_nhds]
    refine and_congr (continuousAt_congr eq) ?_
    exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => (eq.fun_comp d.coord).congr_right
  exact iff_of_false (fun h => c (cont n s g x h)) (fun h => c (emb.continuousAt_iff.mpr h.1))

variable {Y : Type} [TopologicalSpace Y] {P : Plots Y} {f : Y → X} {y : Y}

lemma via_cylinder (b : Y → T.N.X × I) (e : f =ᶠ[𝓝 y] T.cyl ∘ b)
    (sm : matchesAt P T.cylPlots b y) (inside : (b y).1 ∈ E.footprint i)
    (ne : ∀ z, b y ≠ (T.foot i (rim z),1)) : F.Factors P f y :=
  ⟨_,T.cylPlots,T.cyl,b,e,sm,F.left _ inside ne⟩

lemma via_disk (b : Y → Handle k q) (e : f =ᶠ[𝓝 y] T.disk i ∘ b)
    (sm : matchesAt P (handlePlots k q) b y) (ne : ∀ z, b y ≠ wall (rim z)) :
    F.Factors P f y :=
  ⟨_,handlePlots k q,T.disk i,b,e,sm,F.right _ ne⟩

lemma via_chart (b : Y → Rim k q × angle (C.rimChart i).radius)
    (e : f =ᶠ[𝓝 y] (C.rimChart i).chart ∘ Prod.map id (C.rimChart i).change ∘ b)
    (sm : matchesAt P (seamPlots k q _) (Prod.map id F.plane.map ∘ b) y) :
    F.Factors P f y := by
  let R := C.rimChart i
  let a := R.chart ∘ Prod.map id (R.change ∘ F.plane.map.symm)
  refine ⟨_,seamPlots k q R.domain,a,Prod.map id F.plane.map ∘ b,?_,sm,?_⟩
  · refine e.trans (Eventually.of_forall fun z => ?_)
    simp [a,R,Prod.map]
  have eq : F.correction.map ∘ a = R.chart := by
    funext z
    exact (F.onChart z.1 (F.plane.map.symm z.2)).trans
      (congrArg (fun p => R.chart (z.1,p)) (F.plane.map.apply_symm_apply _))
  rw [eq]
  exact R.product _

end Original.Forward

open JointTopology.RelativeTrace
open private handleCont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualWallExtension

namespace Original.Forward
variable (F : Forward C E i) (D : Coordinates C) (B : Upper C i D.radius)

/-- The full product strip at the retained seam. The signed coordinate
ranges over both the kept and inserted parts of the upper level. -/
def stripMap := Prod.map B.map (id : I → I)

abbrev stripPlots (q k : ℕ) (r : ℝ) : Plots (PolarStrip q k r × I) :=
  pair (ambient (fun p => (p.1.val,p.2.1.val,p.2.2.val))) (ambient Subtype.val)

def centerPoint (D : Coordinates C) (z : Rim k q) (t : I) : PolarStrip q k D.radius × I :=
  ((z.2,z.1,⟨0,neg_lt_zero.mpr D.pos,D.pos⟩),t)

omit [T2Space X] in
lemma strip_at_center (x : ↥T.keptSet) (z : Rim k q) (hx : x.val = T.foot i (rim z))
    (t : I) : stripMap D B (centerPoint D z t) = (C.H.keep x,t) := by
  exact Prod.ext ((B.center _ rfl).trans ((C.H.meet x i _).mpr ⟨z,hx,rfl⟩).symm) rfl

omit [T2Space X] in
lemma outside_time (x : ↥T.keptSet) (z : Rim k q) (hx : x.val = T.foot i (rim z))
    (t : I) (outside : (C.H.keep x,t) ∉ range (B.leftMap D.small)) :
    D.radius ≤ 1 - t.val := by
  by_contra! lt
  have pos := sub_nonneg.mpr t.property.2
  let v : leftHalf D.radius :=
    ⟨(1-t.val,0),⟨by simpa [abs_of_nonneg pos] using lt,by simpa using D.pos⟩,pos⟩
  apply outside
  refine ⟨(z.swap,v),Prod.ext ?_ (Subtype.ext ?_)⟩
  · exact (B.center (leftSplit (z.swap,v)).1 rfl).trans ((C.H.meet x i _).mpr ⟨z,hx,rfl⟩).symm
  change 1-(1-t.val) = t.val
  ring

lemma strip_test (G : Correction E i) (p : PolarStrip q k D.radius × I)
    (h : matchesAt (stripPlots q k D.radius) (tests A)
      ((G.map ∘ (RadialTurn.pieces C).cyl) ∘ stripMap D B) p) :
    matchesAt (RadialTurn.pieces C).reverse.cylPlots (tests A)
      (G.map ∘ (RadialTurn.pieces C).cyl) (stripMap D B p) := by
  have op : IsOpenEmbedding (stripMap D B) := B.product.1.prodMap .id
  have sm : ∀ z, matchesAt (stripPlots q k D.radius)
      (RadialTurn.pieces C).reverse.cylPlots (stripMap D B) z := by
    intro z n s f a _
    exact and_congr (B.product.2 _ n s (Prod.fst ∘ f) a rfl) Iff.rfl
  exact G.through_cylinder C op.isEmbedding sm p
    (op.isOpen_range.mem_nhds (mem_range_self p)) h

/-- Remaining local construction on one block. The last condition concerns
the entire cylinder germ at a retained seam point, on both sides. -/
structure Extension where
  H : Correction E i
  ext : D.Extends B H
  disk : ∀ z, z ∉ range (D.bridge B) → F.Factors (handlePlots q k) H.whole z
  retained : ∀ x : ↥T.keptSet, x.val ∈ E.footprint i → x.val ∉ range (T.foot i) →
    ∀ t, (C.H.keep x,t) ∉ range (B.leftMap D.small) →
      F.Factors T.cylPlots (H.map ∘ T.cyl) (x.val,unitInterval.symm t)
  seam : ∀ (z : Rim k q) (t : I), D.radius ≤ 1 - t.val →
    matchesAt (stripPlots q k D.radius) (tests A)
      (((F.correction.compose H).map ∘ (RadialTurn.pieces C).cyl) ∘ stripMap D B)
      (centerPoint D z t)

lemma compatible (W : CornerManifold (d+1) X)
    (avoid : ∀ p, D.frame.patchMap i p ∉ F.patch.zone)
    (H : F.Extension D B) :
    Correction.Compatible D B (F.correction.compose H.H) := by
  let G := F.correction.compose H.H
  have ext : D.Extends B G := by
    intro x
    change F.correction.map (H.H.map x.val) = _
    rw [H.ext x]
    apply F.off
    obtain ⟨u,hu⟩ := (D.localChange (RadialTurn.pieces C) B x).property
    rw [← hu]
    exact avoid u
  apply G.compatible_of_regular W D B ext
  · apply D.regular_of_extension B G ext
    intro z hz
    exact (H.disk z hz).matches handleCont G.whole_emb
  intro x hx t outside
  by_cases a : x.val ∈ range (T.foot i)
  · obtain ⟨w,hw⟩ := a
    have hn := w.2.property.eq_or_lt.resolve_right fun h =>
      x.property (mem_iUnion.mpr ⟨i,w,h,hw⟩)
    let z : Rim k q := (w.1,⟨w.2.val,hn⟩)
    erw [← strip_at_center D B x z hw.symm t]
    exact strip_test D B G _ (H.seam z t (outside_time D B x z hw.symm t outside))
  apply G.retained_plot C x t
  · intro bad
    obtain ⟨j,hj⟩ := mem_iUnion.mp bad
    by_cases eq : i = j
    · exact a (eq.symm ▸ hj)
    exact disjoint_left.mp (E.apart eq) hx (Or.inl hj)
  let := T.compact
  have em : IsEmbedding (G.map ∘ T.cyl) :=
    ((G.cont.comp_continuous T.cylinder.continuous (fun z => Or.inl
      (mem_range_self z))).isClosedEmbedding (G.inj.comp T.cylinder.injective)).isEmbedding
  apply (H.retained x hx a t outside).matches _ em
  intro n s f y hf
  exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
    (CollarComparison.scalar_cont hf.2))

end Original.Forward

def BlockExtension (C : AttachmentCharts T) (E : T.Enlargement) : Prop :=
  ∀ (i : Fin m) (F : Original.Forward C E i),
    ∀ (D : Coordinates C) (B : Upper C i D.radius), D.Aligned B →
      (∀ p, (D.incoming i).map p ∈ interior (E.footprint i)) →
      (∀ p, D.frame.patchMap i p ∈ E.block i ∧
        D.frame.patchMap i p ∉ Correction.rest E i ∪ F.patch.zone) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (h : r ≤ D.radius),
        Nonempty (F.Extension (D.restrict hr h) (B.restrict h))

theorem assemble [CompactSpace X] (W : CornerManifold (d+1) X) {Y : Set X}
    (cut : JointCut A S T.low Y T.region) (hk : 0 < k) (hq : 0 < q)
    (sub : ∀ i, E.footprint i ⊆ C.tube i)
    (norm : ∀ i, Original.NormalizedPlane C E i)
    (build : BlockExtension C E) : RoundedSweeps C E := by
  let F := fun i => Classical.choice (Original.forward_exists W cut (sub i) (norm i))
  let Z := fun i => (F i).patch.zone
  have cl := fun i => (F i).patch.closed
  have away := fun i => (F i).patch.away_low W cut
  obtain ⟨D,_,B,ha,hs,avoid⟩ := supported_patches_avoiding C E Z cl away hk hq 1 zero_lt_one
  have ltD : ∀ᶠ r in 𝓝[>] (0:ℝ), r < D.radius :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)
  obtain ⟨r,hr,lt,step,small⟩ := (eventually_mem_nhdsWithin.and (ltD.and
    ((eventually_all.mpr fun i => build i (F i) D (B i) (ha i) (hs i) (avoid i)).and
    (eventually_all.mpr (patch_small_avoiding D E Z cl away))))).exists
  let H := fun i => Classical.choice (step i hr lt.le)
  let D' := D.restrict hr lt.le
  let B' := fun i => (B i).restrict lt.le
  apply Correction.rounded_sweeps D' B' (fun i => (F i).correction.compose (H i).H)
    (fun i => (F i).compatible D' (B' i) W
      (fun p h => (small i hr lt.le p).2 (Or.inr h)) (H i))
    sub (fun i => D.restrict_aligned (ha i) hr lt.le)
  intro i p
  have le : 2*r ≤ 2*D.radius := by linarith
  let e : Both (2*r) → Both (2*D.radius) :=
    Set.inclusion (Ioo_subset_Ioo (neg_le_neg le) le)
  exact hs i (p.1,p.2.1,e p.2.2)

end Trace.Middle

omit [T2Space X] in
theorem Sided.reverse_sweep_of_extension [CompactSpace X]
    {W : CornerManifold (d+1) X} {L U : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c) (hp : SmoothSided p) (i : Fin (d+2))
    (hi : 0 < i.val) (hq : 0 < d+1-i.val)
    (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement)
    (sub : ∀ j, E.footprint j ⊆ C.tube j)
    (norm : ∀ j, Trace.Middle.Original.NormalizedPlane C E j)
    (build : letI := W.hausdorff; Trace.Middle.BlockExtension C E) :
    Trace.Middle.RoundedSweeps C E := by
  let := W.hausdorff
  exact Trace.Middle.assemble W (hp.1.2.2.2 i).1 hi hq sub norm build

end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Filter Set
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Block

/-- Lift the contraction backwards to get a section. Its composite with
the covering agrees with the identity along every path out of the section. -/
lemma local_bijective {f : Q k q → Q k q} (h : IsLocalHomeomorph f) :
    Function.Bijective f := by
  let : CompactSpace (Q k q) := coord_sur.compactSpace coord_cont
  have c := isLocalHomeomorph_iff_isCoveringMap.mp h
  let x : Q k q := horizontal ⟨0,by simp⟩
  let path : Q k q → C(I,Q k q) := fun z =>
    ⟨fun t => dilate t z,dilate_cont.comp (continuous_id.prodMk continuous_const)⟩
  let back : C(I,Q k q) := (path (f x)).comp ⟨unitInterval.symm,by fun_prop⟩
  let y := c.liftPath back x
    (by change dilate (unitInterval.symm 0) (f x) = _; rw [unitInterval.symm_zero,dilate_one]) 1
  have hy : f y = dilate 0 (f x) := by
    have e := congrFun (c.liftPath_lifts back x
      (by change dilate (unitInterval.symm 0) (f x) = _; rw [unitInterval.symm_zero,dilate_one])) 1
    exact e.trans (congrArg (path (f x)) unitInterval.symm_one)
  let H : C(I × Q k q,Q k q) := ⟨Function.uncurry dilate,dilate_cont⟩
  let g := ContinuousMap.const (Q k q) y
  have init : ∀ z, H (0,z) = f (g z) := fun z => (dilate_zero z (f x)).trans hy.symm
  let L := c.liftHomotopy H g init
  let s := fun z => L (1,z)
  have cs : Continuous s := L.continuous.comp (continuous_const.prodMk continuous_id)
  have sec (z) : f (s z) = z :=
    (congrFun (c.liftHomotopy_lifts H g init) (1,z)).trans (dilate_one z)
  have prop (z : Q k q) (t : I) (ht : s (f (path z t)) = path z t) :
      (s ∘ f) ∘ path z = path z :=
    c.eq_of_comp_eq ((cs.comp h.continuous).comp (path z).continuous) (path z).continuous
      (funext fun u => sec _) t ht
  have atOne (z) : path z 1 = z := dilate_one z
  have e := prop (s x) 1 (by rw [atOne,sec])
  have retraction (z) : s (f z) = z := by
    have start : path z 0 = path (s x) 0 := dilate_zero _ _
    have a := congrFun (prop z 0 (by rw [start]; exact congrFun e 0)) 1
    simpa only [Function.comp_apply,atOne] using a
  exact ⟨Function.LeftInverse.injective retraction,fun z => ⟨_,sec z⟩⟩

variable (E : T.Enlargement) (i : Fin m)

lemma local_bijective_on_block {f : ↥(E.block i) → ↥(E.block i)}
    (hf : IsLocalHomeomorph f) : Function.Bijective f := by
  let e := (chart_emb E i).toHomeomorph.trans (Homeomorph.setCongr (chart_range E i))
  have h := local_bijective (e.symm.isLocalHomeomorph.comp (hf.comp e.isLocalHomeomorph))
  constructor
  · intro x y eq
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact congrArg e (h.1 (congrArg e.symm eq))
  intro y
  obtain ⟨x,hx⟩ := h.2 (e.symm y)
  exact ⟨e x,e.symm.injective hx⟩

/-- It suffices to specify a local homeomorphism relative to the marked
sets. Global bijectivity is automatic on this closed block. -/
lemma correction_of_local {f : ↥(E.block i) → ↥(E.block i)}
    (hf : IsLocalHomeomorph f)
    (fix : ∀ x, x.val ∈ T.low ∪ T.high ∪ E.exterior → f x = x) :
    ∃ G : Correction E i, ∀ x : ↥(E.block i), G.map x.val = (f x).val := by
  classical
  let e := hf.toHomeomorphOfBijective (local_bijective_on_block E i hf)
  refine ⟨Correction.extend E i e fix,?_⟩
  intro x
  change (if h : x.val ∈ E.block i then (e ⟨x.val,h⟩).val else x.val) = _
  rw [dite_eq_left x.property]
  rfl

/-- Coordinates for constructing a block change. The annulus uses the old
time, so its inner edge glues with reversed time to the new handle. -/
def corePoint (p : Handle q k) : ↥(E.block i) :=
  ⟨RadialTurn.block T i p,by
    have a := mem_range_self (f := RadialTurn.block T i) p
    rw [RadialTurn.block_range] at a
    rcases a with ⟨z,hz,e⟩|h
    · exact Or.inl ⟨z,Or.inl hz,e⟩
    exact Or.inr h⟩

def bandPoint (p : Ring k q) : ↥(E.block i) :=
  ⟨collar E i p,Or.inl ⟨(E.band i p.1,p.2),Or.inr (mem_range_self _),rfl⟩⟩

lemma core_band (p : Handle q k) (z : Rim k q) (s t : I) :
    corePoint E i p = bandPoint E i ((z,s),t) ↔
      s = 0 ∧ p = outerDisk (rim z.swap,unitInterval.symm t) := by
  have join : corePoint E i (outerDisk (rim z.swap,unitInterval.symm t)) =
      bandPoint E i ((z,0),t) := by
    apply Subtype.ext
    change RadialTurn.block T i _ = T.cyl (E.band i (z,0),t)
    rw [RadialTurn.block_rim,E.start,unitInterval.symm_symm]
    rfl
  constructor
  · intro h
    have hs := (E.meet i (z,s)).mp ((RadialTurn.cylinder_mem T i (E.band i (z,s),t)).mp
      ⟨p,congrArg Subtype.val h⟩)
    change s = 0 at hs
    subst s
    exact ⟨rfl,(RadialTurn.block_emb T i).injective (congrArg Subtype.val (h.trans join.symm))⟩
  rintro ⟨rfl,rfl⟩
  exact join

lemma point_surjective : Function.Surjective (Sum.elim (corePoint E i) (bandPoint E i)) := by
  intro y
  by_cases a : y.val ∈ range (RadialTurn.block T i)
  · obtain ⟨p,hp⟩ := a
    exact ⟨.inl p,Subtype.ext hp⟩
  rw [RadialTurn.block_range] at a
  rcases y.property with ⟨⟨x,t⟩,hx,e⟩|h
  · rcases hx with h|⟨u,hu⟩
    · exact (a (Or.inl ⟨(x,t),h,e⟩)).elim
    change E.band i u = x at hu
    subst x
    exact ⟨.inr (u,t),Subtype.ext e⟩
  exact (a (Or.inr h)).elim

lemma glue_maps (a : Handle q k → ↥(E.block i)) (b : Ring k q → ↥(E.block i))
    (ca : Continuous a) (cb : Continuous b)
    (join : ∀ z : Rim k q, ∀ t, a (outerDisk (rim z.swap,unitInterval.symm t)) = b ((z,0),t)) :
    ∃ f : ↥(E.block i) → ↥(E.block i), Continuous f ∧
      (∀ p, f (corePoint E i p) = a p) ∧ (∀ p, f (bandPoint E i p) = b p) := by
  have c : Continuous (corePoint E i) := (RadialTurn.block_emb T i).continuous.subtype_mk _
  have d : Continuous (bandPoint E i) :=
    (T.cylinder.continuous.comp (((E.emb i).continuous.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  have cross (p : Handle q k) (u : Ring k q) (h : corePoint E i p = bandPoint E i u) :
      a p = b u := by
    rcases u with ⟨⟨z,s⟩,t⟩
    obtain ⟨rfl,rfl⟩ := (core_band E i p z s t).mp h
    exact join z t
  have inj : Function.Injective (bandPoint E i) := fun _ _ h =>
    ((E.emb i).injective.prodMap Function.injective_id)
      (T.cylinder.injective (congrArg Subtype.val h))
  have ker : ∀ p u, Sum.elim (corePoint E i) (bandPoint E i) p =
      Sum.elim (corePoint E i) (bandPoint E i) u → Sum.elim a b p = Sum.elim a b u := by
    rintro (p|p) (u|u) h
    · exact congrArg a ((RadialTurn.block_emb T i).injective (congrArg Subtype.val h))
    · exact cross p u h
    · exact (cross u p h.symm).symm
    exact congrArg b (inj h)
  obtain ⟨f,cf,e⟩ := descend (c.sumElim d) (ca.sumElim cb) (point_surjective E i) ker
  exact ⟨f,cf,fun p => e (.inl p),fun u => e (.inr u)⟩


lemma on_marks (P : ↥(E.block i) → Prop)
    (bottom : ∀ w, P (corePoint E i (innerDisk (SurgeryData.free w))))
    (top : ∀ w, P (corePoint E i (outerDisk (w,0))))
    (side : ∀ z s t, s = 1 ∨ t = 0 ∨ t = 1 → P (bandPoint E i ((z,s),t)))
    (y : ↥(E.block i)) (hy : y.val ∈ T.low ∪ T.high ∪ E.exterior) : P y := by
  have foot (p : T.N.X × I) (e : T.cyl p = y.val) : p.1 ∈ E.footprint i := by
    rcases y.property with ⟨v,hv,ev⟩|⟨v,ev⟩
    · rw [T.cylinder.injective (e.trans ev.symm)]
      exact hv
    obtain ⟨w,rfl,_⟩ := (T.glue i _ _).mp (e.trans ev.symm)
    exact Or.inl (mem_range_self _)
  have band (z s t) (e : T.cyl (E.band i (z,s),t) = y.val)
      (h : s = 1 ∨ t = 0 ∨ t = 1) : P y := by
    rw [← show bandPoint E i ((z,s),t) = y from Subtype.ext e]
    exact side z s t h
  rcases hy with (⟨x,e⟩|(⟨⟨x,t⟩,⟨ht,hx⟩,e⟩|h))|⟨p,hp,e⟩
  · rcases foot (x,0) e with ⟨w,hw⟩|⟨⟨z,s⟩,hz⟩
    · have eq : corePoint E i (innerDisk (SurgeryData.free w)) = y := by
        apply Subtype.ext
        exact (RadialTurn.block_free T i w).trans
          ((congrArg (fun a => T.cyl (a,0)) hw).trans e)
      rw [← eq]
      exact bottom w
    change E.band i (z,s) = x at hz
    exact band z s 0 ((congrArg (fun a => T.cyl (a,0)) hz).trans e) (Or.inr (Or.inl rfl))
  · change t = 1 at ht
    subst t
    rcases foot (x,1) e with ⟨w,hw⟩|⟨⟨z,s⟩,hz⟩
    · have hn := w.2.property.eq_or_lt.resolve_right fun lt =>
        hx (mem_iUnion.mpr ⟨i,w,lt,hw⟩)
      let z : Rim k q := (w.1,⟨w.2.val,hn⟩)
      exact band z 0 1 ((congrArg (fun a => T.cyl (a,1))
        ((E.start i z).trans hw)).trans e) (Or.inr (Or.inr rfl))
    exact band z s 1 ((congrArg (fun a => T.cyl (a,1)) hz).trans e) (Or.inr (Or.inr rfl))
  · obtain ⟨j,p,hp,e⟩ := mem_iUnion.mp h
    have ji := Correction.unique E (i := j) (Or.inr ⟨p,e⟩) y.property
    subst j
    let w : Wall q k := (⟨p.2.val,hp⟩,p.1)
    have eq : corePoint E i (outerDisk (w,0)) = y :=
      Subtype.ext ((RadialTurn.block_wall T i w).trans e)
    rw [← eq]
    exact top w
  have fr : p.1 ∈ frontier (E.footprint i) :=
    ⟨subset_closure (foot p e),fun a => hp (mem_iUnion.mpr ⟨i,a⟩)⟩
  rw [Trace.Enlargement.footprint,E.frontier_eq] at fr
  obtain ⟨z,hz⟩ := fr
  exact band z 1 p.2 ((congrArg (fun a => T.cyl (a,p.2)) hz).trans e) (Or.inl rfl)

lemma fixed_on_marks (f : ↥(E.block i) → ↥(E.block i))
    (bottom : ∀ w, f (corePoint E i (innerDisk (SurgeryData.free w))) =
      corePoint E i (innerDisk (SurgeryData.free w)))
    (top : ∀ w, f (corePoint E i (outerDisk (w,0))) = corePoint E i (outerDisk (w,0)))
    (side : ∀ z s t, s = 1 ∨ t = 0 ∨ t = 1 →
      f (bandPoint E i ((z,s),t)) = bandPoint E i ((z,s),t))
    (y : ↥(E.block i)) (hy : y.val ∈ T.low ∪ T.high ∪ E.exterior) : f y = y :=
  on_marks E i (fun x => f x = x) bottom top side y hy

theorem correction_of_pieces (a : Handle q k → ↥(E.block i)) (b : Ring k q → ↥(E.block i))
    (ca : Continuous a) (cb : Continuous b)
    (join : ∀ z : Rim k q, ∀ t, a (outerDisk (rim z.swap,unitInterval.symm t)) = b ((z,0),t))
    (bottom : ∀ w, a (innerDisk (SurgeryData.free w)) = corePoint E i (innerDisk (SurgeryData.free w)))
    (top : ∀ w, a (outerDisk (w,0)) = corePoint E i (outerDisk (w,0)))
    (side : ∀ z s t, s = 1 ∨ t = 0 ∨ t = 1 → b ((z,s),t) = bandPoint E i ((z,s),t))
    (loc : ∀ f : ↥(E.block i) → ↥(E.block i), Continuous f →
      (∀ p, f (corePoint E i p) = a p) → (∀ p, f (bandPoint E i p) = b p) →
        IsLocalHomeomorph f) :
    ∃ G : Correction E i, G.whole = Subtype.val ∘ a ∧
      ∀ p, G.map (collar E i p) = (b p).val := by
  obtain ⟨f,cf,fa,fb⟩ := glue_maps E i a b ca cb join
  have fix := fixed_on_marks E i f (fun w => (fa _).trans (bottom w))
    (fun w => (fa _).trans (top w)) (fun z s t h => (fb _).trans (side z s t h))
  obtain ⟨G,h⟩ := correction_of_local E i (loc f cf fa fb) fix
  exact ⟨G,funext fun p => (h (corePoint E i p)).trans (congrArg Subtype.val (fa p)),
    fun p => (h (bandPoint E i p)).trans (congrArg Subtype.val (fb p))⟩

end Block
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData Set Filter Topology
open scoped ContDiff

/-- Vary the breakpoint of the radial exchange from 1 at small
radii to 1/2 outside. The maximum radius is invariant. -/
def cut (r : ℝ) := 1 - Real.smoothTransition (8*r-1)/2

lemma cut_bounds (r : ℝ) : cut r ∈ Icc (1/2:ℝ) 1 := by
  unfold cut
  constructor <;> linarith [Real.smoothTransition.nonneg (8*r-1),
    Real.smoothTransition.le_one (8*r-1)]

lemma cut_pos (r : ℝ) : 0 < cut r := lt_of_lt_of_le (by norm_num) (cut_bounds r).1

lemma cut_small {r : ℝ} (h : r ≤ 1/8) : cut r = 1 := by
  rw [cut,Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma cut_large {r : ℝ} (h : 1/4 ≤ r) : cut r = 1/2 := by
  rw [cut,Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

lemma cut_smooth : ContDiff ℝ ∞ cut :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

def radius (p : Plane) := max p.1 p.2

def foldAt (c : ℝ) (p : Plane) : Plane :=
  (max (c*p.2) (min ((1+c)*p.2-p.1) p.2),max p.1 (min p.2 (p.1/c)))

def fold (p : Plane) : Plane := foldAt (cut (radius p)) p

lemma fold_cont : Continuous fold := by
  have hc : Continuous (fun p : Plane => cut (radius p)) :=
    cut_smooth.continuous.comp (continuous_fst.max continuous_snd)
  unfold fold foldAt
  fun_prop (disch := exact fun p => (cut_pos _).ne')

variable {a b c : ℝ}

lemma upper (_cp : 0 < c) (_cl : c ≤ 1) (_bp : 0 ≤ b) (le : b ≤ a) :
    foldAt c (a,b) = (c*b,a) := by
  unfold foldAt
  dsimp
  rw [max_eq_left ((min_le_left _ _).trans (show (1+c)*b-a ≤ c*b by linarith)),
    max_eq_left ((min_le_left _ _).trans le)]

lemma lower (cp : 0 < c) (cl : c ≤ 1) (bp : 0 ≤ b) (le : a ≤ c*b) (ap : 0 ≤ a) :
    foldAt c (a,b) = (b,a/c) := by
  unfold foldAt
  dsimp
  rw [min_eq_right (show b ≤ (1+c)*b-a by linarith),
    max_eq_right (mul_le_of_le_one_left bp cl),
    min_eq_right ((div_le_iff₀ cp).mpr (by linarith : a ≤ b*c)),
    max_eq_right ((le_div_iff₀ cp).mpr (mul_le_of_le_one_right ap cl))]

lemma middle (cp : 0 < c) (le : a ≤ b) (ge : c*b ≤ a) :
    foldAt c (a,b) = ((1+c)*b-a,b) := by
  unfold foldAt
  dsimp
  rw [min_eq_left (show (1+c)*b-a ≤ b by linarith),
    max_eq_right (show c*b ≤ (1+c)*b-a by linarith),
    min_eq_left ((le_div_iff₀ cp).mpr (by linarith : b*c ≤ a)),max_eq_right le]

def cone : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

lemma invariants (p : Plane) (hp : p ∈ cone) :
    fold p ∈ cone ∧ radius (fold p) = radius p ∧ fold (fold p) = p := by
  suffices ∀ c : ℝ, 0 < c → c ≤ 1 → foldAt c p ∈ cone ∧
      radius (foldAt c p) = radius p ∧ foldAt c (foldAt c p) = p by
    obtain ⟨pos,e,h⟩ := this _ (cut_pos (radius p)) (cut_bounds _).2
    refine ⟨pos,e,?_⟩
    unfold fold
    rw [e,h]
  rintro c cp cl
  rcases p with ⟨a,b⟩
  obtain ⟨ap,bp⟩ := hp
  change 0 ≤ a at ap
  change 0 ≤ b at bp
  have cb := mul_nonneg cp.le bp
  rcases le_total b a with h|h
  · have le := mul_le_mul_of_nonneg_left h cp.le
    rw [upper cp cl bp h,lower cp cl ap le cb,mul_div_cancel_left₀ _ cp.ne']
    exact ⟨⟨cb,ap⟩,(max_eq_right ((mul_le_of_le_one_left bp cl).trans h)).trans
      (max_eq_left h).symm,rfl⟩
  rcases le_total a (c*b) with l|l
  · have d := div_nonneg ap cp.le
    have u : a/c ≤ b := (div_le_iff₀ cp).mpr (by linarith)
    rw [lower cp cl bp l ap,upper cp cl d u,mul_div_cancel₀ _ cp.ne']
    exact ⟨⟨bp,d⟩,(max_eq_left u).trans (max_eq_right h).symm,rfl⟩
  have lo : c*b ≤ (1+c)*b-a := by linarith
  have hi : (1+c)*b-a ≤ b := by linarith
  rw [middle cp h l,middle cp hi lo,sub_sub_cancel]
  exact ⟨⟨cb.trans lo,bp⟩,(max_eq_right hi).trans (max_eq_right h).symm,rfl⟩

lemma near_zero (p : Plane) (h : radius p ≤ 1/8) (hp : p ∈ cone) : fold p = p.swap := by
  rw [fold,cut_small h]
  rcases p with ⟨a,b⟩
  rcases le_total b a with u|u
  · rw [upper zero_lt_one le_rfl hp.2 u,one_mul]; rfl
  rw [lower zero_lt_one le_rfl hp.2 (by simpa only [one_mul] using u) hp.1,div_one]; rfl

/-- Extend the radial turn over the retained ring in unscaled disk
radii. Its second coordinate on that ring is unchanged. -/
def region : Set Plane := {p | p ∈ cone ∧ p.1 ≤ 1 ∧ p.2 ≤ 2 ∧ (p.2 ≤ 1 ∨ 1/2 ≤ p.1)}

def reflect (p : Plane) : Plane := (3/2-p.1,p.2)

def exchange (p : Plane) : Plane := if p.2 ≤ 1 then fold p else reflect p

lemma join (p : Plane) (hp : p ∈ region) (lo : 1/2 ≤ p.1) (h : p.2 = 1) : fold p = reflect p := by
  rcases p with ⟨a,b⟩
  change b = 1 at h
  subst b
  have ha : a ≤ 1 := hp.2.1
  change 1/2 ≤ a at lo
  rw [fold,cut_large (show 1/4 ≤ radius (a,1) from le_trans (show (1:ℝ)/4 ≤ 1 by norm_num) (le_max_right a 1)),
    middle (by norm_num) ha (by simpa using lo)]
  unfold reflect; dsimp; ring_nf

lemma region_closed : IsClosed region := by
    unfold region cone
    simp only [ofPred_and,ofPred_or]
    exact (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_fst)))))

lemma exchange_cont : ContinuousOn exchange region := by
  let L : Set Plane := region ∩ {p | p.2 ≤ 1}
  let R : Set Plane := region ∩ {p | 1 ≤ p.2 ∧ 1/2 ≤ p.1}
  have cl := region_closed
  have eq : region = L ∪ R := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases le_or_gt p.2 1 with h|h
    · exact Or.inl ⟨hp,h⟩
    exact Or.inr ⟨hp,h.le,hp.2.2.2.resolve_left h.not_ge⟩
  have cr : IsClosed R := cl.inter ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_const continuous_fst))
  rw [eq,continuousOn_union_iff_of_isClosed
    (cl.inter (isClosed_le continuous_snd continuous_const)) cr]
  refine ⟨fold_cont.continuousOn.congr (fun p hp => ite_eq_left hp.2),
    (show Continuous reflect by unfold reflect; fun_prop).continuousOn.congr ?_⟩
  intro p hp
  unfold exchange
  split
  · exact join p hp.1 hp.2.2 (le_antisymm (by assumption) hp.2.1)
  rfl

lemma exchange_props (p : Plane) (hp : p ∈ region) :
    exchange p ∈ region ∧ exchange (exchange p) = p := by
  by_cases h : p.2 ≤ 1
  · obtain ⟨pos,e,b⟩ := invariants p hp.1
    have u := max_le_iff.mp (show radius (fold p) ≤ 1 by rw [e]; exact max_le hp.2.1 h)
    rw [exchange,ite_eq_left h,exchange,ite_eq_left u.2]
    exact ⟨⟨pos,u.1,u.2.trans one_le_two,Or.inl u.2⟩,b⟩
  have a := hp.2.2.2.resolve_left h
  have b := hp.2.1
  rw [exchange,ite_eq_right h,exchange,ite_eq_right (show ¬(reflect p).2 ≤ 1 from h)]
  unfold reflect
  exact ⟨⟨⟨by dsimp; linarith,hp.1.2⟩,by dsimp; linarith,hp.2.2.1,
     Or.inr (by dsimp; linarith)⟩,Prod.ext (sub_sub_cancel _ _) rfl⟩

def radial : region ≃ₜ region where
  toFun x := ⟨exchange x.val,(exchange_props _ x.property).1⟩
  invFun x := ⟨exchange x.val,(exchange_props _ x.property).1⟩
  left_inv x := Subtype.ext (exchange_props _ x.property).2
  right_inv x := Subtype.ext (exchange_props _ x.property).2
  continuous_toFun := exchange_cont.domRestrict.subtype_mk _
  continuous_invFun := exchange_cont.domRestrict.subtype_mk _

lemma outer_edge (p : region) (h : p.val.1 = 1) :
    (radial p).val = (min p.val.2 1 / 2,max p.val.2 1) := by
  change exchange p.val = _
  have t : 1/4 ≤ radius p.val := le_trans (by rw [h]; norm_num : 1/4 ≤ p.val.1)
    (le_max_left _ _)
  unfold exchange
  split
  · rename_i h₂
    rw [min_eq_left h₂,max_eq_right h₂,fold,cut_large t,upper (by norm_num) (by norm_num) p.property.1.2
      (by rwa [h]),h]
    ring_nf
  have s : ¬p.val.2 ≤ 1 := by assumption
  rw [min_eq_right (le_of_not_ge s),max_eq_left (le_of_not_ge s)]
  unfold reflect; rw [h]; ring_nf

lemma inner_edge (p : region) (h : p.val.2 = 1) (hp : p.val.1 ≤ 1/2) :
    (radial p).val = (1,2*p.val.1) := by
  change exchange p.val = _
  have t : 1/4 ≤ radius p.val := le_trans (by rw [h]; norm_num : 1/4 ≤ p.val.2)
    (le_max_right _ _)
  rw [exchange,ite_eq_left h.le,fold,cut_large t,lower (by norm_num) (by norm_num)
    p.property.1.2 (by rw [h, mul_one]; exact hp) p.property.1.1,h]
  ring_nf

lemma radial_large (p : region) (h : 1 ≤ p.val.2) (l : 1/2 ≤ p.val.1) :
    (radial p).val = reflect p.val := by
  change exchange p.val = _
  unfold exchange
  split
  · exact join _ p.property l (le_antisymm (by assumption) h)
  rfl

lemma radial_right (p : region) (h : p.val.2 ≤ p.val.1) :
    (radial p).val = (cut p.val.1 * p.val.2,p.val.1) := by
  change exchange p.val = _
  rw [exchange,ite_eq_left (h.trans p.property.2.1),fold,radius,max_eq_left h]
  exact upper (cut_pos _) (cut_bounds _).2 p.property.1.2 h

lemma radial_left (p : region) (h : p.val.1 ≤ cut p.val.2 * p.val.2) (l : p.val.2 ≤ 1) :
    (radial p).val = (p.val.2,p.val.1 / cut p.val.2) := by
  change exchange p.val = _
  have u := h.trans (mul_le_of_le_one_left p.property.1.2 (cut_bounds _).2)
  rw [exchange,ite_eq_left l,fold,radius,max_eq_right u]
  exact lower (cut_pos _) (cut_bounds _).2 p.property.1.2 h p.property.1.1

lemma radial_small (p : region) (h : radius p.val ≤ 1/8) :
    (radial p).val = p.val.swap := by
  change exchange p.val = _
  have u : p.val.2 ≤ 1 := (le_max_right _ _).trans (h.trans (by norm_num))
  rw [exchange,ite_eq_left u,near_zero _ h p.property.1]

def axes : Set region := {p | p.val.1 = 0 ∨ p.val.2 = 0}

lemma on_axes (p : region) (h : p ∈ axes) : (radial p).val = p.val.swap := by
  rcases h with a|b
  · have s := p.property.2.2.2.resolve_right (by linarith)
    rw [radial_left p (by rw [a]; exact mul_nonneg (cut_pos _).le p.property.1.2) s]
    exact Prod.ext rfl (show p.val.1 / _ = p.val.1 by rw [a,zero_div])
  rw [radial_right p (by rw [b]; exact p.property.1.1)]
  exact Prod.ext (show _ * p.val.2 = p.val.2 by rw [b,mul_zero]) rfl

/-- We allow further changes away from both axes. The germs at the axes
are essential for lifting the exchange back to the two disk variables. -/
structure Change where
  e : region ≃ₜ region
  germ : ∀ p ∈ axes, e =ᶠ[𝓝 p] radial

def initial : Change := ⟨radial,fun _ _ => .rfl⟩

variable {k q : ℕ}
open Surgery.Radial Block Surgery.TraceCharts

def lengths (p : Q q k) : region :=
  ⟨(‖p.val.1‖,‖p.val.2‖),⟨norm_nonneg _,norm_nonneg _⟩,p.property⟩

lemma lengths_cont : Continuous (lengths (q := q) (k := k)) := by
  unfold lengths
  fun_prop

lemma radial_sq (p : region) : radial (radial p) = p := radial.symm_apply_apply p

lemma norm_rescale (x : V k) {r : ℝ} (hr : 0 ≤ r) (hz : x = 0 → r = 0) :
    ‖r • normalizeV x‖ = r := by
  by_cases h : x = 0
  · simp [hz h]
  rw [norm_smul,Real.norm_of_nonneg hr,normalizeV_norm h,mul_one]

lemma rescale_norm (x : V k) : ‖x‖ • normalizeV x = x := by
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x

lemma rescale_again (x : V k) {r : ℝ} (hr : 0 ≤ r) (hz : x = 0 ↔ r = 0) :
    ‖x‖ • normalizeV (r • normalizeV x) = x := by
  by_cases h : x = 0
  · simp [h]
  rw [show normalizeV (r • normalizeV x) = normalizeV x by
    change ‖r • normalizeV x‖⁻¹ • (r • normalizeV x) = _
    rw [norm_rescale x hr hz.mp,inv_smul_smul₀ (mt hz.mpr h)],rescale_norm]

namespace Change
variable (J : Change)

lemma axis (p : region) (h : p ∈ axes) : (J.e p).val = p.val.swap := by
  rw [(J.germ p h).eq_of_nhds,on_axes p h]

lemma back_axis (p : region) (h : J.e p ∈ axes) : p ∈ axes := by
  have he := on_axes (J.e p) h
  have a : radial (J.e p) ∈ axes := by
    change (radial (J.e p)).val.1 = 0 ∨ (radial (J.e p)).val.2 = 0
    rw [he]
    exact Or.symm h
  have eq : radial (J.e p) = p := J.e.injective (by
    rw [(J.germ _ a).eq_of_nhds,radial_sq])
  rwa [eq] at a

lemma first_zero (p : region) : p.val.2 = 0 ↔ (J.e p).val.1 = 0 := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [J.axis p (Or.inr h)]; exact h
  rw [J.axis p (J.back_axis p (Or.inl h))] at h
  exact h

lemma second_zero (p : region) : p.val.1 = 0 ↔ (J.e p).val.2 = 0 := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [J.axis p (Or.inl h)]; exact h
  rw [J.axis p (J.back_axis p (Or.inr h))] at h
  exact h

def symm : Change where
  e := J.e.symm
  germ p h := by
    have a : J.e.symm p ∈ axes := J.back_axis (J.e.symm p) (by rwa [Homeomorph.apply_symm_apply])
    filter_upwards [J.e.symm.continuous.continuousAt.eventually (J.germ _ a)] with z hz
    exact (radial_sq _).symm.trans (congrArg radial (hz.symm.trans (J.e.apply_symm_apply z)))

lemma first (p : Q q k) : p.val.2 = 0 ↔ (J.e (lengths p)).val.1 = 0 :=
  (norm_eq_zero (a := p.val.2)).symm.trans (J.first_zero (lengths p))

lemma second (p : Q q k) : p.val.1 = 0 ↔ (J.e (lengths p)).val.2 = 0 :=
  (norm_eq_zero (a := p.val.1)).symm.trans (J.second_zero (lengths p))

def lift (p : Q q k) : Q k q :=
  ⟨((J.e (lengths p)).val.1 • normalizeV p.val.2,
    (J.e (lengths p)).val.2 • normalizeV p.val.1),by
    simp only [model,mem_ofPred_eq,
      norm_rescale _ (J.e (lengths p)).property.1.1 (J.first p).mp,
      norm_rescale _ (J.e (lengths p)).property.1.2 (J.second p).mp]
    exact (J.e (lengths p)).property.2⟩

lemma lengths_lift (p : Q q k) : lengths (J.lift p) = J.e (lengths p) :=
  Subtype.ext (Prod.ext (norm_rescale _ (J.e (lengths p)).property.1.1 (J.first p).mp)
    (norm_rescale _ (J.e (lengths p)).property.1.2 (J.second p).mp))

lemma back (p : Q q k) : J.symm.lift (J.lift p) = p := by
  apply Subtype.ext
  change ((J.e.symm (lengths (J.lift p))).val.1 • normalizeV (J.lift p).val.2,
    (J.e.symm (lengths (J.lift p))).val.2 • normalizeV (J.lift p).val.1) = p.val
  rw [lengths_lift,Homeomorph.symm_apply_apply]
  exact Prod.ext (rescale_again _ (J.e (lengths p)).property.1.2 (J.second p))
    (rescale_again _ (J.e (lengths p)).property.1.1 (J.first p))

lemma continuous_scaled {Y : Type} [TopologicalSpace Y] (r : Y → ℝ) (v : Y → V k)
    (cr : Continuous r) (cv : Continuous v) (pos : ∀ p, 0 ≤ r p)
    (zero : ∀ p, v p = 0 → r p = 0) : Continuous (fun p => r p • normalizeV (v p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : v p = 0
  · unfold ContinuousAt
    dsimp only
    rw [zero _ h,zero_smul]
    apply squeeze_zero_norm (a := r)
    · exact fun y => (norm_rescale _ (pos y) (zero y)).le
    simpa only [zero p h] using cr.tendsto p
  exact cr.continuousAt.smul ((cv.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul
    cv.continuousAt)

lemma lift_cont : Continuous (J.lift (q := q) (k := k)) := by
  have c := continuous_subtype_val.comp
    (J.e.continuous.comp (lengths_cont (q := q) (k := k)))
  exact ((continuous_scaled _ _ c.fst continuous_subtype_val.snd
    (fun p => (J.e (lengths p)).property.1.1) (fun p => (J.first p).mp)).prodMk
    (continuous_scaled _ _ c.snd continuous_subtype_val.fst
      (fun p => (J.e (lengths p)).property.1.2) (fun p => (J.second p).mp))).subtype_mk _

def homeo (q k : ℕ) : Q q k ≃ₜ Q k q :=
  ⟨⟨J.lift,J.symm.lift,J.back,J.symm.back⟩,J.lift_cont,J.symm.lift_cont⟩

def right (p : V q × V k) := (cut ‖p.1‖ • p.2,p.1)
def left (p : V q × V k) := (p.2,(cut ‖p.2‖)⁻¹ • p.1)

lemma right_eq (p : Q q k) (h : J.e (lengths p) = radial (lengths p))
    (le : ‖p.val.2‖ ≤ ‖p.val.1‖) : (J.lift p).val = right p.val := by
  change ((J.e (lengths p)).val.1 • normalizeV p.val.2,
    (J.e (lengths p)).val.2 • normalizeV p.val.1) = _
  rw [h,radial_right _ le]
  change ((cut ‖p.val.1‖ * ‖p.val.2‖) • normalizeV p.val.2,
    ‖p.val.1‖ • normalizeV p.val.1) = _
  rw [← smul_smul,rescale_norm,rescale_norm]
  rfl

lemma left_eq (p : Q q k) (h : J.e (lengths p) = radial (lengths p))
    (le : ‖p.val.1‖ ≤ cut ‖p.val.2‖ * ‖p.val.2‖) (l : ‖p.val.2‖ ≤ 1) :
    (J.lift p).val = left p.val := by
  change ((J.e (lengths p)).val.1 • normalizeV p.val.2,
    (J.e (lengths p)).val.2 • normalizeV p.val.1) = _
  rw [h,radial_left _ le l]
  change (‖p.val.2‖ • normalizeV p.val.2,
    (‖p.val.1‖ / cut ‖p.val.2‖) • normalizeV p.val.1) = _
  rw [div_eq_inv_mul,← smul_smul,rescale_norm,rescale_norm]
  rfl

lemma small_eq (p : Q q k) (h : J.e (lengths p) = radial (lengths p))
    (le : radius (lengths p).val ≤ 1/8) : (J.lift p).val = p.val.swap := by
  change ((J.e (lengths p)).val.1 • normalizeV p.val.2,
    (J.e (lengths p)).val.2 • normalizeV p.val.1) = _
  rw [h,radial_small _ le]
  exact Prod.ext (rescale_norm _) (rescale_norm _)

/-- The lift is represented by a smooth ambient map on a neighborhood
of each axis point, including the common origin. -/
lemma axial_extension (p : Q q k) (h : lengths p ∈ axes) :
    ∃ (g : V q × V k → V k × V q) (U : Set (V q × V k)), IsOpen U ∧ p.val ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ᶠ y in 𝓝 p, (J.lift y).val = g y.val := by
  have e := (lengths_cont.tendsto p).eventually (J.germ _ h)
  have c : Continuous (fun p : Q q k => ‖p.val.1‖) := by fun_prop
  have d : Continuous (fun p : Q q k => ‖p.val.2‖) := by fun_prop
  by_cases a : p.val.1 = 0
  · by_cases b : p.val.2 = 0
    · refine ⟨Prod.swap,univ,isOpen_univ,mem_univ _,contDiffOn_snd.prodMk contDiffOn_fst,?_⟩
      have v : max ‖p.val.1‖ ‖p.val.2‖ < (1:ℝ)/8 := by simp [a,b]
      filter_upwards [e,(c.max d).continuousAt.eventually (gt_mem_nhds v)] with y hy u
      exact J.small_eq _ hy (le_of_lt u)
    let U := {x : V q × V k | x.2 ≠ 0}
    refine ⟨left,U,isOpen_ne_fun continuous_snd continuous_const,b,?_,?_⟩
    · have hn : ContDiffOn ℝ ∞ (fun x : V q × V k => ‖x.2‖) U :=
        contDiffOn_snd.norm ℝ (fun _ h => h)
      exact contDiffOn_snd.prodMk (((cut_smooth.comp_contDiffOn hn).inv
        (fun _ _ => (cut_pos _).ne')).smul contDiffOn_fst)
    have v : ‖p.val.1‖ < cut ‖p.val.2‖ * ‖p.val.2‖ := by
      rw [a,norm_zero]; exact mul_pos (cut_pos _) (norm_pos_iff.mpr b)
    have w : ‖p.val.1‖ < (1:ℝ)/2 := by simp [a]
    filter_upwards [e,(isOpen_lt c ((cut_smooth.continuous.comp d).mul d)).mem_nhds v,
      c.continuousAt.eventually (gt_mem_nhds w)] with y hy l u
    exact J.left_eq _ hy (le_of_lt l) (y.property.2.2.resolve_right (not_le.mpr u))
  have b : ‖p.val.2‖ = 0 := Or.resolve_left h (norm_ne_zero_iff.mpr a)
  let U := {x : V q × V k | x.1 ≠ 0}
  refine ⟨right,U,isOpen_ne_fun continuous_fst continuous_const,a,?_,?_⟩
  · have hn : ContDiffOn ℝ ∞ (fun x : V q × V k => ‖x.1‖) U :=
      contDiffOn_fst.norm ℝ (fun _ h => h)
    exact ((cut_smooth.comp_contDiffOn hn).smul contDiffOn_snd).prodMk contDiffOn_fst
  have v : ‖p.val.2‖ < ‖p.val.1‖ := b.trans_lt (norm_pos_iff.mpr a)
  filter_upwards [e,(isOpen_lt d c).mem_nhds v] with y hy l
  exact J.right_eq _ hy (le_of_lt l)

variable {m : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean m)} {x : s}
  {f : s → Q q k}

lemma axial_plot (h : lengths (f x) ∈ axes) (a : ambient Subtype.val s f x) :
    ambient Subtype.val s (J.lift ∘ f) x := by
  have cf : ContinuousAt f x := by
    obtain ⟨U,o,m,g,d,e⟩ := a
    exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
      ((continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
        continuous_subtype_val.continuousAt))
  obtain ⟨g,U,o,mem,sm,e⟩ := J.axial_extension (f x) h
  obtain ⟨V,v,m,b,d,r⟩ := ambient_comp a o mem sm
  exact ⟨V,v,m,b,d,r.trans ((cf.eventually e).mono fun _ b => b.symm)⟩

lemma radial_plot (h : lengths (f x) ∉ axes) (a : ambient Subtype.val s f x)
    (u : matchesAt (ambient Subtype.val) (ambient Subtype.val) J.e (lengths (f x))) :
    ambient Subtype.val s (J.lift ∘ f) x := by
  have i : (f x).val.1 ≠ 0 := norm_ne_zero_iff.mp (fun e => h (Or.inl e))
  have j : (f x).val.2 ≠ 0 := norm_ne_zero_iff.mp (fun e => h (Or.inr e))
  change Good x (fun y => ((f y).val.1,(f y).val.2)) at a
  obtain ⟨l,r⟩ := goodPair.mp a
  have v : Good x (fun y => ((J.e (lengths (f y))).val.1,(J.e (lengths (f y))).val.2)) :=
    (u m s (lengths ∘ f) x rfl).mp (goodPair.mpr ⟨l.norm i,r.norm j⟩)
  obtain ⟨b,c⟩ := goodPair.mp v
  exact goodPair.mpr ⟨b.smul (r.normalized j),c.smul (l.normalized i)⟩

lemma plot (p : Q q k) (h : lengths p ∈ axes ∨
    matchesAt (ambient Subtype.val) (ambient Subtype.val) J.e (lengths p)) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) J.lift p := by
  intro n s f x hx
  subst p
  constructor
  · intro a
    by_cases z : lengths (f x) ∈ axes
    · exact J.axial_plot z a
    exact J.radial_plot z a (h.resolve_left z)
  intro a
  have e : J.symm.lift ∘ J.lift ∘ f = f := funext fun _ => J.back _
  suffices ambient Subtype.val s (J.symm.lift ∘ J.lift ∘ f) x by rwa [e] at this
  by_cases z : lengths (J.lift (f x)) ∈ axes
  · exact J.symm.axial_plot z a
  rw [lengths_lift] at z
  apply J.symm.radial_plot (f := J.lift ∘ f) (by simpa only [Function.comp_apply,lengths_lift] using z)
    a
  have sm := h.resolve_left (fun h => z (by
    change (J.e (lengths (f x))).val.1 = 0 ∨ (J.e (lengths (f x))).val.2 = 0
    rw [J.axis _ h]
    exact Or.symm h))
  rw [Function.comp_apply,lengths_lift]
  intro m t b y hy
  have inv := (sm m t (J.e.symm ∘ b) y (by simp [hy])).symm
  rw [show J.e ∘ J.e.symm ∘ b = b from funext fun _ => J.e.apply_symm_apply _] at inv
  exact inv

end Change
open scoped unitInterval
open SurgeryData
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {X : Type} [TopologicalSpace X] [T2Space X] {d m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

def opposite (p : Ring q k) : Ring k q := ((p.1.1.swap,p.1.2),unitInterval.symm p.2)

@[simp] lemma opposite_opposite (p : Ring q k) : opposite (opposite p) = p := by
  simp [opposite]

lemma central_ring (p : Handle q k) (z : Rim q k) (s t : I) :
    central p = ringPoint ((z,s),t) ↔ s = 0 ∧ p = outerDisk (rim z,t) := by
  constructor
  · intro e
    have u := second_norm ((z,s),t)
    rw [← e] at u
    change ‖p.2.val‖ = 1+s.val at u
    have hs : s = 0 := Subtype.ext (show s.val = 0 by linarith [p.2.property,s.property.1])
    subst s
    exact ⟨rfl,central_inj (e.trans (ring_base _ _))⟩
  rintro ⟨rfl,rfl⟩
  exact (ring_base _ _).symm

variable (E : T.Enlargement) (i : Fin m)

def raw := Sum.elim (corePoint E i) (bandPoint E i ∘ opposite)

lemma raw_kernel (u v : Handle q k ⊕ Ring q k) :
    coord u = coord v ↔ raw E i u = raw E i v := by
  have cross (p : Handle q k) (w : Ring q k) :
      central p = ringPoint w ↔ corePoint E i p = bandPoint E i (opposite w) := by
    rcases w with ⟨⟨z,s⟩,t⟩
    rw [central_ring,opposite,core_band,unitInterval.symm_symm]
    rfl
  have c : Function.Injective (corePoint E i) := fun _ _ h =>
    (RadialTurn.block_emb T i).injective (congrArg Subtype.val h)
  have b : Function.Injective (bandPoint E i) := fun _ _ h =>
    ((E.emb i).injective.prodMap Function.injective_id)
      (T.cylinder.injective (congrArg Subtype.val h))
  have r : Function.Injective (opposite (k := k) (q := q)) :=
    Function.LeftInverse.injective opposite_opposite
  cases u <;> cases v
  · exact central_inj.eq_iff.trans c.eq_iff.symm
  · exact cross _ _
  · exact eq_comm.trans ((cross _ _).trans eq_comm)
  exact ring_injective.eq_iff.trans (b.comp r).eq_iff.symm

lemma raw_surjective : Function.Surjective (raw E i) := by
  intro y
  obtain ⟨p|u,h⟩ := point_surjective E i y
  · exact ⟨.inl p,h⟩
  refine ⟨.inr (opposite u),?_⟩
  change bandPoint E i (opposite (opposite u)) = y
  rw [opposite_opposite]; exact h

lemma source_exists :
    ∃ e : Q q k ≃ₜ ↥(E.block i), ∀ z, e (coord z) = raw E i z := by
  have c : Continuous (corePoint E i) := (RadialTurn.block_emb T i).continuous.subtype_mk _
  have d : Continuous (bandPoint E i) :=
    (T.cylinder.continuous.comp (((E.emb i).continuous.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  have op : Continuous (opposite (q := q) (k := k)) := by unfold opposite; fun_prop
  obtain ⟨e,ce,eq⟩ := descend Block.coord_cont (c.sumElim (d.comp op)) coord_sur
    (fun u v => (raw_kernel E i u v).mp)
  have inj : Function.Injective e := by
    intro y z h
    obtain ⟨u,rfl⟩ := coord_sur y
    obtain ⟨v,rfl⟩ := coord_sur z
    exact (raw_kernel E i _ _).mpr ((eq _).symm.trans (h.trans (eq _)))
  have sur : Function.Surjective e := by
    intro y
    obtain ⟨u,rfl⟩ := raw_surjective E i y
    exact ⟨_,eq u⟩
  let : CompactSpace (Q q k) := coord_sur.compactSpace Block.coord_cont
  exact ⟨(Equiv.ofBijective e ⟨inj,sur⟩).toHomeomorphOfContinuousClosed ce ce.isClosedMap,eq⟩

def source := (source_exists E i).choose

lemma source_central (p : Handle q k) : source E i (central p) = corePoint E i p :=
  (source_exists E i).choose_spec (.inl p)

lemma source_ring (p : Ring q k) : source E i (ringPoint p) = bandPoint E i (opposite p) :=
  (source_exists E i).choose_spec (.inr p)

def target : Q k q ≃ₜ ↥(E.block i) :=
  (chart_emb E i).toHomeomorph.trans (Homeomorph.setCongr (chart_range E i))

lemma target_central (p : Handle k q) :
    (target E i (central p)).val = RadialTurn.b T i p := chart_central E i p

lemma target_ring (p : Ring k q) : target E i (ringPoint p) = bandPoint E i p :=
  Subtype.ext (chart_coord E i (.inr p))

def marked : Set region :=
  {p | p.val.1 = 1 ∨ (p.val.2 = 1 ∧ p.val.1 ≤ 1/2) ∨
    (p.val.1 = 1/2 ∧ 1 ≤ p.val.2) ∨ p.val.2 = 2}

def Change.Marked (J : Change) : Prop := EqOn J.e radial marked

lemma initial_marked : initial.Marked := fun _ _ => rfl

namespace Change

variable (J : Change)

lemma rescale_unit (x : V k) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    normalizeV (r • x) = x := by
  rw [normalizeV,norm_smul,Real.norm_of_nonneg hr.le,hx,mul_one,inv_smul_smul₀ hr.ne']

lemma ring (p : Ring q k) (h : J.e (lengths (ringPoint p)) = radial (lengths (ringPoint p))) :
    J.lift (ringPoint p) = ringPoint (opposite p) := by
  have a : 1 ≤ (lengths (ringPoint p)).val.2 := by
    change 1 ≤ ‖(ringPoint p).val.2‖
    rw [second_norm]; linarith [p.1.2.property.1]
  have b : 1/2 ≤ (lengths (ringPoint p)).val.1 := by
    change 1/2 ≤ ‖(ringPoint p).val.1‖
    rw [first_norm]; linarith [p.2.property.2]
  apply Subtype.ext
  simp only [lift,h,radial_large _ a b]
  simp only [reflect,lengths,first_norm,second_norm]
  change ((3/2-(1-p.2.val/2)) • normalizeV ((1+p.1.2.val) • p.1.1.2.val),
    (1+p.1.2.val) • normalizeV ((1-p.2.val/2) • p.1.1.1.val)) =
    ((1-(1-p.2.val)/2) • p.1.1.2.val,(1+p.1.2.val) • p.1.1.1.val)
  rw [rescale_unit _ p.1.1.2.property (by linarith [p.1.2.property.1]),
    rescale_unit _ p.1.1.1.property (by linarith [p.2.property.2]),
    show (3:ℝ)/2-(1-p.2.val/2) = 1-(1-p.2.val)/2 by ring]

lemma top (M : J.Marked) (w : Wall q k) :
    J.lift (central (outerDisk (w,0))) = central (innerDisk (SurgeryData.free w)) := by
  let p := central (outerDisk (w,0))
  have a : (lengths p).val.1 = 1 := (outer_norm (w,0)).trans (by norm_num)
  have b : (lengths p).val.2 ≤ 1 := w.2.property
  have e := (congrArg Subtype.val (M (show lengths p ∈ marked from Or.inl a))).trans
    (outer_edge _ a)
  rw [min_eq_left b,max_eq_right b] at e
  apply Subtype.ext
  change ((J.e (lengths p)).val.1 • normalizeV w.2.val,
    (J.e (lengths p)).val.2 • normalizeV ((1-(0:I).val/2) • w.1.val)) = _
  rw [e]
  change ((‖w.2.val‖/2) • normalizeV w.2.val,
    (1:ℝ) • normalizeV ((1-(0:I).val/2) • w.1.val)) = ((1/2:ℝ) • w.2.val,w.1.val)
  rw [rescale_unit _ w.1.property (by norm_num),one_smul,
    show ‖w.2.val‖/2 = (1/2:ℝ)*‖w.2.val‖ by ring,← smul_smul,rescale_norm]

lemma bottom (M : J.Marked) (w : Wall k q) :
    J.lift (central (innerDisk (SurgeryData.free w))) = central (outerDisk (w,0)) := by
  let p := central (innerDisk (SurgeryData.free w))
  have a : (lengths p).val.1 = (1/2:ℝ) * ‖w.2.val‖ := by
    change ‖(1/2:ℝ) • w.2.val‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have b : (lengths p).val.2 = 1 := w.1.property
  have l : (lengths p).val.1 ≤ 1/2 := by rw [a]; linarith [w.2.property]
  have e := (congrArg Subtype.val (M (show lengths p ∈ marked from Or.inr (Or.inl ⟨b,l⟩)))).trans
    (inner_edge _ b l)
  apply Subtype.ext
  change ((J.e (lengths p)).val.1 • normalizeV w.1.val,
    (J.e (lengths p)).val.2 • normalizeV ((1/2:ℝ) • w.2.val)) = _
  rw [e,a,normalizeV_unit w.1.property,one_smul]
  change (w.1.val,(2*((1/2:ℝ)*‖w.2.val‖)) • normalizeV ((1/2:ℝ) • w.2.val)) =
    ((1-(0:I).val/2) • w.1.val,w.2.val)
  rw [show (2:ℝ)*(1/2*‖w.2.val‖) = ‖w.2.val‖ by ring]
  norm_num
  rw [show normalizeV ((1/2:ℝ) • w.2.val) = normalizeV w.2.val by
    unfold normalizeV
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_inv_rev,smul_smul]
    congr 1
    ring,rescale_norm]

def blockChange : ↥(E.block i) ≃ₜ ↥(E.block i) :=
  ((source E i).symm.trans (J.homeo q k)).trans (target E i)

lemma action (p : Q q k) :
    J.blockChange E i (source E i p) = target E i (J.lift p) := by
  change target E i (J.lift ((source E i).symm (source E i p))) = _
  rw [Homeomorph.symm_apply_apply]

lemma fixes (M : J.Marked) :
    ∀ x : ↥(E.block i), x.val ∈ T.low ∪ T.high ∪ E.exterior → J.blockChange E i x = x := by
  apply fixed_on_marks
  · intro w
    rw [← source_central,action,J.bottom M,source_central]
    exact Subtype.ext ((target_central E i _).trans ((RadialTurn.outer T i w 0).trans
      (RadialTurn.block_free T i w).symm))
  · intro w
    rw [← source_central,action,J.top M,source_central]
    exact Subtype.ext ((target_central E i _).trans ((RadialTurn.inner T i _).trans
      (RadialTurn.block_wall T i w).symm))
  intro z s t h
  let p := opposite ((z,s),t)
  have ep : opposite p = ((z,s),t) := opposite_opposite _
  have e : source E i (ringPoint p) = bandPoint E i ((z,s),t) := by rw [source_ring,ep]
  rw [← e,action,J.ring p (M _),target_ring,ep,e]
  change (‖(ringPoint p).val.1‖ = 1 ∨
    (‖(ringPoint p).val.2‖ = 1 ∧ ‖(ringPoint p).val.1‖ ≤ 1/2) ∨
    (‖(ringPoint p).val.1‖ = 1/2 ∧ 1 ≤ ‖(ringPoint p).val.2‖) ∨ ‖(ringPoint p).val.2‖ = 2)
  rw [first_norm,second_norm]
  change (1-(1-t.val)/2 = 1 ∨ (1+s.val = 1 ∧ 1-(1-t.val)/2 ≤ 1/2) ∨
    (1-(1-t.val)/2 = 1/2 ∧ 1 ≤ 1+s.val) ∨ 1+s.val = 2)
  rcases h with rfl|rfl|rfl
  · exact Or.inr (Or.inr (Or.inr (by norm_num)))
  · exact Or.inr (Or.inr (Or.inl ⟨by norm_num,by linarith [s.property.1]⟩))
  exact Or.inl (by norm_num)

def correction (M : J.Marked) : Correction E i :=
  Correction.extend E i (J.blockChange E i) (J.fixes E i M)

lemma applied (M : J.Marked) (p : Q q k) :
    (J.correction E i M).map (source E i p).val = chart E i (J.lift p) := by
  classical
  let x := source E i p
  change (if h : x.val ∈ E.block i then (J.blockChange E i ⟨x.val,h⟩).val else x.val) = _
  rw [dite_eq_left x.property]
  exact congrArg Subtype.val (J.action E i p)

lemma whole (M : J.Marked) (p : Handle q k) :
    (J.correction E i M).whole p = chart E i (J.lift (central p)) := by
  have e := J.applied E i M (central p)
  rw [source_central] at e
  exact e

lemma band (M : J.Marked) (p : Ring k q) :
    (J.correction E i M).map (collar E i p) = chart E i (J.lift (ringPoint (opposite p))) := by
  have e := J.applied E i M (ringPoint (opposite p))
  rw [source_ring,opposite_opposite] at e
  exact e

end Change
variable {E i} {C : AttachmentCharts T} (F : Original.Forward C E i)

lemma corrected_embedding : IsEmbedding (F.correction.map ∘ chart E i) := by
  let : CompactSpace (Q k q) := coord_sur.compactSpace Block.coord_cont
  have em := chart_emb E i
  have sub := (chart_range E i).subset.trans (block_in E i)
  exact ((F.correction.cont.comp_continuous em.continuous
    (fun y => sub (mem_range_self y))).isClosedEmbedding
      (F.correction.inj.comp em.injective)).isEmbedding

lemma through_coordinates {Y : Type} [TopologicalSpace Y] {P : Plots Y}
    {j : Y → Q k q} (hj : IsEmbedding j)
    (sm : ∀ y, matchesAt P (ambient Subtype.val) j y)
    (y : Y) (nh : range j ∈ 𝓝 (j y))
    (test : matchesAt P (tests A) ((F.correction.map ∘ chart E i) ∘ j) y) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i) (j y) := by
  refine throughPatch hj sm (corrected_embedding F) ?_ ?_ y nh test
  · intro n s f g x e
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => (e.fun_comp Subtype.val).congr_right
  intro n s f x h
  obtain ⟨U,o,m,g,d,e⟩ := h
  exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt))

lemma central_embedding : IsEmbedding (central (k := k) (q := q)) :=
  ((show Continuous (central (k := k) (q := q)) by unfold central; fun_prop).isClosedEmbedding
    central_inj).isEmbedding

lemma inside_chart (p : Q k q) (lt : ‖p.val.1‖ < 1/2) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i) p := by
  let j := central ∘ (innerDisk (k := k) (q := q))
  have ej : IsEmbedding j := central_embedding.comp
    ((show Continuous (innerDisk (k := k) (q := q)) by unfold innerDisk; fun_prop).isClosedEmbedding
      inner_inj).isEmbedding
  have inRange (z : Q k q) (h : ‖z.val.1‖ < 1/2) : z ∈ range j := by
    have b := z.property.2.2.resolve_right h.not_ge
    let w : Handle k q :=
      (⟨(2:ℝ) • z.val.1,by rw [norm_smul]; norm_num; linarith⟩,⟨z.val.2,b⟩)
    refine ⟨w,Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1/2:ℝ) • (2:ℝ) • z.val.1 = z.val.1
    rw [smul_smul]; norm_num
  have nh : range j ∈ 𝓝 p := by
    filter_upwards [(isOpen_lt (show Continuous fun p : Q k q => ‖p.val.1‖ by fun_prop)
      continuous_const).mem_nhds lt] with z hz
    exact inRange z hz
  obtain ⟨w,rfl⟩ := inRange p lt
  refine through_coordinates F (P := handlePlots k q) ej (fun y => Correction.good_inner y)
    w nh ?_
  have eq : (F.correction.map ∘ chart E i) ∘ j = F.correction.map ∘ T.disk i :=
    funext fun z => congrArg F.correction.map ((chart_central E i _).trans
      (RadialTurn.inner T i z))
  rw [eq]
  apply F.right
  rintro z rfl
  change ‖(1/2:ℝ) • z.1.val‖ < 1/2 at lt
  rw [norm_smul,z.1.property] at lt
  norm_num at lt

lemma outside_chart (p : Q k q) (a : 1/2 < ‖p.val.1‖) (b : ‖p.val.2‖ < 1) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i) p := by
  let j := central ∘ (outerDisk (k := k) (q := q))
  have ej : IsEmbedding j := central_embedding.comp
    ((show Continuous (outerDisk (k := k) (q := q)) by unfold outerDisk; fun_prop).isClosedEmbedding
      outer_inj).isEmbedding
  have inRange (z : Q k q) (h : 1/2 < ‖z.val.1‖) (l : ‖z.val.2‖ < 1) : z ∈ range j := by
    let v : Handle k q := (⟨_,z.property.1⟩,⟨_,l.le⟩)
    obtain ⟨u|u,e⟩ := halves_surjective v
    · change innerDisk u = v at e
      have ne : ‖(innerDisk u).1.val‖ ≤ 1/2 := by
        change ‖(1/2:ℝ) • u.1.val‖ ≤ _
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        linarith [u.1.property]
      rw [e] at ne
      exact (h.not_ge ne).elim
    exact ⟨u,congrArg central (show outerDisk u = v from e)⟩
  have nh : range j ∈ 𝓝 p := by
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous fun p : Q k q => ‖p.val.1‖ by fun_prop)).mem_nhds a,
      (isOpen_lt (show Continuous fun p : Q k q => ‖p.val.2‖ by fun_prop)
        continuous_const).mem_nhds b] with z h l
    exact inRange z h l
  obtain ⟨⟨w,t⟩,rfl⟩ := inRange p a b
  refine through_coordinates F (P := pair (wallPlots k q) (ambient Subtype.val))
    ej (fun y => Correction.good_outer y) (w,t) nh ?_
  let g := Prod.map (T.foot i) (id : I → I)
  have eq : (F.correction.map ∘ chart E i) ∘ j = (F.correction.map ∘ T.cyl) ∘ g :=
    funext fun z => congrArg F.correction.map ((chart_central E i _).trans
      (RadialTurn.outer T i z.1 z.2))
  rw [eq]
  have ne : ∀ z, g (w,t) ≠ (T.foot i (rim z),1) := by
    intro z h
    have e : w = rim z := (T.framed i).1.injective (congrArg Prod.fst h)
    subst w
    exact (show ‖z.2.val‖ < 1 from b).ne z.2.property
  intro n s f x hx
  exact (and_congr ((T.framed i).2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
    (F.left _ (Or.inl (mem_range_self w)) ne n s (g ∘ f) x (congrArg g hx))

def ringPlots (k q : ℕ) : Plots (Ring k q) :=
  pair (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) (ambient Subtype.val)

lemma opposite_test (p : Ring k q) : matchesAt (ringPlots k q) (ringPlots q k) opposite p := by
  intro n s f x _
  have rev : ambient Subtype.val s (Prod.snd ∘ f) x ↔
      ambient Subtype.val s (unitInterval.symm ∘ Prod.snd ∘ f) x :=
    ⟨ProductRegion.symm_plot,fun h => by simpa [Function.comp_def] using ProductRegion.symm_plot h⟩
  refine and_congr ?_ rev
  change Good x (fun z => ((f z).1.1.1.val,(f z).1.1.2.val,(f z).1.2.val)) ↔
    Good x (fun z => ((f z).1.1.2.val,(f z).1.1.1.val,(f z).1.2.val))
  simp only [goodPair]
  tauto

lemma ring_test (p : Ring k q) : matchesAt (ringPlots k q) (ambient Subtype.val) ringPoint p := by
  intro n s f x _
  let a := fun z => (f z).1.1.1.val
  let b := fun z => (f z).1.1.2.val
  let u := fun z => (f z).1.2.val
  let t := fun z => (f z).2.val
  let y := fun z => (ringPoint (f z)).val.1
  let v := fun z => (ringPoint (f z)).val.2
  change (Good x (fun z => (a z,b z,u z)) ∧ Good x t) ↔ Good x (fun z => (y z,v z))
  rw [goodPair,goodPair,goodPair]
  constructor
  · rintro ⟨⟨ha,hb,hu⟩,ht⟩
    have c : Good x (fun z => 1-t z/2) :=
      ambient_comp (i := id) ht isOpen_univ (mem_univ _) (g := fun l => 1-l/2) (by fun_prop)
    have d : Good x (fun z => 1+u z) :=
      ambient_comp (i := id) hu isOpen_univ (mem_univ _) (g := fun l => 1+l) (by fun_prop)
    exact ⟨c.smul ha,d.smul hb⟩
  rintro ⟨hy,hv⟩
  have yn (z) : ‖y z‖ = 1-t z/2 := first_norm _
  have vn (z) : ‖v z‖ = 1+u z := second_norm _
  have yp (z) : 0 < 1-t z/2 := by unfold t; linarith [(f z).2.property.2]
  have vp (z) : 0 < 1+u z := by unfold u; linarith [(f z).1.2.property.1]
  have nz := norm_pos_iff.mp ((yp x).trans_eq (yn x).symm)
  have nw := norm_pos_iff.mp ((vp x).trans_eq (vn x).symm)
  have ae : (fun z => normalizeV (y z)) = a :=
    funext fun z => Change.rescale_unit _ (f z).1.1.1.property (yp z)
  have be : (fun z => normalizeV (v z)) = b :=
    funext fun z => Change.rescale_unit _ (f z).1.1.2.property (vp z)
  have hu : Good x (fun z => ‖v z‖-1) :=
    ambient_comp (i := id) (hv.norm nw) isOpen_univ (mem_univ _) (g := fun l => l-1) (by fun_prop)
  have ht : Good x (fun z => 2*(1-‖y z‖)) :=
    ambient_comp (i := id) (hy.norm nz) isOpen_univ (mem_univ _) (g := fun l => 2*(1-l)) (by fun_prop)
  rw [show (fun z => ‖v z‖-1) = u by funext z; rw [vn]; ring] at hu
  rw [show (fun z => 2*(1-‖y z‖)) = t by funext z; rw [yn]; ring] at ht
  exact ⟨⟨ae ▸ hy.normalized nz,be ▸ hv.normalized nw,hu⟩,ht⟩

lemma ring_chart (p : Q k q) (a : 1 < ‖p.val.2‖) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i) p := by
  have em : IsEmbedding (ringPoint (k := k) (q := q)) :=
    ((show Continuous (ringPoint (k := k) (q := q)) by unfold ringPoint; fun_prop).isClosedEmbedding
      ring_injective).isEmbedding
  have inRange (z : Q k q) (l : 1 < ‖z.val.2‖) : z ∈ range ringPoint := by
    obtain ⟨w|w,e⟩ := coord_sur z
    · rw [← e] at l
      exact (l.not_ge w.2.property).elim
    exact ⟨w,e⟩
  have nh : range ringPoint ∈ 𝓝 p := by
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous fun z : Q k q => ‖z.val.2‖ by fun_prop)).mem_nhds a] with z h
    exact inRange z h
  obtain ⟨w,rfl⟩ := inRange p a
  apply through_coordinates F em ring_test w nh
  let g := Prod.map (E.band i) (id : I → I)
  have eq : (F.correction.map ∘ chart E i) ∘ ringPoint = (F.correction.map ∘ T.cyl) ∘ g :=
    funext fun z => congrArg F.correction.map (chart_coord E i (.inr z))
  rw [eq]
  have ne : ∀ z, g w ≠ (T.foot i (rim z),1) := by
    intro z h
    have e := (E.meet i w.1).mp ⟨rim z,(congrArg Prod.fst h).symm⟩
    rw [second_norm,e] at a
    norm_num at a
  intro n s f x hx
  exact (and_congr (E.smooth i _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
    (F.left _ (Or.inr (mem_range_self w.1)) ne n s (g ∘ f) x (congrArg g hx))

/-- Only the two transverse joins are excluded in the target. -/
def singlePiece (p : region) : Prop :=
  p.val.1 < 1/2 ∨ (1/2 < p.val.1 ∧ p.val.2 < 1) ∨ 1 < p.val.2

theorem smooth_single (p : Q k q) (h : singlePiece (lengths p)) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i) p := by
  rcases h with h|⟨a,b⟩|h
  · exact inside_chart F p h
  · exact outside_chart F p a b
  exact ring_chart F p h

namespace Change

variable (J : Change)

def regular (p : region) : Prop := p ∈ axes ∨
  matchesAt (ambient Subtype.val) (ambient Subtype.val) J.e p

theorem single_plot (p : Q q k) (hp : J.regular (lengths p))
    (hs : singlePiece (J.e (lengths p))) :
    matchesAt (ambient Subtype.val) (tests A) (F.correction.map ∘ chart E i ∘ J.lift) p := by
  intro n s f x hx
  rw [← J.lengths_lift] at hs
  exact (J.plot p hp n s f x hx).trans
    (smooth_single F _ hs n s (J.lift ∘ f) x (congrArg J.lift hx))

lemma single_disk (M : J.Marked) (p : Handle q k) (hp : J.regular (lengths (central p)))
    (hs : singlePiece (J.e (lengths (central p)))) :
    F.Factors (handlePlots q k) (J.correction E i M).whole p := by
  refine ⟨_,ambient Subtype.val,chart E i ∘ J.lift,central,
    Eventually.of_forall (J.whole E i M),?_,J.single_plot F _ hp hs⟩
  intro n s f x _
  exact Iff.rfl

lemma single_ring (M : J.Marked) (p : Ring k q)
    (hp : J.regular (lengths (ringPoint (opposite p))))
    (hs : singlePiece (J.e (lengths (ringPoint (opposite p))))) :
    matchesAt (ringPlots k q) (tests A)
      (F.correction.map ∘ (J.correction E i M).map ∘ collar E i) p := by
  have op := opposite_test p
  have e : (J.correction E i M).map ∘ collar E i = chart E i ∘ J.lift ∘ ringPoint ∘ opposite :=
    funext (J.band E i M)
  rw [e]
  intro n s f x hx
  exact (op n s f x hx).trans
    ((ring_test _ n s (opposite ∘ f) x (congrArg opposite hx)).trans
    (J.single_plot F _ hp hs n s (ringPoint ∘ opposite ∘ f) x
      (congrArg (ringPoint ∘ opposite) hx)))

end Change
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData Set Filter Topology Original.Boundary

lemma region_compact : IsCompact region := by
  apply (isCompact_Icc (a := ((0,0) : Plane)) (b := (1,2))).of_isClosed_subset region_closed
  exact fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

def inside : Set Plane :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < 1 ∧ p.2 < 2 ∧ (p.2 < 1 ∨ 1/2 < p.1)}

lemma inside_open : IsOpen inside := by
  unfold inside
  simp only [ofPred_and,ofPred_or]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt continuous_snd continuous_const).union
    (isOpen_lt continuous_const continuous_fst)))))

lemma inside_sub : inside ⊆ region := by
  rintro p ⟨a,b,c,d,h⟩
  exact ⟨⟨a.le,b.le⟩,c.le,d.le,h.imp le_of_lt le_of_lt⟩

lemma axes_out {p : region} (hp : p ∈ axes) : p ∉ over region inside := by
  rintro ⟨a,b,-⟩
  exact hp.elim a.ne' b.ne'

lemma marked_out {p : region} (hp : p ∈ marked) : p ∉ over region inside := by
  rintro ⟨_,_,c,d,h⟩
  rcases hp with e|⟨e,l⟩|⟨e,l⟩|e
  · exact c.ne e
  · exact h.elim (fun z => z.ne e) (not_lt.mpr l)
  · exact h.elim (not_lt.mpr l) (fun z => z.ne' e)
  exact d.ne e

/-- Smooth the interior relative to all boundary germs. The exceptional
points on the boundary may have different prescribed corner charts. -/
theorem Change.smooth_inside (J : Change) (m : J.Marked) (bad : Set region)
    (near : ∀ p ∉ over region inside,
      ∀ᶠ y in 𝓝 p, y ∈ over region inside → RegularAt J.e y)
    (edge : ∀ p ∉ over region inside, p ∉ bad → RegularAt J.e p) :
    ∃ H : Change, H.Marked ∧
      (∀ p ∉ over region inside, H.e =ᶠ[𝓝 p] J.e) ∧
      ∀ p ∉ bad, RegularAt H.e p := by
  let : CompactSpace region := isCompact_iff_compactSpace.mp region_compact
  let U := over region inside
  let S := (interior {p : region | p ∈ U → RegularAt J.e p})ᶜ
  have co : IsCompact S := isOpen_interior.isClosed_compl.isCompact
  have sub : S ⊆ U := by
    intro p hp
    by_contra h
    exact hp (mem_interior_iff_mem_nhds.mpr (near p h))
  obtain ⟨G,good⟩ := solve_of_steps (line_of_arc arc_step) box_step region region inside
    inside_open inside_sub J.e S co sub (fun _ h hn => interior_subset (not_not.mp hn) h)
  have germ : ∀ p ∉ U, G.g =ᶠ[𝓝 p] J.e := fun _ h => G.near (fun v => h (G.sub v))
  let H : Change := ⟨G.g,fun p h => (germ p (axes_out h)).trans (J.germ p h)⟩
  refine ⟨H,fun p h => (germ p (marked_out h)).eq_of_nhds.trans (m h),germ,?_⟩
  intro p hp
  by_cases h : p ∈ U
  · exact good p h
  exact regular_congr (edge p h hp) (germ p h).symm


open Surgery.TraceCharts
open scoped ContDiff

def sectors : Set region :=
  {p | radius p.val < 1/8 ∨ p.val.2 < p.val.1 ∨
    (p.val.1 < cut p.val.2 * p.val.2 ∧ p.val.1 < 1/2) ∨ 1 < p.val.2}

lemma sectors_open : IsOpen sectors := by
  have c : Continuous (fun x : region => x.val.1) := by fun_prop
  have d : Continuous (fun x : region => x.val.2) := by fun_prop
  unfold sectors
  simp only [ofPred_and,ofPred_or]
  exact (isOpen_lt (c.max d) continuous_const).union ((isOpen_lt d c).union
    (((isOpen_lt c ((cut_smooth.continuous.comp d).mul d)).inter
      (isOpen_lt c continuous_const)).union (isOpen_lt continuous_const d)))

lemma sectors_map (p : region) (h : p ∈ sectors) : radial p ∈ sectors := by
  unfold sectors
  simp only [mem_ofPred_eq]
  rcases h with h|h|⟨h,l⟩|h
  · rw [radial_small _ h.le]
    simpa only [radius,Prod.fst_swap,Prod.snd_swap,max_comm] using Or.inl
      (b := p.val.1 < p.val.2 ∨
      (p.val.2 < cut p.val.1 * p.val.1 ∧ p.val.2 < 1/2) ∨ 1 < p.val.1) h
  · rw [radial_right _ h.le]
    refine Or.inr (Or.inr (Or.inl ⟨mul_lt_mul_of_pos_left h (cut_pos _),?_⟩))
    change cut p.val.1 * p.val.2 < 1/2
    by_cases t : 1/4 ≤ p.val.1
    · rw [cut_large t]
      linarith [p.property.2.1]
    have z := mul_le_of_le_one_left p.property.1.2 (cut_bounds p.val.1).2
    linarith
  · rw [radial_left _ h.le (p.property.2.2.2.resolve_right (not_le.mpr l))]
    exact Or.inr (Or.inl ((div_lt_iff₀ (cut_pos _)).mpr (by rwa [mul_comm])))
  rw [radial_large _ h.le (p.property.2.2.2.resolve_left (not_le.mpr h))]
  exact Or.inr (Or.inr (Or.inr h))

lemma sectors_formula (p : region) (h : p ∈ sectors) :
    ∃ g : Plane → Plane, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 p, (radial y).val = g y.val := by
  have c : Continuous (fun x : region => x.val.1) := by fun_prop
  have d : Continuous (fun x : region => x.val.2) := by fun_prop
  rcases h with h|h|⟨h,l⟩|h
  · refine ⟨Prod.swap,contDiff_snd.prodMk contDiff_fst,?_⟩
    filter_upwards [(c.max d).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact radial_small _ (le_of_lt hy)
  · refine ⟨fun x => (cut x.1 * x.2,x.1),
      ((cut_smooth.comp contDiff_fst).mul contDiff_snd).prodMk contDiff_fst,?_⟩
    filter_upwards [(isOpen_lt d c).mem_nhds h] with y hy
    exact radial_right _ (le_of_lt hy)
  · refine ⟨fun x => (x.2,x.1 / cut x.2),contDiff_snd.prodMk
      (contDiff_fst.div (cut_smooth.comp contDiff_snd) (fun _ => (cut_pos _).ne')),?_⟩
    filter_upwards [(isOpen_lt c ((cut_smooth.continuous.comp d).mul d)).mem_nhds h,
      c.continuousAt.eventually (gt_mem_nhds l)] with y hy u
    exact radial_left _ (le_of_lt hy) (y.property.2.2.2.resolve_right (not_le.mpr u))
  refine ⟨reflect,by unfold reflect; fun_prop,?_⟩
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact radial_large _ (le_of_lt hy) (y.property.2.2.2.resolve_left (not_le.mpr hy))

lemma sectors_plot {m : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean m)} {x : s}
    {f : s → region} (h : f x ∈ sectors) (a : ambient Subtype.val s f x) :
    ambient Subtype.val s (radial ∘ f) x := by
  have cf : ContinuousAt f x := by
    obtain ⟨U,o,m,g,d,e⟩ := a
    exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
      ((continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
        continuous_subtype_val.continuousAt))
  obtain ⟨g,sm,e⟩ := sectors_formula _ h
  obtain ⟨V,v,m,b,d,r⟩ := Surgery.Radial.ambient_comp a isOpen_univ (mem_univ _) sm.contDiffOn
  exact ⟨V,v,m,b,d,r.trans ((cf.eventually e).mono fun _ b => b.symm)⟩

lemma sectors_regular (p : region) (h : p ∈ sectors) : RegularAt radial p := by
  intro n s f x hx
  subst p
  refine ⟨sectors_plot h,fun a => ?_⟩
  have e : radial ∘ radial ∘ f = f := funext fun _ => radial_sq _
  rw [← e]
  exact sectors_plot (f := radial ∘ f) (sectors_map _ h) a

def corners : Set region :=
  {p | p.val.2 = 1 ∧ (p.val.1 = 1/2 ∨ p.val.1 = 1)}

lemma boundary_sector (p : region) (h : p ∉ over region inside) (w : p ∉ corners) :
    p ∈ sectors := by
  obtain ⟨⟨a,b⟩,c,d,e⟩ := p.property
  by_contra n
  simp only [sectors,mem_ofPred_eq,not_or,not_lt] at n
  have l : 0 < p.val.2 := by
    unfold radius at n
    rw [max_eq_right n.2.1] at n
    linarith [n.1]
  have u : 1/2 ≤ p.val.1 := by
    by_contra! z
    have pos := mul_pos (cut_pos p.val.2) l
    have j := n.2.2.1
    exact h ⟨by by_contra! m; exact j ⟨by linarith,z⟩,l,by linarith,by linarith [n.2.2.2],
      Or.inl (by by_contra! g; have t := le_antisymm n.2.2.2 g; rw [cut_large (by linarith : 1/4 ≤ p.val.2)] at j; exact j ⟨by linarith,z⟩)⟩
  by_cases t : p.val.2 = 1
  · have v : p.val.1 ≠ 1/2 := fun r => w ⟨t,Or.inl r⟩
    have z : p.val.1 ≠ 1 := fun r => w ⟨t,Or.inr r⟩
    exact h ⟨by linarith,l,lt_of_le_of_ne c z,by linarith,Or.inr (lt_of_le_of_ne u v.symm)⟩
  have r := lt_of_le_of_ne n.2.2.2 t
  exact h ⟨by linarith,l,lt_of_le_of_lt n.2.1 r,by linarith,Or.inl r⟩

lemma boundary_regular (p : region) (h : p ∉ over region inside) (w : p ∉ corners) :
    ∀ᶠ y in 𝓝 p, RegularAt radial y := by
  filter_upwards [sectors_open.mem_nhds (boundary_sector p h w)] with y hy
  exact sectors_regular y hy

/-- A modification near the two vertices only needs to preserve smoothness
along the other boundary arcs. No control on the interior joins is required. -/
theorem smooth_of_vertex_changes (J : Change) (m : J.Marked)
    (v : ∀ p ∈ corners, ∀ᶠ y in 𝓝 p, y ≠ p → RegularAt J.e y)
    (e : ∀ p ∉ over region inside, p ∉ corners →
      (J.e =ᶠ[𝓝 p] radial) ∨ ∀ᶠ y in 𝓝 p, RegularAt J.e y) :
    ∃ H : Change, H.Marked ∧ (∀ p ∉ over region inside, H.e =ᶠ[𝓝 p] J.e) ∧
      ∀ p ∉ corners, RegularAt H.e p := by
  have good : ∀ p ∉ over region inside, p ∉ corners →
      ∀ᶠ y in 𝓝 p, RegularAt J.e y := by
    intro p hp hw
    rcases e p hp hw with r|r
    · filter_upwards [boundary_regular p hp hw,r.eventuallyEq_nhds] with y hy he
      exact regular_congr hy he.symm
    exact r
  apply J.smooth_inside m corners _ (fun p hp hw => (good p hp hw).self_of_nhds)
  intro p hp
  by_cases w : p ∈ corners
  · filter_upwards [v p w] with y hy hu
    exact hy (fun h => hp (h ▸ hu))
  filter_upwards [good p hp w] with y hy _
  exact hy

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData Set Filter Topology Original.Boundary Surgery.TraceCharts
open scoped ContDiff

/-- Insert an identity collar around one point where the boundary parameters
agree. Only neighborhoods of the other points on the axis must be regular. -/
lemma pin {D B : Set Plane} (d : HalfOpen D) (b : HalfOpen B) (e : D ≃ₜ B)
    (p : D) (z : p.val.2 = 0)
    (edge : ∀ x : D, x.val.2 = 0 → (e x).val = x.val)
    (reg : ∀ x : D, x.val.2 = 0 → x ≠ p → ∀ᶠ y in 𝓝 x, RegularAt e y) :
    ∃ G : Original.Boundary.Replacement e univ, (∀ x : D, x.val.2 = 0 → (G.g x).val = x.val) ∧
      (∀ᶠ y in 𝓝 p, (G.g y).val = y.val) ∧
      ∀ x : D, x.val.2 = 0 → ∀ᶠ y in 𝓝 x, RegularAt G.g y := by
  obtain ⟨C⟩ := make_cover d b e isOpen_univ (isCompact_singleton (x := p))
    (subset_univ _) (fun x _ => edge x)
  let V := interior {x | RegularAt e x}
  have sub : ∀ x ∈ C.endsSet, x ∈ V ∧ x.val.2 = 0 := by
    intro x h
    obtain ⟨⟨_,m⟩,a⟩ := C.endpoints x h
    exact ⟨mem_interior_iff_mem_nhds.mpr (reg x a m),a⟩
  obtain ⟨H,f,g,k⟩ := ends d b e (show IsOpen V from isOpen_interior)
    (fun x _ => edge x) (fun _ h => interior_subset h) _ C.finite sub
  have fix (x : D) (a : x.val.2 = 0) : (H.g x).val = x.val :=
    (congrArg Subtype.val (f x a)).trans (edge x a)
  let P := C.strip
  have room : P.box ⊆ Subtype.val '' (H.g '' univ) := by
    simpa only [image_univ,H.g.surjective.range_eq,e.surjective.range_eq] using C.right
  let L : Original.Boundary.Patch P H.g := ⟨d,b,fun _ h => by
      obtain ⟨x,_,rfl⟩ := C.left h
      exact x.property,
    fun _ h => by
      obtain ⟨y,_,rfl⟩ := room h
      exact y.property,fun x _ => fix x⟩
  let Q := ((Subtype.val : D → Plane) ⁻¹' P.box) ∪ H.g ⁻¹' ((Subtype.val : B → Plane) ⁻¹' P.box)
  have co : IsCompact Q := (compact_part P.box_compact C.left).union
    (H.g.isCompact_preimage.mpr (compact_part P.box_compact room))
  let A : Original.Boundary.Replacement e univ := ⟨L.homeo,H.K ∪ Q,H.compact.union co,subset_univ _,
    fun x hx => (L.off x (fun a => hx (.inr (.inl a))) (fun a => hx (.inr (.inr a)))).trans
      (H.off x (fun a => hx (.inl a)))⟩
  refine ⟨A,fun x h => (congrArg Subtype.val (L.axis x h (fun _ => fix x h))).trans
    (fix x h),L.below_near p (z.trans_lt (P.positive (C.contains p rfl z))),?_⟩
  intro x a
  by_cases h : x.val.1 ∈ closure P.W
  · have idn : ∀ᶠ y in 𝓝 x, (L.homeo y).val = y.val := by
      by_cases i : x.val.1 ∈ P.W
      · exact L.below_near _ (a.trans_lt (P.positive i))
      exact L.along_near x a i (k x ⟨⟨h,fun t => i (interior_subset t)⟩,a⟩)
    exact (eventually_eventually_nhds.mpr idn).mono fun y hy => regular_identity L.homeo y hy
  have n : x ∉ Q := by
    rintro (m|m)
    · exact h m.1
    change (H.g x).val ∈ P.box at m
    rw [fix x a] at m
    exact h m.1
  have v : x ∈ V := mem_interior_iff_mem_nhds.mpr (reg x a (by
    rintro rfl
    exact h (subset_closure (C.contains _ rfl a))))
  have t : H.g =ᶠ[𝓝 x] A.g := by
    filter_upwards [co.isClosed.isOpen_compl.mem_nhds n] with y hy
    exact (L.off y (fun m => hy (.inl m)) (fun m => hy (.inr m))).symm
  filter_upwards [t.eventuallyEq_nhds,isOpen_interior.mem_nhds v] with y hy m
  exact regular_congr (g y m) hy

namespace Vertex
open RimPlane SmoothManifolds.ModelData

def offset (p : Plane) : Plane := (2*p.1-1,1-p.2)
def shift (p : Plane) : Plane := ((p.1+1)/2,1-p.2)
def flat (p : Plane) := flatten (offset p)
def bend (p : Plane) := shift (restore p)
def line (p : Plane) : Plane := (p.2-1,1-p.1)
def unline (p : Plane) : Plane := (1-p.2,p.1+1)

lemma shift_offset : Function.LeftInverse shift offset := by
  intro p
  ext <;> simp [offset,shift]

lemma bend_flat : Function.LeftInverse bend flat := by
  intro p
  unfold bend flat
  rw [restore_flatten,shift_offset p]

lemma flat_bend (p : Plane) (h : 0 ≤ p.2) : flat (bend p) = p := by
  have a : offset (shift (restore p)) = restore p := by
    ext <;> simp [offset,shift]; ring
  unfold flat bend
  rw [a,flatten_restore _ h]

lemma unline_line : Function.LeftInverse unline line := by
  intro p
  ext <;> simp [line,unline]

lemma line_unline (p : Plane) : line (unline p) = p := by
  ext <;> simp [line,unline]

lemma flat_emb : IsEmbedding flat :=
  bend_flat.isEmbedding ((show Continuous shift by unfold shift; fun_prop).comp restore_cont)
    (flatten_cont.comp (show Continuous offset by unfold offset; fun_prop))

lemma line_emb : IsEmbedding line :=
  unline_line.isEmbedding (by unfold unline; fun_prop) (by unfold line; fun_prop)

def A (x : region) := flat x.val
def B (x : region) := line x.val
lemma a_emb : IsEmbedding A := flat_emb.comp IsEmbedding.subtypeVal
lemma b_emb : IsEmbedding B := line_emb.comp IsEmbedding.subtypeVal

def P : region := ⟨(1/2,1),by norm_num [region,cone]⟩
def T : region := ⟨(1,1),by norm_num [region,cone]⟩

lemma swapP : radial P = T := Subtype.ext ((inner_edge _ rfl le_rfl).trans
  (by norm_num [P,T]))
lemma swapT : radial T = P := by rw [← swapP,radial_sq]
lemma corners_eq (x : region) : x ∈ corners ↔ x = P ∨ x = T := by
  constructor
  · rintro ⟨h,e|e⟩
    · exact .inl (Subtype.ext (Prod.ext e h))
    exact .inr (Subtype.ext (Prod.ext e h))
  rintro (rfl|rfl)
  · exact ⟨rfl,.inl rfl⟩
  exact ⟨rfl,.inr rfl⟩

def L : Set Plane := {p | 1/4 < p.1 ∧ p.1 < 3/4 ∧ 0 < p.2 ∧ p.2 < 2}
def R : Set Plane := {p | 3/4 < p.1 ∧ 0 < p.2 ∧ p.2 < 2}
def U := over region L ∩ radial ⁻¹' over region R
def V := radial '' U

lemma l_open : IsOpen L := by
  unfold L
  simp only [ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))

lemma r_open : IsOpen R := by
  unfold R
  simp only [ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

lemma u_open : IsOpen U := (l_open.preimage continuous_subtype_val).inter
  ((r_open.preimage continuous_subtype_val).preimage radial.continuous)
lemma v_open : IsOpen V := radial.isOpenMap _ u_open

lemma right {x} (h : x ∈ V) : x.val ∈ R := by
  obtain ⟨p,hp,rfl⟩ := h
  exact hp.2

lemma separate : Disjoint U V := by
  apply disjoint_left.mpr
  exact fun _ h k => (lt_asymm h.1.2.1 (right k).1)

lemma center : P ∈ U := by
  refine ⟨by norm_num [P,over,L],?_⟩
  rw [mem_preimage,swapP]
  norm_num [T,over,R]

lemma away {x} (h : x ∈ U) : x ∉ axes := by
  rintro (e|e)
  · linarith [h.1.1]
  exact h.1.2.2.1.ne' e

lemma far {x} (h : x ∈ V) : x ∉ axes := by
  rintro (e|e)
  · linarith [(right h).1]
  exact (right h).2.1.ne' e

def D := A '' U
def E := B '' V
def alpha : U ≃ₜ D := a_emb.homeomorphImage U
def beta : V ≃ₜ E := b_emb.homeomorphImage V
def j : D → region := Subtype.val ∘ alpha.symm
def k : E → region := Subtype.val ∘ beta.symm

lemma aj (x : D) : A (j x) = x.val := congrArg Subtype.val (alpha.apply_symm_apply x)
lemma bk (x : E) : B (k x) = x.val := congrArg Subtype.val (beta.apply_symm_apply x)
lemma ju (x : D) : j x ∈ U := (alpha.symm x).property
lemma kv (x : E) : k x ∈ V := (beta.symm x).property
lemma ja (p : U) : j (alpha p) = p.val := congrArg Subtype.val (alpha.symm_apply_apply p)
lemma kb (p : V) : k (beta p) = p.val := congrArg Subtype.val (beta.symm_apply_apply p)

lemma jo : IsOpenEmbedding j :=
  (u_open.isOpenEmbedding_subtypeVal).comp alpha.symm.isOpenEmbedding
lemma ko : IsOpenEmbedding k :=
  (v_open.isOpenEmbedding_subtypeVal).comp beta.symm.isOpenEmbedding

def turn := (alpha.symm.trans (radial.image U)).trans beta
lemma turn_eq (x : D) : k (turn x) = radial (j x) := kb _

lemma window {W : Set region} {O : Set Plane} (w : IsOpen W) (o : IsOpen O)
    (sub : W ⊆ over region O) (c f : Plane → Plane) (cf : Continuous f)
    (inv : Function.LeftInverse f c) (rev : ∀ x, 0 ≤ x.2 → c (f x) = x)
    (h : ∀ x ∈ O, x ∈ region ↔ 0 ≤ (c x).2) :
    HalfOpen ((fun y : region => c y.val) '' W) := by
  obtain ⟨Z,z,e⟩ := isOpen_induced_iff.mp w
  refine ⟨f ⁻¹' (Z ∩ O),(z.inter o).preimage cf,Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨p,hp,rfl⟩
    have u := sub hp
    refine ⟨?_,(h _ u).mp p.property⟩
    rw [mem_preimage,inv p.val]
    exact ⟨show p ∈ (Subtype.val : region → Plane) ⁻¹' Z by rwa [e],u⟩
  rintro ⟨⟨a,b⟩,d⟩
  have m := (h _ b).mpr (by rw [rev _ d]; exact d)
  exact ⟨⟨_,m⟩,by rw [← e]; exact a,rev _ d⟩

lemma dh : HalfOpen D := by
  apply window u_open l_open inter_subset_left flat bend
    ((show Continuous shift by unfold shift; fun_prop).comp restore_cont) bend_flat flat_bend
  rintro x ⟨a,b,c,d⟩
  rw [flat,depth_iff]
  simp only [offset,region,cone,mem_ofPred_eq]
  constructor
  · rintro ⟨_,_,_,h|h⟩
    · right; linarith
    left; linarith
  rintro (h|h)
  · exact ⟨⟨by linarith,c.le⟩,by linarith,d.le,.inr (by linarith)⟩
  exact ⟨⟨by linarith,c.le⟩,by linarith,d.le,.inl (by linarith)⟩

lemma eh : HalfOpen E := by
  apply window v_open r_open (fun _ h => right h) line unline
    (by unfold unline; fun_prop) unline_line (fun p _ => line_unline p)
  rintro x ⟨a,b,c⟩
  exact ⟨fun h => sub_nonneg.mpr h.2.1,fun h =>
    ⟨⟨by linarith,b.le⟩,sub_nonneg.mp h,c.le,.inr (by linarith)⟩⟩

lemma flat_edge (u : Plane) : (flatten u).2 = 0 ↔
    (u.1 = 0 ∧ u.2 ≤ 0) ∨ (u.2 = 0 ∧ u.1 ≤ 0) := by
  change u.1 + u.2 + Real.sqrt (u.1^2+u.2^2) = 0 ↔ _
  constructor
  · intro h
    have a : u.1 + u.2 ≤ 0 := by linarith [Real.sqrt_nonneg (u.1^2+u.2^2)]
    have b := Real.sq_sqrt (show 0 ≤ u.1^2+u.2^2 by positivity)
    rw [show Real.sqrt (u.1^2+u.2^2) = -(u.1+u.2) by linarith] at b
    rcases mul_eq_zero.mp (show u.1 * u.2 = 0 by nlinarith) with l|l
    · exact .inl ⟨l,by linarith⟩
    exact .inr ⟨l,by linarith⟩
  rintro (⟨z,l⟩|⟨z,l⟩) <;> simp [z,Real.sqrt_sq_eq_abs,abs_of_nonpos l]

lemma axis (p : region) : (A p).2 = 0 ↔
    (p.val.1 = 1/2 ∧ 1 ≤ p.val.2) ∨ (p.val.2 = 1 ∧ p.val.1 ≤ 1/2) := by
  rw [A,flat,flat_edge]
  simp only [offset]
  constructor <;> rintro (⟨a,b⟩|⟨a,b⟩)
  · exact .inl ⟨by linarith,by linarith⟩
  · exact .inr ⟨by linarith,by linarith⟩
  · exact .inl ⟨by linarith,by linarith⟩
  exact .inr ⟨by linarith,by linarith⟩

lemma left_mark (x : D) : j x ∈ marked ↔ x.val.2 = 0 := by
  rw [← aj x,axis]
  obtain ⟨_,a,_,b⟩ := (ju x).1
  constructor
  · rintro (h|h|h|h)
    · linarith
    · exact .inr h
    · exact .inl h
    linarith
  rintro (h|h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inl h)

lemma right_mark (x : E) : k x ∈ marked ↔ x.val.2 = 0 := by
  rw [← bk x]
  obtain ⟨a,_,b⟩ := right (kv x)
  change _ ↔ 1 - (k x).val.1 = 0
  constructor
  · rintro (h|⟨_,h⟩|⟨h,_⟩|h) <;> linarith
  exact fun h => .inl (by linarith)

lemma edge (x : D) (h : x.val.2 = 0) : (turn x).val = x.val := by
  rw [← bk,turn_eq,← aj x]
  rw [← aj x,axis] at h
  apply Prod.ext
  · change (radial (j x)).val.2 - 1 = (2*(j x).val.1-1)-(1-(j x).val.2)
    rcases h with ⟨e,l⟩|⟨e,l⟩
    · rw [radial_large _ l e.ge,reflect]
      dsimp; linarith
    rw [inner_edge _ e l]
    dsimp; linarith
  change 1 - (radial (j x)).val.1 = (A (j x)).2
  rw [(axis _).mpr h]
  rcases h with ⟨e,l⟩|⟨e,l⟩
  · rw [radial_large _ l e.ge,reflect]
    dsimp; linarith
  rw [inner_edge _ e l]
  simp

def o : D := alpha ⟨P,center⟩
lemma jo_eq : j o = P := ja _
lemma oz : o.val.2 = 0 := (left_mark _).mp (by rw [jo_eq]; exact .inr (.inl ⟨rfl,le_rfl⟩))

lemma affine {n : ℕ} {s : Set (Euclidean n)} (x : s) (f : s → Plane)
    {g l : Plane → Plane} (hg : ContDiff ℝ ∞ g) (hl : ContDiff ℝ ∞ l)
    (inv : Function.LeftInverse l g) :
    ambient id s f x ↔ ambient id s (g ∘ f) x := by
  constructor
  · exact fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hg.contDiffOn
  intro h
  have a : ambient id s (l ∘ g ∘ f) x :=
    Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hl.contDiffOn
  rwa [← Function.comp_assoc,inv.comp_eq_id,Function.id_comp] at a

lemma j_test (p : D) (ne : p ≠ o) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) j p := by
  intro n s f x hx
  let t := Subtype.val ∘ j ∘ f
  have m : offset (t x) ≠ 0 := by
    intro e
    have v : j p = P := by
      apply Subtype.ext
      apply shift_offset.injective
      rw [← hx]
      exact e.trans (by norm_num [P,offset]; rfl)
    exact ne (jo.injective (v.trans jo_eq.symm))
  have h := (affine x t (g := offset) (l := shift) (by unfold offset; fun_prop)
    (by unfold shift; fun_prop) shift_offset).trans (good_flatten x _ m)
  have e : flatten ∘ offset ∘ t = Subtype.val ∘ f := funext fun _ => aj _
  rw [e] at h
  exact h.symm

lemma k_test (p : E) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) k p := by
  intro n s f x _
  have h := affine x (Subtype.val ∘ k ∘ f) (g := line) (l := unline)
    (by unfold line; fun_prop) (by unfold unline; fun_prop) unline_line
  rw [show line ∘ Subtype.val ∘ k ∘ f = Subtype.val ∘ f from funext fun _ => bk _] at h
  exact h.symm

lemma edge_reg (x : D) (z : x.val.2 = 0) (n : x ≠ o) :
    ∀ᶠ y in 𝓝 x, RegularAt turn y := by
  have a := (left_mark x).mpr z
  have w : j x ∉ corners := by
    rw [corners_eq]
    rintro (h|h)
    · exact n (jo.injective (h.trans jo_eq.symm))
    exact disjoint_left.mp separate (ju x) (by rw [h,← swapP]; exact mem_image_of_mem _ center)
  have t := (jo.continuous.tendsto x).eventually (boundary_regular _ (marked_out a) w)
  filter_upwards [t,isClosed_singleton.isOpen_compl.mem_nhds n] with y hy ny
  intro m s f u hu
  have g := (j_test y ny m s f u hu).trans (hy m s (j ∘ f) u (congrArg j hu))
  have e : radial ∘ j ∘ f = k ∘ turn ∘ f := funext fun _ => (turn_eq _).symm
  rw [e] at g
  exact g.trans (k_test _ m s (turn ∘ f) u (congrArg turn hu)).symm

lemma in_left {p : region} (h : p ∈ U) : ∃ x, j x = p := ⟨alpha ⟨p,h⟩,ja _⟩
lemma in_right {p : region} (h : p ∈ V) : ∃ x, k x = p := ⟨beta ⟨p,h⟩,kb _⟩

lemma boundary_split (p : region) (h : p ∉ over region inside) :
    p ∈ axes ∨ p ∈ marked := by
  by_contra n
  have a : p ∉ axes := fun m => n (.inl m)
  have b : p ∉ marked := fun m => n (.inr m)
  obtain ⟨⟨l,r⟩,t,u,w⟩ := p.property
  apply h
  refine ⟨lt_of_le_of_ne l (fun e => a (.inl e.symm)),
    lt_of_le_of_ne r (fun e => a (.inr e.symm)),
    lt_of_le_of_ne t (fun e => b (.inl e)),
    lt_of_le_of_ne u (fun e => b (.inr (.inr (.inr e)))),?_⟩
  rcases lt_or_ge p.val.2 1 with g|g
  · exact .inl g
  right
  rcases lt_or_ge (1/2 : ℝ) p.val.1 with f|f
  · exact f
  rcases w with i|i
  · exact (b (.inr (.inl ⟨le_antisymm i g,f⟩))).elim
  exact (b (.inr (.inr (.inl ⟨le_antisymm f i,g⟩)))).elim

lemma radial_marked (p : region) (h : p ∈ marked) : radial p ∈ marked := by
  rcases h with h|⟨h,l⟩|⟨h,l⟩|h
  · rw [marked,mem_ofPred_eq,outer_edge _ h]
    rcases le_total p.val.2 1 with a|a
    · rw [min_eq_left a,max_eq_right a]
      exact .inr (.inl ⟨rfl,by dsimp; linarith⟩)
    rw [min_eq_right a,max_eq_left a]
    exact .inr (.inr (.inl ⟨rfl,a⟩))
  · left
    rw [inner_edge _ h l]
  · left
    rw [radial_large _ l h.ge,reflect,h]
    norm_num
  refine .inr (.inr (.inr ?_))
  rw [radial_large _ (by linarith) (p.property.2.2.2.resolve_left (by linarith)),reflect]
  exact h

lemma ambient_eq {n : ℕ} {s : Set (Euclidean n)} {x : s} {f g : s → region}
    (h : f =ᶠ[𝓝 x] g) : ambient Subtype.val s f x ↔ ambient Subtype.val s g x :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => (h.fun_comp Subtype.val).congr_right

lemma transfer {F : region ≃ₜ region} {g : D ≃ₜ E}
    (e : ∀ x, F (j x) = k (g x)) (x : D) (n : x ≠ o) (r : RegularAt g x) :
    RegularAt F (j x) := by
  apply Original.testsContinuous.matches _ F.isEmbedding
  intro m s f y h c
  let : Nonempty D := ⟨x⟩
  let a := Function.invFun j ∘ f
  have b : a y = x := by
    rw [show a y = Function.invFun j (f y) from rfl,h,Function.leftInverse_invFun jo.injective x]
  have w : j ∘ a =ᶠ[𝓝 y] f := by
    filter_upwards [c.eventually (jo.isOpen_range.mem_nhds (show f y ∈ range j by
      rw [h]; exact mem_range_self _))] with z hz
    exact Function.invFun_eq hz
  have d : k ∘ g ∘ a =ᶠ[𝓝 y] F ∘ f :=
    w.mono fun z hz => (e (a z)).symm.trans (congrArg F hz)
  exact (ambient_eq w).symm.trans ((j_test _ n m s a y b).symm.trans
    ((r m s a y b).trans ((k_test _ m s (g ∘ a) y (congrArg g b)).trans (ambient_eq d))))

lemma invert {F : region ≃ₜ region} (i : Function.Involutive F) {p}
    (h : RegularAt F p) : RegularAt F (F p) := by
  intro n s f x hx
  have a := h n s (F ∘ f) x ((congrArg F hx).trans (i p))
  rw [show F ∘ F ∘ f = f from funext fun _ => i _] at a
  exact a.symm

/-- A supported change in the concave chart also determines the inverse
change at the opposite point by conjugating the original involution. -/
lemma conjugate (G : Original.Boundary.Replacement turn univ)
    (fix : ∀ x : D, x.val.2 = 0 → (G.g x).val = x.val) :
    ∃ J : Change, J.Marked ∧ Function.Involutive J.e ∧
      (∀ x, J.e (j x) = k (G.g x)) ∧
      ∀ p ∉ U, p ∉ V → J.e =ᶠ[𝓝 p] radial := by
  let K := j '' G.K
  have co : IsCompact K := G.compact.image jo.continuous
  have sub : K ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact ju x
  let g := G.g.trans turn.symm
  obtain ⟨H,onJ,off⟩ := RelativeTrace.Graph.extendChart jo g K
    (by rw [co.isClosed.closure_eq]; exact image_subset_range _ _) (by
      intro x h
      change turn.symm (G.g x) = x
      rw [G.off _ (fun m => h ⟨x,m,rfl⟩),Homeomorph.symm_apply_apply])
  let F := (H.trans radial).trans H.symm
  have inv : Function.Involutive F := by
    intro p
    change H.symm (radial (H (H.symm (radial (H p))))) = p
    rw [H.apply_symm_apply,radial_sq,H.symm_apply_apply]
  have germ : ∀ p ∉ U, p ∉ V → F =ᶠ[𝓝 p] radial := by
    intro p a b
    have n : p ∉ K := fun m => a (sub m)
    have t : radial p ∉ K := fun m => b ⟨_,sub m,radial_sq p⟩
    filter_upwards [co.isClosed.isOpen_compl.mem_nhds n,
      (radial.continuous.tendsto p).eventually (co.isClosed.isOpen_compl.mem_nhds t)] with y hy z
    change H.symm (radial (H y)) = radial y
    rw [off y hy,Homeomorph.symm_apply_eq]
    exact (off _ z).symm
  let J : Change := ⟨F,fun p a => germ p (fun h => away h a) (fun h => far h a)⟩
  have hm (p : region) (h : p ∈ marked) : H p = p := by
    by_cases v : p ∈ U
    · obtain ⟨x,rfl⟩ := in_left v
      have z := (left_mark x).mp h
      have eq : G.g x = turn x := Subtype.ext ((fix x z).trans (edge x z).symm)
      rw [onJ,show g x = x from (congrArg turn.symm eq).trans (turn.symm_apply_apply x)]
    exact off p (fun n => v (sub n))
  refine ⟨J,?_,inv,?_,germ⟩
  · intro p h
    change H.symm (radial (H p)) = radial p
    rw [hm p h,Homeomorph.symm_apply_eq]
    exact (hm _ (radial_marked p h)).symm
  intro x
  change H.symm (radial (H (j x))) = k (G.g x)
  rw [onJ,← turn_eq,Homeomorph.symm_apply_eq,off _ (fun h =>
    disjoint_left.mp separate (sub h) (kv _))]
  exact congrArg k (turn.apply_symm_apply _)

lemma markP : P ∈ marked := .inr (.inl ⟨rfl,le_rfl⟩)
lemma markT : T ∈ marked := .inl rfl

lemma smooth_edges (J : Change) (m : J.Marked) (i : Function.Involutive J.e)
    (g : D ≃ₜ E) (e : ∀ x, J.e (j x) = k (g x))
    (reg : ∀ x : D, x.val.2 = 0 → ∀ᶠ y in 𝓝 x, RegularAt g y)
    (out : ∀ p ∉ U, p ∉ V → J.e =ᶠ[𝓝 p] radial) :
    ∃ H : Change, H.Marked ∧ (∀ p ∉ over region inside, H.e =ᶠ[𝓝 p] J.e) ∧
      ∀ p ∉ corners, RegularAt H.e p := by
  have left (p : region) (u : p ∈ U) (h : p ∈ marked) :
      ∀ᶠ y in 𝓝 p, y ≠ P → RegularAt J.e y := by
    obtain ⟨x,rfl⟩ := in_left u
    rw [← jo.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [reg x ((left_mark x).mp h)] with y hy n
    exact transfer e y (fun a => n ((congrArg j a).trans jo_eq)) hy
  have right' (p : region) (v : p ∈ V) (h : p ∈ marked) :
      ∀ᶠ y in 𝓝 p, y ≠ T → RegularAt J.e y := by
    have u : J.e p ∈ U := by
      rw [m h]
      obtain ⟨q,hq,rfl⟩ := v
      rwa [radial_sq]
    have b : J.e p ∈ marked := (m h).symm ▸ radial_marked p h
    filter_upwards [(J.e.continuous.tendsto p).eventually (left _ u b)] with y hy n
    have t := invert i (hy (fun a => n (J.e.injective (a.trans ((m markT).trans swapT).symm))))
    rwa [i y] at t
  apply smooth_of_vertex_changes J m
  · intro p h
    rcases (corners_eq p).mp h with rfl|rfl
    · exact left P center markP
    exact right' T ⟨P,center,swapP⟩ markT
  intro p h n
  rcases boundary_split p h with a|b
  · exact .inl (J.germ p a)
  by_cases u : p ∈ U
  · right
    have ne : p ≠ P := fun eq => n ((corners_eq _).mpr (.inl eq))
    filter_upwards [left p u b,isClosed_singleton.isOpen_compl.mem_nhds ne] with y hy ny
    exact hy ny
  by_cases v : p ∈ V
  · right
    have ne : p ≠ T := fun eq => n ((corners_eq _).mpr (.inr eq))
    filter_upwards [right' p v b,isClosed_singleton.isOpen_compl.mem_nhds ne] with y hy ny
    exact hy ny
  exact .inl (out _ u v)

/-- A change of the two lengths with the prescribed rounded germs in both
directions. Away from the vertices it has smooth ambient plots both ways. -/
structure RoundedChange extends Change where
  marks : toChange.Marked
  smooth : ∀ p ∉ corners, RegularAt e p
  outer : ∀ p : region, p.val.2 = 2 → e =ᶠ[𝓝 p] radial
  at_concave : ∀ᶠ p in 𝓝 P, line (e p).val = flat p.val
  at_straight : ∀ᶠ p in 𝓝 T, flat (e p).val = line p.val

theorem rounded_exists : Nonempty RoundedChange := by
  obtain ⟨G,a,b,c⟩ := pin dh eh turn o oz edge edge_reg
  obtain ⟨J,m,i,h,t⟩ := conjugate G a
  obtain ⟨H,hm,n,r⟩ := smooth_edges J m i G.g h c t
  have u : ∀ᶠ p in 𝓝 P, B (J.e p) = A p := by
    rw [← jo_eq,← jo.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [b] with x hx
    rw [h,bk,aj]
    exact hx
  refine ⟨⟨H,hm,r,?_,?_,?_⟩⟩
  · intro p w
    have md : p ∈ marked := .inr (.inr (.inr w))
    exact (n p (marked_out md)).trans (t p (fun a => a.1.2.2.2.ne w)
      (fun a => (right a).2.2.ne w))
  · filter_upwards [u,n P (marked_out markP)] with y hy he
    rw [he]
    exact hy
  have v : J.e T = P := (m markT).trans swapT
  have q : ∀ᶠ p in 𝓝 T, B (J.e (J.e p)) = A (J.e p) :=
    (J.e.continuous.tendsto T).eventually (by rw [v]; exact u)
  filter_upwards [q,n T (marked_out markT)] with y hy he
  rw [i] at hy
  rw [he]
  exact hy.symm

end Vertex
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData Set Filter Topology Surgery.TraceCharts Surgery.Radial Block
open SmoothManifolds.ModelData
open scoped ContDiff
open Classical

variable {q k n : ℕ} {s : Set (Euclidean n)} {x : s} {f : s → Q q k}

def polar (c : region → Plane) (f : s → Q q k) (x : s) : Prop :=
  Good x (fun y => normalizeV (f y).val.1) ∧
  Good x (fun y => normalizeV (f y).val.2) ∧ Good x (c ∘ lengths ∘ f)

/-- Plot test on the enlarged block using the flattened parameters at
the reentrant vertex and ordinary ambient coordinates everywhere else. -/
def roundedPlots (q k : ℕ) : Plots (Q q k) := fun s f x =>
  ContinuousAt f x ∧
    if lengths (f x) = Vertex.P then polar Vertex.A f x else ambient Subtype.val s f x

lemma ambient_continuous (h : ambient Subtype.val s f x) : ContinuousAt f x := by
  obtain ⟨U,o,m,g,d,e⟩ := h
  exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt))

lemma ordinary (h : lengths (f x) ≠ Vertex.P) :
    roundedPlots q k s f x ↔ ambient Subtype.val s f x := by
  unfold roundedPlots
  rw [ite_eq_right h]
  exact and_iff_right_of_imp ambient_continuous

lemma ordinary_polar (h : lengths (f x) ∉ axes) :
    ambient Subtype.val s f x ↔ polar Vertex.B f x := by
  have i : (f x).val.1 ≠ 0 := norm_ne_zero_iff.mp (fun e => h (.inl e))
  have j : (f x).val.2 ≠ 0 := norm_ne_zero_iff.mp (fun e => h (.inr e))
  have a := Vertex.affine x (Subtype.val ∘ lengths ∘ f)
    (g := Vertex.line) (l := Vertex.unline) (by unfold Vertex.line; fun_prop)
    (by unfold Vertex.unline; fun_prop) Vertex.unline_line
  change Good x (fun y => ((f y).val.1,(f y).val.2)) ↔ _
  constructor
  · intro t
    obtain ⟨l,r⟩ := goodPair.mp t
    exact ⟨l.normalized i,r.normalized j,a.mp (goodPair.mpr ⟨l.norm i,r.norm j⟩)⟩
  rintro ⟨l,r,t⟩
  have b : Good x (fun y => (‖(f y).val.1‖,‖(f y).val.2‖)) := a.mpr t
  obtain ⟨u,v⟩ := goodPair.mp b
  have ll := u.smul l
  have rr := v.smul r
  simp only [rescale_norm] at ll rr
  exact goodPair.mpr ⟨ll,rr⟩

lemma normalize_scaled (v : V k) {r : ℝ} (hr : 0 ≤ r) (hz : v = 0 ↔ r = 0) :
    normalizeV (r • normalizeV v) = normalizeV v := by
  by_cases a : v = 0
  · simp [a,normalizeV]
  exact Change.rescale_unit _ (normalizeV_norm a) (lt_of_le_of_ne hr
    (fun e => a (hz.mpr e.symm)))

lemma polar_lift (J : Change) (c d : region → Plane) (ct : ContinuousAt f x)
    (h : ∀ᶠ p in 𝓝 (lengths (f x)), d (J.e p) = c p) :
    polar c f x ↔ polar d (J.lift ∘ f) x := by
  have e : d ∘ lengths ∘ J.lift ∘ f =ᶠ[𝓝 x] c ∘ lengths ∘ f := by
    filter_upwards [(lengths_cont.continuousAt.comp ct).eventually h] with y hy
    simp only [Function.comp_apply,Change.lengths_lift]
    exact hy
  have w : Good x (d ∘ lengths ∘ J.lift ∘ f) ↔ Good x (c ∘ lengths ∘ f) :=
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => e.congr_right
  have a : (fun y => normalizeV (J.lift (f y)).val.1) =
      fun y => normalizeV (f y).val.2 := funext fun y =>
    normalize_scaled _ (J.e (lengths (f y))).property.1.1 (J.first _)
  have b : (fun y => normalizeV (J.lift (f y)).val.2) =
      fun y => normalizeV (f y).val.1 := funext fun y =>
    normalize_scaled _ (J.e (lengths (f y))).property.1.2 (J.second _)
  unfold polar
  simp only [Function.comp_def] at w ⊢
  rw [a,b,w]
  tauto

namespace Vertex.RoundedChange
variable (J : RoundedChange)

lemma sendsP : J.e P = T := (J.marks markP).trans swapP
lemma sendsT : J.e T = P := (J.marks markT).trans swapT

theorem plot (p : Q q k) :
    matchesAt (roundedPlots q k) (roundedPlots k q) J.lift p := by
  intro m t g y h
  subst p
  change roundedPlots q k t g y ↔ roundedPlots k q t (J.lift ∘ g) y
  have c : ContinuousAt (J.lift ∘ g) y ↔ ContinuousAt g y :=
    (J.homeo q k).isEmbedding.continuousAt_iff.symm
  by_cases a : ContinuousAt g y
  · have b := c.mpr a
    by_cases u : lengths (g y) = P
    · have v : lengths ((J.lift ∘ g) y) = T := by
        rw [Function.comp_apply,Change.lengths_lift,u,J.sendsP]
      have ne : T ≠ P := fun eq => disjoint_left.mp separate center
        (eq ▸ (show T ∈ V from ⟨_,center,swapP⟩))
      rw [ordinary (v.trans_ne ne),ordinary_polar (by rw [v]; exact far ⟨_,center,swapP⟩)]
      unfold roundedPlots
      rw [ite_eq_left u,and_iff_right a]
      exact polar_lift _ _ _ a (by rw [u]; exact J.at_concave)
    rw [ordinary u]
    by_cases v : lengths (g y) = T
    · rw [ordinary_polar (by rw [v]; exact far ⟨_,center,swapP⟩)]
      unfold roundedPlots
      rw [and_iff_right b,ite_eq_left (by rw [Function.comp_apply,Change.lengths_lift,v,J.sendsT])]
      exact polar_lift _ _ _ a (by rw [v]; exact J.at_straight)
    have ne : lengths ((J.lift ∘ g) y) ≠ P := by
      rw [Function.comp_apply,Change.lengths_lift]
      exact fun e => v (J.e.injective (e.trans J.sendsT.symm))
    rw [ordinary ne]
    exact J.toChange.plot _ (.inr (J.smooth _ (by rw [corners_eq]; exact not_or.mpr ⟨u,v⟩))) m t g y rfl
  exact iff_of_false (fun h => a h.1) (fun h => a (c.mp h.1))

end Vertex.RoundedChange
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData SurgeryData Set Topology Filter Surgery.TraceCharts
open Block RimPlane Surgery.Radial
open scoped unitInterval
open Classical
variable {k q : ℕ} {r : ℝ}

/-- Parametrize a shell using the actual unit vectors. -/
def point (z : Rim q k) (p : region) : Q q k :=
  ⟨(p.val.1 • z.1.val,p.val.2 • z.2.val),by
    simp only [model,mem_ofPred_eq,norm_smul,Real.norm_of_nonneg p.property.1.1,
      Real.norm_of_nonneg p.property.1.2,z.1.property,z.2.property,mul_one]
    exact p.property.2⟩

lemma point_lengths (z : Rim q k) (p : region) : lengths (point z p) = p := by
  apply Subtype.ext
  change (‖p.val.1 • z.1.val‖,‖p.val.2 • z.2.val‖) = _
  simp [norm_smul,Real.norm_of_nonneg p.property.1.1,Real.norm_of_nonneg p.property.1.2,
    z.1.property,z.2.property]

lemma Change.on_point (J : Change) (z : Rim q k) (p : region) (a : 0 < p.val.1)
    (b : 0 < p.val.2) : J.lift (point z p) = point z.swap (J.e p) := by
  apply Subtype.ext
  change ((J.e (lengths (point z p))).val.1 • normalizeV (p.val.2 • z.2.val),
    (J.e (lengths (point z p))).val.2 • normalizeV (p.val.1 • z.1.val)) = _
  rw [point_lengths,Change.rescale_unit _ z.1.property a,Change.rescale_unit _ z.2.property b]
  rfl

namespace Vertex

lemma small_lengths (hr : 4*r ≤ 1) (p : angle r) :
    0 < (shift p.val).1 ∧ 0 < (shift p.val).2 ∧ shift p.val ∈ region := by
  obtain ⟨a,b⟩ := abs_lt.mp p.property.1.1
  obtain ⟨c,d⟩ := abs_lt.mp p.property.1.2
  have h : p.val.2 ≤ 1 := by linarith
  simp only [shift,region,cone,mem_ofPred_eq]
  refine ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  rcases p.property.2 with l|l
  · right; linarith
  left; linarith

def tip (hr : 4*r ≤ 1) (p : angle r) : region := ⟨shift p.val,(small_lengths hr p).2.2⟩

def base (hr : 4*r ≤ 1/2) (p : domain r) : region := ⟨unline p.val,by
  obtain ⟨a,b⟩ := abs_lt.mp (bounds p).1
  have c := (bounds p).2
  have d : 0 ≤ p.val.2 := p.property.2
  simp only [unline,region,cone,mem_ofPred_eq]
  refine ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  exact .inr (by linarith)⟩

def Fits (J : RoundedChange) (r : ℝ) :=
  ∀ hr : 4*r ≤ 1/2, ∀ p : angle r,
    J.e (tip (hr.trans (by norm_num)) p) = base hr (change r p)

lemma RoundedChange.fits (J : RoundedChange) : ∀ᶠ r in 𝓝[>] (0:ℝ), Fits J r := by
  obtain ⟨δ,d,h⟩ := Metric.mem_nhds_iff.mp J.at_concave
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds d)] with r hr
  intro b p
  let x := tip (b.trans (by norm_num)) p
  have m : x ∈ Metric.ball P δ := by
    rw [Metric.mem_ball,Subtype.dist_eq,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    change |(p.val.1+1)/2 - 1/2| < δ ∧ |1-p.val.2 - 1| < δ
    have a : r < δ := hr
    obtain ⟨a₁,a₂⟩ := abs_lt.mp p.property.1.1
    obtain ⟨b₁,b₂⟩ := abs_lt.mp p.property.1.2
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  have e : line (J.e x).val = flat x.val := h m
  apply Subtype.ext
  apply unline_line.injective
  change line (J.e x).val = line (unline (flatten p.val))
  rw [e,line_unline,flat]
  congr 1
  change offset (shift p.val) = p.val
  ext <;> simp [offset,shift]; ring

lemma Fits.lift {J : RoundedChange} (h : Fits J r) (b : 4*r ≤ 1/2)
    (z : Rim q k) (p : angle r) :
    J.lift (point z (tip (b.trans (by norm_num)) p)) = point z.swap (base b (change r p)) := by
  have a := small_lengths (b.trans (by norm_num)) p
  rw [Change.on_point _ z _ a.1 a.2.1,h b p]

end Vertex

variable {X : Type} [TopologicalSpace X] [T2Space X] {d m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} (E : T.Enlargement) (i : Fin m)
variable (J : Vertex.RoundedChange)

def exchangeBlock := J.correction E i J.marks

lemma fixed_near_outer (z : Rim k q) (t : I) :
    (exchangeBlock E i J).map =ᶠ[𝓝 (T.cyl (E.band i (z,1),t))] id := by
  let w := opposite ((z,(1:I)),t)
  let p := ringPoint w
  let u := source E i
  have eq : (u p).val = T.cyl (E.band i (z,1),t) := by
    unfold u p w
    rw [source_ring,opposite_opposite]
    rfl
  have l : (lengths p).val.2 = 2 := by
    change ‖(ringPoint w).val.2‖ = 2
    rw [second_norm]
    norm_num [w,opposite]
  have a : ∀ᶠ y in 𝓝 p, (exchangeBlock E i J).map (u y).val = (u y).val := by
    have c : Continuous (fun x : Q q k => (lengths x).val.2) := by unfold lengths; fun_prop
    filter_upwards [(lengths_cont.tendsto p).eventually (J.outer _ l),
      (c.tendsto p).eventually (lt_mem_nhds (show 1 < (lengths p).val.2 by rw [l]; norm_num))]
      with y hy ly
    obtain ⟨a|v,e⟩ := coord_sur y
    · rw [← e] at ly
      exact (not_lt.mpr a.2.property ly).elim
    change ringPoint v = y at e
    subst y
    unfold exchangeBlock u
    rw [J.applied,J.ring v hy,source_ring]
    exact congrArg Subtype.val (target_ring E i (opposite v))
  rw [← eq]
  have b : ∀ᶠ y in 𝓝 (u p), (exchangeBlock E i J).map y.val = y.val := by
    rw [← u.map_nhds_eq]
    exact eventually_map.mpr a
  rw [nhds_subtype_eq_comap] at b
  obtain ⟨O,o,sub⟩ := Filter.mem_comap.mp b
  filter_upwards [o] with y hy
  by_cases v : y ∈ E.block i
  · exact sub (a := ⟨y,v⟩) hy
  exact (exchangeBlock E i J).fixed _ v

open Original.Forward

def FixedSide (H : Correction E i) : Prop :=
  ∀ z : Rim k q, ∀ t : I, H.map =ᶠ[𝓝 (T.cyl (E.band i (z,1),t))] id

/-- A common reparametrization of the block, used in both coordinate
systems. The annulus in the enlargement need not be a smooth continuation
of the attaching map. Only setwise preservation of marks is needed here. -/
structure Reband where
  e : ↥(E.block i) ≃ₜ ↥(E.block i)
  preserves : ∀ x : ↥(E.block i), x.val ∈ T.low ∪ T.high ∪ E.exterior →
    (e.symm x).val ∈ T.low ∪ T.high ∪ E.exterior
  outer : ∀ z : Rim k q, ∀ t, e (bandPoint E i ((z,1),t)) = bandPoint E i ((z,1),t)

namespace Reband
variable {E i} (M : Reband E i)

def src := (source E i).trans M.e
def dst : Q k q → X := Subtype.val ∘ M.e ∘ target E i

def conjugate := (M.e.symm.trans (J.blockChange E i)).trans M.e

lemma marked (x : ↥(E.block i)) (h : x.val ∈ T.low ∪ T.high ∪ E.exterior) :
    M.conjugate J x = x := by
  change M.e (J.blockChange E i (M.e.symm x)) = _
  rw [J.fixes E i J.marks _ (M.preserves x h),M.e.apply_symm_apply]

def corrected := Correction.extend E i (M.conjugate J) (M.marked J)

lemma on_block (x : ↥(E.block i)) :
    (M.corrected J).map x.val = (M.conjugate J x).val := by
  change (if h : x.val ∈ E.block i then (M.conjugate J ⟨x.val,h⟩).val else x.val) = _
  rw [dite_eq_left x.property]

lemma applied (x : Q q k) :
    (M.corrected J).map (M.src x).val = M.dst (J.lift x) := by
  rw [M.on_block]
  change (M.e (J.blockChange E i (M.e.symm (M.e (source E i x))))).val = _
  rw [M.e.symm_apply_apply,J.action]
  rfl

lemma fixed (z : Rim k q) (t : I) :
    (M.corrected J).map =ᶠ[𝓝 (T.cyl (E.band i (z,1),t))] id := by
  let a := bandPoint E i ((z,1),t)
  have v : ∀ᶠ y in 𝓝 a, J.blockChange E i y = y := by
    filter_upwards [(continuous_subtype_val.tendsto a).eventually (fixed_near_outer E i J z t)]
      with y hy
    change (if h : y.val ∈ E.block i then (J.blockChange E i ⟨y.val,h⟩).val else y.val) = y.val at hy
    rw [dite_eq_left y.property] at hy
    exact Subtype.ext hy
  have w : M.e.symm a = a := M.e.symm_apply_eq.mpr (M.outer z t).symm
  have u : ∀ᶠ y in 𝓝 a, (M.corrected J).map y.val = y.val := by
    filter_upwards [(M.e.symm.continuous.tendsto a).eventually
      (show ∀ᶠ y in 𝓝 (M.e.symm a), J.blockChange E i y = y by rw [w]; exact v)] with y hy
    rw [M.on_block]
    change (M.e (J.blockChange E i (M.e.symm y))).val = _
    rw [hy,M.e.apply_symm_apply]
  rw [nhds_subtype_eq_comap] at u
  obtain ⟨O,o,sub⟩ := Filter.mem_comap.mp u
  change (M.corrected J).map =ᶠ[𝓝 a.val] id
  filter_upwards [o] with y hy
  by_cases b : y ∈ E.block i
  · exact sub (a := ⟨y,b⟩) hy
  exact (M.corrected J).fixed _ b

end Reband

def InSource (M : Reband E i) {Y : Type} [TopologicalSpace Y] (P : Plots Y) (f : Y → X) (y : Y) : Prop :=
  ∃ b : Y → Q q k, f =ᶠ[𝓝 y] Subtype.val ∘ M.src ∘ b ∧
    matchesAt P (roundedPlots q k) b y

variable {E i} (F : Original.Forward C E i) (D : Coordinates C) (B : Upper C i D.radius)

/-- Change the reverse collar coordinates to the standard shell coordinates.
No comparison to the old smooth structure is required on this side. -/
structure Incoming (M : Reband E i) (D : Coordinates C)
    (B : Upper C i D.radius) where
  H : Correction E i
  side : FixedSide E i H
  tip : ∀ p : Rim q k × angle D.radius,
    H.map (RimPlane.raw (RadialTurn.pieces C) B D.small p) =
      (M.src (point p.1 (Vertex.tip D.depth p.2))).val
  disk : ∀ z, z ∉ range (D.bridge B) → InSource E i M (handlePlots q k) H.whole z
  retained : ∀ x : ↥T.keptSet, x.val ∈ interior (E.footprint i) → x.val ∉ range (T.foot i) →
    ∀ t, (C.H.keep x,t) ∉ range (B.leftMap D.small) →
      InSource E i M T.cylPlots (H.map ∘ T.cyl) (x.val,unitInterval.symm t)
  seam : ∀ (z : Rim k q) (t : I), D.radius ≤ 1 - t.val →
    InSource E i M (stripPlots q k D.radius)
      ((H.map ∘ (RadialTurn.pieces C).cyl) ∘ stripMap D B) (centerPoint D z t)

/-- Fit the old rounded block to the shell, prescribing the given collar at
the base. This side is independent of the upper collar. -/
structure Outgoing (M : Reband E i) (b : 4*D.radius ≤ 1/2) where
  H : Correction E i
  side : FixedSide E i H
  base : ∀ p : Rim q k × domain D.radius,
    H.map (M.dst (point p.1.swap (Vertex.base b p.2))) = D.frame.patchMap i p
  smooth : ∀ p, matchesAt (roundedPlots k q) (tests A)
    (F.correction.map ∘ H.map ∘ M.dst) p

variable {F D B} {b : 4*D.radius ≤ 1/2}
variable {M : Reband E i} (L : Incoming M D B) (R : Outgoing F D M b)

def combine := R.H.compose ((M.corrected J).compose L.H)

lemma factored {Y : Type} [TopologicalSpace Y] {P : Plots Y} {g : Y → X} {y : Y}
    (h : InSource E i M P (L.H.map ∘ g) y) :
    F.Factors P ((combine J L R).map ∘ g) y := by
  obtain ⟨a,eq,test⟩ := h
  refine ⟨_,roundedPlots q k,R.H.map ∘ M.dst ∘ J.lift,a,?_,test,?_⟩
  · filter_upwards [eq] with v hv
    change R.H.map ((M.corrected J).map ((L.H.map ∘ g) v)) = _
    rw [hv]
    exact congrArg R.H.map (M.applied J _)
  intro n s f x hx
  exact (J.plot _ n s f x hx).trans
    (R.smooth _ n s (J.lift ∘ f) x (congrArg J.lift hx))

omit [T2Space X] in
lemma fixed_side_comp {G H : Correction E i} (a : FixedSide E i G) (c : FixedSide E i H) :
    FixedSide E i (G.compose H) := by
  intro z t
  filter_upwards [a z t,c z t] with x hx hy
  change G.map (H.map x) = x
  rw [hy]
  exact hx

lemma outside (x : T.N.X) (h : x ∈ E.footprint i) (n : x ∉ interior (E.footprint i))
    (t : I) : F.Factors T.cylPlots ((combine J L R).map ∘ T.cyl) (x,t) := by
  have f : x ∈ frontier (E.footprint i) := ⟨subset_closure h,n⟩
  have v : x ∉ range (T.foot i) := fun m => n (Widen.foot_inside E i m)
  rw [Trace.Enlargement.footprint,E.frontier_eq] at f
  obtain ⟨z,rfl⟩ := f
  have a : FixedSide E i (combine J L R) :=
    fixed_side_comp R.side (fixed_side_comp (M.fixed J) L.side)
  refine F.via_cylinder (y := (E.band i (z,1),t)) id ?_ (fun _ _ _ _ _ => Iff.rfl) h ?_
  · exact (a z t).comp_tendsto (T.cylinder.continuous.tendsto _)
  intro w e
  exact v ⟨rim w,(congrArg Prod.fst e).symm⟩

lemma strip_cont (n : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean n))
    (g : s → PolarStrip q k r × I) (x : s) (h : stripPlots q k r s g x) : ContinuousAt g x := by
  let v : PolarStrip q k r → V q × V k × ℝ := fun p => (p.1.val,p.2.1.val,p.2.2.val)
  have a : IsEmbedding v := IsEmbedding.subtypeVal.prodMap
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  refine Filter.Tendsto.prodMk_nhds (mx := Prod.fst ∘ g) (my := Prod.snd ∘ g) (a.continuousAt_iff.mpr ?_)
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr (CollarComparison.scalar_cont h.2))
  obtain ⟨U,o,m,g,d,e⟩ := h.1
  exact (continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
    continuous_subtype_val.continuousAt)

set_option maxHeartbeats 800000 in
lemma fit_tip (fit : Vertex.Fits J D.radius) : D.Extends B (combine J L R) := by
    rintro ⟨_,p,rfl⟩
    rw [D.localChange_apply]
    change R.H.map ((M.corrected J).map
      (L.H.map (RimPlane.raw (RadialTurn.pieces C) B D.small p))) = _
    rw [L.tip]
    rw [M.applied,fit.lift b]
    exact R.base (p.1,change D.radius p.2)
set_option maxHeartbeats 800000 in
def extension (fit : Vertex.Fits J D.radius) : F.Extension D B where
  H := combine J L R
  ext := fit_tip J L R fit
  disk z h := factored J L R (g := RadialTurn.block T i) (L.disk z h)
  retained x h n t a := by
    by_cases u : x.val ∈ interior (E.footprint i)
    · exact factored J L R (L.retained x u n t a)
    exact outside J L R _ h u _
  seam z t h := by
    have g := factored J L R (g := (RadialTurn.pieces C).cyl ∘ stripMap D B) (L.seam z t h)
    exact g.matches strip_cont ((F.correction.compose (combine J L R)).reverse_embedding C |>.comp
      (B.product.1.isEmbedding.prodMap IsEmbedding.id))


/-- Assemble the independent collar changes with a single rounded
exchange. It suffices to fit both changes after arbitrary shrinking. -/
theorem block_extension
    (collars : ∀ (i : Fin m) (F : Original.Forward C E i) (D : Coordinates C)
      (B : Upper C i D.radius), D.Aligned B →
      (∀ p, (D.incoming i).map p ∈ interior (E.footprint i)) →
      (∀ p, D.frame.patchMap i p ∈ E.block i ∧
        D.frame.patchMap i p ∉ Correction.rest E i ∪ F.patch.zone) →
      ∃ M : Reband E i, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hr : 0 < r) (h : r ≤ D.radius) (b : 4*r ≤ 1/2),
        Nonempty (Incoming M (D.restrict hr h) (B.restrict h)) ∧
        Nonempty (Outgoing F (D.restrict hr h) M b)) : BlockExtension C E := by
  obtain ⟨J⟩ := Vertex.rounded_exists
  intro i F D B al sub patch
  obtain ⟨M,c⟩ := collars i F D B al sub patch
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/8 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [c,J.fits,small] with r l fit s
  intro hr h
  obtain ⟨⟨L⟩,⟨R⟩⟩ := l hr h (by linarith)
  exact ⟨extension J L R fit⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData SurgeryData Set Topology Filter Surgery.TraceCharts Block
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] {d m k q : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable (E : T.Enlargement) (i : Fin m)
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

omit [T2Space X] in
lemma band_kept (p : Rim k q × I) : E.band i p ∈ T.keptSet := by
  intro h
  obtain ⟨j,w,l,e⟩ := mem_iUnion.mp h
  by_cases a : i = j
  · subst j
    have z := (E.meet i p).mp ⟨w,e⟩
    obtain ⟨x,t⟩ := p
    change t = 0 at z
    subst t
    rw [E.start] at e
    have u := (T.framed i).1.injective e
    subst w
    exact (show ‖x.2.val‖ < 1 from l).ne x.2.property
  exact disjoint_left.mp (E.apart a) (.inr (mem_range_self p)) (.inl ⟨w,e⟩)

namespace Reband

abbrev Annulus (k q : ℕ) := Rim k q × I

def HoldsRim (d : Handle q k ≃ₜ Handle q k) :=
  ∀ z : Rim q k, ∀ t : I, d (outerDisk (rim z,t)) = outerDisk (rim z,t)

lemma glue (dsk : Handle q k ≃ₜ Handle q k) (h : HoldsRim dsk)
    (a : Annulus k q ≃ₜ Annulus k q) (z : ∀ x, a (x,0) = (x,0)) :
    ∃ f : ↥(E.block i) → ↥(E.block i), Continuous f ∧
      (∀ p, f (corePoint E i p) = corePoint E i (dsk p)) ∧
      ∀ p t, f (bandPoint E i (p,t)) = bandPoint E i (a p,t) := by
  have c : Continuous (corePoint E i) := (RadialTurn.block_emb T i).continuous.subtype_mk _
  have d : Continuous (bandPoint E i) :=
    (T.cylinder.continuous.comp (((E.emb i).continuous.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  obtain ⟨f,cf,l,r⟩ := glue_maps E i (corePoint E i ∘ dsk) (bandPoint E i ∘ Prod.map a id)
    (c.comp dsk.continuous) (d.comp (a.continuous.prodMap continuous_id)) (by
      intro x t
      simp only [Function.comp_apply,Prod.map_apply,z,h _ _,id_eq]
      exact (core_band E i _ _ _ _).mpr ⟨rfl,rfl⟩)
  exact ⟨f,cf,l,fun p t => r (p,t)⟩

set_option maxHeartbeats 500000 in
lemma from_pieces (dsk : Handle q k ≃ₜ Handle q k) (h : HoldsRim dsk)
    (bot : ∀ w, dsk (innerDisk (SurgeryData.free w)) = innerDisk (SurgeryData.free w))
    (top : ∀ w, ∃ u, dsk (outerDisk (u,0)) = outerDisk (w,0))
    (a : Annulus k q ≃ₜ Annulus k q)
    (z : ∀ x, a (x,0) = (x,0)) (o : ∀ x, a (x,1) = (x,1)) :
    ∃ M : Reband E i, (∀ p, M.e (corePoint E i p) = corePoint E i (dsk p)) ∧
      ∀ p t, M.e (bandPoint E i (p,t)) = bandPoint E i (a p,t) := by
  obtain ⟨f,cf,l,r⟩ := glue E i dsk h a z
  obtain ⟨g,cg,u,v⟩ := glue E i dsk.symm
    (fun x t => dsk.symm_apply_eq.mpr (h x t).symm) a.symm (fun x => a.symm_apply_eq.mpr (z x).symm)
  have gf : Function.LeftInverse g f := by
    intro y
    obtain ⟨p|⟨p,t⟩,h⟩ := point_surjective E i y
    · rw [← h,Sum.elim_inl,l,u,dsk.symm_apply_apply]
    rw [← h,Sum.elim_inr,r,v,a.symm_apply_apply]
  have fg : Function.RightInverse g f := by
    intro y
    obtain ⟨p|⟨p,t⟩,h⟩ := point_surjective E i y
    · rw [← h,Sum.elim_inl,u,l,dsk.apply_symm_apply]
    rw [← h,Sum.elim_inr,v,r,a.apply_symm_apply]
  let e : ↥(E.block i) ≃ₜ ↥(E.block i) := ⟨⟨f,g,gf,fg⟩,cf,cg⟩
  have outer (x : Rim k q) (t : I) : f (bandPoint E i ((x,1),t)) = bandPoint E i ((x,1),t) := by
    rw [r,o]
  refine ⟨⟨e,?_,outer⟩,l,r⟩
  intro y hy
  let P := fun x : ↥(E.block i) => x.val ∈ T.low ∪ T.high ∪ E.exterior
  suffices P y → P (g y) from this hy
  refine on_marks E i (fun x => P x → P (g x)) ?_ ?_ ?_ y hy
  · intro w
    rw [u,dsk.symm_apply_eq.mpr (bot w).symm]; exact id
  · intro w _
    obtain ⟨a,ha⟩ := top w
    rw [u,dsk.symm_apply_eq.mpr ha.symm]
    change RadialTurn.block T i (outerDisk (a,0)) ∈ _
    rw [RadialTurn.block_wall]
    exact .inl (.inr (.inr (mem_iUnion.mpr ⟨i,SurgeryData.free a,a.1.property,rfl⟩)))
  intro x s t h m
  rcases h with rfl|rfl|rfl
  · rwa [show g (bandPoint E i ((x,1),t)) = _ from
      (congrArg g (outer x t).symm).trans (gf _)]
  · rw [v]
    exact .inl (.inl ⟨_,rfl⟩)
  rw [v]
  exact .inl (.inr (.inl ⟨(_,1),⟨rfl,band_kept E i _⟩,rfl⟩))

end Reband
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell
open JointTopology HandleData SurgeryData Set Topology Filter Surgery.TraceCharts
open Block RimPlane Original.Forward
open scoped unitInterval
open Classical
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {i : Fin m}
variable {D : Coordinates C} {B : Upper C i D.radius}
variable {P : ReverseProfiles.Parameters C E i D B} {M : Reband E i}
variable {r : ℝ}

/-- The two profile changes induce one map of the block. -/
structure UsesProfiles (M : Reband E i) (P : ReverseProfiles.Parameters C E i D B) : Prop where
  core : ∀ p, M.e (corePoint E i p) = corePoint E i (P.dsk p)
  band : ∀ z t, M.e (bandPoint E i (z,t)) = bandPoint E i (P.a z,t)

omit [T2Space X] in
lemma dsk_at_wall (P : ReverseProfiles.Parameters C E i D B) (w : Wall q k) :
    P.dsk (outerDisk (w,0)) = outerDisk (P.w w,0) := by
  have a (v : Wall q k) : outerDisk (v,0) = ReverseProfiles.expand 1 v := by
    exact Prod.ext (Subtype.ext (by simp [outerDisk,ReverseProfiles.expand,ReverseProfiles.scale])) rfl
  rw [a,a,P.dsk_wall _ (by norm_num)]

lemma use_profiles (P : ReverseProfiles.Parameters C E i D B) :
    ∃ M : Reband E i, UsesProfiles M P := by
  have rim_fixed : Reband.HoldsRim P.dsk := fun z t => P.dsk_fixed _ z.2.property
  have low : ∀ w, P.dsk (innerDisk (SurgeryData.free w)) = innerDisk (SurgeryData.free w) :=
    fun w => P.dsk_fixed _ w.1.property
  have high : ∀ w, ∃ v, P.dsk (outerDisk (v,0)) = outerDisk (w,0) := by
    intro w
    obtain ⟨v,rfl⟩ := P.w.surjective w
    exact ⟨v,dsk_at_wall P v⟩
  obtain ⟨M,a,b⟩ := Reband.from_pieces E i P.dsk rim_fixed low high P.a P.a_zero
    (fun z => P.a_far _ (by norm_num))
  exact ⟨M,a,b⟩

namespace UsesProfiles
variable (u : UsesProfiles M P)
include u

lemma central_eq (v : Handle q k) :
    (M.src (central v)).val = RadialTurn.block T i (P.dsk v) := by
  change (M.e (source E i (central v))).val = _
  rw [source_central,u.core]
  rfl

lemma ring_eq (p : Ring k q) :
    (M.src (ringPoint (opposite p))).val = T.cyl (E.band i (P.a p.1),p.2) := by
  change (M.e (source E i (ringPoint (opposite p)))).val = _
  rw [source_ring,opposite_opposite,u.band]
  rfl

lemma dst_ring (p : Ring k q) :
    M.dst (ringPoint p) = T.cyl (E.band i (P.a p.1),p.2) := by
  change (M.e (target E i (ringPoint p))).val = _
  rw [target_ring,u.band]
  rfl

set_option maxHeartbeats 550000 in
/-- Markings are evaluated before reparametrizing the blocks. The same
profiles appear in the forward chart and in the common change of coordinates. -/
lemma chart_marks (Y : ReverseProfiles.ForwardChart C E i D B P) :
    ∀ x : ↥(E.block i), x.val ∈ T.low ∪ T.high ∪ E.exterior →
      Y.Y ((target E i).symm x) = M.e x := by
  apply on_marks E i (fun x => Y.Y ((target E i).symm x) = M.e x)
  · intro w
    have e : target E i (central (outerDisk (w,0))) =
        corePoint E i (innerDisk (SurgeryData.free w)) :=
      Subtype.ext ((target_central E i _).trans
        ((RadialTurn.outer T i w 0).trans (RadialTurn.block_free T i w).symm))
    rw [u.core,P.dsk_fixed (innerDisk (SurgeryData.free w)) w.1.property,(target E i).symm_apply_eq.mpr e.symm]
    refine Subtype.ext ((Y.foot w.1 w.2 (central (outerDisk (w,0))) ?_).trans (RadialTurn.block_free T i w).symm)
    exact Prod.ext (by simp [central,outerDisk]) rfl
  · intro w
    have e : target E i (central (innerDisk (SurgeryData.free w))) =
        corePoint E i (outerDisk (w,0)) :=
      Subtype.ext ((target_central E i _).trans
        ((RadialTurn.inner T i _).trans (RadialTurn.block_wall T i w).symm))
    rw [u.core,dsk_at_wall,(target E i).symm_apply_eq.mpr e.symm]
    exact Subtype.ext ((Y.free w.1 w.2 (central (innerDisk (SurgeryData.free w))) rfl).trans (RadialTurn.block_wall T i (P.w w)).symm)
  intro z s t h
  rw [u.band,(target E i).symm_apply_eq.mpr (target_ring E i ((z,s),t)).symm]
  refine Subtype.ext (Y.band z s t (ringPoint ((z,s),t)) rfl ?_)
  rcases h with rfl|h
  · exact Or.inr (Or.inr (by simpa using Y.pos))
  exact h.imp_right Or.inl

end UsesProfiles

/-- Identify the two descriptions of the plots, including the flattened radius at the tip. -/
lemma shell_plots_eq : @roundedPlots k q = @ReverseProfiles.shellPlots k q := by
  funext n s f x
  unfold roundedPlots ReverseProfiles.shellPlots
  have eq : lengths (f x) = Vertex.P ↔
      (‖(f x).val.1‖,‖(f x).val.2‖) = ((1:ℝ)/2,1) := Subtype.ext_iff
  by_cases h : lengths (f x) = Vertex.P
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt eq.mpr h)]
  rfl

/-- On its own block the forward correction is a homeomorphism. -/
lemma forward_restriction (F : Original.Forward C E i) :
    ∃ e : ↥(E.block i) ≃ₜ ↥(E.block i), ∀ x, (e x).val = F.correction.map x.val := by
  have ran : range (F.correction.map ∘ chart E i) = E.block i := by
    rw [range_comp, chart_range, F.correction.onto]
  let g := (corrected_embedding F).toHomeomorph.trans (Homeomorph.setCongr ran)
  refine ⟨(target E i).symm.trans g,?_⟩
  intro x
  change F.correction.map (target E i ((target E i).symm x)).val = _
  rw [Homeomorph.apply_symm_apply]

namespace UsesProfiles
variable (u : UsesProfiles M P) (Y : ReverseProfiles.ForwardChart C E i D B P)
variable (F : Original.Forward C E i)

include u in
lemma outgoing_change :
    ∃ H : Correction E i, ∀ p, F.correction.map (H.map (M.dst p)) = (Y.Y p).val := by
  obtain ⟨g,hg⟩ := forward_restriction F
  let e := (target E i).trans M.e
  let a := (e.symm.trans Y.Y).trans g.symm
  have mark : ∀ x : ↥(E.block i), x.val ∈ T.low ∪ T.high ∪ E.exterior → a x = x := by
    intro x hx
    apply g.injective
    change g (g.symm (Y.Y ((target E i).symm (M.e.symm x)))) = g x
    rw [g.apply_symm_apply, u.chart_marks Y _ (M.preserves x hx), M.e.apply_symm_apply]
    exact Subtype.ext ((hg x).trans (F.correction.ends x.val hx)).symm
  let H := Correction.extend E i a mark
  have act (x : ↥(E.block i)) : H.map x.val = (a x).val := by
    change (if h : x.val ∈ E.block i then (a ⟨x.val,h⟩).val else x.val) = _
    rw [dite_eq_left x.property]
  refine ⟨H,?_⟩
  intro p
  change F.correction.map (H.map (e p).val) = _
  rw [act, ← hg]
  change (g (g.symm (Y.Y (e.symm (e p))))).val = _
  rw [e.symm_apply_apply,g.apply_symm_apply]

include u in
/-- The corrected coordinates agree on an entire germ along the outside
of the added annulus. -/
lemma chart_germ (z : Rim k q) (t : I) :
    ∀ᶠ y in 𝓝 (ringPoint ((z,(1:I)),t)), (Y.Y y).val = M.dst y := by
  let p := ringPoint ((z,(1:I)),t)
  have h : ‖p.val.2‖ = 2 := (second_norm _).trans (by norm_num)
  have c : Continuous (fun y : Q k q => ‖y.val.2‖) := by fun_prop
  filter_upwards [(c.tendsto p).eventually (lt_mem_nhds
      (show 1 < ‖p.val.2‖ by rw [h]; norm_num)),
    (c.tendsto p).eventually (lt_mem_nhds
      (show 2 - Y.width < ‖p.val.2‖ by rw [h]; linarith [Y.pos]))] with y hy hw
  obtain ⟨v|⟨⟨w,s⟩,l⟩,e⟩ := coord_sur y
  · rw [← e] at hy
    exact (hy.not_ge v.2.property).elim
  change ringPoint ((w,s),l) = y at e
  subst y
  rw [u.dst_ring]
  apply Y.band w s l _ rfl
  right
  right
  change 2 - Y.width < ‖(ringPoint ((w,s),l)).val.2‖ at hw
  rw [second_norm] at hw
  linarith

include u in
lemma outgoing_fixed (H : Correction E i)
    (act : ∀ p, F.correction.map (H.map (M.dst p)) = (Y.Y p).val) :
    FixedSide E i H := by
  intro z t
  let p := ringPoint ((z,(1:I)),t)
  let e := (target E i).trans M.e
  have ep : (e p).val = T.cyl (E.band i (z,1),t) := by
    change (M.e (target E i p)).val = _
    unfold p
    rw [target_ring,M.outer]
    rfl
  have out : (e p).val ∈ Correction.rest E i := by
    rw [ep]
    left
    refine ⟨(E.band i (z,1),t),?_,rfl⟩
    have fr : E.band i (z,1) ∈ frontier (E.footprint i) := by
      rw [Trace.Enlargement.footprint,E.frontier_eq]
      exact ⟨z,rfl⟩
    exact fr.2
  have away : (e p).val ∉ F.patch.zone := fun h => disjoint_left.mp F.patch.away_rest h out
  have eq : ∀ᶠ x in 𝓝 (e p), F.correction.map (H.map x.val) = x.val := by
    rw [← e.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [u.chart_germ Y z t] with y hy
    exact (act y).trans hy
  rw [nhds_subtype_eq_comap] at eq
  obtain ⟨O,o,sub⟩ := Filter.mem_comap.mp eq
  rw [← ep]
  filter_upwards [o,F.patch.closed.isOpen_compl.mem_nhds away] with x hx ha
  by_cases b : x ∈ E.block i
  · exact F.correction.inj ((sub (a := ⟨x,b⟩) hx).trans (F.off x ha).symm)
  exact H.fixed _ b

end UsesProfiles

omit [T2Space X] in
lemma forward_base (Y : ReverseProfiles.ForwardChart C E i D B P)
    (hr : 0 < r) (h : r ≤ D.radius) (b : 4*r ≤ 1/2) (small : 4*r < Y.width)
    (p : Rim q k × domain r) :
    (Y.Y (point p.1.swap (Vertex.base b p.2))).val =
      (D.restrict hr h).frame.patchMap i p := by
  have hs : |p.2.val.1| < Y.width := by linarith [(bounds p.2).1]
  have hs' : |p.2.val.1| < 2*D.radius := by linarith [(bounds p.2).1]
  let s : Both (2*D.radius) := ⟨-p.2.val.1,abs_lt.mp (by rwa [abs_neg])⟩
  let t : I := ⟨p.2.val.2,p.2.property.2,by linarith [(bounds p.2).2]⟩
  refine Y.base p.1.swap s t _ (by simpa [s] using hs) ((bounds p.2).2.trans small) ?_
  apply Prod.ext
  · rfl
  change (p.2.val.1+1) • p.1.1.val = (1 - -p.2.val.1) • p.1.1.val
  rw [sub_neg_eq_add,add_comm]

lemma UsesProfiles.outgoing (u : UsesProfiles M P)
    (Y : ReverseProfiles.ForwardChart C E i D B P) (F : Original.Forward C E i)
    (avoid : ∀ p, D.frame.patchMap i p ∉ F.patch.zone)
    (hr : 0 < r) (h : r ≤ D.radius) (b : 4*r ≤ 1/2) (small : 4*r < Y.width) :
    Nonempty (Outgoing F (D.restrict hr h) M b) := by
  obtain ⟨H,act⟩ := u.outgoing_change Y F
  refine ⟨⟨H,u.outgoing_fixed Y F H act,?_,?_⟩⟩
  · intro p
    let v : domain D.radius :=
      ⟨p.2.val,⟨p.2.property.1.1.trans_le h,p.2.property.1.2.trans_le h⟩,p.2.property.2⟩
    have off : (D.restrict hr h).frame.patchMap i p ∉ F.patch.zone := avoid (p.1,v)
    apply F.correction.inj
    rw [act,F.off _ off]
    exact forward_base Y hr h b small p
  intro p
  have eq : F.correction.map ∘ H.map ∘ M.dst = Subtype.val ∘ Y.Y := funext act
  rw [eq,shell_plots_eq]
  exact Y.smooth p

omit [T2Space X] in
/-- The reentrant edge of the model is contained in the full wall strip,
even when the coordinates on the inserted face are nonlinear. -/
lemma center_in_bridge (D : Coordinates C) (B : Upper C i D.radius)
    (v : Handle q k) (h : lengths (central v) = Vertex.P) : v ∈ range (D.bridge B) := by
  have a : ‖v.1.val‖ = 1/2 := congrArg (fun p : region => p.val.1) h
  have b : ‖v.2.val‖ = 1 := congrArg (fun p : region => p.val.2) h
  let z : Rim q k :=
    (⟨(2:ℝ) • v.1.val,by rw [norm_smul,a]; norm_num⟩,⟨v.2.val,b⟩)
  let s : Upper.Side q k D.radius := (z.1,z.2,⟨0,le_rfl,D.pos⟩)
  have hs : rim z ∈ range B.face := ⟨s,B.face_zero s rfl⟩
  let t : Both D.radius := ⟨0,neg_lt_zero.mpr D.pos,D.pos⟩
  refine ⟨(⟨rim z,hs⟩,t),Prod.ext (Subtype.ext ?_) rfl⟩
  change (1-(1-(0:ℝ))/2) • (2:ℝ) • v.1.val = v.1.val
  rw [smul_smul]
  norm_num

lemma UsesProfiles.in_disk (u : UsesProfiles M P) (D' : Coordinates C) (B' : Upper C i D'.radius)
    (z : Handle q k) (hz : z ∉ range (D'.bridge B')) :
    InSource E i M (handlePlots q k) (RadialTurn.block T i) z := by
  have ne : lengths (central (P.dsk.symm z)) ≠ Vertex.P := by
    intro eq
    have b : ‖(P.dsk.symm z).2.val‖ = 1 :=
      congrArg (fun p : region => p.val.2) eq
    have e := P.dsk_fixed (P.dsk.symm z) b
    rw [P.dsk.apply_symm_apply] at e
    exact hz (e.symm ▸ center_in_bridge D' B' (P.dsk.symm z) eq)
  refine ⟨central ∘ P.dsk.symm,?_,?_⟩
  · filter_upwards with v
    exact (show (M.src (central (P.dsk.symm v))).val = RadialTurn.block T i v by
      rw [u.central_eq,P.dsk.apply_symm_apply]).symm
  intro n s f x hx
  have tst := P.dsk_smooth _ n s (P.dsk.symm ∘ f) x rfl
  rw [show P.dsk ∘ (P.dsk.symm ∘ f) = f from funext fun _ => P.dsk.apply_symm_apply _] at tst
  refine Iff.trans tst.symm (ordinary (f := (central ∘ P.dsk.symm) ∘ f) (x := x) ?_).symm
  simpa only [Function.comp_apply,hx] using ne

abbrev annPlots (k q : ℕ) : Plots (ReverseProfiles.Ann k q) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

omit [T2Space X] in
lemma band_test (P : ReverseProfiles.Parameters C E i D B)
    (p : ReverseProfiles.Ann k q) :
    matchesAt (annPlots k q) (charts T.N.smooth) (E.band i ∘ P.a) p := by
  intro n s f x hx
  refine Iff.trans ?_ (E.smooth i _ n s (P.a ∘ f) x rfl)
  have test := P.a_smooth p n s f x hx
  change Good x (fun y => (((f y).1.1.val,(f y).1.2.val),(f y).2.val)) ↔
    Good x (fun y => (((P.a (f y)).1.1.val,(P.a (f y)).1.2.val),(P.a (f y)).2.val)) at test
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
    Good x (fun y => ((P.a (f y)).1.1.val,(P.a (f y)).1.2.val,(P.a (f y)).2.val))
  simp only [goodPair] at test ⊢
  tauto

omit [T2Space X] in
/-- Extend inverse annulus coordinates by a point on the inner edge. A
plot with smooth inverse coordinates and positive radial parameter then
lies locally in the image, with no prior continuity hypothesis on the plot. -/
lemma inverse_band (P : ReverseProfiles.Parameters C E i D B) (x : T.N.X)
    (hx : x ∈ interior (E.footprint i)) (off : x ∉ range (T.foot i)) :
    ∃ b : T.N.X → ReverseProfiles.Ann k q,
      0 < (b x).2.val ∧ (∀ᶠ y in 𝓝 x, E.band i (P.a (b y)) = y) ∧
      matchesAt (charts T.N.smooth) (annPlots k q) b x := by
  let := T.N.smooth.topologicalManifold.hausdorff
  let g := E.band i ∘ P.a
  have near : ∀ᶠ y in 𝓝 x, y ∈ range g := by
    filter_upwards [isOpen_interior.mem_nhds hx,
      (isCompact_range (T.framed i).1.continuous).isClosed.isOpen_compl.mem_nhds off] with y hy ny
    obtain ⟨a,ha⟩ := (show y ∈ E.footprint i from interior_subset hy).resolve_left ny
    exact ⟨P.a.symm a, (congrArg (E.band i) (P.a.apply_symm_apply a)).trans ha⟩
  obtain ⟨w,_⟩ := near.self_of_nhds
  let b : T.N.X → ReverseProfiles.Ann k q :=
    fun y => if h : y ∈ range g then h.choose else (w.1,0)
  have eq (y : T.N.X) (hy : y ∈ range g) : g (b y) = y := by
    rw [show b y = hy.choose from dite_eq_left hy]
    exact hy.choose_spec
  have pos : 0 < (b x).2.val := by
    by_contra! h
    have hz : (b x).2 = 0 := Subtype.ext (le_antisymm h (b x).2.property.1)
    have he : E.band i (P.a ((b x).1,(b x).2)) = x := eq x near.self_of_nhds
    rw [hz,P.a_zero,E.start] at he
    exact off ⟨_,he⟩
  refine ⟨b,pos,near.mono eq,?_⟩
  intro n s f a ha
  have t := band_test P _ n s (b ∘ f) a rfl
  constructor
  · intro test
    apply t.mpr
    refine CollarComparison.charts_congr test ?_
    have tend : Tendsto f (𝓝 a) (𝓝 x) := ha ▸ test.1
    filter_upwards [tend.eventually near] with y hy using (eq _ hy).symm
  intro test
  refine CollarComparison.charts_congr (t.mp test) ?_
  change Good a (fun y => ((b (f y)).1.1.val,(b (f y)).1.2.val,(b (f y)).2.val)) at test
  have c : ContinuousAt (fun y => (b (f y)).2.val) a :=
    CollarComparison.scalar_cont (goodPair.mp (goodPair.mp test).2).2
  have l : 0 < (b (f a)).2.val := ha.symm ▸ pos
  filter_upwards [c.eventually (lt_mem_nhds l)] with y hy
  apply eq
  by_contra hn
  change 0 < (b (f y)).2.val at hy
  rw [show b (f y) = (w.1,0) from dite_eq_right hn] at hy
  exact lt_irrefl (0:ℝ) hy

lemma UsesProfiles.retained (u : UsesProfiles M P) (x : T.N.X)
    (hx : x ∈ interior (E.footprint i)) (off : x ∉ range (T.foot i)) (t : I) :
    InSource E i M T.cylPlots T.cyl (x,t) := by
  obtain ⟨a,pos,near,test⟩ := inverse_band P x hx off
  let b := Prod.map a (id : I → I)
  let c := ringPoint ∘ opposite ∘ b
  have ne : lengths (c (x,t)) ≠ Vertex.P := by
    intro h
    have hs : ‖(ringPoint (opposite (a x,t))).val.2‖ = 1 :=
      congrArg (fun p : region => p.val.2) h
    rw [second_norm] at hs
    change 1+(a x).2.val = 1 at hs
    linarith
  refine ⟨c,?_,?_⟩
  · filter_upwards [(continuous_fst.tendsto (x,t)).eventually near] with y hy
    change T.cyl y = (M.src (ringPoint (opposite (a y.1,y.2)))).val
    rw [u.ring_eq]
    exact congrArg T.cyl (Prod.ext hy.symm rfl)
  intro n s f v hv
  have mid : T.cylPlots s f v ↔ ringPlots k q s (b ∘ f) v :=
    and_congr (test n s (Prod.fst ∘ f) v (congrArg Prod.fst hv)) Iff.rfl
  refine mid.trans ((opposite_test _ n s (b ∘ f) v rfl).trans
    ((ring_test _ n s (opposite ∘ b ∘ f) v rfl).trans (ordinary (f := c ∘ f) (x := v) ?_).symm))
  rw [Function.comp_apply,hv]
  exact ne

open Surgery.Radial

def stripRadii (h : r < 1) (s : Both r) (t : I) : region :=
  ⟨(1-t.val/2,1-s.val),by
    have ht := t.property
    have hs := s.property
    refine ⟨⟨?_,?_⟩,?_,?_,Or.inr ?_⟩ <;> dsimp <;> linarith [ht.1,ht.2,hs.1,hs.2]⟩

/-- One formula on the entire signed upper strip, in reverse time. -/
def upperPoint (h : r < 1) (p : PolarStrip q k r × I) : Q q k :=
  point (p.1.1,p.1.2.1) (stripRadii h p.1.2.2 p.2)

lemma upperPoint_lengths (h : r < 1) (p : PolarStrip q k r × I) :
    lengths (upperPoint h p) = stripRadii h p.1.2.2 p.2 := point_lengths _ _

lemma upper_polar (h : r < 1) (p : PolarStrip q k r × I) :
    normalizeV (upperPoint h p).val.1 = p.1.1.val ∧
    normalizeV (upperPoint h p).val.2 = p.1.2.1.val ∧
    Vertex.B (lengths (upperPoint h p)) = (-p.1.2.2.val,p.2.val/2) := by
  refine ⟨Change.rescale_unit _ p.1.1.property (show 0 < 1-p.2.val/2 by linarith [p.2.property.2]),
    Change.rescale_unit _ p.1.2.1.property (sub_pos.mpr (p.1.2.2.property.2.trans h)),?_⟩
  rw [upperPoint_lengths]
  change ((1-p.1.2.2.val)-1,1-(1-p.2.val/2)) = _
  congr 1 <;> ring

lemma upper_test (h : r < 1) (p : PolarStrip q k r × I) (hp : p.2.val < 1) :
    matchesAt (stripPlots q k r) (roundedPlots q k) (upperPoint h) p := by
  intro n s f x hx
  have ne : lengths ((upperPoint h ∘ f) x) ≠ Vertex.P := by
    rw [Function.comp_apply,hx,upperPoint_lengths]
    intro e
    have a : 1-p.2.val/2 = 1/2 := congrArg (fun u : region => u.val.1) e
    linarith
  have ax : lengths ((upperPoint h ∘ f) x) ∉ axes := by
    rw [Function.comp_apply,hx,upperPoint_lengths]
    change ¬ (1-p.2.val/2 = 0 ∨ 1-p.1.2.2.val = 0)
    rintro (e|e) <;> linarith [p.1.2.2.property.2]
  refine Iff.trans ?_ ((ordinary ne).trans (ordinary_polar ax)).symm
  have l := fun y => upper_polar h (f y)
  have a : (fun y => normalizeV ((upperPoint h ∘ f) y).val.1) =
      fun y => (f y).1.1.val := funext fun y => (l y).1
  have b : (fun y => normalizeV ((upperPoint h ∘ f) y).val.2) =
      fun y => (f y).1.2.1.val := funext fun y => (l y).2.1
  let g : Plane → Plane := fun p => (-p.1,p.2/2)
  let j : Plane → Plane := fun p => (-p.1,2*p.2)
  let v : s → Plane := fun y => ((f y).1.2.2.val,(f y).2.val)
  have c : Vertex.B ∘ lengths ∘ upperPoint h ∘ f = g ∘ v := funext fun y => (l y).2.2
  have e : Good x v ↔ Good x (g ∘ v) := Vertex.affine x v (g := g) (l := j)
    (by unfold g; fun_prop) (by unfold j; fun_prop)
    (by intro z; apply Prod.ext <;> simp only [j,g] <;> ring)
  unfold Shell.polar
  rw [a,b,c,← e]
  change (Good x (fun y => ((f y).1.1.val,(f y).1.2.1.val,(f y).1.2.2.val)) ∧
    Good x (fun y => (f y).2.val)) ↔ _
  unfold v
  simp only [goodPair]
  tauto

omit [T2Space X] in
lemma profile_insert (P : ReverseProfiles.Parameters C E i D B)
    (h : r ≤ D.radius) (small : r ≤ P.width) (z : Rim q k) (s : Both r)
    (a : I) (ha : s.val = a.val) :
    (B.restrict h).map (z.1,z.2,s) =
      C.H.insert i (P.w (ReverseProfiles.collar (z,a))) := by
  let s' : Both D.radius := Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h) s
  exact (P.upper z a (ha ▸ s.property.2.trans_le small) s' ha).symm

lemma UsesProfiles.core_near_wall (u : UsesProfiles M P) (z : Rim q k)
    (a t : I) (ht : 1/3 ≤ t.val) (p : Q q k)
    (e : p.val = (t.val • z.1.val,(1-a.val) • z.2.val)) :
    (M.src p).val =
      RadialTurn.block T i (ReverseProfiles.expand t (P.w (ReverseProfiles.collar (z,a)))) := by
  have ep : p = central (ReverseProfiles.expand t (ReverseProfiles.collar (z,a))) := Subtype.ext e
  rw [ep,u.central_eq,P.dsk_wall _ ht]

lemma UsesProfiles.upper_kept (u : UsesProfiles M P) (al : D.Aligned B)
    (hr : 0 < r) (h : r ≤ D.radius) (small : r ≤ P.width)
    (z : Rim q k) (s : Both r) (hs : s.val ≤ 0) (t : I) :
    RadialTurn.cyl C ((B.restrict h).map (z.1,z.2,s),t) =
      (M.src (upperPoint (D.restrict hr h).small ((z.1,z.2,s),t))).val := by
  let a : I := ⟨-s.val,neg_nonneg.mpr hs,by linarith [s.property.1,D.small]⟩
  let v : Both D.radius := Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h) s
  let w : Both (2*D.radius) := ⟨s.val,by constructor <;> linarith [s.property.1,s.property.2]⟩
  obtain ⟨x,hx,ex⟩ := al (z.1,z.2,v) hs w rfl
  have band : E.band i (P.a (z.swap,a)) = x.val :=
    (P.lower z.swap a (by change -s.val < _; linarith [s.property.1]) w
      (neg_neg _).symm).trans ex.symm
  have ep : upperPoint (D.restrict hr h).small ((z.1,z.2,s),t) =
      ringPoint (opposite ((z.swap,a),unitInterval.symm t)) := by
    change _ = ringPoint ((z, a), unitInterval.symm (unitInterval.symm t))
    rw [unitInterval.symm_symm]
    exact Subtype.ext (Prod.ext rfl (by
      change (1-s.val) • z.2.val = (1 + -s.val) • z.2.val
      rw [sub_eq_add_neg]))
  change RadialTurn.cyl C (B.map (z.1,z.2,v),t) = _
  rw [hx,RadialTurn.keep,ep,u.ring_eq]
  exact congrArg T.cyl (Prod.ext band.symm rfl)

/-- In the reparametrized block the retained and inserted formulas
agree on a single smooth chart through the seam. -/
lemma UsesProfiles.upper_eq (u : UsesProfiles M P) (al : D.Aligned B)
    (hr : 0 < r) (h : r ≤ D.radius) (small : r ≤ P.width) (p : PolarStrip q k r × I) :
    (RadialTurn.pieces C).cyl (stripMap (D.restrict hr h) (B.restrict h) p) =
      (M.src (upperPoint (D.restrict hr h).small p)).val := by
  obtain ⟨⟨y,x,s⟩,t⟩ := p
  change RadialTurn.cyl C ((B.restrict h).map (y,x,s),t) = _
  rcases le_total s.val 0 with hs|hs
  · exact u.upper_kept al hr h small (y,x) s hs t
  let a : I := ⟨s.val,hs,(s.property.2.trans_le h).le.trans D.small.le⟩
  let v : I := ⟨1-t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  rw [profile_insert P h small (y,x) s a rfl,RadialTurn.insert]
  exact (u.core_near_wall (y,x) a v (by change 1/3 ≤ 1-t.val/2; linarith [t.property.2])
    _ rfl).symm

lemma UsesProfiles.tip_left (u : UsesProfiles M P) (al : D.Aligned B)
    (hr : 0 < r) (h : r ≤ D.radius) (small : r ≤ P.width)
    (z : Rim q k) (p : leftHalf r) :
    RimPlane.raw (RadialTurn.pieces C) (B.restrict h) (D.restrict hr h).small (z,il p) =
      (M.src (point z (Vertex.tip (D.restrict hr h).depth (il p)))).val := by
  let v : PolarStrip q k r × I :=
    ((leftSplit (z,p)).1,height (D.restrict hr h).small (leftSplit (z,p)).2)
  have eq : upperPoint (D.restrict hr h).small v =
      point z (Vertex.tip (D.restrict hr h).depth (il p)) := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (1-(1-p.val.1)/2) • z.1.val = ((p.val.1+1)/2) • z.1.val
    congr 1
    ring
  rw [raw_left (RadialTurn.pieces C) (B.restrict h) (D.restrict hr h).small (z,p),← eq]
  exact u.upper_eq al hr h small v

lemma UsesProfiles.tip_right (u : UsesProfiles M P)
    (hr : 0 < r) (h : r ≤ D.radius) (small : r ≤ P.width)
    (z : Rim q k) (p : quadrant r) :
    RimPlane.raw (RadialTurn.pieces C) (B.restrict h) (D.restrict hr h).small (z,ir p) =
      (M.src (point z (Vertex.tip (D.restrict hr h).depth (ir p)))).val := by
  let v := (Upper.rearrange (z,p)).1
  let a : I := ⟨p.val.2,p.property.2.2,((abs_lt.mp p.property.1.2).2.trans_le h).le.trans D.small.le⟩
  have face : (B.restrict h).face v = P.w (ReverseProfiles.collar (z,a)) := by
    apply (C.H.inserted i).injective
    exact ((B.restrict h).face_eq v).trans
      (profile_insert P h small z (Upper.inc v).2.2 a rfl)
  have lo : 1/3 ≤ (p.val.1+1)/2 := by linarith [(abs_lt.mp p.property.1.1).1,D.depth]
  let t : I := ⟨(p.val.1+1)/2,by constructor <;> linarith [p.property.2.1]⟩
  have e : innerDisk ((B.restrict h).rightMap (D.restrict hr h).small (z,p)) =
      ReverseProfiles.expand t (P.w (ReverseProfiles.collar (z,a))) := by
    rw [← face]
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1/2:ℝ) • (1 - -p.val.1) • ((B.restrict h).face v).1.val =
      ((p.val.1+1)/2) • ((B.restrict h).face v).1.val
    rw [smul_smul]
    congr 1
    ring
  rw [raw_right (RadialTurn.pieces C) (B.restrict h) (D.restrict hr h).small (z,p)]
  change RadialTurn.block T i (innerDisk ((B.restrict h).rightMap
    (D.restrict hr h).small (z,p))) = _
  rw [e]
  exact (u.core_near_wall z a t lo (point z (Vertex.tip (D.restrict hr h).depth (ir p))) rfl).symm

lemma UsesProfiles.incoming (u : UsesProfiles M P) (al : D.Aligned B)
    (hr : 0 < r) (h : r ≤ D.radius) (small : r ≤ P.width) :
    Nonempty (Incoming M (D.restrict hr h) (B.restrict h)) := by
  let H : Correction E i := ⟨id,continuousOn_id,Function.injective_id,image_id _,fun _ _ => rfl,
    fun _ _ => rfl⟩
  refine ⟨⟨H,fun _ _ => .rfl,?_,?_,?_,?_⟩⟩
  · rintro ⟨z,p⟩
    by_cases l : 0 ≤ p.val.1
    · exact u.tip_left al hr h small z ⟨p.val,p.property.1,l⟩
    exact u.tip_right hr h small z
      ⟨p.val,p.property.1,(lt_of_not_ge l).le,p.property.2.resolve_left l⟩
  · exact u.in_disk (D.restrict hr h) (B.restrict h)
  · intro x hx off t _
    exact u.retained x.val hx off (unitInterval.symm t)
  intro z t ht
  refine ⟨upperPoint (D.restrict hr h).small,?_,upper_test _ _ ?_⟩
  · filter_upwards with p using u.upper_eq al hr h small p
  change t.val < 1
  change r ≤ 1-t.val at ht
  linarith

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Shell

namespace IndexGeometry.TOP08.HandleBlockGeometry
open Trace.Middle Set Topology Filter
open scoped unitInterval

/-- With the smooth forward charts, common boundary profiles give a single
change of coordinates in each block. Both collar equations persist on
every sufficiently small restriction, so the radii may be chosen together. -/
theorem Sided.reverse_sweep_of_normalized_conditional
    (forward : ReverseProfiles.forward_chartSpec) :
    Sided.reverse_sweep_of_normalizedSpec := by
  intro X _ _ d W L U S c p hp i hi hc hq C E sub norm
  let := W.hausdorff
  apply Sided.reverse_sweep_of_extension p hp i hi hq C E sub norm
  apply Shell.block_extension
  intro j F D B aligned inside avoid
  have inc : range (D.incoming j).map ⊆ interior (E.footprint j) := by
    rintro _ ⟨z,rfl⟩
    exact inside z
  obtain ⟨P⟩ := ReverseProfiles.parameters hi hq C E j D B aligned inc sub
  obtain ⟨Y⟩ := forward p hp i hi hc hq C E sub norm j D B aligned inc P
  obtain ⟨M,u⟩ := Shell.use_profiles P
  refine ⟨M,?_⟩
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), r < min P.width (Y.width/4) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min P.pos (by linarith [Y.pos])))
  filter_upwards [small] with r hr
  obtain ⟨a,b⟩ := lt_min_iff.mp hr
  intro pos h bound
  exact ⟨u.incoming aligned pos h a.le,
    u.outgoing Y F (fun p h => (avoid p).2 (Or.inr h)) pos h bound (by linarith)⟩

end IndexGeometry.TOP08.HandleBlockGeometry

theorem _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reverse_sweep_of_normalized» : _root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reverse_sweep_of_normalizedSpec» :=
  @_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Sided».«reverse_sweep_of_normalized_conditional» (@_root_.«IndexGeometry».«TOP08».«HandleBlockGeometry».«Trace».«Middle».«ReverseProfiles».«forward_chart»)
