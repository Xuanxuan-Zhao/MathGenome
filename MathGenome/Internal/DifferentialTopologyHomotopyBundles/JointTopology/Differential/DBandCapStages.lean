import Mathlib.Topology.Connected.TotallyDisconnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Connected.LocallyConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCapStages

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandCapCompare
noncomputable section
namespace JointTopology.Bands
namespace Stages
open SmoothManifolds hiding Sphere
open HandleData GlueData Cap ModelData Set Topology
universe u

abbrev Choice (C : Input.{u} 1) := {s : Set C.N.X // IsClopen s}
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)

def marked := L.space.j '' b.val
def selected : Set C.N.X := L.space.j ⁻¹' marked L b

lemma selected_eq : selected L b = b.val := preimage_image_eq _ L.space.right.injective
lemma selected_clopen : IsClopen (selected L b) := by rw [selected_eq]; exact b.property

/-- Keep all other caps in place and expose precisely the seams along which
the selected disks meet the old surface. -/
def retained : Set L.space.Y := range L.space.i ∪ L.space.j '' (selected L b)ᶜ

theorem retained_partition :
    IsClosed (retained L b) ∧ IsClosed (marked L b) ∧
    retained L b ∪ marked L b = univ ∧
    retained L b ∩ marked L b = L.space.i '' {x | ∃ y ∈ selected L b,
      L.space.i x = L.space.j y} := by
  have := L.space.hausdorff
  have := C.cm
  have := C.cn
  have eq : marked L b = L.space.j '' selected L b := by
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
      exact ⟨Or.inl (mem_range_self x),he.symm ▸ (show L.space.j y ∈ marked L b from hy)⟩


def diskInclusion : selected L b → L.space.Y := L.space.j ∘ Subtype.val

theorem disk_range : range (diskInclusion L b) = marked L b := by
  ext p
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,⟨y,h,rfl⟩⟩,rfl⟩

theorem retained_meet (y : selected L b) :
    diskInclusion L b y ∈ retained L b ↔ y.val ∈ range C.G.map := by
  constructor
  · rintro (⟨x,hx⟩|⟨z,hz,hzy⟩)
    · obtain ⟨u,_,hu⟩ := (L.space.meet x y.val).mp hx
      exact ⟨C.h u,hu⟩
    · exact (hz ((L.space.right.injective hzy).symm ▸ y.property)).elim
  · rintro ⟨z,hz⟩
    obtain ⟨_,g,_,_,hg⟩ := C.diffeo
    obtain ⟨u,hu⟩ := hg.surjective z
    exact Or.inl ⟨C.F.map u,(L.space.meet _ _).mpr
      ⟨u,rfl,(congrArg C.G.map hu).trans hz⟩⟩

theorem retained_quotient :
    IsQuotientMap (Sum.elim (Subtype.val : retained L b → L.space.Y)
      (diskInclusion L b)) := by
  have := L.space.hausdorff
  have := L.space.compact
  have := C.cn
  obtain ⟨h,_,hc,_⟩ := retained_partition L b
  have : CompactSpace (retained L b) := isCompact_iff_compactSpace.mp h.isCompact
  have : CompactSpace (selected L b) :=
    isCompact_iff_compactSpace.mp (selected_clopen L b).1.isCompact
  have co : Continuous (Sum.elim (Subtype.val : retained L b → L.space.Y)
      (diskInclusion L b)) :=
    continuous_subtype_val.sumElim (L.space.right.continuous.comp continuous_subtype_val)
  apply co.isClosedMap.isQuotientMap co
  intro p
  rw [← disk_range] at hc
  rcases hc.symm.subset (mem_univ p) with hp|⟨y,rfl⟩
  · exact ⟨Sum.inl ⟨p,hp⟩,rfl⟩
  · exact ⟨Sum.inr y,rfl⟩

end Stages
end JointTopology.Bands

namespace JointTopology.Bands
namespace Stages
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
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)

def oldInclusion : C.M.X → retained L b :=
  Set.codRestrict L.space.i _ (fun x => Or.inl (mem_range_self x))

def exposed : Set (retained L b) := Subtype.val ⁻¹' marked L b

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
  exact hy (show L.space.j y ∈ marked L b by rw [h]; exact hx)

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
    change L.space.i (C.F.map z) ∈ marked L b
    rw [eq]
    by_contra h
    exact hx ⟨_,h,eq.symm⟩

lemma interior_range :
    Subtype.val '' (exposed L b)ᶜ = (marked L b)ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    have h := (retained_partition L b).2.2.1.symm.subset (mem_univ y)
    exact ⟨⟨y,h.resolve_right hy⟩,hy,rfl⟩

theorem retained_smooth (hc : Full C) (empty : IsEmpty C.M.X → IsEmpty C.N.X) :
    ∃ S : Manifold 2 .halfSpace (retained L b), boundary S = exposed L b ∧
      (∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x) ∧
      IsSmoothEmbedding S L.smooth Subtype.val ∧
      IsSmoothEmbedding C.M.smooth S (oldInclusion L b) := by
  have ht : T2Space L.space.Y := L.space.hausdorff
  have hct : SecondCountableTopology L.space.Y := L.space.countable
  have htR : T2Space (retained L b) := inferInstance
  have hcR : SecondCountableTopology (retained L b) := inferInstance
  cases isEmpty_or_nonempty C.M.X with
  | inr h =>
    have he : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
    apply @cutAtlas (retained L b) _ C.M (resultBody L) Subtype.val (oldInclusion L b) htR hcR
      ‹Nonempty C.M.X› L.closed.2 IsEmbedding.subtypeVal he L.left (exposed L b) (nearOld L b)
      (nearOld_open L b) (exposed_subset L b) (nearOld_subset L b) (exposed_iff L b hc)
    change IsOpen (Subtype.val '' (exposed L b)ᶜ : Set L.space.Y)
    rw [interior_range]
    exact (retained_partition L b).2.1.isOpen_compl
  | inl h =>
    have := empty h
    have : IsEmpty L.space.Y := Function.Surjective.isEmpty L.space.quotient.surjective
    obtain ⟨S,_,bs,ps⟩ := assemble (inducedPlots (resultBody L) (Subtype.val : retained L b → _))
      (exposed L b) (A := (∅ : Set (HalfChart 1 (retained L b)))) (fun x => isEmptyElim x)
      (by simp) (by simp) (by simp)
    have m : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x := fun x => isEmptyElim x
    have i : ∀ x, matchesAt (charts C.M.smooth) (charts S) (oldInclusion L b) x := fun x => isEmptyElim x
    have he : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
    exact ⟨S,bs,m,embeddingOfMatches IsEmbedding.subtypeVal (smoothOfMatches continuous_subtype_val m) m,
      embeddingOfMatches he (smoothOfMatches he.continuous i) i⟩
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
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)

def bases : Set C.A.X := (C.G.map ∘ C.h) ⁻¹' selected L b

lemma bases_clopen : IsClopen (bases L b) :=
  (selected_clopen L b).preimage
    ((continuous_iff_continuousAt.mpr fun x => ((faceParam C.G).sm x).1).comp
      (diffeoOpen C.diffeo).continuous)

def cutLeft (x : bases L b) := oldInclusion L b (C.F.map x.val)
def cutRight (x : bases L b) : selected L b := ⟨C.G.map (C.h x.val),x.property⟩

lemma cutMeet (x : retained L b) (y : selected L b) :
    x.val = diskInclusion L b y ↔ ∃ z, cutLeft L b z = x ∧ cutRight L b z = y := by
  constructor
  · intro h
    have hx : x ∈ exposed L b := by
      change x.val ∈ marked L b
      rw [h]
      exact y.property
    obtain ⟨w,rfl⟩ := nearOld_subset L b (exposed_subset L b hx)
    obtain ⟨z,hz,hy⟩ := (L.space.meet w y.val).mp h
    have hb : C.G.map (C.h z) ∈ selected L b := hy.symm ▸ y.property
    exact ⟨⟨z,hb⟩,congrArg (oldInclusion L b) hz,Subtype.ext hy⟩
  · rintro ⟨z,rfl,rfl⟩
    exact (L.space.meet _ _).mpr ⟨z.val,rfl,rfl⟩

lemma cutLeft_range : range (cutLeft L b) = exposed L b := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change L.space.i (C.F.map z.val) ∈ marked L b
    rw [(L.space.meet _ _).mpr ⟨z.val,rfl,rfl⟩]
    exact z.property
  · intro hx
    obtain ⟨y,hy⟩ := (disk_range L b).symm.subset (show x.val ∈ marked L b from hx)
    obtain ⟨z,hz,_⟩ := (cutMeet L b x y).mp hy.symm
    exact ⟨z,hz⟩

lemma cutRight_range (hc : Full C) :
    range (cutRight L b) = Subtype.val ⁻¹' boundary C.N.smooth := by
  ext y
  rw [← hc.2,mem_preimage,← retained_meet]
  constructor
  · rintro ⟨z,rfl⟩
    exact ((cutMeet L b _ _).mpr ⟨z,rfl,rfl⟩) ▸ (cutLeft L b z).property
  · intro h
    obtain ⟨z,_,hz⟩ := (cutMeet L b ⟨_,h⟩ y).mp rfl
    exact ⟨z,hz⟩

def leftHalfCollar (p : bases L b × Ico (0:ℝ) C.L.width) :=
  oldInclusion L b (C.L.j (p.1.val,p.2))

lemma leftHalf_near (p : bases L b × Ico (0:ℝ) C.L.width) :
    leftHalfCollar L b p ∈ nearOld L b := by
  rintro ⟨y,hy,he⟩
  obtain ⟨z,hz,hzy⟩ := (L.space.meet _ y).mp he.symm
  have hm : C.L.j (p.1.val,p.2) ∈ boundary C.M.smooth :=
    hz ▸ (C.F.incl z).property
  have ht : p.2 = ⟨0,le_rfl,C.L.pos⟩ := Subtype.ext ((C.L.inward _).mp hm)
  have hj : C.F.map z = C.F.map p.1.val := hz.trans (by rw [ht,C.L.base])
  have ez := (faceParam C.F).inj hj
  apply hy
  rw [← hzy,ez]
  exact p.1.property

lemma rightHalf_selected (p : bases L b × Ico (0:ℝ) C.R.width) :
    C.R.j (C.h p.1.val,p.2) ∈ selected L b := by
  let f := fun t : Ico (0:ℝ) C.R.width => C.R.j (C.h p.1.val,t)
  have co : Continuous f := C.R.product.1.continuous.comp (continuous_const.prodMk continuous_id)
  have : PreconnectedSpace (Ico (0:ℝ) C.R.width) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  exact (isPreconnected_range co).subset_isClopen (selected_clopen L b)
    ⟨_,⟨_,C.R.base (C.h p.1.val)⟩,p.1.property⟩ (mem_range_self p.2)

def rightHalfCollar (p : bases L b × Ico (0:ℝ) C.R.width) : selected L b :=
  ⟨_,rightHalf_selected L b p⟩

end Split

section Charts
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)
    {T : Manifold 1 C.A.kind (bases L b)}
    {S : Manifold 2 .halfSpace (retained L b)}
    {R : Manifold 2 C.N.kind (selected L b)}

lemma composeProduct {X Z K : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace K] {f : X → Z} {g : Z → K} {P : Plots X} {Q : Plots Z} {H : Plots K}
    (hf : openProduct P Q f) (hg : openProduct Q H g) :
    openProduct P H (g ∘ f) := by
  refine ⟨hg.1.comp hf.1,?_⟩
  intro x d s p z _
  exact (hf.2 _ d s p z rfl).trans (hg.2 _ d s (f ∘ p) z rfl)

lemma baseProduct (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x) :
    openProduct (charts T) (charts C.A.smooth) Subtype.val :=
  ⟨(bases_clopen L b).2.isOpenEmbedding_subtypeVal,ht⟩

lemma rightBaseProduct (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x) :
    openProduct (charts T) (charts C.B.smooth) (C.h ∘ Subtype.val) :=
  composeProduct (baseProduct L b ht)
    ⟨diffeoOpen C.diffeo,fun _ _ _ g x _ => diffeoPlots C.diffeo g x⟩

lemma rightProduct (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x)
    (hr : ∀ x, matchesAt (charts R) (charts C.N.smooth) Subtype.val x) :
    openProduct (pair (charts T) (ambient Subtype.val)) (charts R) (rightHalfCollar L b) := by
  have e : IsEmbedding (Subtype.val : selected L b → C.N.X) := IsEmbedding.subtypeVal
  exact liftProduct (V := ⟨_,_,R⟩) (W := C.N) (g := rightHalfCollar L b) e hr
    (product_restrict (B := C.B) (rightBaseProduct L b ht) C.R)

lemma leftProduct (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b)) :
    openProduct (pair (charts T) (ambient Subtype.val)) (charts S) (leftHalfCollar L b) := by
  let g := C.L.j ∘ Prod.map (Subtype.val : bases L b → C.A.X) (id : Ico (0:ℝ) C.L.width → _)
  have h : openProduct (pair (charts T) (ambient Subtype.val)) (charts C.M.smooth) g :=
    product_restrict (B := C.A) (baseProduct L b ht) C.L
  have he : IsEmbedding (oldInclusion L b) := L.space.left.codRestrict _ _
  refine ⟨⟨he.comp h.1.isEmbedding,?_⟩,?_⟩
  · obtain ⟨V,hv,eq⟩ := he.isInducing.isOpen_iff.mp h.1.isOpen_range
    have eq' : range (leftHalfCollar L b) = V ∩ nearOld L b := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨show g p ∈ oldInclusion L b ⁻¹' V from eq.symm ▸ mem_range_self p,
          leftHalf_near L b p⟩
      · rintro ⟨hx,hn⟩
        obtain ⟨w,rfl⟩ := nearOld_subset L b hn
        obtain ⟨p,hp⟩ := eq.subset hx
        exact ⟨p,congrArg (oldInclusion L b) hp⟩
    rw [eq']
    exact hv.inter (nearOld_open L b)
  · intro x k s f z _
    exact (h.2 _ k s f z rfl).trans ⟨smoothPlots hs.1,recoverPlot he hs⟩

lemma seamProduct (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x) :
    openProduct (pair (charts T) (ambient Subtype.val)) (charts L.smooth)
      (L.space.seam ∘ Prod.map (Subtype.val : bases L b → C.A.X)
        (id : Ioo (-C.L.width) C.R.width → _)) := by
  refine ⟨L.seam.1.comp ((bases_clopen L b).2.isOpenEmbedding_subtypeVal.prodMap
    IsOpenEmbedding.id),?_⟩
  intro z d s p x _
  exact (and_congr_left' (ht _ d s (Prod.fst ∘ p) x rfl)).trans
    (L.seam.2 _ d s (Prod.map Subtype.val id ∘ p) x rfl)
end Charts

section Regroup
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)
    {T : Manifold 1 C.A.kind (bases L b)}
    {S : Manifold 2 .halfSpace (retained L b)}
    {R : Manifold 2 C.N.kind (selected L b)}

lemma bases_closed (ht : boundary T = Subtype.val ⁻¹' boundary C.A.smooth) :
    IsClosedManifold T := by
  have := C.A.closed.1
  refine ⟨isCompact_iff_compactSpace.mp (bases_clopen L b).1.isCompact,?_⟩
  unfold IsBoundaryless
  rw [ht,C.A.closed.2]
  rfl

lemma rightParam (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x)
    (hr : IsSmoothEmbedding R C.N.smooth Subtype.val) :
    Param T R (cutRight L b) := by
  have u := rightBaseProduct L b ht
  have h := (paramEmb (embeddingOfMatches u.1.isEmbedding
    (smoothOfMatches u.1.continuous u.2) u.2)).comp (faceParam C.G)
  exact (paramEmb hr).lift (f := cutRight L b) h
    (IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (h.sm x).1))

/-- Regroup the original capped pushout with an unchanged ambient atlas.
The retained surface and the selected disks have their induced structures.
Both signed collar widths and the seam itself are inherited from L. -/
theorem regroup (hc : Full C) (bt : boundary T = Subtype.val ⁻¹' boundary C.A.smooth)
    (ht : ∀ x, matchesAt (charts T) (charts C.A.smooth) Subtype.val x)
    (et : IsSmoothEmbedding T C.A.smooth Subtype.val)
    (bs : boundary S = exposed L b)
    (es : IsSmoothEmbedding S L.smooth Subtype.val)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (br : boundary R = Subtype.val ⁻¹' boundary C.N.smooth)
    (hr : ∀ x, matchesAt (charts R) (charts C.N.smooth) Subtype.val x)
    (er : IsSmoothEmbedding R C.N.smooth Subtype.val) :
    ∃ (D : Input.{u} 1) (M : Joined D), Full D ∧ D.M = ⟨_,_,S⟩ ∧
      D.N = ⟨_,_,R⟩ ∧ resultBody M = resultBody L := by
  have := L.space.compact
  have := C.cn
  have cm : CompactSpace (retained L b) :=
    isCompact_iff_compactSpace.mp (retained_partition L b).1.isCompact
  have cn : CompactSpace (selected L b) :=
    isCompact_iff_compactSpace.mp (selected_clopen L b).1.isCompact
  let A : HandleData.Closed 1 := ⟨⟨_,_,T⟩,bases_closed L b bt⟩
  let W : Body 2 := ⟨_,_,S⟩
  let N : Body 2 := ⟨_,_,R⟩
  have hl : Param T S (cutLeft L b) :=
    ((paramEmb et).comp (faceParam C.F)).comp (paramEmb hs)
  obtain ⟨F,hF⟩ := fullFace (W := W) (A := A) (f := cutLeft L b) hl
    ((cutLeft_range L b).trans bs.symm)
  obtain ⟨G,hG⟩ := fullFace (W := N) (A := A) (f := cutRight L b) (rightParam L b ht er)
    ((cutRight_range L b hc).trans br.symm)
  let J : Collar A.smooth W F.map := {
    width := C.L.width
    pos := C.L.pos
    j := leftHalfCollar L b
    base := by
      intro x
      rw [hF]
      exact congrArg (oldInclusion L b) (C.L.base x.val)
    inward := by
      intro p
      change leftHalfCollar L b p ∈ boundary S ↔ _
      rw [bs]
      exact (exposed_iff L b hc _ (leftHalf_near L b p)).trans (C.L.inward _)
    product := leftProduct L b ht hs }
  let K : Collar A.smooth N G.map := {
    width := C.R.width
    pos := C.R.pos
    j := rightHalfCollar L b
    base := by
      intro x
      rw [hG]
      exact Subtype.ext (C.R.base (C.h x.val))
    inward := by
      intro p
      change rightHalfCollar L b p ∈ boundary R ↔ _
      rw [br]
      exact C.R.inward (C.h p.1.val,p.2)
    product := rightProduct L b ht hr }
  let D : Input 1 := ⟨W,N,cm,cn,A,A,F,G,J,K,id,identitySmooth T,id,identitySmooth T,
    fun _ => rfl,fun _ => rfl⟩
  let Z : Space D := {
    Y := L.space.Y
    compact := L.space.compact
    hausdorff := L.space.hausdorff
    countable := L.space.countable
    i := Subtype.val
    j := diskInclusion L b
    left := IsEmbedding.subtypeVal
    right := L.space.right.comp IsEmbedding.subtypeVal
    meet := by
      intro x y
      change _ ↔ ∃ z, F.map z = x ∧ G.map z = y
      rw [hF,hG]
      exact cutMeet L b x y
    quotient := retained_quotient L b
    seam := L.space.seam ∘ Prod.map Subtype.val id
    patch := (seamProduct L b ht).1
    minus := fun z hz => L.space.minus (z.1.val,z.2) hz
    plus := fun z hz => L.space.plus (z.1.val,z.2) hz }
  let M : Joined D := ⟨Z,L.kind,L.smooth,L.closed,es,
    ((paramEmb er).comp (paramEmb L.right)).embedding,seamProduct L b ht⟩
  have full : Full D := ⟨(congrArg range hF).trans ((cutLeft_range L b).trans bs.symm),
    (congrArg range hG).trans ((cutRight_range L b hc).trans br.symm)⟩
  exact ⟨D,M,full,rfl,rfl,rfl⟩
end Regroup


open Cap.Polar
section Count
variable {C : Input.{u} 1} (L : Joined C) {n : ℕ} (M : Family C.N n)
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


end Count
section Enumeration
variable {W : Body.{u} 2} {n m : ℕ} (s : Set W.X)
lemma selectedFamily (M : Family W n) (k : Fin m → Fin n)
    (hk : Function.Injective k)
    (h : ∀ y, y ∈ s ↔ (M.d.symm y).1 ∈ range k)
    {a : ModelKind} {R : Manifold 2 a (s)}
    (br : boundary R = Subtype.val ⁻¹' boundary W.smooth)
    (hr : ∀ x, matchesAt (charts R) (charts W.smooth) Subtype.val x) :
    Disks ⟨_,_,R⟩ m := by
  let f : Fin m × Disk 2 → s := fun p => ⟨M.d (k p.1,p.2),
    (h _).mpr (by rw [M.d.symm_apply_apply]; exact mem_range_self _)⟩
  have cf : Continuous f := (M.d.continuous.comp
    (((continuous_of_discreteTopology (f := k)).comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  have bij : Function.Bijective f := by
    constructor
    · intro p q he
      have eq : (k p.1,p.2) = (k q.1,q.2) := M.d.injective (congrArg Subtype.val he)
      exact Prod.ext (hk (congrArg Prod.fst eq)) (congrArg (fun t : Fin n × Disk 2 => t.2) eq)
    · intro y
      obtain ⟨i,hi⟩ := (h _).mp y.property
      exact ⟨(i,(M.d.symm y.val).2),Subtype.ext (by
        change M.d (k i,_) = y.val
        rw [hi,Prod.eta,M.d.apply_symm_apply])⟩
  have : CompactSpace (Disk 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 2) 1
  have := W.smooth.topologicalManifold.hausdorff
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf
  refine ⟨e,?_,?_⟩
  · intro i p d s g z hz
    exact (M.plots (k i) p d s g z hz).trans
      (hr _ d s (fun x => f (i,g x)) z rfl).symm
  · intro i p
    change f (i,p) ∈ boundary R ↔ _
    rw [br]
    exact M.bd (k i) p
end Enumeration

end Stages

open SmoothManifolds HandleData GlueData Cap ModelData Set Topology DGlue
universe u
open Stages Cap.Polar C3_1
theorem disksOfClopen_conditional : disksOfClopenType.{u} := by
  classical
  intro W n hd s hs k T ht bt
  obtain ⟨d,hp,hb⟩ := hd
  let M : Family W n := ⟨d,hp,hb⟩
  let t := {i : Fin n | ∃ p, M.d (i,p) ∈ s}
  let e := (Fintype.equivFin t).symm
  have : PreconnectedSpace (Disk 2) := diskPreconnected 2
  refine ⟨_,selectedFamily s M (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective) ?_ bt ht⟩
  intro y
  obtain ⟨⟨i,p⟩,rfl⟩ := M.d.surjective y
  rw [M.d.symm_apply_apply]
  constructor
  · intro h
    exact ⟨e.symm ⟨i,p,h⟩,by simp⟩
  · rintro ⟨j,hj⟩
    change (e j).val = i at hj
    subst i
    obtain ⟨q,hq⟩ := (e j).property
    have co : Continuous (fun z : Disk 2 => M.d ((e j).val,z)) :=
      M.d.continuous.comp (continuous_const.prodMk continuous_id)
    exact (isPreconnected_range co).subset_isClopen hs ⟨_,⟨q,rfl⟩,hq⟩ (mem_range_self p)


namespace Stages
open private recoverPlot diffeoOpen from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
section Transport
variable {W : Body.{u} 2} {B : HandleData.Closed.{u} 1} {i : B.X → W.X}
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
variable {C : Input.{u} 1} (L : Joined C) (b : Choice C)
abbrev OtherBase := ↥((bases L b)ᶜ : Set C.A.X)
abbrev OtherDisks := ↥((selected L b)ᶜ : Set C.N.X)

def otherLeft (z : OtherBase L b) := C.F.map z.val

def otherRight (z : OtherBase L b) : OtherDisks L b :=
  ⟨C.G.map (C.h z.val),z.property⟩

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

def otherInclusion (L : Joined C) (b : Choice C)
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

lemma otherQuotient (L : Joined C) (b : Choice C) :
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


variable {S : Manifold 2 .halfSpace (retained L b)}
    {R : Manifold 2 C.N.kind (OtherDisks L b)}

lemma capEmbedding (hr : ∀ x, matchesAt (charts R) (charts C.N.smooth) Subtype.val x)
    (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x) :
    IsSmoothEmbedding R S (otherInclusion L b) := by
  have e : IsEmbedding (otherInclusion L b) :=
    (L.space.right.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ (selected L b)ᶜ))).codRestrict (retained L b) (fun y => (otherInclusion L b y).property)
  have m : ∀ x, matchesAt (charts R) (charts S) (otherInclusion L b) x := by
    intro x d s p z _
    exact (hr _ d s p z rfl).trans (Iff.trans
      ⟨smoothPlots L.right.1,recoverPlot L.space.right L.right⟩
      (ms _ d s (otherInclusion L b ∘ p) z rfl).symm)
  exact embeddingOfMatches e (smoothOfMatches e.continuous m) m

lemma otherRange (hc : Full C) :
    boundary C.M.smooth \ range (otherLeft L b) = oldInclusion L b ⁻¹' exposed L b := by
  rw [← hc.1]
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hn⟩
    change L.space.i (C.F.map z) ∈ marked L b
    rw [(L.space.meet _ _).mpr ⟨z,rfl,rfl⟩]
    by_contra h
    exact hn ⟨⟨z,h⟩,rfl⟩
  · intro hx
    have h := (exposed_iff L b hc x (exposed_subset L b hx)).mp hx
    refine ⟨hc.1.symm.subset h,?_⟩
    rintro ⟨z,rfl⟩
    change L.space.i (C.F.map z.val) ∈ marked L b at hx
    rw [(L.space.meet _ _).mpr ⟨z.val,rfl,rfl⟩] at hx
    exact z.property hx

lemma faceClopen {W : Body.{u} 2} {A : HandleData.Closed.{u} 1} (J : Face W A) :
    IsClopen (Subtype.val ⁻¹' range J.map : Set (boundary W.smooth)) := by
  rw [Face.map,range_comp,preimage_image_eq _ Subtype.val_injective]
  exact J.components

lemma chooseFamily (hc : Caps C) (H : Set C.M.X) (sub : H ⊆ boundary C.M.smooth)
    (cl : IsClopen (Subtype.val ⁻¹' H : Set (boundary C.M.smooth))) :
    ∃ b : Choice C, range (otherLeft L b) = H := by
  obtain ⟨full,n,d,hp,hb⟩ := hc
  let M : Family C.N n := ⟨d,hp,hb⟩
  obtain ⟨e,he⟩ := rimCoordinates L M full
  let t := {i : Fin n | (e (i,1)).val ∉ H}
  let b : Choice C := ⟨(Prod.fst ∘ M.d.symm) ⁻¹' t,
    (isClopen_discrete t).preimage (continuous_fst.comp M.d.symm.continuous)⟩
  have test (x : C.M.X) (hx : x ∈ boundary C.M.smooth) :
      oldInclusion L b x ∈ exposed L b ↔ x ∉ H := by
    obtain ⟨⟨i,z⟩,hz⟩ := e.surjective ⟨x,hx⟩
    have eq : (e (i,z)).val = x := congrArg Subtype.val hz
    rw [← eq]
    change L.space.i _ ∈ marked L b ↔ _
    rw [he]
    change M.d (i,rimPoint z) ∈ selected L b ↔ _
    rw [selected_eq]
    change (M.d.symm (M.d (i,rimPoint z))).1 ∈ t ↔ _
    rw [M.d.symm_apply_apply]
    have co : Continuous (fun w : U => e (i,w)) :=
      e.continuous.comp (continuous_const.prodMk continuous_id)
    have conn := isPreconnected_range co
    exact ⟨fun h => conn.subset_isClopen cl.compl ⟨_,⟨1,rfl⟩,h⟩ (mem_range_self z),
      fun h => conn.subset_isClopen cl.compl ⟨_,⟨z,rfl⟩,h⟩ (mem_range_self 1)⟩
  refine ⟨b,Set.ext fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h
    have hx := hz ▸ (show otherLeft L b z ∈ boundary C.M.smooth from (C.F.incl z.val).property)
    by_contra hn
    have m : x ∈ oldInclusion L b ⁻¹' exposed L b := (test x hx).mpr hn
    rw [← otherRange L b full] at m
    exact m.2 ⟨z,hz⟩
  · intro h
    by_contra hn
    have m : x ∈ boundary C.M.smooth \ range (otherLeft L b) := ⟨sub h,hn⟩
    rw [otherRange L b full] at m
    exact (test x (sub h)).mp m h

include L in
lemma emptyRight (hc : Caps C) (h : IsEmpty C.M.X) : IsEmpty C.N.X := by
  obtain ⟨full,n,d,hp,hb⟩ := hc
  obtain ⟨e,_⟩ := rimCoordinates L (n := n) ⟨d,hp,hb⟩ full
  exact ⟨fun y => h.false (e ((d.symm y).1,1)).val⟩

lemma compareRetained (cmp : compareCapsType.{u}) (hc : Caps C)
    (bs : boundary S = exposed L b)
    (ms : ∀ x, matchesAt (charts S) (charts L.smooth) Subtype.val x)
    (hs : IsSmoothEmbedding C.M.smooth S (oldInclusion L b))
    (I : Input.{u} 1) (Z : Space I) {k : ModelKind} (U : Manifold 2 k Z.Y)
    (hi : PartialCap I Z U) (f : C.M.X → I.M.X) (df : IsDiffeomorphism C.M.smooth I.M.smooth f)
    (rg : f '' range (otherLeft L b) = range I.F.map)
    (cl : IsClopen (Subtype.val ⁻¹' range (otherLeft L b) : Set (boundary C.M.smooth))) :
    Unchanged ⟨_,_,S⟩ ⟨_,_,U⟩ := by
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
  obtain ⟨F,hF⟩ := unionFace (B := B) (W := C.M) pf
    (by rintro _ ⟨z,rfl⟩; exact (C.F.incl z.val).property) cl
  have hp := (paramEmb (embeddingOfMatches q.1.isEmbedding
    (smoothOfMatches q.1.continuous q.2) q.2)).comp (faceParam C.G)
  have pg : Param T R (otherRight L b) := (paramEmb er).lift (f := otherRight L b) hp
    (IsInducing.subtypeVal.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x => (hp.sm x).1))
  obtain ⟨G,hG⟩ := fullFace (W := ⟨_,_,R⟩) (A := B) pg ((otherRight_range L b hc.1).trans br.symm)
  have := C.cn
  have := L.space.compact
  have := L.space.hausdorff
  have := L.space.countable
  let N : Body 2 := ⟨_,_,R⟩
  let J : Collar B.smooth C.M F.map := {
    width := C.L.width
    pos := C.L.pos
    j := C.L.j ∘ Prod.map Subtype.val id
    base := by intro x; rw [hF]; exact C.L.base x.val
    inward := fun x => C.L.inward _
    product := product_restrict (B := C.A) p C.L }
  let K : Collar B.smooth N G.map := {
    width := C.R.width
    pos := C.R.pos
    j := otherCollar L b
    base := by intro x; rw [hG]; exact Subtype.ext (C.R.base (C.h x.val))
    inward := by
      intro x
      change otherCollar L b x ∈ boundary R ↔ _
      rw [br]
      exact C.R.inward (C.h x.1.val,x.2)
    product := liftProduct (V := N) (W := C.N) (g := otherCollar L b)
      IsEmbedding.subtypeVal hr (product_restrict (B := C.B) q C.R) }
  have cn : CompactSpace (OtherDisks L b) :=
    isCompact_iff_compactSpace.mp (selected_clopen L b).compl.1.isCompact
  let D : Input 1 := ⟨C.M,N,C.cm,cn,B,B,F,G,J,K,id,identitySmooth T,id,
    identitySmooth T,fun _ => rfl,fun _ => rfl⟩
  let g := L.space.seam ∘ Prod.map (Subtype.val : OtherBase L b → C.A.X)
    (id : Ioo (-C.L.width) C.R.width → _)
  have hg (x : Strip D) : g x ∈ retained L b := by
    change L.space.seam (x.1.val,x.2) ∈ retained L b
    rcases le_total x.2.val 0 with h|h
    · rw [L.space.minus _ h]
      exact Or.inl (mem_range_self _)
    · rw [L.space.plus _ h]
      exact Or.inr ⟨_,otherIn L b (x.1,⟨_,h,x.2.property.2⟩),rfl⟩
  let seam : Strip D → retained L b := fun x => ⟨g x,hg x⟩
  have prod : openProduct (pair (charts T) (ambient Subtype.val)) (charts S) seam := by
    apply liftProduct (V := ⟨_,_,S⟩) (W := resultBody L) IsEmbedding.subtypeVal ms
    refine ⟨L.seam.1.comp (p.1.prodMap IsOpenEmbedding.id),?_⟩
    intro z d s w x _
    exact (and_congr_left' (ht _ d s (Prod.fst ∘ w) x rfl)).trans
      (L.seam.2 _ d s (Prod.map Subtype.val id ∘ w) x rfl)
  let Y : Space D := {
    Y := retained L b
    compact := isCompact_iff_compactSpace.mp (retained_partition L b).1.isCompact
    hausdorff := inferInstance
    countable := inferInstance
    i := oldInclusion L b
    j := otherInclusion L b
    left := L.space.left.codRestrict _ _
    right := (L.space.right.comp (IsEmbedding.subtypeVal
      (p := fun y => y ∈ (selected L b)ᶜ))).codRestrict _ (fun y => (otherInclusion L b y).property)
    meet := by
      intro x y
      change _ ↔ ∃ z, F.map z = x ∧ G.map z = y
      rw [hF,hG]
      exact otherMeet L b x y
    quotient := otherQuotient L b
    seam := seam
    patch := prod.1
    minus := fun z hz => Subtype.ext (L.space.minus (z.1.val,z.2) hz)
    plus := fun z hz => Subtype.ext (L.space.plus (z.1.val,z.2) hz) }
  obtain ⟨n,hn⟩ := hc.2
  have hd := disksOfClopen_conditional C.N n hn _ (selected_clopen L b).compl R hr br
  refine cmp D I Y Z S U ⟨hd,(congrArg range hG).trans
    ((otherRight_range L b hc.1).trans br.symm),hs,capEmbedding L b hr ms,prod,?_⟩ hi f df ?_
  · change boundary S = oldInclusion L b '' (boundary C.M.smooth \ range F.map)
    rw [hF,otherRange L b hc.1,bs,image_preimage_eq_of_subset
      ((exposed_subset L b).trans (nearOld_subset L b))]
  · change f '' range F.map = _
    rwa [hF]
end Other

lemma matchFace (I : Input.{u} 1) (W : Body.{u} 2) (eq : I.M = W) :
    ∃ (H : Set W.X) (f : W.X → I.M.X), H ⊆ boundary W.smooth ∧
      IsClopen (Subtype.val ⁻¹' H : Set (boundary W.smooth)) ∧
      IsDiffeomorphism W.smooth I.M.smooth f ∧ f '' H = range I.F.map := by
  subst W
  refine ⟨range I.F.map,id,?_,faceClopen I.F,
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩,image_id _⟩
  rintro _ ⟨z,rfl⟩
  exact (I.F.incl z).property

end Stages

theorem capInStages_conditional (cmp : compareCapsType.{u})
    (fullCmp : compareFullCapsType.{u}) : capInStagesType.{u} := by
  intro C L hc I Z k U eq hi
  obtain ⟨H,f,sub,cl,df,rg⟩ := matchFace I C.M eq
  obtain ⟨b,hb⟩ := chooseFamily L hc H sub cl
  subst H
  obtain ⟨S,bs,ms,es,hs⟩ := retained_smooth L b hc.1 (emptyRight L hc)
  have same := compareRetained L b cmp hc bs ms hs I Z U hi f df rg cl
  obtain ⟨T,bt,ht,et⟩ := restrictSmooth C.A.smooth (bases_clopen L b).2
  obtain ⟨R,br,hr,er⟩ := restrictSmooth C.N.smooth (selected_clopen L b).2
  obtain ⟨D,M,fd,dm,dn,result⟩ := regroup L b hc.1 bt ht et bs es hs br hr er
  obtain ⟨n,hn⟩ := hc.2
  have capD : Caps D := by
    refine ⟨fd,?_⟩
    rw [dn]
    exact disksOfClopen_conditional C.N n hn _ (selected_clopen L b) R hr br
  obtain ⟨E,em,fe,de,⟨N⟩⟩ := Cap.cap (⟨Z.Y,k,U⟩ : Body 2) Z.compact
  refine ⟨E,N,em,⟨fe,de⟩,?_⟩
  rw [← result]
  apply fullCmp D E M N capD ⟨fe,de⟩
  rw [dm,em]
  exact same

end JointTopology.Bands

universe v8_closure_bf79c9728d1c53df_u0
theorem _root_.«JointTopology».«Bands».«capInStages» : _root_.«JointTopology».«Bands».«capInStagesType».{v8_closure_bf79c9728d1c53df_u0} :=
  @_root_.«JointTopology».«Bands».«capInStages_conditional».{v8_closure_bf79c9728d1c53df_u0} (@_root_.«JointTopology».«Bands».«compareCaps».{v8_closure_bf79c9728d1c53df_u0}) (@_root_.«JointTopology».«Bands».«compareFullCaps».{v8_closure_bf79c9728d1c53df_u0})
theorem _root_.«JointTopology».«Bands».«disksOfClopen» : _root_.«JointTopology».«Bands».«disksOfClopenType».{v8_closure_bf79c9728d1c53df_u0} :=
  @_root_.«JointTopology».«Bands».«disksOfClopen_conditional».{v8_closure_bf79c9728d1c53df_u0}
