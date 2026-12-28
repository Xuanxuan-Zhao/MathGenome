import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalInvariant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalTrackOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalCollarSign
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.NormalIndex.Curve
open Filter Topology Set
universe u
variable {X : Type u} [TopologicalSpace X]

/-- An oriented open arc between consecutive cuts, directed from x to y.
R and L describe the germs pointing forward and backward respectively. -/
structure Segment (R L : X → Filter X) (F : Finset X) (x y : X) (I : Set X) : Prop where
  distinct : x ≠ y
  initial : x ∈ closure I
  ends : closure I ⊆ insert x (insert y I)
  conn : IsPreconnected I
  op : IsOpen I
  avoids : ∀ z ∈ I, z ∉ F
  forward : I ∈ R x
  backward : I ∈ L y
  arrived : (L y).NeBot

variable {R L : X → Filter X} {F : Finset X}

lemma Segment.same_start {x x' y : X} {I J : Set X} (a : Segment R L F x y I)
    (b : Segment R L F x' y J) (hx : x ∈ F) (hx' : x' ∈ F) (hy : y ∈ F) : x = x' := by
  have := a.arrived
  have hi : (I ∩ J).Nonempty := Filter.nonempty_of_mem (inter_mem a.backward b.backward)
  have sub : I ⊆ J := by
    apply a.conn.subset_of_closure_inter_subset b.op hi
    rintro z ⟨hz,hzI⟩
    rcases b.ends hz with rfl|rfl|h
    · exact (a.avoids _ hzI hx').elim
    · exact (a.avoids _ hzI hy).elim
    · exact h
  rcases b.ends (closure_mono sub a.initial) with h|h|h
  · exact h
  · exact (a.distinct h).elim
  · exact (b.avoids _ h hx).elim

/-- Locally every outgoing side can be followed to a common terminal
point, stopping at the first marker if a finite cut set is prescribed. -/
def LocalArcs (R L : X → Filter X) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∃ z : X, ∀ y ∈ U, (R y).NeBot → ∀ F : Finset X, z ∈ F →
    ∃ w ∈ F, ∃ I, Segment R L F y w I

lemma finiteCuts [CompactSpace X] (h : LocalArcs R L) :
    ∃ C : Finset X, ∀ F : Finset X, C ⊆ F → ∀ y, (R y).NeBot →
      ∃ w ∈ F, ∃ I, Segment R L F y w I := by
  classical
  choose U ho z hz using h
  obtain ⟨c,hc⟩ := CompactSpace.elim_nhds_subcover U ho
  refine ⟨c.image z,fun F hf y hy => ?_⟩
  have hmem : y ∈ ⋃ x ∈ c, U x := by rw [hc]; trivial
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp hmem
  exact hz x y hyx hy F (hf (Finset.mem_image_of_mem _ hx))

open scoped Classical in
lemma cut_bound (h : ∀ y, (R y).NeBot → ∃ w ∈ F, ∃ I, Segment R L F y w I) :
    (F.filter fun x => (R x).NeBot).card ≤ (F.filter fun x => (L x).NeBot).card := by
  classical
  choose! w hw I hi using h
  apply Finset.card_le_card_of_injOn w
  · intro x hx
    obtain ⟨_,hR⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hw _ hR,(hi _ hR).arrived⟩
  · intro x hx y hy he
    obtain ⟨hxf,hR⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyf,hS⟩ := Finset.mem_filter.mp hy
    have a := hi x hR
    rw [he] at a
    exact a.same_start (hi y hS) hxf hyf (hw _ hS)

open scoped Classical in
def weight (R L : X → Filter X) (x : X) : ℝ :=
  (if (L x).NeBot then 1 else 0) - (if (R x).NeBot then 1 else 0)

lemma balance [CompactSpace X] (r : LocalArcs R L) (l : LocalArcs L R)
    (B : Finset X) (hb : ∀ x, x ∉ B → weight R L x = 0) :
    ∑ x ∈ B, weight R L x = 0 := by
  classical
  obtain ⟨C,hC⟩ := finiteCuts r
  obtain ⟨D,hD⟩ := finiteCuts l
  let F := B ∪ (C ∪ D)
  have eq := le_antisymm
    (cut_bound (hC F (fun x hx => by simp [F,hx])))
    (cut_bound (hD F (fun x hx => by simp [F,hx])))
  have hsub : B ⊆ F := fun x hx => by simp [F,hx]
  rw [Finset.sum_subset hsub (fun x _ hx => hb x hx)]
  simp only [weight,Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul,eq,sub_self]

/-- One-sided chart data. Every subinterval interior is open in the
curve, and the chosen side filters agree with increasing parameter. -/
def DirectedCharts (R L : X → Filter X) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∃ (γ : ℝ → X) (a b : ℝ),
    ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → IsOpen (γ '' Ioo s t)) ∧
    (∀ s ∈ Ico a b, R (γ s) = map γ (𝓝[>] s)) ∧
    (∀ s ∈ Ioc a b, L (γ s) = map γ (𝓝[<] s)) ∧
    ∀ y ∈ U, (R y).NeBot → ∃ s ∈ Ico a b, γ s = y

lemma localArcs [T2Space X] (h : DirectedCharts R L) : LocalArcs R L := by
  intro x
  obtain ⟨U,hu,g,a,b,hg,hi,ho,hr,hl,hy⟩ := h x
  refine ⟨U,hu,g b,?_⟩
  intro y hy' hR F hf
  obtain ⟨s,hs,rfl⟩ := hy y hy' hR
  let J := {t | t ∈ Ioc s b ∧ g t ∈ F}
  have sub : J ⊆ Icc a b := fun _ ht => ⟨hs.1.trans ht.1.1.le, ht.1.2⟩
  have fin : J.Finite := Set.Finite.of_injOn (fun _ ht => ht.2) (hi.mono sub) F.finite_toSet
  obtain ⟨t,ht,hmin⟩ := Set.exists_min_image J id fin ⟨b,⟨hs.2,le_rfl⟩,hf⟩
  have st : s < t := ht.1.1
  have tb : t ≤ b := ht.1.2
  have ct := hg.mono (Icc_subset_Icc hs.1 tb)
  have ht' : t ∈ Ioc a b := ⟨hs.1.trans_lt st,tb⟩
  refine ⟨g t,ht.2,g '' Ioo s t,?_,?_,?_,isPreconnected_Ioo.image _ (ct.mono Ioo_subset_Icc_self),
    ho s t hs.1 st tb,?_,?_,?_,?_⟩
  · exact fun he => st.ne (hi ⟨hs.1,hs.2.le⟩ (sub ht) he)
  · apply ((ct s (show s ∈ Icc s t from ⟨le_rfl,st.le⟩)).mono Ioo_subset_Icc_self).mem_closure_image
    rw [closure_Ioo st.ne]
    exact ⟨le_rfl,st.le⟩
  · apply subset_trans (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn ct).isClosed)
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with rfl|h1
    · exact Or.inl rfl
    rcases hu.2.eq_or_lt with rfl|h2
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨u,⟨h1,h2⟩,rfl⟩)
  · rintro _ ⟨u,hu,rfl⟩ hF
    exact hu.2.not_ge (hmin u ⟨⟨hu.1,hu.2.le.trans tb⟩,hF⟩)
  · rw [hr s hs]
    exact Filter.mem_map.mpr (mem_of_superset (Ioo_mem_nhdsGT st) (subset_preimage_image _ _))
  · rw [hl t ht']
    exact Filter.mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT st) (subset_preimage_image _ _))
  · rw [hl t ht']
    infer_instance
end JointTopology.NormalIndex.Curve


namespace JointTopology.NormalIndex
open SmoothManifolds SectionData DoubleData Filter Topology BundleData
open private blocks from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
open private finiteZeros from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
universe u
variable {m r : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N}
  {f : M → N}

section
variable {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (D : BundleData.SmoothVectorBundle S r M E) (p : ∀ x, E x)

private lemma frameNeg (i x : M) (hx : x ∈ D.baseSet i) :
    (fun y => (D.trivialization i ⟨y,-p y⟩).2) =ᶠ[𝓝 x]
      (fun y => -(D.trivialization i ⟨y,p y⟩).2) := by
  have ho : IsOpen (D.baseSet i) := D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hx] with y hy
  exact map_neg (D.fiberCoordinates i y hy) _

lemma smoothNeg (hp : BundleDefs.IsSmoothSection D p) :
    BundleDefs.IsSmoothSection D (fun x => -p x) := by
  intro i x hx
  obtain ⟨h,k⟩ := hp i x hx
  have e := frameNeg D p i x hx
  refine ⟨h.neg.congr e.symm, ?_⟩
  intro c hc hxc
  obtain ⟨U,ho,hu,F,hF,he⟩ := k c hc hxc
  refine ⟨U,ho,hu,-F,hF.neg,?_⟩
  filter_upwards [he,e] with y hy ey
  exact (congrArg Neg.neg hy).trans ey.symm

lemma regularNeg (hp : Regular D p) : Regular D (fun x => -p x) := by
  intro x hx
  obtain ⟨i,hi,c,hc,hxc,F,hF,he,h⟩ := hp x (neg_eq_zero.mp hx)
  refine ⟨i,hi,c,hc,hxc,-F,hF.neg,?_,?_⟩
  · filter_upwards [he,frameNeg D p i x hi] with y hy ey
    exact (congrArg Neg.neg hy).trans ey.symm
  · rw [fderiv_neg]
    intro y
    obtain ⟨v,hv⟩ := h (-y)
    exact ⟨v, (congrArg Neg.neg hv).trans (neg_neg _)⟩
end

open Matrix in
lemma orderedNeg (A C : Block m) (hm : Odd m) :
    orderedSign A (-C) = -orderedSign A C := by
  have h := Matrix.det_mul (joinFrames A C)
    (fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
      (0 : Matrix (Fin m) (Fin m) ℝ) (-1 : Matrix (Fin m) (Fin m) ℝ))
  rw [blocks, det_fromBlocks_zero₂₁, det_neg, Fintype.card_fin, hm.neg_one_pow] at h
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    det_one, mul_one, mul_neg] at h
  unfold orderedSign
  rw [h, Real.sign_neg]

variable (B : BundleDefs.NormalBundle S T f) (o : DetData.SmoothOrientation T)
  (p : BundleDefs.NormalSection B)

def opposite : BundleDefs.NormalSection B :=
  let := (normal B).topology
  ⟨fun x => -p.val x, smoothNeg (normal B).bundle p.val p.property⟩

lemma derivativeNeg {x : M} {L : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x}
    (h : IsZeroDerivative B p x L) : IsZeroDerivative B (opposite B p) x (-L) := by
  let := (normal B).topology
  let D := (normal B).bundle
  refine ⟨(congrArg Neg.neg h.1).trans neg_zero, ⟨?_,?_⟩, ?_⟩
  · exact fun _ _ he => h.2.1.1 (neg_injective he)
  · intro y
    obtain ⟨v,hv⟩ := h.2.1.2 (-y)
    exact ⟨v,(congrArg Neg.neg hv).trans (neg_neg _)⟩
  intro i hi j
  obtain ⟨g,hg,hv⟩ := h.2.2 i hi j
  refine ⟨-g,?_,?_⟩
  · change -g.val = _
    rw [hg]
    apply Germ.coe_eq.mpr
    filter_upwards [frameNeg D p.val i x hi] with y hy
    exact congrFun hy.symm j
  · intro v
    rw [map_neg, hv]
    exact congrFun (map_neg (D.fiberCoordinates i x hi) (L v)).symm j

private lemma negateLift {V W U : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (b : Module.Basis (Fin m) ℝ V) (e : Module.Basis (Fin m ⊕ Fin m) ℝ W)
    (A L : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] U) (D : V →ₗ[ℝ] U)
    (h : Q.comp L = D) (hm : Odd m) :
    ∃ K : V →ₗ[ℝ] W, Q.comp K = -D ∧ zeroSign e b A K = -zeroSign e b A L := by
  refine ⟨-L,by rw [LinearMap.comp_neg,h],?_⟩
  unfold zeroSign
  rw [map_neg, orderedNeg _ _ hm]

lemma signNeg (hm : Odd m) {x : M} {s : ℝ} (h : HasZeroSign B o p x s) :
    HasZeroSign B o (opposite B p) x (-s) := by
  obtain ⟨D,L,b,e,hd,hl,he,rfl⟩ := h
  obtain ⟨K,hk,hs⟩ := negateLift (V := TangentSpace S x) (W := TangentSpace T (f x)) (U := BundleDefs.NormalFiber B x) b (e.reindex finSumFinEquiv.symm) (B.differential x) L _ D hl hm
  exact ⟨-D,K,b,e,derivativeNeg B p hd,hk,he,hs⟩

lemma sumNeg (hm : Odd m) {s : ℝ} (h : HasSum B o p s) :
    HasSum B o (opposite B p) (-s) := by
  obtain ⟨Z,w,hZ,hw,rfl⟩ := h
  refine ⟨Z,-w,fun x => (hZ x).trans neg_eq_zero.symm,
    fun x hx => signNeg B o p hm (hw x hx),?_⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]


def track {E : M → Type u} [∀ x, AddCommGroup (E x)] (H : ℝ → ∀ x, E x) :
    Set (ℝ × M) := {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ H z.1 z.2 = 0}

lemma compactTrack [CompactSpace M] {E : M → Type u} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (D : BundleData.SmoothVectorBundle S r M E) {H : ℝ → ∀ x, E x} (h : Cylinder D H) :
    IsCompact (track H) := by
  refine (isCompact_Icc.prod (isCompact_univ (X := M))).of_isClosed_subset ?_
    (fun z hz => ⟨hz.1,Set.mem_univ _⟩)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨t,x⟩ hz
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have hn : H t x ≠ 0 := fun he => hz ⟨ht,he⟩
    obtain ⟨i,hi,c,hc,hx,F,hF,he,_⟩ := h t ht x
    have ho : IsOpen (D.baseSet i) := D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
    have ct : ContinuousAt (fun z : ℝ × M => (z.1,(c z.2).val)) (t,x) :=
      continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
        ((c.continuousAt hx).comp continuousAt_snd))
    have hf : F (t,(c x).val) ≠ 0 :=
      he.self_of_nhds.trans_ne ((map_ne_zero_iff (D.fiberCoordinates i x hi)
        (D.fiberCoordinates i x hi).injective).mpr hn)
    filter_upwards [he,(hF.continuousAt.comp (f := fun z : ℝ × M => (z.1,(c z.2).val)) ct).eventually_ne hf,
      continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hi)] with z he' hn' hi'
    exact fun hzero => hn' (he'.trans ((congrArg (D.fiberCoordinates i z.2 hi')
      hzero.2).trans (map_zero _)))
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (isClosed_Icc.isOpen_compl.mem_nhds ht)] with z hz'
    exact fun hzero => hz' hzero.1

lemma hasSum_of_signs [CompactSpace M]
    (hp : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (hs : ∀ x, p.val x = 0 → ∃ s, HasZeroSign B o p x s) :
    ∃ s, HasSum B o p s := by
  classical
  let := (normal B).topology
  have hfin := finiteZeros (normal B).bundle (by omega) p.val p.property hp
  choose! w hw using hs
  exact ⟨_, hfin.toFinset, w, fun x => hfin.mem_toFinset,
    fun x hx => hw x (hfin.mem_toFinset.mp hx), rfl⟩

lemma derivative_unique {x : M} {L K : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x}
    (h : IsZeroDerivative B p x L) (k : IsZeroDerivative B p x K) : L = K := by
  let := (normal B).topology
  let D := (normal B).bundle
  obtain ⟨i,hi⟩ := D.covers x
  apply LinearMap.ext
  intro v
  apply (D.fiberCoordinates i x hi).injective
  funext j
  obtain ⟨g,hg,hv⟩ := h.2.2 i hi j
  obtain ⟨g',hg',hv'⟩ := k.2.2 i hi j
  have e : g = g' := Subtype.ext (hg.trans hg'.symm)
  exact (hv v).symm.trans ((congrArg v.val e).trans (hv' v))

open FiniteRegularityData QuotientBundles
open scoped ContDiff

/-- Evaluate a coordinate derivative on intrinsic tangent vectors. The
smooth representative can differ from the differentiable extension. -/
lemma coordinateGerms (x : M) (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) (g : M → Euclidean r)
    (hg : FrameData.VectorSmoothAt S.smoothStructure.val g x)
    (L : Euclidean m →L[ℝ] Euclidean r) (hl : HasCoordinateDerivative c g x L)
    (j : Fin r) :
    ∃ G : SmoothGerm S x, G.val = Germ.ofFun (fun y => g y j) ∧
      ∀ v : TangentSpace S x, v.val G = L (coordinateDerivationEquiv S x c hc hx v) j := by
  obtain ⟨U,ho,hu,F,hF,he⟩ := hg.2 c hc hx
  have df := ((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have eq := FiniteRegularity.extension_independence c g x hx _ L ⟨F,df,he⟩ hl
  let π : Euclidean r →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have H : ∃ V, IsOpen V ∧ (c x).val ∈ V ∧ ContDiffOn ℝ ∞ (π ∘ F) V :=
    ⟨U,ho,hu,π.contDiff.comp_contDiffOn hF⟩
  refine ⟨germOfChart S x c hc hx _ H, Germ.coe_eq.mpr ?_,?_⟩
  · filter_upwards [he] with y hy
    exact congrFun hy j
  intro v
  rw [derivation_coordinate_formula S x c hc hx v _ (π ∘ F) ⟨H,rfl⟩,
    (π.hasFDerivAt.comp _ df).fderiv,eq]
  let w := coordinateDerivationEquiv S x c hc hx v
  have hw := (Pi.basisFun ℝ (Fin m)).sum_repr w
  have h := congrArg (π.comp L) hw
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at h
  exact h

section
variable {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (D : BundleData.SmoothVectorBundle S r M E) (s : ∀ x, E x)

lemma frameDerivative {x : M} (hz : s x = 0) (c : ModelChart m a M)
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (i k : M) (hi : x ∈ D.baseSet i) (hk : x ∈ D.baseSet k)
    (L : Euclidean m →L[ℝ] Euclidean r)
    (hl : HasCoordinateDerivative c (fun y => (D.trivialization i ⟨y,s y⟩).2) x L) :
    HasCoordinateDerivative c (fun y => (D.trivialization k ⟨y,s y⟩).2) x
      ((bundleTransitionOperator D i k x).comp L) := by
  obtain ⟨F,hF,he⟩ := hl
  obtain ⟨U,ho,hu,A,hA,ha⟩ := (bundleTransitionOperator_smooth D i k x hi hk).2 c hc hx
  have df := ((hA.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hf : F (c x).val = 0 :=
    he.self_of_nhds.trans ((congrArg (D.fiberCoordinates i x hi) hz).trans (map_zero _))
  refine ⟨fun z => A z (F z),?_,?_⟩
  · have h := df.clm_apply hF
    convert h using 1
    ext v : 1
    simp [hf,show A (c x).val = _ from ha.self_of_nhds]
  · have op (j : M) : IsOpen (D.baseSet j) :=
      D.trivialization_baseSet j ▸ (D.trivialization j).open_baseSet
    filter_upwards [he,ha,(op i).mem_nhds hi,(op k).mem_nhds hk] with y hy ha' hi' hk'
    rw [ha',hy,bundleTransitionOperator_apply D i k y hi' hk']
    exact congrArg (D.fiberCoordinates k y hk') ((D.fiberCoordinates i y hi').symm_apply_apply _)
end

/-- At a regular zero the differential in any witnessing frame induces a
single bijection into the actual quotient. -/
lemma existsDerivative
    (hp : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (x : M) (hz : p.val x = 0) : ∃ L, IsZeroDerivative B p x L := by
  let := (normal B).topology
  let D := (normal B).bundle
  obtain ⟨i,hi,c,hc,hx,F,hF,he,hs⟩ := hp x hz
  let A := fderiv ℝ F (c x).val
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [ModelData.Euclidean])).mpr hs
  let P := coordinateDerivationEquiv S x c hc hx
  let J := D.fiberCoordinates i x hi
  let L := (P.trans (LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hs⟩)).trans J.symm
  refine ⟨L.toLinearMap,hz,L.bijective,?_⟩
  intro k hk j
  have hd := frameDerivative D p.val hz c hc hx i k hi hk A
    ⟨F,(hF.differentiableAt (by simp)).hasFDerivAt,he⟩
  obtain ⟨G,hG,hv⟩ := coordinateGerms x c hc hx _ (p.property k x hk) _ hd j
  refine ⟨G,hG,fun v => (hv v).trans ?_⟩
  exact congrFun (bundleTransitionOperator_apply D i k x hi hk (A (P v))) j

open OrientationData OrientationResults Module in
lemma positiveBasis {n : ℕ} {b : ModelKind} {X : Type u} [TopologicalSpace X]
    (R : Manifold n b X) (hn : 2 ≤ n) (x : X) (t : DeterminantRay R x) :
    ∃ e : Basis (Fin n) ℝ (TangentSpace R x), IsPositive t (exteriorPower.ιMulti ℝ n e) := by
  obtain ⟨c,hc,hx⟩ := R.smoothStructure.property.1.1 x
  let e := (Pi.basisFun ℝ (Fin n)).map (coordinateDerivationEquiv R x c hc hx).symm
  have ne : exteriorPower.ιMulti ℝ n e ≠ 0 := by
    rw [← top_exterior_basis (V := TangentSpace R x) e]
    exact Module.Basis.ne_zero _ _
  rcases determinant_ray_eq_or_neg R x t (rayOfNeZero ℝ _ ne) with h|h
  · exact ⟨e,ne,h.symm⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨e.reindex (Equiv.swap i j),?_⟩
  rw [Module.Basis.coe_reindex, Equiv.symm_swap, AlternatingMap.map_swap _ _ hij]
  exact ⟨neg_ne_zero.mpr ne, h.symm⟩

private lemma packageSign {V W U : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (A : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] U) (hq : Function.Surjective Q)
    (P : (V →ₗ[ℝ] U) → Prop) (hd : ∃ D, P D)
    (b : Module.Basis (Fin m) ℝ V)
    (E : Module.Basis (Fin (m+m)) ℝ W → Prop) (he : ∃ e, E e) :
    ∃ s : ℝ, ∃ (D : V →ₗ[ℝ] U) (L : V →ₗ[ℝ] W) (p : Module.Basis (Fin m) ℝ V)
      (e : Module.Basis (Fin (m+m)) ℝ W),
      P D ∧ Q.comp L = D ∧ E e ∧
      zeroSign (e.reindex finSumFinEquiv.symm) p A L = s := by
  obtain ⟨D,hD⟩ := hd
  obtain ⟨L,hL⟩ := NormalFrame.liftExists b Q hq D
  obtain ⟨e,hE⟩ := he
  exact ⟨_,D,L,b,e,hD,hL,hE,rfl⟩

open Module OrientationData OrientationResults Matrix
section
variable {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma determinantPositive {n : ℕ} (e b : Basis (Fin n) ℝ W)
    (t : Module.Ray ℝ (⋀[ℝ]^n W))
    (he : IsPositive t (exteriorPower.ιMulti ℝ n e))
    (hb : IsPositive t (exteriorPower.ιMulti ℝ n b)) : 0 < e.det b := by
  obtain ⟨h,rfl⟩ := he
  obtain ⟨c,hc,eq⟩ := (positive_iff_pos_smul _ h _).mp hb
  have f := congrArg (exteriorPower.alternatingMapLinearEquiv e.det) eq
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self,smul_eq_mul,mul_one] at f
  exact f.symm ▸ hc

end

private lemma uniquePackage {V W U : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (A : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] U)
    (P : (V →ₗ[ℝ] U) → Prop) (hd : ∀ {D D'}, P D → P D' → D = D')
    (hq : ∀ L K : V →ₗ[ℝ] W, Q.comp L = Q.comp K →
      (LinearMap.range A).mkQ.comp L = (LinearMap.range A).mkQ.comp K)
    (t : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) :
    let H := fun s : ℝ => ∃ (D : V →ₗ[ℝ] U) (L : V →ₗ[ℝ] W) (p : Module.Basis (Fin m) ℝ V)
      (e : Module.Basis (Fin (m+m)) ℝ W),
      P D ∧ Q.comp L = D ∧ IsPositive t (exteriorPower.ιMulti ℝ (m+m) e) ∧
      zeroSign (e.reindex finSumFinEquiv.symm) p A L = s
    ∀ {s r}, H s → H r → s = r := by
  intro H s r hs hr
  obtain ⟨D,L,b,e,hD,hl,he,rfl⟩ := hs
  obtain ⟨D',L',b',e',hD',hl',he',rfl⟩ := hr
  have hpos := determinantPositive e e' t he he'
  rw [NormalFrame.ambientChange e e' b A L, Real.sign_of_pos hpos, one_mul]
  exact DDoubles.independent _ b b' A L L' (hq _ _ (hl.trans ((hd hD hD').trans hl'.symm)))

private lemma familySigns {X : Type u} {V W : X → Type u}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    (A : ∀ x, V x →ₗ[ℝ] W x) (x : X)
    (P : (V x →ₗ[ℝ] QuotientData.QuotientFiber (E := W) (fun y => LinearMap.range (A y)) x) → Prop)
    (t : Module.Ray ℝ (⋀[ℝ]^(m+m) (W x))) :
    let H := fun s : ℝ => ∃ (D : V x →ₗ[ℝ] QuotientData.QuotientFiber (E := W)
        (fun y => LinearMap.range (A y)) x)
      (L : V x →ₗ[ℝ] W x) (p : Basis (Fin m) ℝ (V x)) (e : Basis (Fin (m+m)) ℝ (W x)),
      P D ∧ (QuotientData.quotientProjection (E := W)
        (fun y => LinearMap.range (A y)) x).comp L = D ∧
      IsPositive t (exteriorPower.ιMulti ℝ (m+m) e) ∧
      zeroSign (e.reindex finSumFinEquiv.symm) p (A x) L = s
    ((∃ D, P D) → Basis (Fin m) ℝ (V x) →
      (∃ e : Basis (Fin (m+m)) ℝ (W x), IsPositive t (exteriorPower.ιMulti ℝ (m+m) e)) →
      ∃ s, H s) ∧
    ((∀ {D D'}, P D → P D' → D = D') → ∀ {s r}, H s → H r → s = r) := by
  intro H
  let Q := QuotientData.quotientProjection (E := W) (fun y => LinearMap.range (A y)) x
  constructor
  · intro hd b he
    exact packageSign (m := m) (A x) Q (Submodule.mkQ_surjective _) P hd b
      (fun e => IsPositive t (exteriorPower.ιMulti ℝ (m+m) e)) he
  · intro hd
    exact uniquePackage (m := m) (A x) Q P hd (fun _ _ h => h) t

lemma existsSign (hm : 2 ≤ m)
    (hp : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (x : M) (hz : p.val x = 0) : ∃ s, HasZeroSign B o p x s := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  let b := (Pi.basisFun ℝ (Fin m)).map (coordinateDerivationEquiv S x c hc hx).symm
  have h := familySigns (m := m) (V := TangentData.TangentSpace S)
    (W := fun y => TangentData.TangentSpace T (f y)) B.differential x
  have hh := h (IsZeroDerivative B p x) (o.val (f x))
  exact hh.1 (existsDerivative B p hp x hz) b
    (positiveBasis T (hm.trans (Nat.le_add_right m m)) (f x) (o.val (f x)))

lemma sign_unique {x : M} {s t : ℝ} (hs : HasZeroSign B o p x s)
    (ht : HasZeroSign B o p x t) : s = t := by
  have h := familySigns (m := m) (V := TangentData.TangentSpace S)
    (W := fun y => TangentData.TangentSpace T (f y)) B.differential x
  have hh := h (IsZeroDerivative B p x) (o.val (f x))
  exact hh.2 (fun h k => derivative_unique B p h k) hs ht


private lemma frameUnit {X : Type u} {V W : X → Type u}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    (A : ∀ x, V x →ₗ[ℝ] W x) (x : X)
    (D : V x →ₗ[ℝ] QuotientData.QuotientFiber (E := W) (fun y => LinearMap.range (A y)) x)
    (L : V x →ₗ[ℝ] W x) (b : Basis (Fin m) ℝ (V x))
    (e : Basis (Fin m ⊕ Fin m) ℝ (W x))
    (ha : Function.Injective (A x)) (h : Function.Bijective D)
    (hl : (QuotientData.quotientProjection (E := W)
      (fun y => LinearMap.range (A y)) x).comp L = D) :
    zeroSign e b (A x) L = 1 ∨ zeroSign e b (A x) L = -1 := by
  subst D
  exact (NormalFrame.zeroUnit b (A x) L e ha h).symm

lemma sign_unit {x : M} {s : ℝ} (hs : HasZeroSign B o p x s) : s = 1 ∨ s = -1 := by
  obtain ⟨D,L,b,e,hd,hl,_,rfl⟩ := hs
  have h := frameUnit (m := m) (V := TangentData.TangentSpace S)
    (W := fun y => TangentData.TangentSpace T (f y)) B.differential x
  exact h D L b (e.reindex finSumFinEquiv.symm) (B.injective x) hd.2.1 hl

lemma sum_unique {s t : ℝ} (hs : HasSum B o p s) (ht : HasSum B o p t) : s = t := by
  obtain ⟨Z,g,hZ,hg,rfl⟩ := hs
  obtain ⟨Y,k,hY,hk,rfl⟩ := ht
  have eq : Z = Y := Finset.ext fun x => (hZ x).trans (hY x).symm
  subst Y
  exact Finset.sum_congr rfl fun x hx => sign_unique B o p (hg x hx) (hk x hx)

lemma sum_existsUnique [CompactSpace M] (hm : 2 ≤ m)
    (hp : letI := (normal B).topology; Regular (normal B).bundle p.val) :
    ∃! t, HasSum B o p t := by
  obtain ⟨t,ht⟩ := hasSum_of_signs B o p hp (existsSign B o p hm hp)
  exact ⟨t,ht,fun _ h => sum_unique B o p h ht⟩

/-- The boundary comparison reduces to oriented interval charts and the
two local determinant identities on the collars. -/
def OrientedTrack (q : BundleDefs.NormalSection B) (H : ℝ → ∀ x, BundleDefs.NormalFiber B x) :
    Prop :=
  ∃ R L : track H → Filter (track H), Curve.DirectedCharts R L ∧ Curve.DirectedCharts L R ∧
    (∀ z : track H, z.val.1 = 0 → HasZeroSign B o p z.val.2 (-Curve.weight R L z)) ∧
    (∀ z : track H, z.val.1 = 1 → HasZeroSign B o q z.val.2 (Curve.weight R L z)) ∧
    ∀ z : track H, z.val.1 ≠ 0 → z.val.1 ≠ 1 → Curve.weight R L z = 0

lemma boundary_of_charts (q : BundleDefs.NormalSection B)
    (H : ℝ → ∀ x, BundleDefs.NormalFiber B x)
    (rel : letI := (normal B).topology; Relative (normal B).bundle p.val q.val H)
    (compact : IsCompact (track H)) (ho : OrientedTrack B o p q H)
    {s t : ℝ} (hs : HasSum B o p s) (ht : HasSum B o q t) : t - s = 0 := by
  classical
  have := S.topologicalManifold.hausdorff
  have := isCompact_iff_compactSpace.mp compact
  obtain ⟨R,L,hR,hL,h0,h1,hint⟩ := ho
  obtain ⟨Z,g,hZ,hg,rfl⟩ := hs
  obtain ⟨Y,k,hY,hk,rfl⟩ := ht
  obtain ⟨δ,hδ,ha,hb⟩ := rel.2.1
  have eq0 := ha 0 hδ.le
  have eq1 := hb 1 (sub_le_self _ hδ.le)
  let i : Z → track H := fun x =>
    ⟨(0,x.val),⟨le_rfl,zero_le_one⟩,by change H 0 x.val = 0; rw [eq0]; exact (hZ _).mp x.property⟩
  let j : Y → track H := fun x =>
    ⟨(1,x.val),⟨zero_le_one,le_rfl⟩,by change H 1 x.val = 0; rw [eq1]; exact (hY _).mp x.property⟩
  let A := Z.attach.image i
  let C := Y.attach.image j
  have hd : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hz'
    exact one_ne_zero (congrArg (fun u : track H => u.val.1) he)
  have hsum := Curve.balance (Curve.localArcs hR) (Curve.localArcs hL) (A ∪ C)
  have bound (z : track H) (hz : z ∉ A ∪ C) : Curve.weight R L z = 0 := by
    apply hint
    · intro he
      have hm : z.val.2 ∈ Z := (hZ _).mpr (by rw [← eq0,← he]; exact z.property.2)
      exact hz (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨_,hm⟩,Finset.mem_attach _ _,Subtype.ext (Prod.ext he.symm rfl)⟩))
    · intro he
      have hm : z.val.2 ∈ Y := (hY _).mpr (by rw [← eq1,← he]; exact z.property.2)
      exact hz (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨_,hm⟩,Finset.mem_attach _ _,Subtype.ext (Prod.ext he.symm rfl)⟩))
  have first : ∑ z ∈ A, Curve.weight R L z = -∑ x ∈ Z, g x := by
    have inj : Function.Injective i := fun _ _ he =>
      Subtype.ext (congrArg (fun u : track H => u.val.2) he)
    rw [show A = Z.attach.image i from rfl,Finset.sum_image inj.injOn,← Finset.sum_attach Z g,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sign_unique B o p (hg _ x.property) (h0 (i x) rfl), neg_neg]
  have last : ∑ z ∈ C, Curve.weight R L z = ∑ x ∈ Y, k x := by
    have inj : Function.Injective j := fun _ _ he =>
      Subtype.ext (congrArg (fun u : track H => u.val.2) he)
    rw [show C = Y.attach.image j from rfl,Finset.sum_image inj.injOn,← Finset.sum_attach Y k]
    exact Finset.sum_congr rfl fun x _ => sign_unique B o q (h1 (j x) rfl) (hk _ x.property)
  specialize hsum bound
  rw [Finset.sum_union hd,first,last,add_comm,← sub_eq_add_neg] at hsum
  exact hsum

/-- Reduction to compatible oriented coordinates on the regular track. -/
lemma of_boundary_formula
    (hm : 2 ≤ m) (hc : IsClosedManifold S) (hf : IsSmoothImmersion S T f)
    (e : BundleOperationsData.TangentIndex T) (he : e.val.source = Set.univ) :
    letI := (normal B).topology
    let D := (normal B).bundle
    (∀ (p q : BundleDefs.NormalSection B) (H : ℝ → ∀ x, BundleDefs.NormalFiber B x),
      Relative D p.val q.val H → IsCompact (track H) →
      OrientedTrack B o p q H) →
    ∃ r : ℝ, (∀ p : BundleDefs.NormalSection B, Regular D p.val →
      ∀ t, HasSum B o p t ↔ t = r) ∧ (Odd m → r = 0) := by
  let := hc.1
  let := (normal B).topology
  let D := (normal B).bundle
  intro _ charts
  obtain ⟨⟨w,hw,hr,_⟩,interp⟩ := SectionResults.general S T f hm hc hf B e he
  let p : BundleDefs.NormalSection B := ⟨project B e he w,hw⟩
  obtain ⟨s,hs⟩ := (sum_existsUnique B o p hm hr).exists
  have same (q : BundleDefs.NormalSection B) (hq : Regular D q.val) (t : ℝ)
      (ht : HasSum B o q t) : t = s := by
    obtain ⟨u,ρ,v,_,_,_,_,rel⟩ := interp p q hr hq
    have hK := compactTrack D rel.1
    exact sub_eq_zero.mp (boundary_of_charts B o p q _ rel hK (charts p q _ rel hK) hs ht)
  refine ⟨s,fun q hq t => ⟨same q hq t,?_⟩,?_⟩
  · intro ht
    obtain ⟨r,hr'⟩ := (sum_existsUnique B o q hm hq).exists
    rw [ht, ← same q hq r hr']
    exact hr'
  · intro odd
    have h := same (opposite B p) (regularNeg D p.val hr) (-s) (sumNeg B o p odd hs)
    linarith

end JointTopology.NormalIndex
namespace JointTopology.NormalIndex.Curve
open Filter Topology Set
universe u
variable {X : Type u} [TopologicalSpace X]

def SmallIntervals (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCompact K ∧ IsPreconnected K

def up (u : X → ℝ) (x : X) := 𝓝[{y | u x < u y}] x
def down (u : X → ℝ) (x : X) := 𝓝[{y | u y < u x}] x

lemma up_neg (u : X → ℝ) : up (-u) = down u := by
  funext x
  simp [up,down]
lemma down_neg (u : X → ℝ) : down (-u) = up u := by
  funext x
  simp [up,down]

private lemma sides {U : Set X} (hu : IsOpen U) {u : X → ℝ} (hc : ContinuousOn u U)
    (hi : InjOn u U) {I : Set ℝ} {g : ℝ → X} (hg : ContinuousOn g I)
    (he : ∀ t ∈ I, g t ∈ U ∧ u (g t) = t)
    {s : ℝ} (hs : s ∈ I) (D : Set ℝ) (hd : I ∈ 𝓝[D] s) :
    𝓝[u ⁻¹' D] (g s) = map g (𝓝[D] s) := by
  have ht : Tendsto u (𝓝[u ⁻¹' D] (g s)) (𝓝[D] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, self_mem_nhdsWithin⟩
    have h := (hc.continuousAt (hu.mem_nhds (he s hs).1)).tendsto
    rw [(he s hs).2] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · have hl : g ∘ u =ᶠ[𝓝[u ⁻¹' D] (g s)] id := by
      filter_upwards [ht hd,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (he s hs).1)] with y hy hy'
      exact hi (he _ hy).1 hy' (he _ hy).2
    have h := map_mono (m := g) ht
    rw [map_map,map_congr hl,Filter.map_id] at h
    exact h
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hg s hs).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hd)),?_⟩
    filter_upwards [hd,self_mem_nhdsWithin] with t ht' htd
    exact show u (g t) ∈ D from (he t ht').2.symm ▸ htd

lemma directed_of_axes (small : SmallIntervals X) (R L : X → Filter X)
    (axes : ∀ x, ∃ (u : X → ℝ) (U : Set X), IsOpen U ∧ x ∈ U ∧ ContinuousOn u U ∧
      InjOn u U ∧ ∀ y ∈ U, R y = up u y ∧ L y = down u y) :
    DirectedCharts R L := by
  intro x
  obtain ⟨u,U,ho,hx,hc,hi,hr⟩ := axes x
  obtain ⟨K,hk,ks,hcomp,hconn⟩ := small x U (ho.mem_nhds hx)
  have hcK := hc.mono ks
  have cp := hcomp.image_of_continuousOn hcK
  have ne := (Filter.nonempty_of_mem hk).image u
  obtain ⟨a,ha⟩ := cp.exists_isLeast ne
  obtain ⟨b,hb⟩ := cp.exists_isGreatest ne
  have sub := (hconn.image u hcK).ordConnected.out ha.1 hb.1
  let : Nonempty K := ⟨⟨x,mem_of_mem_nhds hk⟩⟩
  let := isCompact_iff_compactSpace.mp hcomp
  let f := K.domRestrict u
  have emb := ((continuousOn_iff_continuous_domRestrict.mp hcK).isClosedEmbedding
    (fun y z e => Subtype.ext (hi (ks y.property) (ks z.property) e))).isEmbedding
  let v := Function.invFun f
  let g := fun t => (v t).val
  have eq (t) (ht : t ∈ Icc a b) : f (v t) = t := by
    apply Function.invFun_eq
    obtain ⟨y,hy,he⟩ := sub ht
    exact ⟨⟨y,hy⟩,he⟩
  have hv : ContinuousOn v (Icc a b) :=
    emb.continuousOn_iff.mpr (continuousOn_id.congr eq)
  have hg : ContinuousOn g (Icc a b) := continuous_subtype_val.comp_continuousOn hv
  have he (t) (ht : t ∈ Icc a b) : g t ∈ U ∧ u (g t) = t := ⟨ks (v t).property,eq t ht⟩
  have lk (y) (hy : y ∈ K) : u y ∈ Icc a b :=
    ⟨ha.2 (mem_image_of_mem u hy), hb.2 (mem_image_of_mem u hy)⟩
  refine ⟨interior K,interior_mem_nhds.mpr hk,g,a,b,hg,?_,?_,?_,?_,?_⟩
  · exact fun s hs t ht e => (he s hs).2.symm.trans ((congrArg u e).trans (he t ht).2)
  · intro s t h1 _ h2
    have eq' : g '' Ioo s t = U ∩ u ⁻¹' Ioo s t := by
      have hsub : Ioo s t ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc h1 h2)
      ext y
      constructor
      · rintro ⟨r,hr',rfl⟩
        exact ⟨(he r (hsub hr')).1,show u (g r) ∈ Ioo s t by rwa [(he r (hsub hr')).2]⟩
      · rintro ⟨hy,hr'⟩
        exact ⟨u y,hr',hi (he _ (hsub hr')).1 hy (he _ (hsub hr')).2⟩
    rw [eq']
    exact hc.isOpen_inter_preimage ho isOpen_Ioo
  · intro t ht
    have h : t ∈ Icc a b := Ico_subset_Icc_self ht
    rw [(hr _ (he t h).1).1, up, (he t h).2]
    exact sides ho hc hi hg he h (Ioi t) (mem_of_superset (Ioo_mem_nhdsGT ht.2)
      fun _ h' => ⟨ht.1.trans h'.1.le,h'.2.le⟩)
  · intro t ht
    have h : t ∈ Icc a b := Ioc_subset_Icc_self ht
    rw [(hr _ (he t h).1).2, down, (he t h).2]
    exact sides ho hc hi hg he h (Iio t) (mem_of_superset (Ioo_mem_nhdsLT ht.1)
      fun _ h' => ⟨h'.1.le,h'.2.le.trans ht.2⟩)
  · intro y hy hy'
    have hyK := interior_subset hy
    rw [(hr y (ks hyK)).1,up] at hy'
    have := hy'
    obtain ⟨z,hz,hl⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy))
        (self_mem_nhdsWithin (a := y) (s := {z | u y < u z})))
    exact ⟨u y,⟨(lk y hyK).1, lt_of_lt_of_le hl (lk z hz).2⟩,
      hi (he _ (lk y hyK)).1 (ks hyK) (he _ (lk y hyK)).2⟩

/-- A real parameter and local inverse, with an interval restriction at ends. -/
structure Axis (x : X) (u : X → ℝ) (J : Set ℝ) : Prop where
  coord : ∃ U ∈ 𝓝 x, ContinuousOn u U ∧ InjOn u U
  domain : ∀ᶠ y in 𝓝 x, u y ∈ J
  path : ∃ g : ℝ → X, g (u x) = x ∧ ∀ᶠ t in 𝓝[J] (u x), ContinuousWithinAt g J t ∧ u (g t) = t

variable {x : X} {u : X → ℝ} {J : Set ℝ}

lemma Axis.small (h : Axis x u J) (hj : IsClosed J) (ho : J.OrdConnected)
    (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCompact K ∧ IsPreconnected K := by
  obtain ⟨V,hv,hc,hi⟩ := h.coord
  obtain ⟨g,hx,hg⟩ := h.path
  have hxJ := h.domain.self_of_nhds
  have ht : Tendsto g (𝓝[J] (u x)) (𝓝 x) := by simpa only [hx] using (hg.self_of_nhdsWithin hxJ).1.tendsto
  obtain ⟨W,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hg.and (ht.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U ∩ V from inter_mem hu hv)))
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
  let a := u x - ε
  let b := u x + ε
  have ha : a < u x := sub_lt_self _ hε
  have hb : u x < b := lt_add_of_pos_right _ hε
  have hw' : Icc a b ⊆ W := by simpa only [Real.closedBall_eq_Icc] using hball
  let I := Icc a b ∩ J
  have hI : I ⊆ W ∩ J := fun _ h' => ⟨hw' h'.1,h'.2⟩
  have hgc : ContinuousOn g I := fun t ht' =>
    ((hsub (hI ht')).1.1).mono inter_subset_right
  refine ⟨g '' I,?_,?_,((isCompact_Icc.inter_right hj).image_of_continuousOn hgc),
    (ordConnected_Icc.inter ho).isPreconnected.image _ hgc⟩
  · filter_upwards [hv,h.domain,(hc.continuousAt hv).preimage_mem_nhds (Icc_mem_nhds ha hb)]
      with y hy hyJ hyI
    have hy' : u y ∈ I := ⟨hyI,hyJ⟩
    have hh := hsub (hI hy')
    exact ⟨u y, hy', hi hh.2.2 hy hh.1.2⟩
  · rintro _ ⟨t,ht',rfl⟩
    exact (hsub (hI ht')).2.1

lemma Axis.side (h : Axis x u J) (D : Set ℝ) (hd : J ∈ 𝓝[D] (u x))
    [NeBot (𝓝[D] (u x))] : NeBot (𝓝[u ⁻¹' D] x) := by
  obtain ⟨g,hx,hg⟩ := h.path
  have ht : Tendsto g (𝓝[J] (u x)) (𝓝 x) := by
    simpa only [hx] using (hg.self_of_nhdsWithin h.domain.self_of_nhds).1.tendsto
  have le : 𝓝[D] (u x) ≤ 𝓝[J] (u x) := nhdsWithin_le_iff.mpr hd
  apply Tendsto.neBot (f := g) (x := 𝓝[D] (u x))
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left le,?_⟩
  filter_upwards [hg.filter_mono le, self_mem_nhdsWithin] with t he ht'
  exact show u (g t) ∈ D by rwa [he.2]

lemma Axis.full (h : Axis x u univ) : NeBot (up u x) ∧ NeBot (down u x) :=
  ⟨h.side (Ioi (u x)) univ_mem,h.side (Iio (u x)) univ_mem⟩

/-- Sign consistency of coordinates is only needed as a germ. -/
def Consistent (u : X → X → ℝ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, up (u y) y = up (u x) y ∧ down (u y) y = down (u x) y

lemma axes_of_consistent (small : SmallIntervals X) (u : X → X → ℝ)
    (hc : ∀ x, ∃ U ∈ 𝓝 x, ContinuousOn (u x) U ∧ InjOn (u x) U)
    (h : Consistent u) :
    DirectedCharts (fun x => up (u x) x) (fun x => down (u x) x) := by
  apply directed_of_axes small
  intro x
  obtain ⟨U,hu,he,hi⟩ := hc x
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hu (h x))
  exact ⟨u x,V,ho,hx,he.mono (hv.trans inter_subset_left),
    hi.mono (hv.trans inter_subset_left),fun _ hy => (hv hy).2⟩

lemma axis_of_inverse {Y : Type u} [TopologicalSpace Y] {Z : Set Y} (x : Z)
    (v : Y → ℝ) (g : ℝ → Y) (J : Set ℝ)
    (hc : ∀ᶠ y in 𝓝 x.val, ContinuousAt v y)
    (hl : ∀ᶠ y in 𝓝 x, g (v y.val) = y.val)
    (hd : ∀ᶠ y in 𝓝 x, v y.val ∈ J)
    (hr : ∀ᶠ t in 𝓝[J] (v x.val), ContinuousAt g t ∧ g t ∈ Z ∧ v (g t) = t) :
    Axis x (fun y => v y.val) J := by
  classical
  let w : ℝ → Z := fun t => if h : g t ∈ Z then ⟨g t,h⟩ else x
  have ew (t) (h : g t ∈ Z) : (w t).val = g t := by simp [w,h]
  have h0 := hl.self_of_nhds
  have eq : Subtype.val ∘ w =ᶠ[𝓝[J] (v x.val)] g :=
    hr.mono fun t ht => ew _ ht.2.1
  refine ⟨?_,hd,w,Subtype.ext ((ew _ (h0.symm ▸ x.property)).trans h0),?_⟩
  · have h := hl.and ((continuous_subtype_val.tendsto x).eventually hc)
    obtain ⟨U,hu,he⟩ := h.exists_mem
    refine ⟨U,hu,fun y hy => ((he _ hy).2.comp continuous_subtype_val.continuousAt).continuousWithinAt,?_⟩
    intro y hy z hz e
    exact Subtype.ext ((he y hy).1.symm.trans ((congrArg g e).trans (he z hz).1))
  · filter_upwards [hr,eventually_eventually_nhdsWithin.mpr eq] with t ht he
    exact ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff.mpr
      (ht.1.continuousWithinAt.congr_of_eventuallyEq he (ew _ ht.2.1)),
      (congrArg v (ew _ ht.2.1)).trans ht.2.2⟩
end JointTopology.NormalIndex.Curve

namespace JointTopology.NormalIndex
open SmoothManifolds SectionData Filter Topology Set
open scoped ContDiff
universe u
variable {m r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M}

/-- Complete a regular equation of codimension one to an invertible system. -/
lemma transverseParameter (D : ℝ × Euclidean m →L[ℝ] Euclidean r)
    (hr : m = r) (hd : Function.Surjective D) :
    ∃ l : ℝ × Euclidean m →L[ℝ] ℝ, Function.Bijective (l.prod D) := by
  have hn : ¬Function.Injective D := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) hi
    simp [Module.finrank_prod,← hr] at h
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,hxy,hn⟩ := hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hn)
  let L := l.toContinuousLinearMap
  have hs : Function.Surjective (L.prod D) := by
    rintro ⟨s,w⟩
    obtain ⟨v,hv⟩ := hd w
    refine ⟨v + (s - L v) • (x-y),?_⟩
    have hL : L (x-y) = 1 := hl
    have hD : D (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    rw [ContinuousLinearMap.prod_apply]
    simp [hL,hD,hv]
  refine ⟨L,?_,hs⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod D).toLinearMap) (by rw [hr])).mpr hs

/-- The product chart on the time axis and a boundaryless source. -/
def spaceTime (c : ModelChart m a M) (z : ℝ × M) : ℝ × Euclidean m :=
  (z.1,(c z.2).val)

lemma spaceTimeInverse (hc : IsBoundaryless S) (c : ModelChart m a M)
    (h : c ∈ S.smoothStructure.val) (z : ℝ × M) (hz : z.2 ∈ c.source) :
    (∀ᶠ y in 𝓝 z, ContinuousAt (spaceTime c) y) ∧
    ∃ w : ℝ × Euclidean m → ℝ × M,
      (∀ᶠ y in 𝓝 z, w (spaceTime c y) = y) ∧
      ∀ᶠ v in 𝓝 (spaceTime c z), ContinuousAt w v ∧ spaceTime c (w v) = v := by
  classical
  have hn : (c z.2).val ∈ interior (modelSet m a) := by
    by_contra h'
    have hb : z.2 ∈ JointTopology.boundary S :=
      ⟨c,h,hz,(mem_modelFace_iff_not_mem_interior _).mpr h'⟩
    rw [hc] at hb
    exact hb
  let j : Euclidean m → ModelSpace m a :=
    fun v => if hv : v ∈ modelSet m a then ⟨v,hv⟩ else c z.2
  have hj (v) (hv : v ∈ modelSet m a) : (j v).val = v := by simp [j,hv]
  have he : Subtype.val ∘ j =ᶠ[𝓝 (c z.2).val] id :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hn) hj
  have ht : ∀ᶠ v in 𝓝 (c z.2).val, ContinuousAt j v ∧ j v ∈ c.target ∧ (j v).val = v := by
    have hjc : ∀ᶠ v in 𝓝 (c z.2).val, ContinuousAt j v :=
      he.eventuallyEq_nhds.mono fun v hv =>
        IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (continuousAt_id.congr hv.symm)
    have ht : j (c z.2).val ∈ c.target := by
      rw [show j (c z.2).val = c z.2 from Subtype.ext he.self_of_nhds]
      exact c.map_source hz
    filter_upwards [hjc,hjc.self_of_nhds.preimage_mem_nhds (c.open_target.mem_nhds ht),he] with v hv hvt hev
    exact ⟨hv,hvt,hev⟩
  have hs : ∀ᶠ y in 𝓝 z, y.2 ∈ c.source :=
    continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz)
  refine ⟨?_,fun v => (v.1,c.symm (j v.2)),?_,?_⟩
  · filter_upwards [hs] with y hy
    exact continuousAt_fst.prodMk
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hy).comp continuousAt_snd))
  · filter_upwards [hs] with y hy
    change (y.1,c.symm (j (c y.2).val)) = y
    rw [show j (c y.2).val = c y.2 from Subtype.ext (hj _ (c y.2).property),c.left_inv hy]
  · filter_upwards [(continuous_snd.tendsto (spaceTime c z)).eventually ht] with v hv
    refine ⟨continuousAt_fst.prodMk ((c.symm.continuousAt hv.2.1).comp (f := fun p : ℝ × Euclidean m => j p.2)
      (hv.1.comp continuousAt_snd)),?_⟩
    exact Prod.ext rfl ((congrArg Subtype.val (c.right_inv hv.2.1)).trans hv.2.2)

lemma interiorAxis (hc : IsBoundaryless S) {Z : Set (ℝ × M)} (z : Z)
    (c : ModelChart m a M) (h : c ∈ S.smoothStructure.val) (hz : z.val.2 ∈ c.source)
    (F : ℝ × Euclidean m → Euclidean r)
    (hf : ContDiffAt ℝ ∞ F (spaceTime c z.val))
    (he : ∀ᶠ y in 𝓝 z.val, y ∈ Z ↔ F (spaceTime c y) = 0)
    (l : ℝ × Euclidean m →L[ℝ] ℝ)
    (hb : Function.Bijective (l.prod (fderiv ℝ F (spaceTime c z.val)))) :
    Curve.Axis z (fun y => l (spaceTime c y.val)) univ := by
  let k := spaceTime c
  let x := k z.val
  obtain ⟨hct,w,hw,hw'⟩ := spaceTimeInverse hc c h z.val hz
  let G := fun y => (l y,F y)
  let e := (LinearEquiv.ofBijective (l.prod (fderiv ℝ F x)).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt G (e : _ →L[ℝ] _) x :=
    l.hasStrictFDerivAt.prodMk (hf.hasStrictFDerivAt (by simp))
  let g := hd.toOpenPartialHomeomorph G
  have hx : x ∈ g.source := hd.mem_toOpenPartialHomeomorph_source
  have hf0 : F x = 0 := he.self_of_nhds.mp z.property
  let a := fun t : ℝ => (t,(0 : Euclidean r))
  have ha : Continuous a := continuous_id.prodMk continuous_const
  have heq : a (l x) = g x := Prod.ext rfl hf0.symm
  let j := g.symm ∘ a
  have hjx : j (l x) = x := by unfold j; rw [Function.comp_apply,heq,g.left_inv hx]
  have hm : a (l x) ∈ g.target := heq.symm ▸ g.map_source hx
  have hj : ContinuousAt j (l x) := (g.symm.continuousAt hm).comp ha.continuousAt
  have ht : Tendsto j (𝓝 (l x)) (𝓝 x) := by simpa only [hjx] using hj.tendsto
  have hwz : w x = z.val := hw.self_of_nhds
  have ht' : Tendsto (w ∘ j) (𝓝 (l x)) (𝓝 z.val) := by
    have h2 : Tendsto w (𝓝 x) (𝓝 z.val) := by
      rw [← hwz]
      exact hw'.self_of_nhds.1
    exact h2.comp ht
  refine Curve.axis_of_inverse z (fun y => l (k y)) (w ∘ j) univ ?_ ?_
    (Eventually.of_forall fun _ => trivial) ?_
  · exact hct.mono fun y hy => l.continuous.continuousAt.comp hy
  · have hsub := continuous_subtype_val.tendsto z
    have hmem : ∀ᶠ y in 𝓝 z.val, k y ∈ g.source :=
      hct.self_of_nhds.preimage_mem_nhds (g.open_source.mem_nhds hx)
    filter_upwards [hsub.eventually he,hsub.eventually hw,hsub.eventually hmem] with y hy hwy hy'
    have e' : a (l (k y.val)) = g (k y.val) := Prod.ext rfl (hy.mp y.property).symm
    change w (g.symm (a (l (k y.val)))) = _
    rw [e',g.left_inv hy']
    exact hwy
  · rw [nhdsWithin_univ]
    filter_upwards [ha.continuousAt.preimage_mem_nhds (g.open_target.mem_nhds hm),
      ht.eventually hw', ht'.eventually he] with t ht0 ht1 ht2
    have hgt : G (j t) = a t := g.right_inv ht0
    have hkj : k ((w ∘ j) t) = j t := ht1.2
    refine ⟨ht1.1.comp (f := j) ((g.symm.continuousAt ht0).comp ha.continuousAt),
      ht2.mpr ?_,?_⟩
    · exact (congrArg F hkj).trans (congrArg Prod.snd hgt)
    · exact (congrArg l hkj).trans (congrArg Prod.fst hgt)
end JointTopology.NormalIndex

namespace JointTopology.NormalIndex.Curve
open Filter Topology Set
universe u
variable {X : Type u} [TopologicalSpace X] {x : X} {v : X → ℝ}

/-- Local chart properties that are unchanged on reversing the parameter. -/
def AxisData (x : X) (v : X → ℝ) : Prop :=
  (∃ U ∈ 𝓝 x, ContinuousOn v U ∧ InjOn v U) ∧
  ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCompact K ∧ IsPreconnected K

lemma AxisData.neg (h : AxisData x v) : AxisData x (-v) := by
  obtain ⟨⟨U,hu,hc,hi⟩,hs⟩ := h
  exact ⟨⟨U,hu,hc.neg,fun _ ha _ hb he => hi ha hb (neg_injective he)⟩,hs⟩

def localWeight (v : X → ℝ) (x : X) := weight (up v) (down v) x

lemma localWeight_neg (v : X → ℝ) (x : X) : localWeight (-v) x = -localWeight v x := by
  unfold localWeight
  rw [up_neg,down_neg]
  simp only [weight,neg_sub]

lemma Axis.interior (h : Axis x v univ) : AxisData x v ∧ localWeight v x = 0 := by
  refine ⟨⟨h.coord,h.small isClosed_univ ordConnected_univ⟩,?_⟩
  simp [localWeight,weight,h.full.1,h.full.2]

lemma Axis.initial (h : Axis x v (Icc 0 1)) (hx : v x = 0) : localWeight v x = -1 := by
  have hr : NeBot (up v x) := h.side (Ioi (v x)) (by
    rw [hx]
    exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have hl : ¬NeBot (down v x) := by
    intro he
    have : NeBot (𝓝[{y | v y < v x}] x) := he
    obtain ⟨y,hy,hy'⟩ := Filter.nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (show {y | v y ∈ Icc 0 1} ∈ 𝓝 x from h.domain))
      (self_mem_nhdsWithin (a := x) (s := {y | v y < v x})))
    exact (not_lt_of_ge (hx.symm ▸ hy.1 : v x ≤ v y)) hy'
  simp [localWeight,weight,hr,hl]

lemma Axis.terminal (h : Axis x v (Icc 0 1)) (hx : v x = 1) : localWeight v x = 1 := by
  have hl : NeBot (down v x) := h.side (Iio (v x)) (by
    rw [hx]
    exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have hr : ¬NeBot (up v x) := by
    intro he
    have : NeBot (𝓝[{y | v x < v y}] x) := he
    obtain ⟨y,hy,hy'⟩ := Filter.nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (show {y | v y ∈ Icc 0 1} ∈ 𝓝 x from h.domain))
      (self_mem_nhdsWithin (a := x) (s := {y | v x < v y})))
    exact (not_lt_of_ge (hx.symm ▸ hy.2 : v y ≤ v x)) hy'
  simp [localWeight,weight,hr,hl]

lemma Axis.signedTime (h : Axis x v (Icc 0 1)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let w := fun y => s * v y
    AxisData x w ∧ (v x = 0 → -localWeight w x = s) ∧ (v x = 1 → localWeight w x = s) := by
  have hdata : AxisData x v := ⟨h.coord,h.small isClosed_Icc ordConnected_Icc⟩
  rcases hs with rfl | rfl
  · simp only [one_mul]
    exact ⟨hdata,fun hx => by rw [h.initial hx,neg_neg],h.terminal⟩
  · simp only [neg_one_mul]
    change AxisData x (-v) ∧ (v x = 0 → -localWeight (-v) x = -1) ∧
      (v x = 1 → localWeight (-v) x = -1)
    rw [localWeight_neg,neg_neg]
    exact ⟨hdata.neg,h.initial,fun hx => congrArg Neg.neg (h.terminal hx)⟩

lemma bothCharts (u : X → X → ℝ) (hd : ∀ x, AxisData x (u x)) (hc : Consistent u) :
    DirectedCharts (fun x => up (u x) x) (fun x => down (u x) x) ∧
    DirectedCharts (fun x => down (u x) x) (fun x => up (u x) x) := by
  have hs : SmallIntervals X := fun x => (hd x).2
  refine ⟨axes_of_consistent hs u (fun x => (hd x).1) hc,?_⟩
  have hneg : Consistent (fun x => -u x) := by
    intro x
    filter_upwards [hc x] with y hy
    simpa only [up_neg,down_neg] using hy.symm
  simpa only [up_neg,down_neg] using
    axes_of_consistent hs (fun x => -u x) (fun x => (hd x).neg.1) hneg
end JointTopology.NormalIndex.Curve

namespace JointTopology.NormalIndex
open SmoothManifolds SectionData DoubleData Curve Filter Topology Set
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
universe u
variable {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}

/-- Near an isolated zero on a constant collar only the time coordinate moves. -/
lemma timeAxis [T2Space M] {E : M → Type u} [∀ x, AddCommGroup (E x)]
    (H : ℝ → ∀ x, E x) (p : ∀ x, E x) (z : track H)
    (hfin : {x | p x = 0}.Finite) (hcoll : ∀ᶠ r in 𝓝 z.val.1, H r = p) :
    Axis z (fun y => y.val.1) (Icc 0 1) := by
  have hz : p z.val.2 = 0 := by rw [← hcoll.self_of_nhds]; exact z.property.2
  have hne : ({x | p x = 0} \ {z.val.2})ᶜ ∈ 𝓝 z.val.2 :=
    hfin.sdiff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  refine axis_of_inverse z Prod.fst (fun t => (t,z.val.2)) (Icc 0 1)
    (Eventually.of_forall fun _ => continuousAt_fst) ?_
    (Eventually.of_forall fun y => y.property.1) ?_
  · filter_upwards [((continuous_fst.comp continuous_subtype_val).tendsto z).eventually hcoll,
      ((continuous_snd.comp continuous_subtype_val).tendsto z).eventually hne] with y he hy
    have hzero : p y.val.2 = 0 := by rw [← he]; exact y.property.2
    refine Prod.ext rfl (Eq.symm ?_)
    by_contra h
    exact hy ⟨hzero,h⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hcoll] with t ht he
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt,⟨ht,?_⟩,rfl⟩
    change H t z.val.2 = 0
    rwa [he]

variable (B : BundleDefs.NormalBundle S T f) (o : DetData.SmoothOrientation T)
  (hm : 2 ≤ m) (hc : IsClosedManifold S) (hf : IsSmoothImmersion S T f)
  (e : BundleOperationsData.TangentIndex T) (he : e.val.source = univ)
  (H : ℝ → ∀ x, BundleDefs.NormalFiber B x)

include hm hc hf he

/-- In the interior, orient the parameter supplied by the implicit function
theorem using the determinant of the augmented equation. -/
lemma interiorCoordinate
    (cyl : letI := (normal B).topology; Cylinder (normal B).bundle H)
    (z : track H) (h0 : z.val.1 ≠ 0) (h1 : z.val.1 ≠ 1) :
    ∃ u : ℝ × M → ℝ, NormalFrame.PositiveAt B o H z.val u ∧
      AxisData z (fun y => u y.val) ∧ localWeight (fun y => u y.val) z = 0 := by
  let := (normal B).topology
  let D := (normal B).bundle
  obtain ⟨i,hi,c,hc',hx,F,hF,heq,hs⟩ := cyl z.val.1 z.property.1 z.val.2
  have hin : z.val.1 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne z.property.1.1 (Ne.symm h0), lt_of_le_of_ne z.property.1.2 h1⟩
  have ho : IsOpen (D.baseSet i) := D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
  have hz : ∀ᶠ y in 𝓝 z.val, y ∈ track H ↔ F (spaceTime c y) = 0 := by
    filter_upwards [heq,continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hin),
      continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hi)] with y hy ht hi'
    have ey : F (spaceTime c y) = D.fiberCoordinates i y.2 hi' (H y.1 y.2) := hy
    rw [ey,map_eq_zero_iff _ (D.fiberCoordinates i y.2 hi').injective]
    exact ⟨fun h => h.2,fun h => ⟨Ioo_subset_Icc_self ht,h⟩⟩
  obtain ⟨l,hl⟩ := transverseParameter (fderiv ℝ F (spaceTime c z.val)) (by omega)
    (hs z.property.2)
  have choice := (NormalFrame.trackOrder hm hc hf B e he o H cyl z.val z.property.1
    z.property.2).1 ⟨c,hc'⟩ i hx hi F hF heq l hl
  have ax := interiorAxis hc.2 z c hc' hx F hF hz l hl
  let u := fun y : ℝ × M => l (spaceTime c y)
  rcases choice with pos | neg
  · exact ⟨u,pos,ax.interior⟩
  · refine ⟨-u,neg,ax.interior.1.neg,?_⟩
    change localWeight (-(fun y : track H => l (spaceTime c y.val))) z = 0
    rw [localWeight_neg,ax.interior.2,neg_zero]

lemma consistentCoordinates
    (cyl : letI := (normal B).topology; Cylinder (normal B).bundle H)
    (u : track H → ℝ × M → ℝ) (hp : ∀ z, NormalFrame.PositiveAt B o H z.val (u z)) :
    Consistent (fun z y : track H => u z y.val) := by
  have ord := NormalFrame.trackOrder hm hc hf B e he o H cyl
  intro x
  have h := (ord x.val x.property.1 x.property.2).2.1 _ (hp x)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  have cmp := (ord y.val y.property.1 y.property.2).2.2 _ _ (hp y) (hy y.property.1 y.property.2)
  constructor <;> apply nhdsWithin_eq_iff_eventuallyEqSet.mpr <;> apply Filter.eventuallyEqSet_iff.mpr
  · filter_upwards [(continuous_subtype_val.tendsto y).eventually cmp] with w hw
    exact (hw w.property.1 w.property.2).1
  · filter_upwards [(continuous_subtype_val.tendsto y).eventually cmp] with w hw
    exact (hw w.property.1 w.property.2).2

open private finiteZeros from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral

/-- The determinant orientation selects signed time on a constant collar.
Its outgoing weight is the zero sign at time one and its negative at zero. -/
lemma collarCoordinate (p : BundleDefs.NormalSection B)
    (hp : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (z : track H) (hcoll : ∀ᶠ r in 𝓝 z.val.1, H r = p.val) :
    ∃ u : ℝ × M → ℝ, NormalFrame.PositiveAt B o H z.val u ∧
      AxisData z (fun y => u y.val) ∧
      (z.val.1 = 0 → HasZeroSign B o p z.val.2 (-localWeight (fun y => u y.val) z)) ∧
      (z.val.1 = 1 → HasZeroSign B o p z.val.2 (localWeight (fun y => u y.val) z)) := by
  let := (normal B).topology
  have := hc.1
  have := S.topologicalManifold.hausdorff
  have hz : p.val z.val.2 = 0 := by rw [← hcoll.self_of_nhds]; exact z.property.2
  obtain ⟨s,hs⟩ := existsSign B o p hm hp z.val.2 hz
  have hunit := sign_unit B o p hs
  have hpos := NormalFrame.collarSign hm hc hf B e he o p H z.val.1 z.val.2 s hs hunit hcoll
  have hfin := finiteZeros (normal B).bundle (by omega) p.val p.property hp
  obtain ⟨hd,h0,h1⟩ := (timeAxis H p.val z hfin hcoll).signedTime s hunit
  exact ⟨fun y => s * y.1,hpos,hd,fun h => (h0 h).symm ▸ hs,fun h => (h1 h).symm ▸ hs⟩

lemma orientedTrack (p q : BundleDefs.NormalSection B)
    (rel : letI := (normal B).topology; Relative (normal B).bundle p.val q.val H) :
    OrientedTrack B o p q H := by
  let := (normal B).topology
  obtain ⟨cyl,⟨δ,hδ,ha,hb⟩,hp,hq,_⟩ := rel
  rw [ha 0 hδ.le] at hp
  rw [hb 1 (sub_le_self _ hδ.le)] at hq
  have coord (z : track H) :
      ∃ u : ℝ × M → ℝ, NormalFrame.PositiveAt B o H z.val u ∧
        AxisData z (fun y => u y.val) ∧
        (z.val.1 = 0 → HasZeroSign B o p z.val.2 (-localWeight (fun y => u y.val) z)) ∧
        (z.val.1 = 1 → HasZeroSign B o q z.val.2 (localWeight (fun y => u y.val) z)) ∧
        (z.val.1 ≠ 0 → z.val.1 ≠ 1 → localWeight (fun y => u y.val) z = 0) := by
    by_cases h0 : z.val.1 = 0
    · have hcoll : ∀ᶠ r in 𝓝 z.val.1, H r = p.val := by
        rw [h0]
        filter_upwards [Iio_mem_nhds hδ] with r hr
        exact ha r (le_of_lt hr)
      obtain ⟨u,hu,hd,hs,_⟩ := collarCoordinate B o hm hc hf e he H p hp z hcoll
      exact ⟨u,hu,hd,hs,fun h => (zero_ne_one (h0.symm.trans h)).elim,fun h => (h h0).elim⟩
    by_cases h1 : z.val.1 = 1
    · have hcoll : ∀ᶠ r in 𝓝 z.val.1, H r = q.val := by
        rw [h1]
        filter_upwards [Ioi_mem_nhds (sub_lt_self (1:ℝ) hδ)] with r hr
        exact hb r (le_of_lt hr)
      obtain ⟨u,hu,hd,_,hs⟩ := collarCoordinate B o hm hc hf e he H q hq z hcoll
      exact ⟨u,hu,hd,fun h => (h0 h).elim,hs,fun _ h => (h h1).elim⟩
    obtain ⟨u,hu,hd,hw⟩ := interiorCoordinate B o hm hc hf e he H cyl z h0 h1
    exact ⟨u,hu,hd,fun h => (h0 h).elim,fun h => (h1 h).elim,fun _ _ => hw⟩
  choose u hu hd h0 h1 hi using coord
  let v := fun x y : track H => u x y.val
  have cons := consistentCoordinates B o hm hc hf e he H cyl u hu
  obtain ⟨hr,hl⟩ := bothCharts v hd cons
  exact ⟨fun x => up (v x) x,fun x => down (v x) x,hr,hl,h0,h1,hi⟩

omit hm hc hf he in
/-- The signed count of transverse normal zeros is independent of the
section, and vanishes in odd dimension. -/
theorem invariant : invariantType.{u} := by
  intro m a M N _ _ S T f hm hc hf B e he o
  exact of_boundary_formula B o hm hc hf e he
    (fun p q H rel _ => orientedTrack B o hm hc hf e he H p q rel)

end JointTopology.NormalIndex
