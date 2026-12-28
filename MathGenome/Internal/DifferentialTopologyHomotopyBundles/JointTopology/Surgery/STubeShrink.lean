import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace JointTopology.STubeShrink
open SmoothManifolds Bundle TubeData Filter Set
open scoped Topology
noncomputable section
universe u v w z l
variable {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : BundleMetricData.SmoothFiberMetric B)

theorem projCont (B : SmoothVectorBundle S r ι E) :
    Continuous (TotalSpace.proj (F := Euclidean r) (E := E)) :=
  continuous_iff_continuousAt.mpr fun p => (B.projection_smooth p).1

theorem zeroCont (B : SmoothVectorBundle S r ι E) :
    Continuous (fun x => (⟨x,0⟩ : TotalSpace (Euclidean r) E)) :=
  continuous_iff_continuousAt.mpr fun x => (B.zero_smooth x).1

theorem baseOpen (B : SmoothVectorBundle S r ι E) (i : ι) : IsOpen (B.baseSet i) :=
  (B.trivialization_baseSet i) ▸ (B.trivialization i).open_baseSet

theorem expand (i : ι) (x : A) (hx : x ∈ B.baseSet i) (v w : E x) :
    g.form x v w = ∑ j, (B.trivialization i ⟨x,v⟩).2 j *
      ∑ k, (B.trivialization i ⟨x,w⟩).2 k *
        g.form x ((B.trivialization i).symm x (Pi.single j 1))
          ((B.trivialization i).symm x (Pi.single k 1)) := by
  have eq (v : E x) : (∑ j : Fin r, (B.trivialization i ⟨x,v⟩).2 j •
      (B.trivialization i).symm x (Pi.single j 1)) = v := by
    refine Eq.trans ?_ ((B.fiberCoordinates i x hx).symm_apply_apply v)
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul,
      BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply,
      LinearEquiv.symm_apply_apply, BundleData.SmoothVectorBundle.fiberCoordinates_apply]
      using congrArg (B.fiberCoordinates i x hx).symm
        ((Pi.basisFun ℝ (Fin r)).sum_repr ((B.fiberCoordinates i x hx) v))
  conv_lhs => rw [← eq v, ← eq w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm]
theorem normCont : Continuous (normSq g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, hi⟩ := B.covers p.proj
  have h := (Frames.trivializationCoordinates_smoothAt B i p hi).1
  have hp := (projCont B).continuousAt (x := p)
  apply ContinuousAt.congr_of_eventuallyEq (f := fun q : TotalSpace (Euclidean r) E =>
    ∑ j, (B.trivialization i q).2 j * ∑ k, (B.trivialization i q).2 k *
      g.form q.proj ((B.trivialization i).symm q.proj (Pi.single j 1))
        ((B.trivialization i).symm q.proj (Pi.single k 1)))
  · refine tendsto_finsetSum _ ?_
    intro j _
    apply ((continuous_apply j).continuousAt.comp h).mul
    refine tendsto_finsetSum _ ?_
    intro k _
    exact ((continuous_apply k).continuousAt.comp h).mul
      ((g.smooth i j k _ hi).1.comp hp)
  · filter_upwards [hp ((baseOpen B i).mem_nhds hi)] with q hq
    exact expand g i _ hq q.2 q.2

theorem rayCont (B : SmoothVectorBundle S r ι E) (x : A) (v : E x) :
    Continuous (fun t : unitInterval => (⟨x,t.val • v⟩ : TotalSpace (Euclidean r) E)) := by
  obtain ⟨i,hi⟩ := B.covers x
  let w := B.fiberCoordinates i x hi v
  have e : (B.trivialization i).symm x w = v :=
    (B.fiberCoordinates i x hi).symm_apply_apply v
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (B.smul_smooth i (x,t.val,w) hi).1
  rw [← e]
  exact h.comp (f := fun s : unitInterval => (x,s.val,w)) (by fun_prop)

theorem compact : ShrinkContracts.compact.{u,w,z} := by
  intro n r a A _ S ι E _ _ _ B g K hK U hU hz
  let := S.topologicalManifold.hausdorff
  let := B.totalManifold.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyCompactSpace B.totalManifold.topologicalManifold
  obtain ⟨L,hL,hzL,hLU⟩ := exists_compact_between (hK.image (zeroCont B)) hU
    (image_subset_iff.mpr hz)
  have hk := hK.isClosed.preimage (projCont B)
  let D := L ∩ (TotalSpace.proj ⁻¹' K) ∩ (interior L)ᶜ
  have hd : IsCompact D := (hL.inter_right hk).inter_right isOpen_interior.isClosed_compl
  have bound : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ D, d^2 < normSq g p := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp,hm⟩ := hd.exists_isMinOn h (normCont g).continuousOn
    have hv : p.2 ≠ 0 := by
      intro e
      apply hp.2
      exact hzL ⟨p.proj,hp.1.2,by simp [← e]⟩
    have hpos : 0 < normSq g p := g.positive _ _ hv
    refine ⟨Real.sqrt (normSq g p / 2),Real.sqrt_pos.mpr (half_pos hpos),fun q hq => ?_⟩
    rw [Real.sq_sqrt (half_pos hpos).le]
    exact (half_lt_self hpos).trans_le (hm hq)
  obtain ⟨d,hdp,hb⟩ := bound
  refine ⟨d,hdp,fun c hc hcd => ?_⟩
  let P := {p : TotalSpace (Euclidean r) E | p.proj ∈ K ∧ normSq g p ≤ c^2}
  have sub : P ⊆ L := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    let f := fun t : unitInterval => (⟨x,t.val • v⟩ : TotalSpace (Euclidean r) E)
    have hf : Continuous f := rayCont B x v
    have eq : f ⁻¹' L = f ⁻¹' interior L := by
      apply Subset.antisymm _ (preimage_mono interior_subset)
      intro t ht
      by_contra hn
      apply (hb (f t) ⟨⟨ht,hx⟩,hn⟩).not_ge
      have hn0 : 0 ≤ g.form x v v := by
        by_cases h : v = 0
        · simp [h]
        exact (g.positive x v h).le
      change g.form x (t.val • v) (t.val • v) ≤ d^2
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact le_trans (mul_le_of_le_one_left (mul_nonneg t.property.1 hn0) t.property.2)
        ((mul_le_of_le_one_left hn0 t.property.2).trans
          (hv.trans (pow_le_pow_left₀ hc hcd 2)))
    have cl : IsClopen (f ⁻¹' L) :=
      ⟨hL.isClosed.preimage hf, by rw [eq]; exact isOpen_interior.preimage hf⟩
    have h0 : (0 : unitInterval) ∈ f ⁻¹' L := by
      rw [eq]
      simpa [f] using (hzL (mem_image_of_mem _ hx))
    have h1 : (1 : unitInterval) ∈ f ⁻¹' L := by
      rw [(isClopen_iff.mp cl).resolve_left (nonempty_iff_ne_empty.mp ⟨_,h0⟩)]
      exact mem_univ _
    simpa [f] using h1
  exact ⟨hL.of_isClosed_subset (hk.inter (isClosed_le (normCont g) continuous_const)) sub,
    sub.trans hLU⟩

theorem smallAt (U : Set (TotalSpace (Euclidean r) E)) (ho : IsOpen U)
    (x : A) (hx : (⟨x,0⟩ : TotalSpace (Euclidean r) E) ∈ U) :
    ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ ∃ d : ℝ, 0 < d ∧
      ∀ p : TotalSpace (Euclidean r) E, p.proj ∈ V → normSq g p ≤ d^2 → p ∈ U := by
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset (ho.preimage (zeroCont B)) hx
  obtain ⟨d,hd,h⟩ := compact g K hK U ho hKU
  exact ⟨_,isOpen_interior,hxK,d,hd,fun _ hp hv =>
    (h d hd.le le_rfl).2 ⟨interior_subset hp,hv⟩⟩

theorem convergence : ShrinkContracts.convergence.{u,w,z,l} := by
  intro n r a A _ S ι E _ _ _ B g α f p x
  constructor
  · intro h
    refine ⟨((projCont B).tendsto _).comp h, ?_⟩
    have hn := ((normCont g).tendsto _).comp h
    simpa [Function.comp_def, normSq] using hn
  · rintro ⟨hp,hv⟩
    apply tendsto_nhds.mpr
    intro U ho hx
    obtain ⟨V,hV,hxV,d,hd,h⟩ := smallAt g U ho x hx
    filter_upwards [hp (hV.mem_nhds hxV),hv (gt_mem_nhds (pow_pos hd 2))] with j hj hj'
    exact h _ hj (le_of_lt hj')

theorem shrink : ShrinkContracts.shrink.{u,w,z} := by
  classical
  intro n r a A _ S ι E _ _ _ B g U ho hz
  choose V hV hx d hd h using fun x => smallAt g U ho x (hz x)
  obtain ⟨ρ,hs,hn,hf,ht,hu⟩ := Partition.smoothPartition S V hV (fun x => ⟨x,hx x⟩)
  let s := fun x => ∑ᶠ j, ρ j x * d j
  have sm : ScalarSmooth S.smoothStructure.val s :=
    scalarContDiff_finsum (f := fun j x => ρ j x * d j)
      (fun j => scalarContDiff_mul (hs j) (scalarContDiff_const _ _ _))
      (hf.subset fun _ => closure_mono fun _ hp => left_ne_zero_of_mul hp)
  have cs : Continuous s := continuous_iff_continuousAt.mpr fun x =>
    ((scalarContDiffAt_iff _ _ _ _).mp (sm x)).1
  have bounds (x : A) : 0 < s x ∧ ∃ j, x ∈ V j ∧ s x ≤ d j := by
    let J := (hf.point_finite x).toFinset
    have mem (j) : j ∈ J ↔ x ∈ tsupport (ρ j) := Set.Finite.mem_toFinset _
    have sum := ht x
    rw [finsum_eq_sum_of_support_subset _ (s := J)
      (fun j hj => (mem j).mpr (subset_closure hj))] at sum
    have ne : J.Nonempty := by
      by_contra! e
      simp [e] at sum
    obtain ⟨j,hj,hmax⟩ := J.exists_max_image d ne
    obtain ⟨k,hk,hmin⟩ := J.exists_min_image d ne
    unfold s
    rw [finsum_eq_sum_of_support_subset _ (s := J)
      (fun i hi => (mem i).mpr (subset_closure (left_ne_zero_of_mul hi)))]
    constructor
    · calc
        0 < d k := hd k
        _ = ∑ i ∈ J, ρ i x * d k := by rw [← Finset.sum_mul,sum,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hn i x).1
    · refine ⟨j,hu j ((mem j).mp hj),?_⟩
      calc
        _ ≤ ∑ i ∈ J, ρ i x * d j :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hn i x).1
        _ = _ := by rw [← Finset.sum_mul,sum,one_mul]
  refine ⟨s,sm,fun x => (bounds x).1,isOpen_lt (normCont g) ((cs.comp (projCont B)).pow 2),?_⟩
  intro p hp
  obtain ⟨hpos,j,hj,hle⟩ := bounds p.proj
  exact h j p hj (le_trans (le_of_lt hp) (pow_le_pow_left₀ hpos.le hle 2))

theorem tubeCompact : ShrinkContracts.tubeCompact.{u,v,w,z} := by
  intro n r a A _ S ι E _ _ _ B g m b M _ T i t K hk
  obtain ⟨d,hd,h⟩ := compact g K hk _ t.open_disk fun x _ =>
    show g.form x 0 0 < (t.radius x)^2 by rw [map_zero]; exact pow_pos (t.positive x) _
  refine ⟨d,hd,fun c hc hcd => ?_⟩
  obtain ⟨hC,hsub⟩ := h c hc hcd
  refine ⟨hsub, IsCompact.image ?_ continuous_subtype_val⟩
  rw [t.chart.symm.isEmbedding.isCompact_iff, Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hC using 1
  ext p
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact hy
  · intro hp
    let q : disk g t.radius := ⟨p,hsub hp⟩
    refine ⟨q,⟨t.chart q,?_,t.chart.symm_apply_apply q⟩,rfl⟩
    change t.pi (t.chart q) ∈ K ∧ t.rho (t.chart q) ≤ c^2
    unfold Tube.pi Tube.rho
    rw [t.chart.symm_apply_apply]
    exact hp

theorem tubeShrink : ShrinkContracts.tubeShrink.{u,v,w,z} := by
  intro n r a A _ S ι E _ _ _ B g m b M _ T i t V ho hv
  let U := (fun p : disk g t.radius => (t.chart p).val) ⁻¹' V
  have hu : IsOpen U := ho.preimage (continuous_subtype_val.comp t.chart.continuous)
  have hz (x : A) : (⟨x,0⟩ : TotalSpace (Euclidean r) E) ∈ disk g t.radius := by
    change g.form x 0 0 < (t.radius x)^2
    rw [map_zero]
    exact pow_pos (t.positive x) _
  obtain ⟨s,hs,hp,hsO,hsub⟩ := shrink g _ (t.open_disk.isOpenMap_subtype_val U hu)
    (fun x => ⟨⟨_,hz x⟩,show (t.chart ⟨_,hz x⟩).val ∈ V by
      rw [t.zero]; exact hv ⟨x,rfl⟩,rfl⟩)
  have inc : disk g s ⊆ disk g t.radius := by
    intro p h
    obtain ⟨q,_,rfl⟩ := hsub h
    exact q.property
  let f := fun x => min (s x) (t.radius x)
  have pos (x) : 0 < f x := lt_min (hp x) (t.positive x)
  have eq : disk g s = disk g f := by
    ext p
    constructor
    · intro h
      change normSq g p < (min (s p.proj) (t.radius p.proj))^2
      rcases min_choice (s p.proj) (t.radius p.proj) with e|e
      · rw [e]; exact h
      · rw [e]; exact inc h
    · intro h
      exact lt_of_lt_of_le h (pow_le_pow_left₀ (pos _).le (min_le_left _ _) 2)
  obtain ⟨q,hq,hd,he⟩ := STube.restriction t f pos (fun _ => min_le_right _ _) (eq ▸ hsO)
  have ed : disk g s = disk g q.radius := hq.symm ▸ eq
  let e := Homeomorph.setCongr ed
  let q' : Tube S T i g :=
    { q with
      radius := s
      positive := hp
      open_disk := hsO
      chart := e.trans q.chart
      forward := by
        intro p
        obtain ⟨F,hF,h⟩ := q.forward (e p)
        exact ⟨F,hF,fun x => h (e x)⟩
      backward := q.backward
      zero := fun x h => q.zero x (ed ▸ h) }
  have sub : q.domain ⊆ t.domain := fun y h => ((hd y).mp h).choose
  refine ⟨q',hs,?_,sub,fun y h => (he y h).1⟩
  intro y hy
  let p : t.domain := ⟨y,sub hy⟩
  have hm : (t.chart.symm p).val ∈ disk g s := by
    rw [eq]
    exact ((hd y).mp hy).choose_spec
  obtain ⟨z,hz,heq⟩ := hsub hm
  have ez : z = t.chart.symm p := Subtype.ext heq
  change (t.chart z).val ∈ V at hz
  rw [ez,t.chart.apply_symm_apply] at hz
  exact hz

open SmoothManifolds.BundleMetrics
open Module

private def CoordSmooth (B : SmoothVectorBundle S r ι E) (i : ι) (v : ∀ x, E x) :=
  ∀ x ∈ B.baseSet i, FrameData.VectorSmoothAt S.smoothStructure.val
    (fun y => coordinateMap B i y (v y)) x

variable {g} {i : ι} {v w : ∀ x, E x}
private theorem CoordSmooth.sub (h : CoordSmooth B i v) (k : CoordSmooth B i w) :
    CoordSmooth B i (fun x => v x - w x) := by
  intro x hx
  simp only [map_sub]
  exact ((h x hx).prod (k x hx)).postcomp (contDiff_fst.sub contDiff_snd)

private theorem CoordSmooth.smul {f : A → ℝ}
    (hf : BundleData.SmoothOnBase S f (B.baseSet i)) (h : CoordSmooth B i v) :
    CoordSmooth B i (fun x => f x • v x) := by
  intro x hx
  simp only [map_smul]
  have H : FrameData.VectorSmoothAt S.smoothStructure.val f x := hf x hx
  exact (H.prod (h x hx)).postcomp (contDiff_fst.smul contDiff_snd)

private theorem pairSmooth (g : BundleMetricData.SmoothFiberMetric B)
    (h : CoordSmooth B i v) (k : CoordSmooth B i w) :
    BundleData.SmoothOnBase S (fun x => g.form x (v x) (w x)) (B.baseSet i) := by
  intro x hx
  have H : FrameData.VectorSmoothAt S.smoothStructure.val (fun y =>
      ∑ j, coordinateMap B i y (v y) j * ∑ l, coordinateMap B i y (w y) l *
        g.form y ((B.trivialization i).symm y (Pi.single j 1))
          ((B.trivialization i).symm y (Pi.single l 1))) x := by
    apply FrameData.VectorSmoothAt.sum
    intro j
    have hj := (h x hx).postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
    refine (hj.prod ?_).postcomp (contDiff_fst.mul contDiff_snd)
    apply FrameData.VectorSmoothAt.sum (f := fun l y => coordinateMap B i y (w y) l *
      g.form y ((B.trivialization i).symm y (Pi.single j 1))
        ((B.trivialization i).symm y (Pi.single l 1)))
    intro l
    have hl := (k x hx).postcomp (ContinuousLinearMap.proj (R := ℝ) l).contDiff
    exact (hl.prod (g.smooth i j l _ hx)).postcomp (contDiff_fst.mul contDiff_snd)
  apply H.congr
  filter_upwards [(baseOpen B i).mem_nhds hx] with y hy
  simp only [coordinateMap_of_mem B i y hy]
  exact (expand g i y hy _ _).symm

private theorem normalizeSmooth (g : BundleMetricData.SmoothFiberMetric B)
    (h : CoordSmooth B i v) (hv : ∀ x ∈ B.baseSet i, v x ≠ 0) :
    CoordSmooth B i (fun x => (Real.sqrt (g.form x (v x) (v x)))⁻¹ • v x) := by
  refine CoordSmooth.smul ?_ h
  intro x hx
  have H : FrameData.VectorSmoothAt S.smoothStructure.val
      (fun y => g.form y (v y) (v y)) x := pairSmooth g h h x hx
  exact H.postcompOn (h := fun t => (Real.sqrt t)⁻¹) (isOpen_Ioi (a := (0 : ℝ)))
    (g.positive x _ (hv x hx))
    ((contDiffOn_id.sqrt (fun _ ht => ne_of_gt ht)).inv
      (fun _ ht => (Real.sqrt_pos.mpr ht).ne'))

/-- Modified Gram–Schmidt. Indices in J already pair as the identity
against the full family, including the columns yet to be normalized. -/
private theorem partialFrame (g : BundleMetricData.SmoothFiberMetric B)
    (i : ι) (J : Finset (Fin r)) :
    ∃ e : Fin r → ∀ x, E x, (∀ j, CoordSmooth B i (e j)) ∧
      ∀ x ∈ B.baseSet i, (∃ b : Basis (Fin r) ℝ (E x), ∀ j, b j = e j x) ∧
        ∀ j ∈ J, ∀ k, g.form x (e j x) (e k x) = if j = k then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun j x => (B.trivialization i).symm x (Pi.single j 1),?_,?_⟩
    · intro j x hx
      exact transitionVector_smoothAt B i i _ x hx hx
    · intro x hx
      refine ⟨⟨(Pi.basisFun ℝ (Fin r)).map (B.fiberCoordinates i x hx).symm,?_⟩,by simp⟩
      intro j
      rw [Basis.map_apply,Pi.basisFun_apply]
      rfl
  | @insert m J hm ih =>
    obtain ⟨e,hs,hb⟩ := ih
    have ne (x) (hx : x ∈ B.baseSet i) : e m x ≠ 0 := by
      obtain ⟨b,h⟩ := (hb x hx).1
      rw [← h]
      exact b.ne_zero m
    let u := fun x => (Real.sqrt (g.form x (e m x) (e m x)))⁻¹ • e m x
    have hu : CoordSmooth B i u := normalizeSmooth g (hs m) ne
    let f : Fin r → ∀ x, E x := fun j => if j = m then u else
      fun x => e j x - g.form x (u x) (e j x) • u x
    refine ⟨f,?_,?_⟩
    · intro j
      unfold f
      split
      · exact hu
      exact (hs j).sub (CoordSmooth.smul (pairSmooth g hu (hs j)) hu)
    intro x hx
    obtain ⟨⟨b,hbe⟩,ho⟩ := hb x hx
    have pos := g.positive x _ (ne x hx)
    have fm : f m x = u x := by simp [f]
    have fj (j) (h : j ≠ m) : f j x = e j x - g.form x (u x) (e j x) • u x := by
      simp [f,h]
    have unit : g.form x (u x) (u x) = 1 := by
      simp only [u,map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
    have perp (j) (hj : j ∈ J) : g.form x (e j x) (u x) = 0 := by
      have h : j ≠ m := fun he => hm (he ▸ hj)
      simp [u,ho j hj m,h]
    constructor
    · let P := Submodule.span ℝ (range fun j => f j x)
      have hf (j) : f j x ∈ P := Submodule.subset_span ⟨j,rfl⟩
      have hux : u x ∈ P := fm ▸ hf m
      have htop : ⊤ ≤ P := by
        rw [← b.span_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        rw [hbe]
        by_cases h : j = m
        · subst j
          have H := P.smul_mem (Real.sqrt (g.form x (e m x) (e m x))) hux
          change e m x ∈ P
          simpa only [u, smul_inv_smul₀ (Real.sqrt_pos.mpr pos).ne'] using H
        · have H := P.add_mem (hf j) (P.smul_mem (g.form x (u x) (e j x)) hux)
          rw [fj j h,sub_add_cancel] at H
          exact H
      exact ⟨basisOfTopLeSpanOfCardEqFinrank (fun j => f j x) htop
        (finrank_eq_card_basis b).symm,by intro j; rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
    · intro j hj k
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [fm]
        by_cases h : k = j
        · subst k
          simp [fm,unit]
        rw [fj k h, map_sub, map_smul (g.form x (u x)), smul_eq_mul, unit, mul_one, sub_self,
          ite_eq_right (Ne.symm h)]
      have h : j ≠ m := fun he => hm (he ▸ hj)
      have fe : f j x = e j x := by
        rw [fj j h,g.symmetric,perp j hj,zero_smul,sub_zero]
      rw [fe]
      by_cases hk : k = m
      · subst k
        rw [fm,perp j hj,ite_eq_right h]
      rw [fj k hk,map_sub,map_smul,smul_eq_mul,perp j hj,mul_zero,sub_zero,ho j hj]

theorem frames : ShrinkContracts.frames.{u,w,z} := by
  intro n r a A _ S ι E _ _ _ B g i
  obtain ⟨e,hs,h⟩ := partialFrame g i Finset.univ
  refine ⟨e,?_,fun x hx => ⟨(h x hx).1,fun j => (h x hx).2 j (Finset.mem_univ _)⟩⟩
  intro j x hx
  apply (hs j x hx).congr
  filter_upwards [(baseOpen B i).mem_nhds hx] with y hy
  exact coordinateMap_of_mem B i y hy _

end
end JointTopology.STubeShrink
