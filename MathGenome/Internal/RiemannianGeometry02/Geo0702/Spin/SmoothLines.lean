import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothLines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles
import Mathlib.Topology.Metrizable.Urysohn
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Geo0702.SmoothLines

open Set Filter CategoryTheory
open scoped Topology BigOperators
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec Geo0702.LogClass.Spec
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.PartitionData
open P202.MetricData
open Specs.Geo0702.Spin.UnitCircle Geo0702.Spin.UnitCircle
open Specs.Geo0702.Spin.LineBundles (SmoothRegularity Isomorphic reindex anchor)
open private scalar_mul scalar_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
open private defect_eval eval_triple from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles
open private exp_sub from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass

universe u v
variable {M : Type u} [TopologicalSpace M] {n : ℕ}
variable {S : SmoothManifold n .euclidean M}

theorem goodRefinement : Spec.goodRefinementType.{u,v} := by
  classical
  intro M _ n S g κ W
  obtain ⟨C, ι, p, U, σ, ρ, _, _, hcov, hfin, hconv, _, href, _, _, hconn, hρ, hsub⟩ :=
    Geo0702.exists_goodCover S g W.sets W.isOpen (iUnion_eq_univ_iff.mpr W.covers)
  letI : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  let V : OpenCover (TopCat.of M) ι :=
    ⟨U, fun i => (hconv i).1, iUnion_eq_univ_iff.mp hcov⟩
  choose e he using href
  refine ⟨ι, ‹LinearOrder ι›, V, e, ρ, ?_, hfin, he, hρ, hsub⟩
  intro d t hne
  let A := intersection (P := AbsolutePair (TopCat.of M)) V t
  let s := Finset.univ.image (fun j => t j)
  have hs : A = ⋂ j ∈ s, U j := by
    ext x
    simp [A, intersection, s, V]
  change ContractibleSpace A
  obtain ⟨q, hq⟩ := hne
  have hq' : q ∈ ⋂ j ∈ s, U j := hs ▸ hq
  have hi : t 0 ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have h := hconn s (t 0) hi
  apply (contractible_iff_id_nullhomotopic A).mpr
  refine ⟨⟨q, hq⟩, Nonempty.intro ?_⟩
  let f : unitInterval × A → A := fun z =>
    ⟨σ (t 0) q z.2 z.1, by
      apply (le_of_eq hs.symm)
      exact ((h.1 q hq' z.2 (hs ▸ z.2.prop)).2.2.2.2 z.1 z.1.prop).1⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (h.2 q hq').2.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.prop, hs ▸ z.2.prop⟩)
  exact (show (ContinuousMap.const A ⟨q, hq⟩).Homotopy (ContinuousMap.id A) from
    ⟨⟨f, hf⟩,
      fun z => Subtype.ext (h.1 q hq' z (hs ▸ z.prop)).1,
      fun z => Subtype.ext (h.1 q hq' z (hs ▸ z.prop)).2.1⟩).symm

private theorem weightSmooth {ι : Type v} {ρ : ι → M → ℝ}
    (hρ : IsSmoothPartition S.smoothStructure.val ρ) (i : ι) :
    SmoothOnBase S (ρ i) univ :=
  fun x _ => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hρ.1 i x)

private def continuousPartition {ι : Type v} (ρ : ι → M → ℝ)
    (hρ : IsSmoothPartition S.smoothStructure.val ρ) : PartitionOfUnity ι M univ where
  toFun i := ⟨ρ i, continuous_iff_continuousAt.mpr fun x => (weightSmooth hρ i x trivial).1⟩
  locallyFinite' := hρ.2.2.1.subset fun i => subset_closure
  nonneg' := hρ.2.1
  sum_eq_one' x _ := hρ.2.2.2 x
  sum_le_one' x := (hρ.2.2.2 x).le

private theorem smooth_const (a : ℝ) {V : Set M} :
    SmoothOnBase S (fun _ => a) V := fun x _ =>
  ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, trivial, fun _ => a, contDiffOn_const, EventuallyEq.rfl⟩⟩

private theorem smooth_add {f g : M → ℝ} {V : Set M}
    (hf : SmoothOnBase S f V) (hg : SmoothOnBase S g V) :
    SmoothOnBase S (fun x => f x + g x) V := by
  intro x hx
  refine ⟨(hf x hx).1.add (hg x hx).1, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
  obtain ⟨Z, hZ, hxZ, H, hH, eH⟩ := (hg x hx).2 c hc hcx
  exact ⟨W ∩ Z, hW.inter hZ, ⟨hxW, hxZ⟩, fun y => F y + H y,
    (hF.mono inter_subset_left).add (hH.mono inter_subset_right), eF.add eH⟩

private theorem smooth_exp {f : M → ℝ} {V : Set M} (hf : SmoothOnBase S f V) :
    SmoothRegularity S (fun x => unitExpValue (f x)) V := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (unitExpValue t : ℂ)) := by
    simp only [unitExpValue, Circle.coe_exp]
    fun_prop
  intro x hx
  refine ⟨he.continuous.continuousAt.comp (hf x hx).1, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
  exact ⟨W, hW, hxW, fun y => (unitExpValue (F y) : ℂ),
    he.comp_contDiffOn hF, eF.fun_comp (fun t : ℝ => (unitExpValue t : ℂ))⟩

private theorem smooth_weighted {ι : Type v} {ρ : ι → M → ℝ}
    (hρ : IsSmoothPartition S.smoothStructure.val ρ)
    {U : ι → Set M} (hsub : IsSubordinate U ρ)
    {V : Set M} (f : ι → M → ℝ)
    (hf : ∀ i, SmoothOnBase S (f i) (U i ∩ V)) :
    SmoothOnBase S (fun x => ∑ᶠ i, ρ i x * f i x) V := by
  classical
  have hm (i : ι) : SmoothOnBase S (fun x => ρ i x * f i x) V := by
    intro x hx
    by_cases hs : x ∈ tsupport (ρ i)
    · exact scalar_mul (fun y _ => weightSmooth hρ i y trivial) (hf i) x ⟨hsub i hs, hx⟩
    · have he : (fun _ : M => (0 : ℝ)) =ᶠ[𝓝 x] (fun y => ρ i y * f i y) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with y hy
        have hz : ρ i y = 0 := by
          by_contra hn
          exact hy (subset_closure hn)
        simp [hz]
      refine ⟨continuousAt_const.congr he, fun _ _ _ => ?_⟩
      exact ⟨univ, isOpen_univ, trivial, fun _ => 0, contDiffOn_const, he⟩
  have hsum (I : Finset ι) : SmoothOnBase S (fun x => ∑ i ∈ I, ρ i x * f i x) V := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (smooth_const (S := S) (V := V) 0)
    | insert i I hi ih =>
      simpa only [Finset.sum_insert hi] using smooth_add (hm i) ih
  intro x hx
  have hlf : LocallyFinite (fun i => Function.support (ρ i)) :=
    hρ.2.2.1.subset fun i => subset_closure
  obtain ⟨I, hI⟩ := hlf.exists_finset_support x
  have he : (fun y => ∑ i ∈ I, ρ i y * f i y) =ᶠ[𝓝 x] (fun y => ∑ᶠ i, ρ i y * f i y) := by
    filter_upwards [hI] with y hy
    symm
    exact finsum_eq_sum_of_support_subset _ (fun i hi =>
      hy (fun hz => hi (mul_eq_zero_of_left hz _)))
  refine ⟨(hsum I x hx).1.congr he, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hsum I x hx).2 c hc hcx
  exact ⟨W, hW, hxW, F, hF, eF.trans he⟩

theorem realize : Spec.realizeType.{u,v} := by
  intro M _ n S ι _ U ρ hsub hρ a ha
  obtain ⟨T, t, he, hd⟩ := Geo0702.CircleBundles.realize U ρ hsub a ha
  have ht (i j : ι) : SmoothOnBase S (t.value i j) univ := by
    rw [he]
    exact smooth_weighted hρ hsub (fun l _ => (Geo0702.CircleBundles.Spec.alternating a ![l,i,j] : ℝ))
      (fun l => smooth_const _)
  refine ⟨T, t, fun i j => ?_, he, ht, hd⟩
  have h := smooth_exp (V := U.sets i ∩ U.sets j) (fun x _ => ht i j x trivial)
  exact scalar_congr ((U.isOpen i).inter (U.isOpen j)) h
    (fun x hx => congrArg (fun z : Circle => (z : ℂ)) (t.exp_eq i j x hx.1 hx.2))

theorem trivialize : Spec.trivializeType.{u,v} := by
  intro M _ n S ι _ U ρ hsub hρ T t ht b hb
  let g (i j : ι) (x : M) := t.value i j x - (Geo0702.CircleBundles.Spec.alternating b ![i,j] : ℝ)
  have hg (i j : ι) : SmoothOnBase S (g i j) (U.sets i ∩ U.sets j) := by
    simpa only [g, sub_eq_add_neg] using
      smooth_add (ht i j) (smooth_const (-(Geo0702.CircleBundles.Spec.alternating b ![i,j] : ℝ)))
  have δg (i j k : ι) (x : M) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
      g j k x - g i k x + g i j x = 0 := by
    have h := defect_eval t hb ![i,j,k] x (by intro m; fin_cases m <;> assumption)
    rw [eval_triple b i j k x hi hj hk] at h
    push_cast at h
    change _ = t.value j k x - t.value i k x + t.value i j x at h
    dsimp only [g]
    linarith
  let s (i : ι) (x : M) : ℝ := ∑ᶠ l, ρ l x * g l i x
  refine ⟨s, fun i => smooth_weighted hρ hsub (fun l => g l i) (fun l => hg l i), ?_⟩
  intro i j x hi hj
  have hs (i : ι) : s i x = ∑ l ∈ ρ.finsupport x, ρ l x * g l i x :=
    (ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun l => g l i)).symm
  have hdiff : s j x - s i x = g i j x := by
    rw [hs, hs, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ l ∈ ρ.finsupport x, ρ l x * g i j x := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := hsub l ((ρ.mem_fintsupport_iff x l).mp (ρ.finsupport_subset_fintsupport x hl))
        rw [← mul_sub]
        congr 1
        linarith only [δg l i j x hl' hi hj]
      _ = _ := by rw [← Finset.sum_mul, ρ.sum_finsupport (Set.mem_univ x), one_mul]
  rw [hdiff, show g i j x = t.value i j x - (Geo0702.CircleBundles.Spec.alternating b ![i,j] : ℝ) from rfl,
    exp_sub, (unitExp_kernel _).mpr ⟨_, rfl⟩, div_one, t.exp_eq i j x hi hj]


open Geo0702.ChernNormalization.Spec (IsComplexThom firstChern)
open Specs.Geo0702.Spin.LineBundles (ContinuousRegularity)
open Specs.Geo0702.Spin.Lines (HermitianLine)
open private smoothLaws continuousLaws sameCharts fromMatrix transIso symmIso
  reindex_iso from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
open private hasThom exists_representative represents_sub boundary_of_represents_zero
  differenceLog ofLine_eq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles
open private logClassUnique from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ChernNormalization

variable {ι : Type u} [LinearOrder ι] {U : OpenCover (TopCat.of M) ι}

private theorem smooth_logs {T : Geo0702.LogClass.Spec.Presentation U}
    (hT : Spec.IsSmoothPresentation S T) (t : Logarithms T) (i j : ι) :
    SmoothOnBase S (t.value i j) (U.sets i ∩ U.sets j) :=
  Geo0702.LogClass.intrinsicSmoothLift S _ ((U.isOpen i).inter (U.isOpen j))
    _ _ (t.continuousOn i j) (hT i j) (fun x hx => t.exp_eq i j x hx.1 hx.2)

private theorem smooth_iso_of_local_frames
    {T N : Geo0702.LogClass.Spec.Presentation U} (hN : Spec.IsSmoothPresentation S N)
    (g : ι → M → Circle) (hg : ∀ i, SmoothRegularity S (g i) (U.sets i))
    (he : ∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
      g i x * T.val.g i j x = N.val.g i j x * g j x) :
    Isomorphic (SmoothRegularity S) T.val N.val := by
  apply fromMatrix (smoothLaws S) (fun i j x => N.val.g i j x * g j x)
  · intro i j
    rw [T.property, N.property]
    exact scalar_mul (hN i j) (fun x hx => hg j x hx.2)
  · have equal (i : ι) : T.val.baseSet i = N.val.baseSet i :=
      (congrFun T.property i).trans (congrFun N.property i).symm
    intro i k j l x hi hk hj hl
    change (N.val.g i k x * (N.val.g k l x * g l x) * T.val.g l j x : Circle) =
      N.val.g i j x * g j x
    calc
      _ = N.val.g i l x * (g l x * T.val.g l j x) := by
        simpa only [mul_assoc] using congrArg
          (fun z : Circle => z * g l x * T.val.g l j x)
          (N.val.comp i k l x hi hk (equal l ▸ hl))
      _ = _ := by
        calc
          _ = N.val.g i l x * (N.val.g l j x * g j x) :=
            congrArg (fun z : Circle => N.val.g i l x * z)
              (he l j x (congrFun T.property l ▸ hl) (congrFun T.property j ▸ hj))
          _ = _ := by
            simpa only [mul_assoc] using congrArg (fun z : Circle => z * g j x)
              (N.val.comp i l j x hi (equal l ▸ hl) (equal j ▸ hj))

private theorem smooth_same_cover [LocallyPathConnectedSpace M] (hU : GoodCover U)
    (ρ : PartitionOfUnity ι M univ) (hsub : ρ.IsSubordinate U.sets)
    (hρ : IsSmoothPartition S.smoothStructure.val (fun i => ρ i))
    {T N : Geo0702.LogClass.Spec.Presentation U}
    (hT : Spec.IsSmoothPresentation S T) (hN : Spec.IsSmoothPresentation S N)
    (he : firstChern T.val (hasThom hU T) = firstChern N.val (hasThom hU N)) :
    Isomorphic (SmoothRegularity S) T.val N.val := by
  obtain ⟨B⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨t⟩ := Geo0702.LogClass.logarithms hU T
  obtain ⟨s⟩ := Geo0702.LogClass.logarithms hU N
  obtain ⟨a, ha, _⟩ := Geo0702.LogClass.cocycle hU t
  obtain ⟨d, hd, _⟩ := Geo0702.LogClass.cocycle hU s
  have hc := represents_sub (Geo0702.ChernNormalization.normalization hU B t ha (hasThom hU T))
    (Geo0702.ChernNormalization.normalization hU B s hd (hasThom hU N))
  rw [he, sub_self] at hc
  obtain ⟨b, hb⟩ := boundary_of_represents_zero hc
  have hdef : IsDefect (differenceLog t s) (nerveD (P := AbsolutePair (TopCat.of M)) ℤ U 1 b) := by
    rw [hb]
    intro q x
    change ((a.val q - d.val q : ℤ) : ℝ) = _
    rw [Int.cast_sub, ha q x, hd q x]
    simp only [defect, differenceLog]
    ring
  have hsmooth : ∀ i j, SmoothOnBase S ((differenceLog t s).value i j) (U.sets i ∩ U.sets j) := by
    intro i j
    have hs := scalar_mul (smooth_const (S := S) (-1)) (smooth_logs hN s i j)
    simpa only [differenceLog, sub_eq_add_neg, neg_one_mul] using
      smooth_add (smooth_logs hT t i j) hs
  obtain ⟨r, hr, htr⟩ := trivialize S U ρ hsub hρ _ hsmooth b hdef
  apply smooth_iso_of_local_frames hN (fun i x => unitExpValue (r i x))
    (fun i => smooth_exp (hr i))
  intro i j x hi hj
  have h := htr i j x hi hj
  change T.val.g i j x / N.val.g i j x = _ at h
  rw [exp_sub] at h
  have hh := congrArg (fun z : Circle => z * N.val.g i j x * unitExpValue (r i x)) h
  simpa [div_mul_cancel_right, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hh

private def restrictLine {J : Type u} (T : HermitianLine M J)
    (e : ι → J) (he : ∀ i, U.sets i ⊆ T.baseSet (e i)) :
    Geo0702.LogClass.Spec.Presentation U :=
  ⟨{
    baseSet := U.sets
    isOpen_baseSet := U.isOpen
    covers := U.covers
    g i j := T.g (e i) (e j)
    continuousOn_g i j := (T.continuousOn_g _ _).mono (fun _ hx => ⟨he i hx.1, he j hx.2⟩)
    self i x hx := T.self _ _ (he i hx)
    comp i j k x hi hj hk := T.comp _ _ _ _ (he i hi) (he j hj) (he k hk)
  }, rfl⟩

private theorem ofLine_rep (T : Spec.SmoothRepresentative S) :
    Geo0702.CircleBundles.Spec.ofLine T.val =
      (Quot.mk _ ⟨T.val, T.val.continuousOn_g⟩ : Geo0702.CircleBundles.Spec.LineClasses M) := by
  symm
  apply Quot.sound
  exact reindex_iso continuousLaws T.val.continuousOn_g

theorem classification : Spec.classificationType.{u} := by
  classical
  intro M _ n S g
  letI : T2Space M := S.topologicalManifold.hausdorff
  letI : SecondCountableTopology M := S.topologicalManifold.secondCountable
  letI : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  letI : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let W : OpenCover (TopCat.of M) Unit := ⟨fun _ => univ, fun _ => isOpen_univ, fun x => ⟨(), trivial⟩⟩
  obtain ⟨ι, _, U, _, ρ, hU, hfin, _, hρ, hsub⟩ := goodRefinement S g W
  obtain ⟨c, hc⟩ := Geo0702.CircleBundles.classification (TopCat.of M)
    ⟨ι, ‹LinearOrder ι›, U, hU, hfin⟩
  obtain ⟨forget, hforget⟩ := Geo0702.Spin.LineBundles.forget (K := ℂ) S
  have hf (T : Spec.SmoothRepresentative S) :
      forget (Quot.mk _ T) = Geo0702.CircleBundles.Spec.ofLine T.val := by
    obtain ⟨h, he⟩ := hforget T
    exact he.trans (ofLine_rep T).symm
  have hbij : Function.Bijective forget := by
    constructor
    · intro x y hxy
      induction x using Quot.ind with
      | mk T =>
        induction y using Quot.ind with
        | mk N =>
          rw [hf, hf] at hxy
          let W' : OpenCover (TopCat.of M) (M × M) :=
            ⟨fun ij => T.val.baseSet ij.1 ∩ N.val.baseSet ij.2,
              fun ij => (T.val.isOpen_baseSet ij.1).inter (N.val.isOpen_baseSet ij.2),
              fun x => ⟨(anchor T.val x, anchor N.val x),
                Specs.Geo0702.Spin.LineBundles.mem_anchor T.val x,
                Specs.Geo0702.Spin.LineBundles.mem_anchor N.val x⟩⟩
          obtain ⟨J, _, V, e, w, hV, _, he, hw, hwsub⟩ := goodRefinement S g W'
          let T' := restrictLine (U := V) T.val (fun j => (e j).1) (fun j x hx => (he j hx).1)
          let N' := restrictLine (U := V) N.val (fun j => (e j).2) (fun j x hx => (he j hx).2)
          have hTA : Spec.IsSmoothPresentation S T' := fun i j x hx =>
            T.property _ _ x ⟨(he i hx.1).1, (he j hx.2).1⟩
          have hNA : Spec.IsSmoothPresentation S N' := fun i j x hx =>
            N.property _ _ x ⟨(he i hx.1).2, (he j hx.2).2⟩
          have hTC : Isomorphic ContinuousRegularity T.val T'.val :=
            sameCharts continuousLaws (fun j => (e j).1) (fun j x hx => (he j hx).1)
              (fun _ _ _ _ _ => rfl) T.val.continuousOn_g
          have hNC : Isomorphic ContinuousRegularity N.val N'.val :=
            sameCharts continuousLaws (fun j => (e j).2) (fun j x hx => (he j hx).2)
              (fun _ _ _ _ _ => rfl) N.val.continuousOn_g
          have hCT := ofLine_eq (X := TopCat.of M) (L := T.val) (N := T'.val) hTC
          have hCN := ofLine_eq (X := TopCat.of M) (L := N.val) (N := N'.val) hNC
          have hEq := congrArg c (hCT.symm.trans (hxy.trans hCN))
          rw [hc.thom hV T' (hasThom hV T'), hc.thom hV N' (hasThom hV N')] at hEq
          have hs := smooth_same_cover hV (continuousPartition w hw) hwsub hw hTA hNA hEq
          have hTS : Isomorphic (SmoothRegularity S) T.val T'.val :=
            sameCharts (smoothLaws S) (fun j => (e j).1) (fun j x hx => (he j hx).1)
              (fun _ _ _ _ _ => rfl) T.property
          have hNS : Isomorphic (SmoothRegularity S) N.val N'.val :=
            sameCharts (smoothLaws S) (fun j => (e j).2) (fun j x hx => (he j hx).2)
              (fun _ _ _ _ _ => rfl) N.property
          exact Quot.sound (transIso (smoothLaws S) hTS
            (transIso (smoothLaws S) hs (symmIso (smoothLaws S) hNS)))
    · intro z
      obtain ⟨B⟩ := Geo0702.LogClass.comparison U hU
      obtain ⟨a, hd, ha⟩ := exists_representative B (c z)
      obtain ⟨T, t, hT, _, _, ht⟩ := realize S U (continuousPartition ρ hρ) hsub hρ a hd
      let T' : Spec.SmoothRepresentative S :=
        ⟨reindex T.val, fun i j x hx =>
          hT _ _ x ⟨congrFun T.property _ ▸ hx.1, congrFun T.property _ ▸ hx.2⟩⟩
      refine ⟨Quot.mk _ T', hc.bijective.1 ?_⟩
      calc
        c (forget (Quot.mk _ T')) = c (Geo0702.CircleBundles.Spec.ofLine T'.val) :=
          congrArg c (hf T')
        _ = c (Geo0702.CircleBundles.Spec.ofLine T.val) :=
          congrArg c (ofLine_eq (reindex_iso continuousLaws T.val.continuousOn_g)).symm
        _ = firstChern T.val (hasThom hU T) := hc.thom hU T (hasThom hU T)
        _ = c z := logClassUnique hU B t ht
          (Geo0702.ChernNormalization.normalization hU B t ht (hasThom hU T)) ha
  obtain ⟨G, hone, hmul, hinv⟩ := Geo0702.Spin.LineBundles.smoothGroup (K := ℂ) S
  refine ⟨forget, c, hbij, ?_, hc, G, hone, hmul, hinv, ?_⟩
  · intro T
    exact (hf T).trans (ofLine_rep T)
  · letI := G
    let e := Equiv.ofBijective (c ∘ forget) (hc.bijective.comp hbij)
    refine ⟨{ toEquiv := e, map_add' := ?_ }, fun _ => rfl⟩
    intro x y
    change c (forget (x.toMul * y.toMul)) = c (forget x.toMul) + c (forget y.toMul)
    generalize x.toMul = x'
    generalize y.toMul = y'
    induction x' using Quot.ind with
    | mk T =>
      induction y' using Quot.ind with
      | mk N =>
        obtain ⟨h, hp⟩ := hmul T N
        rw [hp, hf, hf, hf]
        let L := Specs.Geo0702.Spin.Lines.tensor T.val N.val
        have he : Geo0702.CircleBundles.Spec.ofLine (reindex L) =
            Geo0702.CircleBundles.Spec.ofLine L := by
          symm
          apply Quot.sound
          exact reindex_iso continuousLaws (reindex L).continuousOn_g
        exact (congrArg c he).trans (hc.tensor T.val N.val)

end Geo0702.SmoothLines
