import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_04
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_03
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Regularity
open BundleCalculus
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}
  {P : BundleKernel D R} {u : DistributionSection D} {y : DistributionSection R}
  {V : Set A.Base} {m s : ℝ} {φ : A.Base → ℂ}

theorem Acts.unique {z : DistributionSection R} (hy : Acts P u y) (hz : Acts P u z) :
    y = z := by
  have eq : y.val = z.val := by
    funext i a
    apply ContinuousLinearMap.ext
    intro f
    let v : Tests A i q := Pi.single a f
    obtain ⟨N,j,w,h⟩ := (hy i v).1
    have e := ((hy i v).2 N j w h).trans ((hz i v).2 N j w h).symm
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a] at e
    · simpa [v] using e
    all_goals simp_all [v, Pi.single_eq_of_ne]
  cases y
  cases z
  congr

private theorem lift_support (i : A.Index) (f : TestSpace (patch A i)) :
    tsupport (liftCut A i f) ⊆ (A.chart i).symm '' tsupport f := by
  apply closure_minimal _ (f.hasCompactSupport.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono f.tsupport_subset)).isClosed
  intro x hx
  by_cases h : x ∈ (A.chart i).source
  · refine ⟨A.chart i x, subset_tsupport f ?_, (A.chart i).left_inv h⟩
    simpa [Function.mem_support, liftCut, h] using hx
  · simp [Function.mem_support, liftCut, h] at hx

theorem lift_cut {i : A.Index} {f : TestSpace (patch A i)}
    (hf : Inside (A := A) V i f) : Cut A V (liftCut A i f) := by
  have h := lift_support (A := A) i f
  refine ⟨(f.hasCompactSupport.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono f.tsupport_subset)).of_isClosed_subset
      (isClosed_tsupport _) h, h.trans (Set.image_subset_iff.mpr hf), ?_⟩
  intro j t ht
  have hc := (A.chart j).continuousAt_symm ht
  by_cases he : (A.chart j).symm t ∈ (A.chart i).source
  · have hn := hc.preimage_mem_nhds ((A.chart i).open_source.mem_nhds he)
    have hd := (A.smooth i j).contDiffAt
      (inter_mem ((A.chart j).open_target.mem_nhds ht) hn)
    apply (f.contDiff.contDiffAt.comp t hd).contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with x hx
      exact Set.indicator_of_mem (show (A.chart j).symm x ∈ (A.chart i).source from hx) (fun y => f (A.chart i y))
    · exact Set.indicator_of_mem he _
  · have hn : (A.chart j).symm t ∉ tsupport (liftCut A i f) := by
      intro hh
      obtain ⟨x,hx,hxt⟩ := h hh
      exact he (hxt ▸ (A.chart i).map_target (f.tsupport_subset hx))
    apply (contDiffAt_const (c := (0 : ℂ))).contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hc.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hn))] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    · exact image_eq_zero_of_notMem_tsupport hn

def singleton (A : SmoothAtlas n) (i : A.Index) (f : TestSpace (patch A i)) :
    Pieces A (liftCut A i f) where
  count := 1
  idx := fun _ => i
  cut := fun _ => f
  factor := fun _ => ⟨1, fun _ => contDiffOn_const, (one_mul _).symm⟩
  total := by simp

theorem Pieces.inside (L : Pieces A φ) (hφ : Cut A V φ) (k : Fin L.count) :
    Inside (A := A) V (L.idx k) (L.cut k) := by
  obtain ⟨b,_,hb⟩ := L.factor k
  intro x hx
  apply hφ.2.1
  apply (A.chart (L.idx k)).continuousOn_symm.mono (L.cut k).tsupport_subset x hx |>.mono
    (subset_tsupport _) |>.mem_closure hx
  intro t ht
  have ht' := (L.cut k).tsupport_subset (subset_tsupport _ ht)
  have e := congrFun hb ((A.chart (L.idx k)).symm t)
  rw [liftCut, Set.indicator_of_mem ((A.chart _).map_target ht'),
    (A.chart _).right_inv ht', Pi.mul_apply] at e
  exact right_ne_zero_of_mul (e ▸ (show L.cut k t ≠ 0 from ht))

theorem Local.finite (hy : Local V s y) (L : Pieces A φ) (hφ : Cut A V φ) :
    FiniteNorm L s y := fun k a => hy _ a _ (L.inside hφ k)

theorem negativeOrder (L : Pieces A φ) (u : DistributionSection D) :
    ∃ N : ℝ, FiniteNorm L (-N) u := by
  obtain ⟨N,h⟩ := CompactOrder.patches (ι := Fin L.count × Fin q) (n := fun _ => n)
    (Ω := fun p => patch A (L.idx p.1))
    (fun p => u.val (L.idx p.1) p.2) (fun p => L.cut p.1)
  refine ⟨N, fun k a => ?_⟩
  obtain ⟨_,_,ht⟩ := h (k,a)
  exact (ht N le_rfl).1.1

theorem Estimate.localGain (est : Estimate V m P) (act : Acts P u y)
    (hy : Local V s y) : Local V (s+m) u := by
  intro i a f hf
  obtain ⟨ψ,χ,hψ,_,J,K,h⟩ := (est _ (lift_cut hf)).2 (singleton A i f)
  obtain ⟨N,hN⟩ := negativeOrder K u
  obtain ⟨_,_,hb⟩ := h N s
  exact (hb u y act (hy.finite J hψ) hN).1 ⟨0, Nat.zero_lt_one⟩ a

open private estimate represents lOne localized cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
open private W W_apply weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private wave from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform

theorem smooth_of_local (hu : ∀ s : ℝ, Local V s u) : SmoothOn V u := by
  intro i a f hf
  let F := localizedFourier (u.val i a) f
  have hm (k : ℕ) : MemLp (sobolevWeight ((k : ℝ) + n/2 + 1) F) 2 volume :=
    hu _ i a f hf
  have hs (k : ℕ) := lt_add_one ((k : ℝ) + n/2)
  refine ⟨inverseFourier F, contDiff_infty.mpr (fun k => (estimate (hs k) (hm k)).1), ?_⟩
  obtain ⟨T,ht,hF⟩ := localized (u.val i a) f
  have h := represents (u := T) ⟨hm 0,hF⟩ (lOne (hs 0) (hm 0))
  intro φ
  rw [← ht]
  exact h (P102.U4.testToSchwartz n ℂ φ)

theorem SmoothOn.localAll (hu : SmoothOn V u) (s : ℝ) : Local V s u := by
  intro i a f hf
  obtain ⟨g,hg,he⟩ := hu i a f hf
  obtain ⟨b,hb⟩ := cutoff f.hasCompactSupport f.tsupport_subset
  let t : P102.U4.WholeTests n ℂ :=
    ⟨fun x => g x * b x, hg.mul b.contDiff, b.hasCompactSupport.mul_left, Set.subset_univ _⟩
  let T := P102.U4.testToSchwartz n ℂ t
  have eq : localizedFourier (u.val i a) f = ⇑(fourierSchwartz n T) := by
    rw [TemperedTransform.forward_apply]
    funext ξ
    obtain ⟨_,_,_,_,_,hw,_⟩ := CompactTransform.localized (u.val i a) f
    obtain ⟨e,ee,ef⟩ := hw ξ
    let w := JointAnalysis.AN11.planeWave (WithLp.toLp 2
      (fun j => (frequencyScale n ξ j : ℂ)))
    let v : P102.U4.WholeTests n ℂ :=
      ⟨fun x => w.val x * b x, (contDiffOn_univ.mp w.property.1).mul b.contDiff,
        b.hasCompactSupport.mul_left, Set.subset_univ _⟩
    rw [ef, show P102.U4.coefficientTestProduct e f =
        P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ f by
          ext x
          change e.val x * f x = w.val x * b x * f x
          by_cases hx : x ∈ tsupport f
          · rw [(hb x hx).self_of_nhds,mul_one,ee]
            exact congrArg (· * f x) (wave ξ x).symm
          · simp [image_eq_zero_of_notMem_tsupport hx]]
    refine (he v).2.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change g x * (w.val x * b x) = _ * (g x * b x)
    rw [show w.val x = _ from wave ξ x]
    ring
  rw [eq, show sobolevWeight s (fourierSchwartz n T) = ⇑(W s (fourierSchwartz n T)) by
    funext x
    rw [weight,W_apply]]
  exact (W s (fourierSchwartz n T)).memLp 2 volume

theorem Estimate.smoothGain (est : Estimate V m P) (act : Acts P u y)
    (hy : SmoothOn V y) : SmoothOn V u := by
  apply smooth_of_local
  intro s
  simpa only [sub_add_cancel] using est.localGain act (hy.localAll (s-m))


private def UnitRange (z : ℂ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t

private lemma bump (A : SmoothAtlas n) (x : A.Base) :
    ∃ i : A.Index, ∃ f : TestSpace (patch A i), (∀ t, UnitRange (f t)) ∧
      ∀ᶠ y in 𝓝 x, liftCut A i f y = 1 := by
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨a,ha,W,hW,_,hw⟩ := P102.U4.cutoff n (patch A i)
    ⟨{A.chart i x},isCompact_singleton⟩ (Set.singleton_subset_iff.mpr ((A.chart i).map_source hi))
  refine ⟨i,TestFunction.postcompCLM Complex.ofRealCLM a,
    fun t => ⟨a t,(ha t).1,(ha t).2,rfl⟩,?_⟩
  filter_upwards [(A.chart i).open_source.mem_nhds hi,
    (A.chart i).continuousAt hi |>.preimage_mem_nhds
      (W.isOpen.mem_nhds (hW (Set.mem_singleton _)))] with y hy hy'
  rw [liftCut,Set.indicator_of_mem hy]
  change (a (A.chart i y) : ℂ) = 1
  rw [hw _ hy',Complex.ofReal_one]

private lemma lift_unit {i : A.Index} {f : TestSpace (patch A i)}
    (hf : ∀ t, UnitRange (f t)) (x : A.Base) : UnitRange (liftCut A i f x) := by
  by_cases hx : x ∈ (A.chart i).source
  · rw [liftCut,Set.indicator_of_mem hx]
    exact hf _
  · rw [liftCut,Set.indicator_of_notMem hx]
    exact ⟨0,le_rfl,zero_le_one,Complex.ofReal_zero.symm⟩

private lemma lift_smooth (i : A.Index) (f : TestSpace (patch A i)) :
    BaseSmooth A (liftCut A i f) :=
  (lift_cut (A := A) (i := i) (f := f) (V := Set.univ) (fun _ _ => Set.mem_univ _)).2.2

private lemma multiply_cut {i : A.Index} (f : TestSpace (patch A i)) (hφ : BaseSmooth A φ) :
    ∃ g : TestSpace (patch A i), liftCut A i g = φ * liftCut A i f ∧
      ∀ t, g t = φ ((A.chart i).symm t) * f t := by
  let g := P102.U4.coefficientTestProduct
    ⟨fun t => φ ((A.chart i).symm t), hφ i⟩ f
  refine ⟨g,?_,fun _ => rfl⟩
  funext x
  by_cases hx : x ∈ (A.chart i).source
  · simp only [liftCut,Set.indicator_of_mem hx,Pi.mul_apply]
    change φ ((A.chart i).symm (A.chart i x)) * _ = _
    rw [(A.chart i).left_inv hx]
  · simp [liftCut,hx]

private abbrev ChartCut (A : SmoothAtlas n) := Σ i, TestSpace (patch A i)
private def total {N : ℕ} (c : Fin N → ChartCut A) (x : A.Base) :=
  ∑ k, liftCut A (c k).1 (c k).2 x

/-- Add a new chart bump multiplied by the unused part of the partition. -/
private lemma partitionAux (A : SmoothAtlas n) {ι : Type} (i : ι → A.Index)
    (f : ∀ k, TestSpace (patch A (i k))) (hf : ∀ k t, UnitRange (f k t)) (d : Finset ι) :
    ∃ N : ℕ, ∃ c : Fin N → ChartCut A, (∀ k t, UnitRange ((c k).2 t)) ∧
      (∀ x, UnitRange (total c x)) ∧
      ∀ k ∈ d, ∀ x, liftCut A (i k) (f k) x = 1 → total c x = 1 := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,fun k => Fin.elim0 k,fun x => ⟨0,le_rfl,zero_le_one,?_⟩,by simp⟩
    simp [total]
  | @insert k d hk ih =>
    obtain ⟨N,c,hc,ht,he⟩ := ih
    have hs : BaseSmooth A (1 - total c) := by
      intro j
      apply contDiffOn_const.sub
      exact ContDiffOn.sum (fun l _ => lift_smooth (A := A) (c l).1 (c l).2 j)
    obtain ⟨g,hg,hv⟩ := multiply_cut (i := i k) (f k) hs
    let b : Fin (N+1) → ChartCut A := Fin.cons ⟨i k,g⟩ c
    have eq (x) : total b x =
        (1 - total c x) * liftCut A (i k) (f k) x + total c x := by
      unfold total
      rw [Fin.sum_univ_succ]
      change liftCut A (i k) g x + total c x = _
      rw [hg]
      rfl
    refine ⟨N+1,b,?_,?_,?_⟩
    · intro l
      refine Fin.cases ?_ (fun j => ?_) l
      · intro t
        change UnitRange (g t)
        obtain ⟨r,hr,hr',hrv⟩ := ht ((A.chart (i k)).symm t)
        obtain ⟨s,hs₀,hs₁,hsv⟩ := hf k t
        rw [hv,Pi.sub_apply,Pi.one_apply,hrv,hsv]
        exact ⟨(1-r)*s,by nlinarith,by nlinarith,by push_cast; rfl⟩
      · exact hc j
    · intro x
      obtain ⟨r,hr,hr',hrv⟩ := ht x
      obtain ⟨s,hs₀,hs₁,hsv⟩ := lift_unit (A := A) (i := i k) (hf k) x
      rw [eq,hrv,hsv]
      exact ⟨(1-r)*s+r,by nlinarith,by nlinarith,by push_cast; rfl⟩
    · intro l hl x hx
      rw [eq]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [hx,mul_one,sub_add_cancel]
      · rw [he l hl x hx,sub_self,zero_mul,zero_add]

private theorem finitePartition (A : SmoothAtlas n) {S : Set A.Base} (hS : IsCompact S) :
    ∃ N : ℕ, ∃ c : Fin N → ChartCut A, (∀ k t, UnitRange ((c k).2 t)) ∧
      ∀ x ∈ S, total c x = 1 := by
  choose i f hf h using bump A
  obtain ⟨d,_,hd⟩ := hS.elim_nhds_subcover (fun x => {y | liftCut A (i x) (f x) y = 1})
    (fun x _ => h x)
  obtain ⟨N,c,hc,_,he⟩ := partitionAux A i f hf d
  refine ⟨N,c,hc,fun x hx => ?_⟩
  obtain ⟨k,hk,hx'⟩ := Set.mem_iUnion₂.mp (hd hx)
  exact he k hk x hx'

theorem closedLocalization (A : SmoothAtlas n) [CompactSpace A.Base] :
    Nonempty (FiniteLocalization A) := by
  obtain ⟨N,c,hc,h⟩ := finitePartition A isCompact_univ
  refine ⟨⟨N,fun k => (c k).1,fun k => (c k).2,?_,fun x => h x (Set.mem_univ x)⟩⟩
  intro k t
  obtain ⟨r,hr,_,eq⟩ := hc k t
  rw [eq]
  exact ⟨Complex.ofReal_im _,hr⟩

theorem piecesOfCut (hφ : Cut A V φ) : Nonempty (Pieces A φ) := by
  obtain ⟨N,c,_,h⟩ := finitePartition A hφ.1
  choose g hg _ using fun k => multiply_cut (i := (c k).1) (c k).2 hφ.2.2
  refine ⟨⟨N,fun k => (c k).1,g,fun k =>
    ⟨_,lift_smooth (A := A) (c k).1 (c k).2,(hg k).trans (mul_comm _ _)⟩,?_⟩⟩
  intro x
  simp only [hg,Pi.mul_apply,← Finset.mul_sum]
  change φ x * total c x = φ x
  by_cases hx : x ∈ tsupport φ
  · rw [h x hx,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]


private lemma cutAt (hV : IsOpen V) {x : A.Base} (hx : x ∈ V) :
    ∃ f, Cut A V f ∧ ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨i,hi⟩ := A.cover x
  let W : TopologicalSpace.Opens (E n) := ⟨_,(A.chart i).isOpen_inter_preimage_symm hV⟩
  have hw : A.chart i x ∈ W := ⟨(A.chart i).map_source hi,
    show (A.chart i).symm (A.chart i x) ∈ V by rwa [(A.chart i).left_inv hi]⟩
  obtain ⟨a,ha⟩ := cutoff (Ω := W) (isCompact_singleton (x := A.chart i x))
    (Set.singleton_subset_iff.mpr hw)
  let f : TestSpace (patch A i) :=
    ⟨a,a.contDiff,a.hasCompactSupport,a.tsupport_subset.trans Set.inter_subset_left⟩
  have hf : Inside (A := A) V i f := a.tsupport_subset.trans Set.inter_subset_right
  refine ⟨_,lift_cut hf,?_⟩
  filter_upwards [(A.chart i).open_source.mem_nhds hi,
    (A.chart i).continuousAt hi |>.preimage_mem_nhds
      (ha _ (Set.mem_singleton _))] with y hy hy'
  rw [liftCut,Set.indicator_of_mem hy]
  exact hy'

private lemma cutUnion {f g : A.Base → ℂ} (hf : Cut A V f) (hg : Cut A V g) :
    Cut A V (f + (1 - f) * g) := by
  have sub : tsupport (f + (1 - f) * g) ⊆ tsupport f ∪ tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra h
    rw [Set.mem_union,not_or] at h
    simp [Function.mem_support,image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2] at hx
  exact ⟨(hf.1.union hg.1).of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans (Set.union_subset hf.2.1 hg.2.1),fun i =>
      (hf.2.2 i).add ((contDiffOn_const.sub (hf.2.2 i)).mul (hg.2.2 i))⟩

theorem cutoffNear (A : SmoothAtlas n) {V S : Set A.Base} (hV : IsOpen V)
    (hS : IsCompact S) (h : S ⊆ V) :
    ∃ f, Cut A V f ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = 1 := by
  classical
  choose f hf he using fun x : S => cutAt (A := A) hV (h x.property)
  obtain ⟨d,hd⟩ := hS.elim_nhds_subcover_nhdsSet'
    (fun x hx => {y | f ⟨x,hx⟩ y = 1}) (fun x hx => he ⟨x,hx⟩)
  suffices ∃ g, Cut A V g ∧ ∀ k ∈ d, ∀ y, f k y = 1 → g y = 1 by
    obtain ⟨g,hg,hg'⟩ := this
    refine ⟨g,hg,fun x hx => ?_⟩
    filter_upwards [mem_nhdsSet_iff_forall.mp hd x hx] with y hy
    obtain ⟨k,hk,hk'⟩ := Set.mem_iUnion₂.mp hy
    exact hg' k hk y hk'
  clear hd
  induction d using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨?_,?_,fun _ => contDiffOn_const⟩,by simp⟩
    · exact HasCompactSupport.zero
    · simp
  | @insert k d _ ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨_,cutUnion (hf k) hg,?_⟩
    intro j hj y hy
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hy,sub_self,zero_mul,add_zero]
    · rw [hg' j hj y hy,mul_one,add_sub_cancel]

open MicrolocalInverse Parametrix
/-- The error after inserting ψ on the input of B is φ(BψP−I).
Its input only sees the identity and the projection of P over supp ψ. -/
def ErrorInput (P : BundleKernel D R) (φ ψ : A.Base → ℂ) : Set A.Base :=
  tsupport φ ∪ Prod.snd '' (bundleKernelSupport P ∩ Prod.fst ⁻¹' tsupport ψ)

theorem localData (param : Parametrix.Expected.localized) (hp : Proper m P)
    (hV : IsOpen V) (hell : ∀ z : PuncturedCotangent A, z.val.1 ∈ V → BundleEllipticAt m P z)
    (hφ : Cut A V φ) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧
      ∃ E, Error B P E ∧ LeftLocalized φ E ∧
      ∃ ψ χ, Cut A V ψ ∧ Cut A Set.univ χ ∧
        (∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
        (∀ x ∈ ErrorInput P φ ψ, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
        Nonempty (Pieces A ψ) ∧ Nonempty (Pieces A χ) := by
  obtain ⟨B,hB,E,hE,hL⟩ := (param hp V hV hell φ hφ.1 hφ.2.1 hφ.2.2).1
  obtain ⟨ψ,hψ,hψ'⟩ := cutoffNear A hV hφ.1 hφ.2.1
  have hc : IsCompact (ErrorInput P φ ψ) :=
    hφ.1.union ((hp.1.1 _ hψ.1).image continuous_snd)
  obtain ⟨χ,hχ,hχ'⟩ := cutoffNear A isOpen_univ hc (Set.subset_univ _)
  exact ⟨B,hB,E,hE,hL,ψ,χ,hψ,hχ,hψ',hχ',piecesOfCut hψ,piecesOfCut hχ⟩


/-- Fourier coordinates of a finite family of chart localizations. -/
abbrev Spectra (L : Pieces A φ) (q : ℕ) := Fin L.count → Fin q → E n → ℂ

def spectra (L : Pieces A φ) (u : DistributionSection D) : Spectra L q :=
  fun k a => localizedFourier (u.val (L.idx k) a) (L.cut k)

def Controlled {L : Pieces A φ} (t b : ℝ) (F : Spectra L q) : Prop :=
  (∀ k a, MemLp (sobolevWeight t (F k a)) 2 (euclideanVolume n)) ∧
  Real.sqrt (∑ k, ∑ a, sobolevFourierNorm t (F k a) ^ 2) ≤ b

private theorem normDifference {F G : E n → ℂ} {t : ℝ}
    (hf : MemLp (sobolevWeight t F) 2 (euclideanVolume n)) :
    sobolevFourierNorm t (F-G) ≤ sobolevFourierNorm t F + sobolevFourierNorm t G := by
  unfold sobolevFourierNorm
  rw [← mul_add, show sobolevWeight t (F-G) = sobolevWeight t F - sobolevWeight t G by
    ext1 x
    simp [sobolevWeight,smul_sub]]
  exact mul_le_mul_of_nonneg_left (lpNorm_sub_le hf (by norm_num)) (by positivity)

private lemma sum_triangle {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    Real.sqrt (∑ i, (f i + g i)^2) ≤
      Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  gcongr
  exact Real.sum_mul_le_sqrt_mul_sqrt _ f g

theorem Controlled.sub {L : Pieces A φ} {t b c : ℝ} {F G : Spectra L q}
    (hf : Controlled t b F) (hg : Controlled t c G) : Controlled t (b+c) (F-G) := by
  constructor
  · intro k a
    rw [show sobolevWeight t ((F-G) k a) =
        sobolevWeight t (F k a) - sobolevWeight t (G k a) by
          ext1 x
          simp [sobolevWeight,smul_sub]]
    exact (hf.1 k a).sub (hg.1 k a)
  · refine le_trans ?_ (add_le_add hf.2 hg.2)
    let f := fun p : Fin L.count × Fin q => sobolevFourierNorm t (F p.1 p.2)
    let g := fun p : Fin L.count × Fin q => sobolevFourierNorm t (G p.1 p.2)
    have h := sum_triangle f g
    simp only [Fintype.sum_prod_type,f,g] at h
    apply le_trans _ h
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro a _
    exact pow_le_pow_left₀ (by exact mul_nonneg (Real.rpow_nonneg (by positivity) _) lpNorm_nonneg)
      (normDifference (G := G k a) (hf.1 k a)) _

variable {ψ χ : A.Base → ℂ}

/-- Combine separate mapping estimates at orders −m and −N−(s+m).
The two spectra are those of the localized principal term and the error. -/
theorem combineBounds (L : Pieces A φ) (J : Pieces A ψ) (K : Pieces A χ)
    (P : BundleKernel D R) (s m N : ℝ)
    (h : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ u y, Acts P u y → FiniteNorm J s y → FiniteNorm K (-N) u →
      ∃ F G : Spectra L q, spectra L u = F-G ∧
        Controlled (s-(-m)) (C₁ * cutNorm J s y) F ∧
        Controlled (-N-(-N-(s+m))) (C₂ * cutNorm K (-N) u) G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u y, Acts P u y → FiniteNorm J s y → FiniteNorm K (-N) u →
      FiniteNorm L (s+m) u ∧
      cutNorm L (s+m) u ≤ C * (cutNorm J s y + cutNorm K (-N) u) := by
  obtain ⟨a,b,ha,_,h⟩ := h
  refine ⟨max a b,ha.trans (le_max_left _ _),fun u y act hy hu => ?_⟩
  obtain ⟨F,G,e,hF,hG⟩ := h u y act hy hu
  rw [sub_neg_eq_add] at hF
  rw [sub_sub_cancel] at hG
  have hb := hF.sub hG
  rw [← e] at hb
  refine ⟨hb.1,hb.2.trans ?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))


section Chart
open TopologicalSpace LocalMapping
open P102.Specs.U3.TemperedFourier (Induces)
open P102.U4 (testToSchwartz WholeTests)
open private transposed transferTest norm_rep from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
variable {U : Opens (E n)} {K : Kernel U}
  {T : DistributionSpace U →L[ℂ] DistributionSpace U}

private theorem induces_local {f : E n → ℂ} {t : Tempered n} (h : Induces t f) :
    LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun C hC => ?_
  obtain ⟨a,ha⟩ := cutoff (Ω := ⊤) hC (Set.subset_univ _)
  refine (h (testToSchwartz n ℂ a)).1.integrableOn.congr_fun ?_ hC.measurableSet
  intro x hx
  change f x * a x = _
  rw [(ha x hx).self_of_nhds,mul_one]

/-- Identify the Sobolev coordinates of an output given only its test action. -/
theorem identifyOutput {r : ℝ} (v : SobolevSpace n r) (u : DistributionSpace U)
    (f : TestSpace U) (h : ∀ a : WholeTests n ℂ,
      v.val (testToSchwartz n ℂ a) = JointAnalysis.AN11.localize u f a) :
    MemLp (sobolevWeight r (localizedFourier u f)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm r f u = sobolevNorm v := by
  obtain ⟨t,ht,hi⟩ := localized u f
  have et : t = v.val := by
    apply ContinuousLinearMap.ext
    intro a
    exact congrFun ((P102.U4.testToSchwartz_denseRange n ℂ).equalizer
      t.continuous v.val.continuous (funext fun b => (ht b).trans (h b).symm)) a
  rw [et] at hi
  obtain ⟨g,hg⟩ := v.property
  have eq : g =ᵐ[volume] localizedFourier u f := by
    apply ae_eq_of_integral_contDiff_smul_eq (induces_local (f := g) hg.2) (induces_local hi)
    intro a ha hc
    let b : SchwartzTests n := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ha)
    have hh := (hg.2 b).2.symm.trans (hi b).2
    change (∫ x, g x * (a x : ℂ)) = ∫ x, localizedFourier u f x * (a x : ℂ) at hh
    simpa only [Complex.real_smul,mul_comm] using hh
  have hm : MemLp (sobolevWeight r (localizedFourier u f)) 2 (euclideanVolume n) := by
    apply hg.1.ae_eq
    filter_upwards [eq] with x hx
    simp only [sobolevWeight,hx]
  exact ⟨hm,(norm_rep v ⟨hm,hi⟩).symm⟩

/-- On one chart, the estimate needs only the designated input cutoff to be finite.
Choose the cutoffs before the operator order to allow smoothing at arbitrary orders. -/
theorem chartEstimate (hK : ProperlySupported K) (f : TestSpace U) :
    ∃ θ : TestSpace U, ∀ m s : ℝ, IsPsi m K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T, DualAction K T → ∀ u : DistributionSpace U,
        MemLp (sobolevWeight s (localizedFourier u θ)) 2 (euclideanVolume n) →
        MemLp (sobolevWeight (s-m) (localizedFourier (T u) f)) 2 (euclideanVolume n) ∧
        localSobolevSeminorm (s-m) f (T u) ≤ C * localSobolevSeminorm s θ u := by
  obtain ⟨b,hb,_,_⟩ := ProperAction.insert_cutoff hK f
  obtain ⟨θ,hθ⟩ := cutoff b.hasCompactSupport b.tsupport_subset
  refine ⟨θ,fun m s hm => ?_⟩
  obtain ⟨p,L,hp,hL,h⟩ := ProperAction.local_rectangle hm f b
  obtain ⟨a,ha,hs,he⟩ := ProperAction.localized_amplitude hp hL f b
  have hex : Exact K f b m a := ⟨ha,hs,fun v w => (h v w).1.trans (he v w)⟩
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s m _ f.hasCompactSupport
  obtain ⟨B,hB,hbnd⟩ := C01_02.finite_bounds
    (ha.2.2 _ (Set.subset_univ _) f.hasCompactSupport) N
  obtain ⟨M,hadd,_,hn,hop⟩ := H 0 a ha (fun x ξ hx => hs x (by simpa using hx) ξ)
  have bound := hn B hB (fun x hx => hbnd x (by simpa using hx))
  have hc := mul_nonneg hC hB
  refine ⟨C*B,hc,?_⟩
  rintro T ⟨S,hS,hT⟩ u hu
  obtain ⟨t,ht,hi⟩ := localized u θ
  have hr : isSobolevRepresentative s t (localizedFourier u θ) := ⟨hu,hi⟩
  let z : SobolevSpace n s := ⟨t,_,hr⟩
  have eval (v : WholeTests n ℂ) :
      (M z).val (testToSchwartz n ℂ v) = JointAnalysis.AN11.localize (T u) f v := by
    obtain ⟨w,hw,hw'⟩ := transposed hb hθ hS hex v
    have e := transferTest M hadd hc bound v w (fun a' y hy =>
      (hop a' y hy _).2.trans ((hw' a').trans (hy (testToSchwartz n ℂ w)).symm)) z
    rw [e]
    exact (ht w).trans ((congrArg u hw).trans (hT u _).symm)
  obtain ⟨hv,eq⟩ := identifyOutput (M z) (T u) f eval
  refine ⟨hv,?_⟩
  rw [eq]
  exact (bound z).trans_eq (congrArg (C*B * ·) (norm_rep z hr))

open private pairCLM pair_apply pair_ext pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

/-- A chart identity on tests passes to distributions by transposing both factors. -/
theorem chartIdentity {B P R M : Kernel U}
    {b p r : DistributionSpace U →L[ℂ] DistributionSpace U}
    (hb : DualAction B b) (hp : DualAction P p) (hr : DualAction R r)
    (prod : ProperCalculus.ProductKernel B P M)
    (err : ∀ u v, kernelAction R u v = kernelAction M u v - testPairing u v)
    (u : DistributionSpace U) : b (p u) - r u = u := by
  obtain ⟨S,hS,eb⟩ := hb
  obtain ⟨Q,hQ,ep⟩ := hp
  obtain ⟨D,hD,er⟩ := hr
  obtain ⟨_,L,hL,hM⟩ := prod
  apply ContinuousLinearMap.ext
  intro v
  have e : Q (S v) - D v = v := by
    apply pair_ext
    intro w
    have eq : pairCLM w (Q (S v)) = kernelAction M w v := by
      rw [hM,hS,pair_apply,← hQ,hL.1]
      exact (pair_apply (S v) (L w)).symm.trans ((pair_comm (L w) (S v)).trans
        (pair_apply (L w) (S v)))
    rw [map_sub,eq,pair_apply,← hD,err,sub_sub_cancel,pair_comm,pair_apply]
  rw [sub_apply,eb,ep,er,← map_sub,e]

/-- Quantitative two-term estimate for the single-chart parametrix identity. -/
theorem chartParametrix {B P R M : Kernel U}
    {b p r : DistributionSpace U →L[ℂ] DistributionSpace U}
    (hB : IsProperPsi (-m) B) (hR : ProperlySupported R) (hs : IsPsiMinusInfinity R)
    (hb : DualAction B b) (hp : DualAction P p) (hr : DualAction R r)
    (prod : ProperCalculus.ProductKernel B P M)
    (err : ∀ u v, kernelAction R u v = kernelAction M u v - testPairing u v)
    (f : TestSpace U) :
    ∃ g h : TestSpace U, ∀ N s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      MemLp (sobolevWeight s (localizedFourier (p u) g)) 2 (euclideanVolume n) →
      MemLp (sobolevWeight (-N) (localizedFourier u h)) 2 (euclideanVolume n) →
      MemLp (sobolevWeight (s+m) (localizedFourier u f)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm (s+m) f u ≤
        C * (localSobolevSeminorm s g (p u) + localSobolevSeminorm (-N) h u) := by
  obtain ⟨g,hg⟩ := chartEstimate hB.2 f
  obtain ⟨h,hh⟩ := chartEstimate hR f
  refine ⟨g,h,fun N s => ?_⟩
  obtain ⟨a,ha,ea⟩ := hg (-m) s hB.1
  obtain ⟨d,_,ed⟩ := hh (-N-(s+m)) (-N) (hs _)
  refine ⟨max a d,ha.trans (le_max_left _ _),fun u hy hu => ?_⟩
  obtain ⟨hF,hf⟩ := ea b hb (p u) hy
  obtain ⟨hG,hg'⟩ := ed r hr u hu
  rw [sub_neg_eq_add] at hF hf
  rw [sub_sub_cancel] at hG hg'
  let F := localizedFourier (b (p u)) f
  let G := localizedFourier (r u) f
  have e : localizedFourier u f = F - G :=
    congrArg (fun t => localizedFourier t f) (chartIdentity hb hp hr prod err u).symm
  constructor
  · rw [e,show sobolevWeight (s+m) (F-G) = sobolevWeight (s+m) F - sobolevWeight (s+m) G by
      ext1 x
      simp [sobolevWeight,smul_sub]]
    exact hF.sub hG
  · unfold localSobolevSeminorm
    rw [e,mul_add]
    have hn (t : ℝ) (z : E n → ℂ) : 0 ≤ sobolevFourierNorm t z :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) lpNorm_nonneg
    exact (normDifference (F := F) (G := G) hF).trans (add_le_add
      (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn _ _)))
      (hg'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn _ _))))

end Chart

section Pairing

theorem componentContinuous (i j : A.Index) (v : Tests A j q) (a : Fin q)
    (x : E n) (hx : x ∈ patch A i) :
    ContinuousAt (fun t => components D i j v t a) x := by
  have hi := (A.chart i).continuousAt_symm hx
  by_cases h : (A.chart i).symm x ∈ (A.chart j).source
  · have hw : overlap A j i ∈ 𝓝 x :=
      inter_mem ((A.chart i).open_target.mem_nhds hx)
        (hi.preimage_mem_nhds ((A.chart j).open_source.mem_nhds h))
    have ht : ContinuousAt (transition A j i) x := (A.smooth j i).continuousOn.continuousAt hw
    have hh : transition A j i x ∈ overlap A i j := by
      refine ⟨(A.chart j).map_source h,?_⟩
      change (A.chart j).symm (A.chart j ((A.chart i).symm x)) ∈ (A.chart i).source
      rw [(A.chart j).left_inv h]
      exact (A.chart i).map_target hx
    have ho : IsOpen (overlap A i j) :=
      (A.chart j).isOpen_inter_preimage_symm (A.chart i).open_source
    have hc : ContinuousAt (fun t => ∑ b, D.S i j (transition A j i t) a b *
        v b (transition A j i t)) x := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro b _
      exact (((D.smooth i j a b).continuousOn.continuousAt
        (ho.mem_nhds hh)).comp ht).mul ((v b).contDiff.continuous.continuousAt.comp ht)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hw] with t ht'
    rw [components,Set.indicator_of_mem ht']
    rfl
  · have hv (b : Fin q) : ∀ᶠ t in 𝓝 x, liftCut A j (v b) ((A.chart i).symm t) = 0 := by
      have hn : (A.chart i).symm x ∉ tsupport (liftCut A j (v b)) := by
        intro hh
        obtain ⟨z,hz,e⟩ := lift_support (A := A) j (v b) hh
        exact h (e ▸ (A.chart j).map_target ((v b).tsupport_subset hz))
      filter_upwards [hi.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)]
        with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_all.mpr hv] with t ht
    by_cases he : t ∈ overlap A j i
    · rw [components,Set.indicator_of_mem he,Matrix.mulVec,dotProduct]
      apply Finset.sum_eq_zero
      intro b _
      have hb := ht b
      rw [liftCut,Set.indicator_of_mem (show (A.chart i).symm t ∈ (A.chart j).source from he.2)] at hb
      exact mul_eq_zero_of_right _ hb
    · rw [components,Set.indicator_of_notMem he]
      rfl

private theorem componentInt (i j : A.Index) (v : Tests A j q) (a : Fin q)
    (f : TestSpace (patch A i)) :
    Integrable (fun x => components D i j v x a * f x) (euclideanVolume n) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport _ f.hasCompactSupport.mul_left
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (componentContinuous (D := D) i j v a x (f.tsupport_subset hx)).mul
      f.contDiff.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with t ht
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ht)

def dualPair (D : FrameBundle A q) (i j : A.Index) (v : Tests A i q) (f : Tests A j q) :=
  ∑ a, testPairing (fun x => components D i j f x a) (v a)

theorem outputPair {j : A.Index} {f : Tests A j q} {N : ℕ} {s : Fin N → A.Index}
    {w : ∀ k, Tests A (s k) q} (h : Output P j f N s w) (i : A.Index) (v : Tests A i q) :
    bundleKernelAction P i j f v = ∑ k, dualPair R i (s k) v (w k) := by
  rw [h]
  unfold dualPair testPairing
  rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun k _ => componentInt (D := R) i (s k) (w k) a (v a))

theorem productTranspose {B : BundleKernel R D} {M : BundleKernel D D}
    (prod : Product B P M) {i : A.Index} {v : Tests A i q}
    {N : ℕ} {s : Fin N → A.Index} {w : ∀ k, Tests A (s k) q}
    (h : Transpose B i v N s w) (j : A.Index) (f : Tests A j q) :
    bundleKernelAction M i j f v = ∑ k, bundleKernelAction P (s k) j f (w k) := by
  obtain ⟨l,t,g,hg⟩ := (prod j f).1
  rw [(prod j f).2 l t g hg, show (∑ k, bundleKernelAction P (s k) j f (w k)) =
      ∑ k, ∑ r, dualPair R (s k) (t r) (w k) (g r) from
        Finset.sum_congr rfl (fun k _ => outputPair hg _ _),Finset.sum_comm (s := Finset.univ (α := Fin N))]
  exact Finset.sum_congr rfl (fun r _ => h _ _)


def evaluate (u : DistributionSection D) (i : A.Index) (v : Tests A i q) :=
  ∑ a, u.val i a (v a)

theorem Acts.expand (act : Acts P u y) {i : A.Index} {v : Tests A i q}
    {ι : Type} [Fintype ι] (s : ι → A.Index) (w : ∀ k, Tests A (s k) q)
    (h : ∀ j f, bundleKernelAction P i j f v = ∑ k, dualPair D (s k) j (w k) f) :
    evaluate y i v = ∑ k, evaluate u (s k) (w k) := by
  let e := (Fintype.equivFin ι).symm
  refine ((act i v).2 _ (s ∘ e) (fun k => w (e k)) ?_).trans ?_
  · intro j f
    exact (h j f).trans (Fintype.sum_equiv e
      (fun k => dualPair D (s (e k)) j (w (e k)) f) _ (fun _ => rfl)).symm
  · exact Fintype.sum_equiv e (fun k => evaluate u (s (e k)) (w (e k))) _ (fun _ => rfl)

private theorem dualPair_neg (i j : A.Index) (v : Tests A i q) (f : Tests A j q) :
    dualPair D i j (-v) f = -dualPair D i j v f := by
  unfold dualPair testPairing
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_neg _ _

/-- Transfer the kernel remainder to distribution sections, allowing the
output test to have been multiplied by a cutoff before applying BP−I. -/
theorem distributionError {B : BundleKernel R D} {E S : BundleKernel D D}
    {z r : DistributionSection D} (h : Error B P E)
    (actP : Acts P u y) (actB : Acts B y z) (actS : Acts S u r)
    (i : A.Index) (v v' : Tests A i q)
    (hs : ∀ j f, bundleKernelAction S i j f v = bundleKernelAction E i j f v') :
    evaluate r i v = evaluate z i v' - evaluate u i v' := by
  classical
  obtain ⟨M,prod,err⟩ := h
  obtain ⟨N,s,w,hw⟩ := (actB i v').1
  choose l t g hg using fun k => (actP (s k) (w k)).1
  let I := Σ k, Fin (l k)
  let d : Option I → (Σ j, Tests A j q) := fun
    | none => ⟨i,-v'⟩
    | some p => ⟨t p.1 p.2,g p.1 p.2⟩
  have hd (j) (f : Tests A j q) :
      bundleKernelAction S i j f v = ∑ k, dualPair D (d k).1 j (d k).2 f := by
    rw [hs,err,productTranspose prod hw,Fintype.sum_option]
    change (∑ k, bundleKernelAction P (s k) j f (w k)) - dualPair D i j v' f =
      dualPair D i j (-v') f + ∑ p : (Σ k, Fin (l k)), dualPair D (t p.1 p.2) j (g p.1 p.2) f
    rw [dualPair_neg,Fintype.sum_sigma,sub_eq_add_neg,add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun k _ => hg k j f))
  rw [actS.expand (fun k => (d k).1) (fun k => (d k).2) hd,Fintype.sum_option]
  change evaluate u i (-v') + (∑ p : (Σ k, Fin (l k)), evaluate u (t p.1 p.2) (g p.1 p.2)) = _
  have hn : evaluate u i (-v') = -evaluate u i v' := by simp [evaluate]
  rw [hn,Fintype.sum_sigma,sub_eq_add_neg,add_comm]
  exact congrArg (· + _) ((Finset.sum_congr rfl
    (fun k _ => ((actP (s k) (w k)).2 _ _ _ (hg k)).symm)).trans
      ((actB i v').2 N s w hw).symm)

end Pairing

theorem smoothKernelOrders (h : Smooth P) (m : ℝ) : IsBundlePsi m P :=
  ⟨h.1,fun i a b => ProperCalculus.smoothing.mpr (h.2 i a b) m⟩

theorem evaluateSingle (u : DistributionSection D) (i : A.Index) (a : Fin q)
    (f : TestSpace (patch A i)) : evaluate u i (Pi.single a f) = u.val i a f := by
  unfold evaluate
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem globalError {B : BundleKernel R D} {E : BundleKernel D D}
    {z r : DistributionSection D} (h : Error B P E)
    (actP : Acts P u y) (actB : Acts B y z) (actE : Acts E u r)
    (i : A.Index) (a : Fin q) : u.val i a = z.val i a - r.val i a := by
  apply ContinuousLinearMap.ext
  intro f
  have e := distributionError h actP actB actE i (Pi.single a f) (Pi.single a f)
    (fun _ _ => rfl)
  simp only [evaluateSingle] at e
  rw [sub_apply,e,sub_sub_cancel]

/-- A finite localization of the whole manifold represents the multiplier one. -/
def wholePieces (L : FiniteLocalization A) : Pieces A 1 where
  count := L.count
  idx := L.idx
  cut := L.cut
  factor := fun k => ⟨_,lift_smooth (A := A) (L.idx k) (L.cut k),(mul_one _).symm⟩
  total := L.unity

/-- The mapping statement on compact manifolds needed for both terms of
the closed estimate. -/
def MapsClosed (A : SmoothAtlas n) (q : ℕ) [CompactSpace A.Base] : Prop :=
  ∀ {D R : FrameBundle A q} {d : ℝ} {K : BundleKernel D R},
    IsBundlePsi d K → ∀ L : FiniteLocalization A, ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ClosedSobolev D s, ∃ w : ClosedSobolev R (s-d),
        Acts K v.val w.val ∧ closedSobolevNorm L w ≤ C * closedSobolevNorm L v

/-- Reduce the closed estimate to Sobolev mapping alone, using the global
inverse for the leading term and arbitrary order for its smooth error. -/
theorem closedOfMapping (param : Parametrix.Expected.globalInverse)
    [CompactSpace A.Base] (mapping : MapsClosed A q) (hp : Proper m P)
    (hell : ∀ z, BundleEllipticAt m P z) (L : FiniteLocalization A) (N s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u y, Acts P u y →
      ∀ (hy : memManifoldLocalSobolev s y) (hu : memManifoldLocalSobolev (-N) u),
      ∃ h : memManifoldLocalSobolev (s+m) u,
        closedSobolevNorm L ⟨u,h⟩ ≤ C *
          (closedSobolevNorm L ⟨y,hy⟩ + closedSobolevNorm L ⟨u,hu⟩) := by
  obtain ⟨B,hB,E,_,hE,hs,_⟩ := param hp hell
  obtain ⟨a,ha,h₁⟩ := mapping hB.2 L s
  obtain ⟨b,_,h₂⟩ := mapping (smoothKernelOrders hs (-N-(s+m))) L (-N)
  rw [sub_neg_eq_add] at h₁
  rw [sub_sub_cancel] at h₂
  refine ⟨max a b,ha.trans (le_max_left _ _),fun u y act hy hu => ?_⟩
  obtain ⟨z,hz,ez⟩ := h₁ ⟨y,hy⟩
  obtain ⟨r,hr,er⟩ := h₂ ⟨u,hu⟩
  have e := globalError hE act hz hr
  have h : memManifoldLocalSobolev (s+m) u := by
    intro i j f
    rw [e]
    have he : sobolevWeight (s+m) (localizedFourier (z.val.val i j - r.val.val i j) f) =
        sobolevWeight (s+m) (localizedFourier (z.val.val i j) f) -
        sobolevWeight (s+m) (localizedFourier (r.val.val i j) f) := by
      funext x
      exact smul_sub _ _ _
    rw [he]
    exact (z.property i j f).sub (r.property i j f)
  have H₁ : Controlled (s+m) (a * closedSobolevNorm L ⟨y,hy⟩)
      (spectra (wholePieces L) z.val) := ⟨fun k j => z.property _ _ _,ez⟩
  have H₂ : Controlled (s+m) (b * closedSobolevNorm L ⟨u,hu⟩)
      (spectra (wholePieces L) r.val) := ⟨fun k j => r.property _ _ _,er⟩
  have he : spectra (wholePieces L) u =
      spectra (wholePieces L) z.val - spectra (wholePieces L) r.val := by
    funext k j
    unfold spectra
    rw [e]
    rfl
  have hb := H₁.sub H₂
  rw [← he] at hb
  refine ⟨h,hb.2.trans ?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))


/-- Agreement of the error kernels on an output set. -/
def ErrorOn (W : Set A.Base) (E S : BundleKernel D D) : Prop :=
  ∀ i (v : Tests A i q), (∀ a, Inside (A := A) W i (v a)) →
    ∀ j f, bundleKernelAction S i j f v = bundleKernelAction E i j f v

theorem errorOnOfLocalized {ρ : A.Base → ℂ} {W : Set A.Base} {E : BundleKernel D D}
    (hρ : ∀ x ∈ W, ρ x = 1) (he : LeftLocalized ρ E) :
    ∃ S, Smooth S ∧ ErrorOn W E S := by
  obtain ⟨S,hS,h⟩ := he
  refine ⟨S,hS,fun i v hv j f => ?_⟩
  obtain ⟨w,hw,eq⟩ := h i j f v
  have e : w = v := by
    funext a
    ext x
    by_cases hx : x ∈ patch A i
    · rw [hw a x hx]
      by_cases ht : x ∈ tsupport (v a)
      · rw [hρ _ (hv a ht),one_mul]
      · rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((w a).tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx ((v a).tsupport_subset h))]
  rwa [e] at eq

theorem testError {B : BundleKernel R D} {E S : BundleKernel D D}
    {z r : DistributionSection D} {W : Set A.Base} (h : Error B P E)
    (he : ErrorOn W E S) (actP : Acts P u y) (actB : Acts B y z) (actS : Acts S u r)
    (i : A.Index) (a : Fin q) (f : TestSpace (patch A i)) (hf : Inside (A := A) W i f) :
    u.val i a f = z.val i a f - r.val i a f := by
  have hv (b : Fin q) : Inside (A := A) W i ((Pi.single a f : Tests A i q) b) := by
    by_cases hba : b = a
    · simpa [hba] using hf
    · simp [Inside,Pi.single_eq_of_ne hba]
  have eq := distributionError h actP actB actS i _ _ (he i _ hv)
  simp only [evaluateSingle] at eq
  rw [eq,sub_sub_cancel]

theorem spectraError {B : BundleKernel R D} {E S : BundleKernel D D}
    {z r : DistributionSection D} (h : Error B P E) (he : ErrorOn (tsupport φ) E S)
    (actP : Acts P u y) (actB : Acts B y z) (actS : Acts S u r)
    (hφ : Cut A V φ) (L : Pieces A φ) :
    spectra L u = spectra L z - spectra L r := by
  have hc : Cut A (tsupport φ) φ := ⟨hφ.1,Set.Subset.rfl,hφ.2.2⟩
  funext k a ξ
  let e := JointAnalysis.AN11.planeWave (WithLp.toLp 2
      (fun j => (frequencyScale n ξ j : ℂ)))
  let f := P102.U4.coefficientTestProduct
    ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ (L.cut k)
  have hf : Inside (A := A) (tsupport φ) (L.idx k) f :=
    tsupport_mul_subset_right.trans (L.inside hc k)
  exact testError h he actP actB actS _ a f hf

/-- The localized inverse gives an all-orders kernel and a single Fourier
identity on every chart piece. The choice precedes both real orders. -/
theorem localInverse (param : Parametrix.Expected.localized) (hp : Proper m P)
    (hV : IsOpen V) (hell : ∀ z : PuncturedCotangent A, z.val.1 ∈ V → BundleEllipticAt m P z)
    (hφ : Cut A V φ) :
    ∃ B : BundleKernel R D, Proper (-m) B ∧ ∃ S : BundleKernel D D,
      (∀ d, IsBundlePsi d S) ∧
      ∀ u y z r, Acts P u y → Acts B y z → Acts S u r →
      ∀ L : Pieces A φ, spectra L u = spectra L z - spectra L r := by
  obtain ⟨ρ,hρ,h₁⟩ := cutoffNear A hV hφ.1 hφ.2.1
  obtain ⟨B,hB,E,hE,hL⟩ := (param hp V hV hell ρ hρ.1 hρ.2.1 hρ.2.2).1
  obtain ⟨S,hS,h⟩ := errorOnOfLocalized (fun x hx => (h₁ x hx).self_of_nhds) hL
  exact ⟨B,hB,S,smoothKernelOrders hS,fun _ _ _ _ a b c => spectraError hE h a b c hφ⟩


section Transition
open P102.U4 (SmoothChart coefficientTestProduct)
open private pairCLM pair_apply pair_ext pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

abbrev common (A : SmoothAtlas n) (i j : A.Index) : TopologicalSpace.Opens (E n) :=
  ⟨overlap A i j,(A.chart j).isOpen_inter_preimage_symm (A.chart i).open_source⟩

lemma overlapMap (A : SmoothAtlas n) (i j : A.Index) :
    Set.MapsTo (transition A i j) (overlap A i j) (overlap A j i) := by
  intro t ht
  refine ⟨(A.chart i).map_source ht.2,?_⟩
  change (A.chart i).symm (A.chart i ((A.chart j).symm t)) ∈ (A.chart j).source
  rw [(A.chart i).left_inv ht.2]
  exact (A.chart j).map_target ht.1

lemma overlapInv (A : SmoothAtlas n) (i j : A.Index) (t : E n) (ht : t ∈ overlap A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv ht.2,(A.chart j).right_inv ht.1]

/-- From i-coordinates on the overlap to j-coordinates. -/
def frameChart (A : SmoothAtlas n) (i j : A.Index) :
    SmoothChart (common A i j) (common A j i) where
  toFun := transition A j i
  invFun := transition A i j
  mapsTo := overlapMap A j i
  inv_mapsTo := overlapMap A i j
  left_inv := overlapInv A j i
  right_inv := overlapInv A i j
  smooth := A.smooth j i
  inv_smooth := A.smooth i j

def times {U : TopologicalSpace.Opens (E n)} (c f : TestSpace U) : TestSpace U :=
  coefficientTestProduct ⟨c,c.contDiff.contDiffOn⟩ f

def restrictBy (A : SmoothAtlas n) (i j : A.Index) (c : TestSpace (patch A j))
    (f : TestSpace (patch A i)) : TestSpace (patch A i) :=
  coefficientTestProduct ⟨_,lift_smooth (A := A) j c i⟩ f

lemma restrictBy_apply (i j : A.Index) (c : TestSpace (patch A j))
    (f : TestSpace (patch A i)) (t : E n) :
    restrictBy A i j c f t = liftCut A j c ((A.chart i).symm t) * f t := rfl

lemma restrictBy_support (i j : A.Index) (c : TestSpace (patch A j))
    (f : TestSpace (patch A i)) :
    tsupport (restrictBy A i j c f) ⊆ overlap A j i := by
  let g := restrictBy A i j c f
  intro x hx
  have hx' := g.tsupport_subset hx
  refine ⟨hx',?_⟩
  have h : (A.chart i).symm x ∈ tsupport (liftCut A j c) := by
    apply ((A.chart i).continuousAt_symm hx').continuousWithinAt.mem_closure hx
    intro t ht
    exact left_ne_zero_of_mul (show liftCut A j c ((A.chart i).symm t) * f t ≠ 0 from ht)
  obtain ⟨y,hy,e⟩ := lift_support (A := A) j c h
  change (A.chart i).symm x ∈ (A.chart j).source
  exact e ▸ (A.chart j).map_target (c.tsupport_subset hy)

private theorem transition_integral (i j : A.Index) (c f : TestSpace (patch A j))
    (a b : Fin q) (v : TestSpace (patch A i)) (w : TestSpace (patch A j))
    (hw : ⇑w = (overlap A i j).indicator (fun t =>
      D.S i j t a b * restrictBy A i j c v (transition A i j t) *
        (absJacobian (transition A i j) t : ℂ))) :
    testPairing (fun x => components D i j (Pi.single b (times c f)) x a) v =
      pairCLM f w := by
  let F := frameChart A i j
  let H := fun x => components D i j (Pi.single b (times c f)) x a * v x
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (common A i j).isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn H
  rw [F.inv_image] at hcov
  rw [pair_apply]
  change (∫ x, H x) = ∫ y, w y * f y
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (common A j i : Set _))
    (f := H) (by intro x hx; simp [H,components,Set.indicator_of_notMem (show x ∉ overlap A j i from hx)]),
    hcov]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (common A i j : Set _))
    (f := fun y => w y * f y) (by
      intro y hy
      rw [hw,Set.indicator_of_notMem (show y ∉ overlap A i j from hy),zero_mul])]
  apply setIntegral_congr_fun (common A i j).isOpen.measurableSet
  intro y hy
  have hy' : y ∈ overlap A i j := hy
  have comp : components D i j (Pi.single b (times c f)) (transition A i j y) a =
      D.S i j y a b * (c y * f y) := by
    rw [components,Set.indicator_of_mem (overlapMap A i j hy'),overlapInv A i j y hy',
      Matrix.mulVec,dotProduct,Finset.sum_eq_single b]
    · rw [Pi.single_eq_same]
      rfl
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl]
      simp
    · simp
  have lift : liftCut A j c ((A.chart i).symm (transition A i j y)) = c y := by
    rw [transition,(A.chart i).left_inv hy'.2,liftCut,
      Set.indicator_of_mem ((A.chart j).map_target hy'.1),(A.chart j).right_inv hy'.1]
  change absJacobian (transition A i j) y •
    (components D i j (Pi.single b (times c f)) (transition A i j y) a *
      v (transition A i j y)) = w y * f y
  rw [comp,hw,Set.indicator_of_mem hy',restrictBy_apply,lift,Complex.real_smul]
  ring

/-- The local transpose on the input chart j is characterized by testing
against arbitrary single-component sections in that chart. -/
def RepresentsInput (D : FrameBundle A q) (i j : A.Index) (v : Tests A i q)
    (c : TestSpace (patch A j)) (w : Tests A j q) : Prop :=
  ∀ b f, dualPair D i j v (Pi.single b (times c f)) = pairCLM f (w b)

lemma localizePair (u : DistributionSection D) (i j : A.Index) (v : Tests A i q)
    (c : TestSpace (patch A j)) :
    ∃ w, RepresentsInput D i j v c w ∧
      evaluate u i (fun a => restrictBy A i j c (v a)) = evaluate u j w := by
  choose t ht he using fun a => u.glue i j a _ (restrictBy_support i j c (v a))
  refine ⟨fun b => ∑ a, t a b,?_,?_⟩
  · intro b f
    unfold dualPair
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => transition_integral i j c f a b (v a) _ (ht a b))
  · simp only [evaluate,he,map_sum]
    rw [Finset.sum_comm]

end Transition
section Independence
open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- All the base points seen by the chart tests of a finite expansion. -/
def familySupport (A : SmoothAtlas n) (i : ι → A.Index) (v : ∀ k, Tests A (i k) q) :=
  ⋃ k, ⋃ a, (A.chart (i k)).symm '' tsupport (v k a)

lemma compactFamily (i : ι → A.Index) (v : ∀ k, Tests A (i k) q) :
    IsCompact (familySupport A i v) :=
  isCompact_iUnion fun k => isCompact_iUnion fun a =>
    (v k a).hasCompactSupport.image_of_continuousOn
      ((A.chart (i k)).continuousOn_symm.mono (v k a).tsupport_subset)

def restrictedValue (u : DistributionSection D) (i : ι → A.Index) (v : ∀ k, Tests A (i k) q)
    (j : A.Index) (c : TestSpace (patch A j)) : ℂ :=
  ∑ k, evaluate u (i k) (fun a => restrictBy A (i k) j c (v k a))

theorem restrictFamily (u : DistributionSection D) (i : ι → A.Index)
    (v : ∀ k, Tests A (i k) q) (j : A.Index) (c : TestSpace (patch A j)) :
    ∃ w : Tests A j q, restrictedValue u i v j c = evaluate u j w ∧
      ∀ b f, ∑ k, dualPair D (i k) j (v k) (Pi.single b (times c f)) = pairCLM f (w b) := by
  choose t ht he using fun k => localizePair u (i k) j (v k) c
  refine ⟨fun b => ∑ k, t k b,?_,?_⟩
  · simp only [restrictedValue,he]
    simp only [evaluate,map_sum]
    rw [Finset.sum_comm]
  · intro b f
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => ht k b f)

theorem partitionValue (u : DistributionSection D) (i : ι → A.Index)
    (v : ∀ k, Tests A (i k) q) (j : κ → A.Index) (c : ∀ l, TestSpace (patch A (j l)))
    (h : ∀ x ∈ familySupport A i v, ∑ l, liftCut A (j l) (c l) x = 1) :
    ∑ k, evaluate u (i k) (v k) = ∑ l, restrictedValue u i v (j l) (c l) := by
  unfold restrictedValue
  rw [Finset.sum_comm (s := Finset.univ (α := κ))]
  apply Finset.sum_congr rfl
  intro k _
  unfold evaluate
  rw [Finset.sum_comm (s := Finset.univ (α := κ))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← map_sum]
  apply congrArg (u.val (i k) a)
  ext t
  change v k a t = FunLike.coeAddMonoidHom (TestSpace (patch A (i k))) (E n) ℂ
    (∑ l, restrictBy A (i k) (j l) (c l) (v k a)) t
  rw [map_sum,Finset.sum_apply]
  change v k a t = ∑ l, liftCut A (j l) (c l) ((A.chart (i k)).symm t) * v k a t
  rw [← Finset.sum_mul]
  by_cases ht : t ∈ tsupport (v k a)
  · rw [h _ (Set.mem_iUnion₂.mpr ⟨k,a,t,ht,rfl⟩),one_mul]
  · rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]

/-- Distribution sections respect all finite test-density relations which
vanish on compact chart sections. No choice of a preferred transpose is needed. -/
theorem evaluation_congr (u : DistributionSection D) (i : ι → A.Index)
    (v : ∀ k, Tests A (i k) q) (j : κ → A.Index) (w : ∀ l, Tests A (j l) q)
    (h : ∀ l f, ∑ k, dualPair D (i k) l (v k) f = ∑ k, dualPair D (j k) l (w k) f) :
    ∑ k, evaluate u (i k) (v k) = ∑ k, evaluate u (j k) (w k) := by
  obtain ⟨N,c,_,hc⟩ := finitePartition A ((compactFamily i v).union (compactFamily j w))
  rw [partitionValue u i v (fun l => (c l).1) (fun l => (c l).2)
    (fun x hx => hc x (.inl hx)),partitionValue u j w (fun l => (c l).1)
    (fun l => (c l).2) (fun x hx => hc x (.inr hx))]
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨t,ht,et⟩ := restrictFamily u i v (c l).1 (c l).2
  obtain ⟨r,hr,er⟩ := restrictFamily u j w (c l).1 (c l).2
  have e : t = r := by
    funext b
    apply pair_ext
    intro f
    exact (et b f).symm.trans ((h _ _).trans (er b f))
  rw [ht,hr,e]

end Independence

section OutputGlue

lemma prodSupport {U W : TopologicalSpace.Opens (E n)} (f : TestSpace U) (g : TestSpace W) :
    tsupport (productTest f g) ⊆ tsupport f ×ˢ tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  change f p.1 * g p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),subset_tsupport _ (right_ne_zero_of_mul hp)⟩

lemma prod_zero_left {U W : TopologicalSpace.Opens (E n)} (f : TestSpace W) :
    productTest (0 : TestSpace U) f = 0 := by
  ext x
  exact zero_mul (f x.2)

lemma prod_zero_right {U W : TopologicalSpace.Opens (E n)} (f : TestSpace U) :
    productTest f (0 : TestSpace W) = 0 := by
  ext x
  exact mul_zero (f x.1)

lemma actionSingle (P : BundleKernel D R) (i j : A.Index)
    (a : Fin q) (v : TestSpace (patch A i)) (f : Tests A j q) :
    bundleKernelAction P i j f (Pi.single a v) =
      ∑ b, P.val i j a b (productTest v (f b)) := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb,prod_zero_left]
  · simp

def moveDensity (R : FrameBundle A q) (i k : A.Index) (a : Fin q)
    (v : TestSpace (patch A i)) (h : tsupport v ⊆ overlap A k i) : Tests A k q :=
  fun b =>
    let t : TestSpace (common A k i) := ⟨v,v.contDiff,v.hasCompactSupport,h⟩
    let w := P102.U4.coefficientTestProduct ⟨_,R.smooth i k a b⟩
      ((frameChart A i k).transportTest t)
    ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans Set.inter_subset_left⟩

lemma moveDensity_eq (R : FrameBundle A q) (i k : A.Index) (a : Fin q)
    (v : TestSpace (patch A i)) (h : tsupport v ⊆ overlap A k i) (b : Fin q) :
    ⇑(moveDensity R i k a v h b) = (overlap A i k).indicator (fun t =>
      R.S i k t a b * v (transition A i k t) * (absJacobian (transition A i k) t : ℂ)) := by
  funext t
  change R.S i k t a b * (overlap A i k).indicator (fun y =>
    absJacobian (transition A i k) y • v (transition A i k y)) t = _
  by_cases ht : t ∈ overlap A i k
  · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,Complex.real_smul]
    ring
  · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,mul_zero]

lemma selfOverlap (A : SmoothAtlas n) (i : A.Index) :
    (patch A i : Set _) ⊆ overlap A i i :=
  fun _ h => ⟨h,(A.chart i).map_target h⟩

lemma transition_self (A : SmoothAtlas n) (i : A.Index) (x : E n) (hx : x ∈ overlap A i i) :
    transition A i i x = x := (A.chart i).right_inv hx.1

lemma outputEntry (P : BundleKernel D R) (i k j : A.Index) (a b : Fin q)
    (v : TestSpace (patch A i)) (h : tsupport v ⊆ overlap A k i)
    (f : TestSpace (patch A j)) :
    P.val i j a b (productTest v f) =
      ∑ c, P.val k j c b (productTest (moveDensity R i k a v h c) f) := by
  obtain ⟨g,hg,e⟩ := P.glue i j k j a b (productTest v f)
    ((prodSupport v f).trans (Set.prod_mono h (f.tsupport_subset.trans (selfOverlap A j))))
  rw [e]
  apply Finset.sum_congr rfl
  intro c _
  have he (d : Fin q) : g c d = if d = b then productTest (moveDensity R i k a v h c) f
      else 0 := by
    ext z
    rw [hg]
    by_cases hx : z.1 ∈ overlap A i k
    · by_cases hy : z.2 ∈ overlap A j j
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy),transition_self A j _ hy,
          D.unit j _ hy.1,Matrix.one_apply]
        split_ifs
        · change _ * _ * (v _ * f _) * _ = moveDensity R i k a v h c z.1 * f z.2
          rw [moveDensity_eq,Set.indicator_of_mem hx]
          ring
        · simp
      · rw [Set.indicator_of_notMem (fun hz => hy hz.2)]
        have hz := image_eq_zero_of_notMem_tsupport
          (fun hz => hy (selfOverlap A j (f.tsupport_subset hz)))
        split_ifs
        · exact (mul_eq_zero_of_right _ hz).symm
        · rfl
    · rw [Set.indicator_of_notMem (fun hz => hx hz.1)]
      have hz := congrFun (moveDensity_eq R i k a v h c) z.1
      rw [Set.indicator_of_notMem hx] at hz
      split_ifs
      · exact (mul_eq_zero_of_left hz _).symm
      · rfl
  rw [Finset.sum_eq_single b]
  · simp [he]
  · intro d _ hd
    simp [he,hd]
  · simp

theorem outputGlue (P : BundleKernel D R) (i k : A.Index) (a : Fin q)
    (v : TestSpace (patch A i)) (h : tsupport v ⊆ overlap A k i)
    (j : A.Index) (f : Tests A j q) :
    bundleKernelAction P i j f (Pi.single a v) =
      bundleKernelAction P k j f (moveDensity R i k a v h) := by
  rw [actionSingle]
  unfold bundleKernelAction
  rw [Finset.sum_comm (f := fun c b =>
    P.val k j c b (productTest (moveDensity R i k a v h c) (f b)))]
  exact Finset.sum_congr rfl (fun b _ => outputEntry P i k j a b v h _)

end OutputGlue

section Extension
open TopologicalSpace

/-- Pairing obtained from a finite transpose expansion. -/
def Value (P : BundleKernel D R) (u : DistributionSection D) (i : A.Index)
    (v : Tests A i q) (z : ℂ) : Prop :=
  ∃ N j w, Transpose P i v N j w ∧ z = ∑ k, evaluate u (j k) (w k)

lemma Value.ofFamily {i : A.Index} {v : Tests A i q} {z : ℂ}
    {ι : Type} [Fintype ι] (j : ι → A.Index) (w : ∀ k, Tests A (j k) q)
    (h : ∀ l f, bundleKernelAction P i l f v = ∑ k, dualPair D (j k) l (w k) f)
    (e : z = ∑ k, evaluate u (j k) (w k)) : Value P u i v z := by
  let t := (Fintype.equivFin ι).symm
  refine ⟨_,j ∘ t,fun k => w (t k),fun l f => ?_,?_⟩
  · exact (h l f).trans (Fintype.sum_equiv t
      (fun k => dualPair D (j (t k)) l (w (t k)) f) _ (fun _ => rfl)).symm
  · exact e.trans (Fintype.sum_equiv t (fun k => evaluate u (j (t k)) (w (t k))) _
      (fun _ => rfl)).symm

theorem Value.congr {i k : A.Index} {v : Tests A i q} {w : Tests A k q} {z z' : ℂ}
    (hv : Value P u i v z) (hw : Value P u k w z')
    (he : ∀ j f, bundleKernelAction P i j f v = bundleKernelAction P k j f w) : z = z' := by
  obtain ⟨_,l,g,hg,rfl⟩ := hv
  obtain ⟨_,s,t,ht,rfl⟩ := hw
  exact evaluation_congr u l g s t (fun j f => (hg j f).symm.trans ((he j f).trans (ht j f)))

lemma Value.components {i : A.Index} (v : Tests A i q) (z : Fin q → ℂ)
    (h : ∀ a, Value P u i (Pi.single a (v a)) (z a)) : Value P u i v (∑ a, z a) := by
  unfold Value at h
  choose N j w ht he using h
  refine Value.ofFamily (ι := Σ a, Fin (N a)) (fun p => j p.1 p.2)
    (fun p => w p.1 p.2) ?_ ?_
  · intro l f
    rw [Fintype.sum_sigma]
    unfold bundleKernelAction
    apply Finset.sum_congr rfl
    intro a _
    exact (actionSingle P i l a (v a) f).symm.trans (ht a l f)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun a _ => he a)

/-- It suffices to construct the transpose action locally on each compact
output support and for one output component at a time. -/
def StageValues (P : BundleKernel D R) (u : DistributionSection D) : Prop :=
  ∀ i a (K : Compacts (E n)), (K : Set (E n)) ⊆ patch A i →
    ∃ T : DistributionSpace (patch A i), ∀ v : TestSpace (patch A i), tsupport v ⊆ K →
      Value P u i (Pi.single a v) (T v)

lemma componentAction (h : StageValues P u) (i : A.Index) (a : Fin q) :
    ∃ T : DistributionSpace (patch A i), ∀ v, Value P u i (Pi.single a v) (T v) := by
  choose L hL using h i a
  let t := fun v : TestSpace (patch A i) =>
    L ⟨tsupport v,v.hasCompactSupport⟩ v.tsupport_subset v
  have ht (v : TestSpace (patch A i)) : Value P u i (Pi.single a v) (t v) :=
    hL _ _ v Set.Subset.rfl
  refine ⟨TestFunction.limitCLM ℂ t
    (fun K hk => (L K hk).comp (TestFunction.ofSupportedInCLM ℂ hk)) ?_,ht⟩
  intro K hk f
  exact (ht (TestFunction.ofSupportedIn hk f)).congr
    (hL K hk (TestFunction.ofSupportedIn hk f) f.tsupport_subset) (fun _ _ => rfl)

theorem actionOfStages (h : StageValues P u) : ∃! y, Acts P u y := by
  choose T hT using componentAction h
  have e (i) (v : Tests A i q) : Value P u i v (∑ a, T i a (v a)) :=
    Value.components v _ (fun a => hT i a (v a))
  have gl : ∀ i j a (f : TestSpace (patch A i)) (hf : tsupport f ⊆ overlap A j i),
      T i a f = ∑ b, T j b (moveDensity R i j a f hf b) :=
    fun i j a f hf => (hT i a f).congr (e _ _) (outputGlue P i j a f hf)
  let y : DistributionSection R := ⟨T,fun i j a f hf =>
    ⟨_,moveDensity_eq R i j a f hf,gl i j a f hf⟩⟩
  have act : Acts P u y := by
    intro i v
    obtain ⟨N,j,w,hw,_⟩ := e i v
    refine ⟨⟨N,j,w,hw⟩,fun l s t ht => ?_⟩
    exact (e i v).congr (show Value P u i v (∑ k, evaluate u (s k) (t k)) from
      ⟨l,s,t,ht,rfl⟩) (fun _ _ => rfl)
  exact ⟨y,act,fun _ hz => hz.unique act⟩

end Extension

section Blocks
open TopologicalSpace KernelLimit AmplitudeReduction
open P102.U4 (WholeTests coefficientTestProduct)
variable {U W : Opens (E n)}

def clip (c : TestSpace U) : WholeTests n ℂ →L[ℂ] TestSpace U :=
  let t : WholeTests n ℂ := ⟨c,c.contDiff,c.hasCompactSupport,Set.subset_univ _⟩
  let Y : Compacts (E n) := ⟨tsupport c,c.hasCompactSupport⟩
  let b : P102.U4.SmoothFunctions ℂ (⊤ : Opens (E n)) →L[ℂ] P102.U4.FixedSupport n ℂ Y :=
    ⟨P102.U4.smoothCutoffStage t,P102.U4.smoothCutoffStage_continuous t⟩
  (P102.U4.stageInclusion ℂ (K := Y) c.tsupport_subset).comp
    (b.comp ((P102.U4.schwartzToSmooth n ℂ).comp (P102.U4.testToSchwartzCLM n ℂ)))

lemma clip_apply (c : TestSpace U) (v : WholeTests n ℂ) (x : E n) :
    clip c v x = v x * c x := rfl

def ambient (U : Opens (E n)) : TestSpace U →L[ℂ] WholeTests n ℂ :=
  TestFunction.monoCLM ℂ

lemma ambient_apply (f : TestSpace U) (x : E n) : ambient U f x = f x := by
  unfold ambient
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,le_top⟩]

abbrev RectKernel (U W : Opens (E n)) := RectangleTest U W →L[ℂ] ℂ

/-- A compact rectangle in coordinates, extended by zero to the ambient square. -/
def Block (m : ℝ) (H : RectKernel U W) (d : TestSpace U) (c : TestSpace W) : Prop :=
  ∃ K : Kernel (n := n) ⊤, IsProperPsi m K ∧
    ∀ u v : WholeTests n ℂ, kernelAction K u v = H (productTest (clip d v) (clip c u))

lemma proper_of_compact {K : Kernel (n := n) ⊤} {C : Set (E n × E n)}
    (hc : IsCompact C) (h : ∀ v : KernelTest (n := n) ⊤, tsupport v ⊆ Cᶜ → K v = 0) :
    ProperlySupported K := by
  have sub : kernelSupport K ⊆ C := by
    intro z hz
    by_contra hn
    exact hz.2 ⟨Cᶜ,⟨hc.isClosed.isOpen_compl,fun _ _ => ⟨trivial,trivial⟩,h⟩,hn⟩
  have hk : IsCompact (kernelSupport K) := by
    simpa only [Set.inter_eq_self_of_subset_left sub] using
      (ProperAction.compact_support_piece (K := K) hc (fun _ _ => ⟨trivial,trivial⟩))
  intro Y _ hy
  exact ⟨hk.inter_right (hy.isClosed.preimage continuous_fst),
    hk.inter_right (hy.isClosed.preimage continuous_snd)⟩

theorem diagonalBlock {K : Kernel U} (hk : IsPsi m K) (d c : TestSpace U) :
    Block m K d c := by
  obtain ⟨p,L,hp,hL,e⟩ := ProperAction.local_rectangle hk d c
  let b := fun z : E n × E n => d z.1 * c z.2
  let p' := scaleBase b p
  have hb : ContDiff ℝ ∞ b := (d.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)
  have hs : Function.support b ⊆ tsupport d ×ˢ tsupport c := by
    intro z hz
    change d z.1 * c z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have ha : IsAmplitude Set.univ m p' :=
    (scale_supported hb (IsCompact.union d.hasCompactSupport c.hasCompactSupport)
      (Set.union_subset d.tsupport_subset c.tsupport_subset)
      (hs.trans (Set.prod_mono Set.subset_union_left Set.subset_union_right)) hp).1
  obtain ⟨Q,hQ,_⟩ := distributionLimit (U := ⊤) ha
  obtain ⟨k,hk',hreg,_⟩ := regular (U := ⊤) ha hQ
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have scale (ε : ℝ) (z : E n × E n) :
      cutoffKernel p' χ ε z = b z * cutoffKernel p χ ε z := by
    unfold cutoffKernel inverseFourier
    change _ * (∫ ξ, _ * (b z * p (z.1,z.2,ξ) * χ (ε • ξ)) ∂euclideanVolume n) = _
    rw [mul_left_comm (b z),← integral_const_mul (b z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  refine ⟨Q,⟨⟨⟨k,hk',hreg⟩,fun x hx => ⟨⊤,hx,Q,⟨le_rfl,fun _ => rfl⟩,p',ha,hQ⟩⟩,
    proper_of_compact (d.hasCompactSupport.prod c.hasCompactSupport) ?_⟩,?_⟩
  · intro v hv
    apply tendsto_nhds_unique (hQ χ hχ v)
    apply tendsto_const_nhds.congr'
    filter_upwards with ε
    symm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    rw [scale]
    by_cases h : z ∈ tsupport v
    · rw [show b z = 0 by by_contra hn; exact hv h (hs hn),zero_mul,zero_mul]; rfl
    · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]; rfl
  · intro u v
    refine Eq.trans ?_ (e u v).1.symm
    unfold kernelAction
    apply tendsto_nhds_unique (hQ χ hχ _)
    apply (hL χ hχ _).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    change cutoffKernel p χ ε z * (v z.1 * d z.1 * (u z.2 * c z.2)) =
      cutoffKernel p' χ ε z * (v z.1 * u z.2)
    rw [scale]
    unfold b
    ring

lemma clip_support (d : TestSpace U) (v : WholeTests n ℂ) :
    tsupport (clip d v) ⊆ tsupport d := tsupport_mul_subset_right

theorem smoothBlock {H : RectKernel U W} {d : TestSpace U} {c : TestSpace W}
    {G : Set (E n × E n)} (ho : IsOpen G) (hs : tsupport d ×ˢ tsupport c ⊆ G)
    (g : E n × E n → ℂ) (hg : ContDiffOn ℝ ∞ g G)
    (h : ∀ t : RectangleTest U W, tsupport t ⊆ G → H t = ∫ z, g z * t z ∂(euclideanVolume n).prod (euclideanVolume n))
    (m : ℝ) : Block m H d c := by
  let k := fun z : E n × E n => g z * (d z.1 * c z.2)
  have hz (z : E n × E n) (he : z ∉ tsupport d ×ˢ tsupport c) : k z = 0 := by
    by_contra hn
    have hn' : d z.1 * c z.2 ≠ 0 := right_ne_zero_of_mul hn
    exact he ⟨subset_tsupport _ (left_ne_zero_of_mul hn'),subset_tsupport _ (right_ne_zero_of_mul hn')⟩
  have hd : ContDiff ℝ ∞ k := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases he : z ∈ tsupport d ×ˢ tsupport c
    · exact (hg.contDiffAt (ho.mem_nhds (hs he))).mul
        ((d.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)).contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport d).prod (isClosed_tsupport c)).isOpen_compl.mem_nhds he]
        with z' he'
      exact hz z' he'
  obtain ⟨p,hp,he⟩ := ProperAction.smooth_amplitude hd ⊤ m
  obtain ⟨Q,hQ,_⟩ := distributionLimit (U := ⊤) hp
  have hsm : IsSmoothingKernel Q := ⟨k,hd.contDiffOn,he Q hQ⟩
  refine ⟨Q,⟨ProperCalculus.smoothing.mpr hsm m,
    proper_of_compact (d.hasCompactSupport.prod c.hasCompactSupport) ?_⟩,?_⟩
  · intro v hv
    rw [he Q hQ]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases h' : z ∈ tsupport v
    · exact mul_eq_zero_of_left (hz z (hv h')) _
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h')
  · intro u v
    rw [kernelAction,he Q hQ,h _ ((prodSupport _ _).trans
      ((Set.prod_mono (clip_support d v) (clip_support c u)).trans hs))]
    apply integral_congr_ae
    filter_upwards with z
    change g z * (d z.1 * c z.2) * (v z.1 * u z.2) =
      g z * (v z.1 * d z.1 * (u z.2 * c z.2))
    ring

def Separated (A : SmoothAtlas n) (i j : A.Index)
    (d : TestSpace (patch A i)) (c : TestSpace (patch A j)) : Prop :=
  ∀ x ∈ tsupport d, ∀ y ∈ tsupport c, (A.chart i).symm x ≠ (A.chart j).symm y

theorem offBlock (hp : BundleSmoothOffDiagonal P) {i j : A.Index}
    {d : TestSpace (patch A i)} {c : TestSpace (patch A j)} (hs : Separated A i j d c)
    (a b : Fin q) (m : ℝ) : Block m (P.val i j a b) d c := by
  obtain ⟨g,hg,h⟩ := hp i j a b
  refine smoothBlock ?_ ?_ g hg h m
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,he⟩
    have hx := (A.chart i).continuousAt_symm hz.1
    have hy := (A.chart j).continuousAt_symm hz.2
    exact inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz)
      (((hx.comp continuousAt_fst).prodMk_nhds (hy.comp continuousAt_snd))
        ((isClosed_diagonal (X := A.Base)).isOpen_compl.mem_nhds he))
  · exact fun z hz => ⟨⟨d.tsupport_subset hz.1,c.tsupport_subset hz.2⟩,hs _ hz.1 _ hz.2⟩

lemma clip_ambient (d v : TestSpace U) : clip d (ambient U v) = times d v := by
  ext x
  rw [clip_apply,ambient_apply]
  exact mul_comm _ _

/-- A transpose representative supported in the input chart. -/
theorem Block.transpose {H : RectKernel U W} {d : TestSpace U} {c : TestSpace W}
    (h : Block m H d c) :
    ∃ S : TestSpace U →L[ℂ] TestSpace W, ∀ v f,
      H (productTest (times d v) (times c f)) = testPairing f (S v) := by
  obtain ⟨K,hK,eq⟩ := h
  obtain ⟨_,_,_,s,_,ht,_⟩ := ProperAction.actions hK
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff c.hasCompactSupport c.tsupport_subset
  refine ⟨(clip θ).comp (s.comp (ambient U)),fun v f => ?_⟩
  let r := ambient W (times θ f)
  have er : clip c r = times c f := by
    ext x
    rw [clip_apply,ambient_apply]
    change θ x * f x * c x = c x * f x
    by_cases hx : x ∈ tsupport c
    · rw [(hθ x hx).self_of_nhds,one_mul,mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]
  rw [← clip_ambient d v,← er,← eq]
  refine (ht.1 (ambient U v) r).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change s (ambient U v) x * ambient W (times θ f) x =
    f x * (s (ambient U v) x * θ x)
  rw [ambient_apply]
  change _ * (θ x * f x) = _
  ring

end Blocks

section InputGlue
open TopologicalSpace P102.U4

lemma jacobian_self (A : SmoothAtlas n) (i : A.Index) (x : E n) (hx : x ∈ overlap A i i) :
    absJacobian (transition A i i) x = 1 := by
  have h : transition A i i =ᶠ[𝓝 x] id := by
    filter_upwards [(common A i i).isOpen.mem_nhds hx] with y hy
    exact transition_self A i y hy
  rw [absJacobian,h.fderiv_eq]
  simp

def entry (D : FrameBundle A q) (j l : A.Index) (b e : Fin q) (f : TestSpace (patch A l)) :=
  (overlap A l j).indicator (fun t => D.S j l (transition A l j t) e b * f (transition A l j t))

lemma entry_smooth (D : FrameBundle A q) (j l : A.Index) (b e : Fin q)
    (f : TestSpace (patch A l)) :
    ContDiffOn ℝ ∞ (entry D j l b e f) (patch A j : Set _) := by
  intro x hx
  by_cases h : x ∈ overlap A l j
  · have hc := ((D.smooth j l e b).comp (A.smooth l j) (overlapMap A l j)).mul
      (f.contDiff.comp_contDiffOn (A.smooth l j))
    have hn := (common A l j).isOpen.mem_nhds h
    apply ((hc.contDiffAt hn).congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [hn] with t ht
    exact Set.indicator_of_mem (show t ∈ overlap A l j from ht) _
  · have hn : (A.chart j).symm x ∉ tsupport (liftCut A l f) := by
      intro hh
      obtain ⟨z,hz,e'⟩ := lift_support (A := A) l f hh
      exact h ⟨hx,show (A.chart j).symm x ∈ (A.chart l).source from
        e' ▸ (A.chart l).map_target (f.tsupport_subset hz)⟩
    apply ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards [((A.chart j).continuousAt_symm hx).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with t ht
    by_cases hy : t ∈ overlap A l j
    · have he : liftCut A l f ((A.chart j).symm t) = 0 := image_eq_zero_of_notMem_tsupport ht
      rw [liftCut,Set.indicator_of_mem (show (A.chart j).symm t ∈ (A.chart l).source from hy.2)] at he
      rw [entry,Set.indicator_of_mem hy]
      exact mul_eq_zero_of_right _ he
    · exact Set.indicator_of_notMem hy _

def moved (D : FrameBundle A q) (j l : A.Index) (b e : Fin q)
    (c : TestSpace (patch A j)) (f : TestSpace (patch A l)) : TestSpace (patch A j) :=
  coefficientTestProduct ⟨_,entry_smooth D j l b e f⟩ c

lemma inputEntry (P : BundleKernel D R) (i j l : A.Index) (a b : Fin q)
    (v : TestSpace (patch A i)) (c : TestSpace (patch A j)) (f : TestSpace (patch A l)) :
    P.val i l a b (productTest v (restrictBy A l j c f)) =
      ∑ e, P.val i j a e (productTest v (moved D j l b e c f)) := by
  obtain ⟨g,hg,eq⟩ := P.glue i l i j a b _ ((prodSupport v (restrictBy A l j c f)).trans
    (Set.prod_mono (v.tsupport_subset.trans (selfOverlap A i)) (restrictBy_support l j c f)))
  have he (d e : Fin q) : g d e = if a = d then productTest v (moved D j l b e c f)
      else 0 := by
    ext z
    rw [hg]
    by_cases hx : z.1 ∈ overlap A i i
    · by_cases hy : z.2 ∈ overlap A l j
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy),transition_self A i _ hx,
          R.unit i _ hx.1,Matrix.one_apply,jacobian_self A i _ hx]
        split_ifs
        · change _ * _ * (v z.1 * restrictBy A l j c f (transition A l j z.2)) * _ =
            v z.1 * (entry D j l b e f z.2 * c z.2)
          rw [restrictBy_apply,entry,Set.indicator_of_mem hy]
          have hh : liftCut A j c ((A.chart l).symm (transition A l j z.2)) = c z.2 := by
            rw [transition,(A.chart l).left_inv hy.2,liftCut,
              Set.indicator_of_mem ((A.chart j).map_target hy.1),(A.chart j).right_inv hy.1]
          rw [hh,Complex.ofReal_one]
          ring
        · simp
      · rw [Set.indicator_of_notMem (fun hz => hy hz.2)]
        split_ifs
        · change 0 = v z.1 * (entry D j l b e f z.2 * c z.2)
          rw [entry,Set.indicator_of_notMem hy,zero_mul,mul_zero]
        · rfl
    · rw [Set.indicator_of_notMem (fun hz => hx hz.1)]
      have hv := image_eq_zero_of_notMem_tsupport (fun hz => hx (selfOverlap A i (v.tsupport_subset hz)))
      split_ifs
      · exact (mul_eq_zero_of_left hv _).symm
      · rfl
  rw [eq,Finset.sum_eq_single a]
  · simp [he]
  · intro d _ hd
    simp [he,Ne.symm hd]
  · simp

lemma sum_moved (D : FrameBundle A q) (j l : A.Index) (e : Fin q)
    (c : TestSpace (patch A j)) (f : Tests A l q) (x : E n) :
    (∑ b, moved D j l b e c (f b)) x = components D j l f x e * c x := by
  change FunLike.coeAddMonoidHom (TestSpace (patch A j)) (E n) ℂ (∑ b, moved D j l b e c (f b)) x = _
  rw [map_sum,Finset.sum_apply]
  change (∑ b, entry D j l b e (f b) x * c x) = _
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ overlap A l j
  · simp only [entry,components,Set.indicator_of_mem hx,Matrix.mulVec,dotProduct]
  · simp [entry,components,Set.indicator_of_notMem hx]

lemma product_sum {U W : Opens (E n)} (v : TestSpace U) {ι : Type} [Fintype ι]
    (f : ι → TestSpace W) : productTest v (∑ b, f b) = ∑ b, productTest v (f b) := by
  ext x
  change v x.1 * FunLike.coeAddMonoidHom (TestSpace W) (E n) ℂ (∑ b, f b) x.2 =
    FunLike.coeAddMonoidHom (RectangleTest U W) (E n × E n) ℂ (∑ b, productTest v (f b)) x
  rw [map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  rfl


lemma inputSum (P : BundleKernel D R) (i j l : A.Index) (a : Fin q)
    (v : TestSpace (patch A i)) (c : TestSpace (patch A j)) (f : Tests A l q) :
    bundleKernelAction P i l (fun b => restrictBy A l j c (f b)) (Pi.single a v) =
      ∑ e, P.val i j a e (productTest v (∑ b, moved D j l b e c (f b))) := by
  rw [actionSingle]
  simp only [product_sum,map_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin q)) (f := fun e b =>
    P.val i j a e (productTest v (moved D j l b e c (f b))))]
  exact Finset.sum_congr rfl (fun b _ => inputEntry P i j l a b v c (f b))

lemma testFactor (D : FrameBundle A q) (j l : A.Index) (e : Fin q)
    (c θ : TestSpace (patch A j)) (f : Tests A l q)
    (he : ∀ x ∈ tsupport c, θ x = 1) :
    ∑ b, moved D j l b e c (f b) = times c (∑ b, moved D j l b e θ (f b)) := by
  ext x
  rw [sum_moved]
  change _ = c x * (∑ b, moved D j l b e θ (f b)) x
  rw [sum_moved]
  by_cases hx : x ∈ tsupport c
  · rw [he x hx,mul_one,mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

def PartTranspose (P : BundleKernel D R) (i j : A.Index) (a : Fin q)
    (d : TestSpace (patch A i)) (c : TestSpace (patch A j))
    (T : Fin q → TestSpace (patch A i) →L[ℂ] TestSpace (patch A j)) : Prop :=
  ∀ v l f, bundleKernelAction P i l (fun b => restrictBy A l j c (f b))
    (Pi.single a (times d v)) = dualPair D j l (fun e => T e v) f

theorem partOfBlocks (P : BundleKernel D R) (i j : A.Index) (a : Fin q)
    (d : TestSpace (patch A i)) (c : TestSpace (patch A j))
    (h : ∀ b, Block m (P.val i j a b) d c) :
    ∃ T, PartTranspose P i j a d c T := by
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff c.hasCompactSupport c.tsupport_subset
  choose S hS using fun b => (h b).transpose
  refine ⟨fun e => (clip θ).comp ((ambient _).comp (S e)),fun v l f => ?_⟩
  rw [inputSum]
  apply Finset.sum_congr rfl
  intro e _
  rw [testFactor D j l e c θ f (fun x hx => (hθ x hx).self_of_nhds),hS]
  apply integral_congr_ae
  filter_upwards with x
  change (∑ b, moved D j l b e θ (f b)) x * S e v x =
    components D j l f x e * clip θ (ambient _ (S e v)) x
  rw [sum_moved,clip_apply,ambient_apply]
  ring

end InputGlue
section Support
open TopologicalSpace
open scoped Manifold

private lemma vanishRect {U W : Opens (E n)} (H : RectKernel U W) (v : RectangleTest U W)
    (h : ∀ z ∈ tsupport v, ∃ G : Set (E n × E n), IsOpen G ∧ z ∈ G ∧
      ∀ t : RectangleTest U W, tsupport t ⊆ G → H t = 0) : H v = 0 := by
  classical
  choose G ho hz he using h
  let S := tsupport v
  let O := fun x : S => G x x.property
  obtain ⟨d,hd⟩ := v.hasCompactSupport.elim_finite_subcover O (fun x => ho _ _)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hz x hx⟩)
  have cover : S ⊆ ⋃ k : d, O k.val := by
    intro x hx
    obtain ⟨p,hp,hx'⟩ := Set.mem_iUnion₂.mp (hd hx)
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hx'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E n × E n))
    (isClosed_tsupport v) (fun k : d => O k.val) (fun _ => ho _ _) cover
  let g := fun k : d => Complex.ofRealCLM ∘ (ρ k : E n × E n → ℝ)
  let t : d → RectangleTest U W := fun k =>
    ⟨g k * v, (Complex.ofRealCLM.contDiff.comp (ρ k).contMDiff.contDiff).mul v.contDiff,
      v.hasCompactSupport.mul_left,tsupport_mul_subset_right.trans v.tsupport_subset⟩
  have eq : ∑ k, t k = v := by
    ext x
    change FunLike.coeAddMonoidHom (RectangleTest U W) (E n × E n) ℂ (∑ k, t k) x = v x
    rw [map_sum,Finset.sum_apply]
    change (∑ k, (ρ k x : ℂ) * v x) = _
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hx : x ∈ S
    · rw [← finsum_eq_sum_of_fintype,ρ.sum_eq_one hx,Complex.ofReal_one,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  rw [← eq,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply he k.val.val k.val.property
  exact tsupport_mul_subset_left.trans
    ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ k)).trans (hρ k))

def productChange (A : SmoothAtlas n) (k r i l : A.Index) :=
  Prod.map (transition A k i) (transition A r l)

lemma changeContinuous (A : SmoothAtlas n) (k r i l : A.Index) :
    ContinuousOn (productChange A k r i l) (overlap A k i ×ˢ overlap A r l) :=
  (A.smooth k i).continuousOn.prodMap (A.smooth r l).continuousOn

theorem localVanish (P : BundleKernel D R) (i l : A.Index) (a b : Fin q)
    (z : E n × E n) (hz : z ∈ rectangle (patch A i) (patch A l))
    (h : ((A.chart i).symm z.1,(A.chart l).symm z.2) ∉ bundleKernelSupport P) :
    ∃ G : Set (E n × E n), IsOpen G ∧ z ∈ G ∧
      ∀ t : RectangleTest (patch A i) (patch A l), tsupport t ⊆ G → P.val i l a b t = 0 := by
  obtain ⟨k,r,O,hk,hr,ho,hm,_,he⟩ := not_not.mp h
  let V := overlap A k i ×ˢ overlap A r l
  have hv : IsOpen V := (common A k i).isOpen.prod (common A r l).isOpen
  let F := productChange A k r i l
  have hc : ContinuousOn F V := changeContinuous _ _ _ _ _
  refine ⟨V ∩ F ⁻¹' O,hc.isOpen_inter_preimage hv ho,⟨⟨⟨hz.1,hk⟩,⟨hz.2,hr⟩⟩,hm⟩,?_⟩
  intro t ht
  have sub : tsupport t ⊆ V := ht.trans Set.inter_subset_left
  obtain ⟨w,hw,eq⟩ := P.glue i l k r a b t sub
  rw [eq]
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  apply he
  have compact := t.hasCompactSupport.image_of_continuousOn (hc.mono sub)
  refine Set.Subset.trans (b := F '' tsupport t) (closure_minimal ?_ compact.isClosed)
    (Set.image_subset_iff.mpr (ht.trans Set.inter_subset_right))
  intro p hp
  change w c d p ≠ 0 at hp
  rw [hw] at hp
  by_cases hy : p ∈ overlap A i k ×ˢ overlap A l r
  · rw [Set.indicator_of_mem hy] at hp
    refine ⟨productChange A i l k r p, subset_tsupport _
      (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),?_⟩
    exact Prod.ext (overlapInv A i k _ hy.1) (overlapInv A l r _ hy.2)
  · exact (hp (Set.indicator_of_notMem hy _)).elim

def inputs (P : BundleKernel D R) (i : A.Index) (d : TestSpace (patch A i)) :=
  Prod.snd '' (bundleKernelSupport P ∩ Prod.fst ⁻¹' ((A.chart i).symm '' tsupport d))

lemma inputsCompact (hp : BundleProperlySupported P) (i : A.Index) (d : TestSpace (patch A i)) :
    IsCompact (inputs P i d) :=
  (hp.1 _ (d.hasCompactSupport.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono d.tsupport_subset))).image continuous_snd

lemma vanishInput (P : BundleKernel D R) (i l : A.Index) (a b : Fin q)
    (d v : TestSpace (patch A i)) (f : TestSpace (patch A l))
    (h : ∀ x ∈ inputs P i d, ∀ᶠ y in 𝓝 x, ∀ t ∈ patch A l, (A.chart l).symm t = y → f t = 0) :
    P.val i l a b (productTest (times d v) f) = 0 := by
  apply vanishRect
  intro z hz
  obtain ⟨hx,hy⟩ := prodSupport _ _ hz
  have hd : z.1 ∈ tsupport d := tsupport_mul_subset_left hx
  refine localVanish P i l a b _ ⟨d.tsupport_subset hd,f.tsupport_subset hy⟩ ?_
  intro he
  have ht := (A.chart l).continuousAt_symm (f.tsupport_subset hy)
  apply (mem_closure_iff_frequently.mp hy)
  filter_upwards [ht.preimage_mem_nhds (h _ ⟨((A.chart i).symm z.1,(A.chart l).symm z.2),⟨he,z.1,hd,rfl⟩,rfl⟩),
    (A.chart l).open_target.mem_nhds (f.tsupport_subset hy)] with t ht' ht''
  exact fun hn => hn (ht' t ht'' rfl)

end Support

section Assembly
open TopologicalSpace
variable {ι : Type} [Fintype ι]

def CoversInputs (P : BundleKernel D R) (i : A.Index) (d : TestSpace (patch A i))
    (j : ι → A.Index) (c : ∀ k, TestSpace (patch A (j k))) : Prop :=
  ∀ x ∈ inputs P i d, ∀ᶠ y in 𝓝 x, ∑ k, liftCut A (j k) (c k) y = 1

lemma insertPartition (P : BundleKernel D R) (i : A.Index) (d : TestSpace (patch A i))
    (j : ι → A.Index) (c : ∀ k, TestSpace (patch A (j k))) (hc : CoversInputs P i d j c)
    (a : Fin q) (v : TestSpace (patch A i)) (l : A.Index) (f : Tests A l q) :
    bundleKernelAction P i l f (Pi.single a (times d v)) =
      ∑ k, bundleKernelAction P i l (fun b => restrictBy A l (j k) (c k) (f b))
        (Pi.single a (times d v)) := by
  simp only [actionSingle]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_congr rfl
  intro b _
  let g := fun k => restrictBy A l (j k) (c k) (f b)
  have h : P.val i l a b (productTest (times d v) (f b - ∑ k, g k)) = 0 := by
    apply vanishInput
    intro x hx
    filter_upwards [hc x hx] with y hy
    rintro t _ rfl
    change f b t - FunLike.coeAddMonoidHom (TestSpace (patch A l)) (E n) ℂ (∑ k, g k) t = 0
    rw [map_sum,Finset.sum_apply]
    change f b t - (∑ k, liftCut A (j k) (c k) ((A.chart l).symm t) * f b t) = 0
    rw [← Finset.sum_mul,hy,one_mul,sub_self]
  rw [show productTest (times d v) (f b - ∑ k, g k) =
       productTest (times d v) (f b) - productTest (times d v) (∑ k, g k) by
        ext z
        exact mul_sub (times d v z.1) (f b z.2) ((∑ k, g k) z.2),
      product_sum,map_sub,map_sum,sub_eq_zero] at h
  exact h

lemma transposeValue (P : BundleKernel D R) (u : DistributionSection D)
    (i : A.Index) (a : Fin q) (d : TestSpace (patch A i))
    (j : ι → A.Index) (c : ∀ k, TestSpace (patch A (j k))) (hc : CoversInputs P i d j c)
    (T : ∀ k, Fin q → TestSpace (patch A i) →L[ℂ] TestSpace (patch A (j k)))
    (ht : ∀ k, PartTranspose P i (j k) a d (c k) (T k)) (v : TestSpace (patch A i)) :
    Value P u i (Pi.single a (times d v)) (∑ k, ∑ b, u.val (j k) b (T k b v)) := by
  apply Value.ofFamily j (fun k b => T k b v) _ rfl
  intro l f
  exact (insertPartition P i d j c hc a v l f).trans
    (Finset.sum_congr rfl (fun k _ => ht k v l f))

lemma lift_near (i : A.Index) (d : TestSpace (patch A i)) :
    ∃ c : TestSpace (patch A i), ∀ x ∈ tsupport d,
      ∀ᶠ y in 𝓝 ((A.chart i).symm x), liftCut A i c y = 1 := by
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff d.hasCompactSupport d.tsupport_subset
  refine ⟨c,fun x hx => ?_⟩
  have hs := (A.chart i).map_target (d.tsupport_subset hx)
  have he := hc x hx
  rw [← (A.chart i).right_inv (d.tsupport_subset hx)] at he
  filter_upwards [(A.chart i).open_source.mem_nhds hs,
    ((A.chart i).continuousAt hs).preimage_mem_nhds he] with y hy h
  rw [liftCut,Set.indicator_of_mem hy]
  exact h

lemma farPieces (hp : BundleProperlySupported P) (i : A.Index)
    (d c : TestSpace (patch A i))
    (hc : ∀ x ∈ tsupport d, ∀ᶠ y in 𝓝 ((A.chart i).symm x), liftCut A i c y = 1) :
    ∃ φ : A.Base → ℂ, ∃ L : Pieces A φ,
      (∀ k, Separated A i (L.idx k) d (L.cut k)) ∧
      ∀ x ∈ inputs P i d, ∀ᶠ y in 𝓝 x, liftCut A i c y + φ y = 1 := by
  obtain ⟨χ,hχ,h⟩ := cutoffNear A isOpen_univ (inputsCompact hp i d) (Set.subset_univ _)
  let φ := (1 - liftCut A i c) * χ
  have hφ : Cut A (tsupport φ) φ :=
    ⟨hχ.1.mul_left,Set.Subset.rfl,fun j =>
      (contDiffOn_const.sub (lift_smooth (A := A) i c j)).mul (hχ.2.2 j)⟩
  obtain ⟨L⟩ := piecesOfCut hφ
  refine ⟨φ,L,?_,?_⟩
  · intro k x hx y hy e
    have hmem : (A.chart (L.idx k)).symm y ∈ tsupport φ := L.inside hφ k hy
    rw [← e] at hmem
    apply mem_closure_iff_frequently.mp hmem
    filter_upwards [hc x hx] with t ht
    exact fun hn => hn (by simp [φ,ht])
  · intro x hx
    filter_upwards [h x hx] with y hy
    simp [φ,hy]

theorem transposeFamily (hp : Proper m P) (i : A.Index) (a : Fin q)
    (d : TestSpace (patch A i)) :
    ∃ N : ℕ, ∃ j : Option (Fin N) → A.Index,
      ∃ c : ∀ k, TestSpace (patch A (j k)), CoversInputs P i d j c ∧
      ∀ k, ∃ T, PartTranspose P i (j k) a d (c k) T := by
  obtain ⟨c,hc⟩ := lift_near (A := A) i d
  obtain ⟨φ,L,hsep,h⟩ := farPieces hp.1 i d c hc
  let F : Option (Fin L.count) → (Σ j, TestSpace (patch A j)) := fun
    | none => ⟨i,c⟩
    | some k => ⟨L.idx k,L.cut k⟩
  refine ⟨L.count,fun k => (F k).1,fun k => (F k).2,?_,?_⟩
  · intro x hx
    filter_upwards [h x hx] with y hy
    rw [Fintype.sum_option]
    exact (congrArg (liftCut A i c y + ·) (L.total y)).trans hy
  · rintro (_|k)
    · exact partOfBlocks (m := m) P i i a d c
        (fun b => diagonalBlock (hp.2.2 i a b) d c)
    · exact partOfBlocks (m := m) P i (L.idx k) a d (L.cut k)
        (fun b => offBlock hp.2.1 (hsep k) a b m)

theorem stageValues (hp : Proper m P) (u : DistributionSection D) : StageValues P u := by
  intro i a K hK
  obtain ⟨d,hd⟩ := ProperAction.compact_cutoff K.isCompact hK
  obtain ⟨N,j,c,hc,h⟩ := transposeFamily hp i a d
  choose T ht using h
  refine ⟨∑ k, ∑ b, (u.val (j k) b).comp (T k b),fun v hv => ?_⟩
  have eq : times d v = v := by
    ext x
    change d x * v x = v x
    by_cases hx : x ∈ tsupport v
    · rw [(hd x (hv hx)).self_of_nhds,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have e := transposeValue P u i a d j c hc T ht v
  rw [eq] at e
  simpa only [sum_apply,ContinuousLinearMap.comp_apply] using e

theorem action_conditional : Expected.action := by
  intro n q A D R m P hp u
  exact actionOfStages (stageValues hp u)

end Assembly

section Mapping
open P102.U4 (WholeTests testToSchwartz)
open TopologicalSpace
open private localized from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
open private transferTest norm_rep from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping

abbrev Probe (n : ℕ) := WholeTests n ℂ → ℂ

def Realized (s M : ℝ) (f : Probe n) : Prop :=
  ∃ t : SobolevSpace n s, sobolevNorm t ≤ M ∧
    ∀ v, t.val (testToSchwartz n ℂ v) = f v

def Bounded {α : Type} (s : ℝ) (B : α → ℝ) (f : α → Probe n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Realized s (C * B x) (f x)

def observe {U : Opens (E n)} (d : TestSpace U) (u : DistributionSpace U) : Probe n :=
  fun v => u (clip d v)

variable {α ι : Type} {B : α → ℝ} {F G : α → Probe n}

lemma Bounded.congr (h : Bounded s B F) (he : ∀ x v, F x v = G x v) : Bounded s B G :=
  (show F = G from funext fun x => funext (he x)) ▸ h

lemma Bounded.weaken {B' : α → ℝ} (h : Bounded s B F) (he : ∀ x, B x ≤ B' x) :
    Bounded s B' F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨t,hb,ht⟩ := h x
  exact ⟨t,hb.trans (mul_le_mul_of_nonneg_left (he x) hC),ht⟩

lemma Bounded.sum [Fintype ι] (f : ι → α → Probe n) (h : ∀ k, Bounded s B (f k)) :
    Bounded s B (fun x v => ∑ k, f k x v) := by
  unfold Bounded at h
  choose C hC ht using h
  refine ⟨∑ k, C k,Finset.sum_nonneg (fun k _ => hC k),fun x => ?_⟩
  obtain ⟨e,he⟩ := SobolevCore.core n
  obtain ⟨ha,hs,_,hn,_⟩ := he s
  have hzero : (e s 0).val = 0 := by
    have eq := hs 0 0
    rw [zero_smul] at eq
    apply ContinuousLinearMap.ext
    intro v
    rw [show (e s 0).val v = ((0 : ℂ) • (e s 0).val) v from congrArg (fun t => t v) eq]
    simp
  have hsum (g : ι → SobolevCore.Hilbert n) (l : Finset ι) :
      (e s (∑ k ∈ l, g k)).val = ∑ k ∈ l, (e s (g k)).val := by
    classical
    induction l using Finset.induction_on with
    | empty => simp [hzero]
    | @insert k l hk ih => rw [Finset.sum_insert hk,Finset.sum_insert hk,ha,ih]
  choose t hb heq using fun k => ht k x
  let r := fun k => (e s).symm (t k)
  refine ⟨e s (∑ k, r k),?_,?_⟩
  · rw [hn,Equiv.symm_apply_apply,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hn (t k)).symm.le.trans (hb k))
  · intro v
    rw [hsum]
    simp only [r,Equiv.apply_symm_apply,sum_apply,heq]

lemma Bounded.sub (hf : Bounded s B F) (hg : Bounded s B G) :
    Bounded s B (fun x v => F x v - G x v) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun x => ?_⟩
  obtain ⟨e,he⟩ := SobolevCore.core n
  obtain ⟨ha,hs,_,hn,_⟩ := he s
  obtain ⟨t,ht,et⟩ := h x
  obtain ⟨u,hu,eu⟩ := k x
  refine ⟨e s ((e s).symm t - (e s).symm u),?_,?_⟩
  · rw [hn,Equiv.symm_apply_apply,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((hn t).symm.le.trans ht) ((hn u).symm.le.trans hu))
  · intro v
    rw [sub_eq_add_neg,ha,← neg_one_smul ℂ ((e s).symm u),hs]
    simp [et,eu,sub_eq_add_neg]

lemma realized_iff {U : Opens (E n)} {d : TestSpace U} {u : DistributionSpace U} {M : ℝ} :
    Realized s M (observe d u) ↔
      MemLp (sobolevWeight s (localizedFourier u d)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm s d u ≤ M := by
  constructor
  · rintro ⟨t,hb,he⟩
    obtain ⟨hm,hn⟩ := identifyOutput t u d he
    exact ⟨hm,hn.le.trans hb⟩
  · rintro ⟨hm,hb⟩
    obtain ⟨t,ht,hi⟩ := localized u d
    have hr : isSobolevRepresentative s t (localizedFourier u d) := ⟨hm,hi⟩
    let v : SobolevSpace n s := ⟨t,_,hr⟩
    exact ⟨v,(norm_rep v hr).le.trans hb,ht⟩

lemma clip_insert {U : Opens (E n)} (c : TestSpace U) (θ : WholeTests n ℂ)
    (h : ∀ x ∈ tsupport c, θ x = 1) (v : WholeTests n ℂ) :
    clip c (clip θ v) = clip c v := by
  ext x
  simp only [clip_apply]
  by_cases hx : x ∈ tsupport c
  · rw [h x hx,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]

lemma Block.estimate {U W : Opens (E n)} {K : RectKernel U W} {d : TestSpace U} {c : TestSpace W}
    (h : Block m K d c) (s : ℝ) :
    ∃ S : WholeTests n ℂ →L[ℂ] WholeTests n ℂ,
      (∀ f v, K (productTest (clip d v) (clip c f)) = testPairing (S v) f) ∧
      ∀ {α : Type} (B : α → ℝ) (F : α → Probe n), Bounded s B F →
        Bounded (s-m) B (fun x v => F x (S v)) := by
  obtain ⟨Q,hQ,eq⟩ := h
  obtain ⟨_,_,_,S,_,hs,_⟩ := ProperAction.actions hQ
  refine ⟨S,fun f v => (eq f v).symm.trans (hs.1 v f),?_⟩
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := ⊤) d.hasCompactSupport (Set.subset_univ _)
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (U := ⊤) c.hasCompactSupport (Set.subset_univ _)
  obtain ⟨p,L,hp,hL,e⟩ := ProperAction.local_rectangle hQ.1 χ ψ
  obtain ⟨a,ha,hd,he⟩ := ProperAction.localized_amplitude hp hL χ ψ
  have ht (f v : WholeTests n ℂ) : testPairing (Op a f) v = testPairing f (S v) := by
    have h1 : kernelAction Q (clip ψ f) (clip χ v) = testPairing (Op a f) v :=
      (e f v).1.trans (he f v)
    rw [eq,clip_insert d χ (fun x hx => (hχ x hx).self_of_nhds),
      clip_insert c ψ (fun x hx => (hψ x hx).self_of_nhds),← eq] at h1
    rw [← h1]
    refine (hs.1 v f).trans ?_
    exact integral_congr_ae (.of_forall fun x => mul_comm (S v x) (f x))
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s m _ χ.hasCompactSupport
  obtain ⟨b,hb,hbnd⟩ := C01_02.finite_bounds
    (ha.2.2 _ (Set.subset_univ _) χ.hasCompactSupport) N
  obtain ⟨M,hadd,_,hn,hop⟩ := H 0 a ha (fun x ξ hx => hd x (by simpa using hx) ξ)
  have bound := hn b hb (fun x hx => hbnd x (by simpa using hx))
  rintro α B F ⟨D,hD,hF⟩
  refine ⟨C*b*D,by positivity,fun x => ?_⟩
  obtain ⟨t,hb',et⟩ := hF x
  refine ⟨M t,(bound t).trans ?_,fun v => ?_⟩
  · rw [mul_assoc (C*b)]
    exact mul_le_mul_of_nonneg_left hb' (mul_nonneg hC hb)
  · exact (transferTest M hadd (mul_nonneg hC hb) bound v (S v) (fun f y hy =>
      (hop f y hy _).2.trans ((ht f v).trans (hy (testToSchwartz n ℂ (S v))).symm)) t).trans
      (et (S v))

/-- Restriction of one input component to Euclidean observations. -/
def Reads (u : α → DistributionSection D) (B : α → ℝ) (i : A.Index)
    (c : TestSpace (patch A i)) (s : ℝ) : Prop :=
  ∀ b, Bounded s B (fun x => observe c ((u x).val i b))

def Records (u : α → DistributionSection D) (B : α → ℝ) (V : Set A.Base) (s : ℝ) : Prop :=
  ∀ i c, Inside (A := A) V i c → Reads u B i c s

def Term (P : BundleKernel D R) (i j : A.Index) (a : Fin q) (d : TestSpace (patch A i))
    (c : TestSpace (patch A j)) (w : WholeTests n ℂ → Tests A j q) : Prop :=
  ∀ v l f, bundleKernelAction P i l (fun b => restrictBy A l j c (f b))
    (Pi.single a (clip d v)) = dualPair D j l (w v) f

theorem boundedTerm {i j : A.Index} {a : Fin q}
    {d : TestSpace (patch A i)} {c θ : TestSpace (patch A j)}
    (hθ : ∀ x ∈ tsupport c, θ x = 1) {t : ℝ}
    (h : ∀ b, Block (s-t) (P.val i j a b) d c) (u : α → DistributionSection D)
    (hu : Reads u B j θ s) :
    ∃ w, Term P i j a d c w ∧ Bounded t B (fun x v => evaluate (u x) j (w v)) := by
  choose S hS he using fun b => (h b).estimate s
  let w := fun v b => clip θ (S b v)
  refine ⟨w,?_,?_⟩
  · intro v l f
    obtain ⟨η,hη⟩ := ProperAction.compact_cutoff d.hasCompactSupport d.tsupport_subset
    have e : clip d v = times d (clip η v) := by
      ext x
      change v x * d x = d x * (v x * η x)
      by_cases hx : x ∈ tsupport d
      · rw [(hη x hx).self_of_nhds,mul_one,mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]
    rw [e,inputSum,← e]
    apply Finset.sum_congr rfl
    intro b _
    rw [testFactor D j l b c θ f hθ,← clip_ambient,hS]
    apply integral_congr_ae
    filter_upwards with x
    change S b v x * ambient _ (∑ r, moved D j l r b θ (f r)) x =
      components D j l f x b * clip θ (S b v) x
    rw [ambient_apply,sum_moved,clip_apply]
    ring
  · have hs (b : Fin q) : Bounded t B (fun x v => (u x).val j b (w v b)) := by
      have hb := he b B _ (hu b)
      rw [sub_sub_cancel] at hb
      exact hb
    exact Bounded.sum _ hs

lemma wholeInsert [Fintype ι] {i : A.Index} {a : Fin q} {d : TestSpace (patch A i)}
    {j : ι → A.Index} {c : ∀ k, TestSpace (patch A (j k))} (h : CoversInputs P i d j c)
    (w : ∀ k, WholeTests n ℂ → Tests A (j k) q) (hw : ∀ k, Term P i (j k) a d (c k) (w k))
    (v : WholeTests n ℂ) (u : DistributionSection D) :
    Value P u i (Pi.single a (clip d v)) (∑ k, evaluate u (j k) (w k v)) := by
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff d.hasCompactSupport d.tsupport_subset
  have e : clip d v = times d (clip η v) := by
    ext x
    change v x * d x = d x * (v x * η x)
    by_cases hx : x ∈ tsupport d
    · rw [(hη x hx).self_of_nhds,mul_one,mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]
  apply Value.ofFamily j (fun k => w k v) _ rfl
  intro l f
  have insert := insertPartition P i d j c h a (clip η v) l f
  rw [← e] at insert
  exact insert.trans (Finset.sum_congr rfl (fun k _ => hw k v l f))

theorem Acts.value (h : Acts P u y) (i : A.Index) (a : Fin q) (f : TestSpace (patch A i)) :
    Value P u i (Pi.single a f) (y.val i a f) := by
  obtain ⟨N,j,w,hw⟩ := (h i (Pi.single a f)).1
  exact ⟨N,j,w,hw,(evaluateSingle y i a f).symm.trans ((h _ _).2 N j w hw)⟩

theorem boundedByTerms [Fintype ι] {i : A.Index} {a : Fin q} {d : TestSpace (patch A i)}
    {j : ι → A.Index} {c : ∀ k, TestSpace (patch A (j k))} (h : CoversInputs P i d j c)
    (u : α → DistributionSection D) {t : ℝ}
    (hw : ∀ k, ∃ w, Term P i (j k) a d (c k) w ∧
      Bounded t B (fun x v => evaluate (u x) (j k) (w v)))
    (hv : ∀ x v, Value P (u x) i (Pi.single a (clip d v)) (F x v)) :
    Bounded t B F := by
  choose w hw hb using hw
  exact (Bounded.sum _ hb).congr (fun x v =>
    (wholeInsert h w hw v (u x)).congr (hv x v) (fun _ _ => rfl))

open private cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding

lemma insideCut {i : A.Index} {d : TestSpace (patch A i)} (hV : IsOpen V)
    (hd : Inside (A := A) V i d) :
    ∃ c : TestSpace (patch A i), Inside (A := A) V i c ∧
      (∀ x ∈ tsupport d, ∀ᶠ y in 𝓝 x, c y = 1) := by
  let W : Opens (E n) := ⟨_,(A.chart i).isOpen_inter_preimage_symm hV⟩
  obtain ⟨a,ha⟩ := cutoff (Ω := W) d.hasCompactSupport
    (fun x hx => ⟨d.tsupport_subset hx,hd hx⟩)
  exact ⟨⟨a,a.contDiff,a.hasCompactSupport,a.tsupport_subset.trans Set.inter_subset_left⟩,
    a.tsupport_subset.trans Set.inter_subset_right,ha⟩

lemma liftInside {i : A.Index} {d : TestSpace (patch A i)} (hV : IsOpen V)
    (hd : Inside (A := A) V i d) :
    ∃ c : TestSpace (patch A i), Inside (A := A) V i c ∧ ∀ x ∈ tsupport d,
      ∀ᶠ y in 𝓝 ((A.chart i).symm x), liftCut A i c y = 1 := by
  obtain ⟨c,h,hc⟩ := insideCut hV hd
  refine ⟨c,h,fun x hx => ?_⟩
  have hs := (A.chart i).map_target (d.tsupport_subset hx)
  have he := hc x hx
  rw [← (A.chart i).right_inv (d.tsupport_subset hx)] at he
  filter_upwards [(A.chart i).open_source.mem_nhds hs,
    ((A.chart i).continuousAt hs).preimage_mem_nhds he] with y hy h
  rw [liftCut,Set.indicator_of_mem hy]
  exact h

lemma farCompact {U : Set A.Base} {H : Set A.Base} (hp : IsCompact H) (i : A.Index)
    (d c : TestSpace (patch A i)) (ho : IsOpen U) (hs : H ⊆ U)
    (hc : ∀ x ∈ tsupport d, ∀ᶠ y in 𝓝 ((A.chart i).symm x), liftCut A i c y = 1) :
    ∃ φ : A.Base → ℂ, ∃ L : Pieces A φ, Cut A U φ ∧
      (∀ k, Separated A i (L.idx k) d (L.cut k)) ∧
      ∀ x ∈ H, ∀ᶠ y in 𝓝 x, liftCut A i c y + φ y = 1 := by
  obtain ⟨χ,hχ,h⟩ := cutoffNear A ho hp hs
  let φ := (1 - liftCut A i c) * χ
  have hφ : Cut A (tsupport φ) φ :=
    ⟨hχ.1.mul_left,Set.Subset.rfl,fun j =>
      (contDiffOn_const.sub (lift_smooth (A := A) i c j)).mul (hχ.2.2 j)⟩
  obtain ⟨L⟩ := piecesOfCut hφ
  refine ⟨φ,L,⟨hφ.1,tsupport_mul_subset_right.trans hχ.2.1,hφ.2.2⟩,?_,?_⟩
  · intro k x hx y hy e
    have hmem : (A.chart (L.idx k)).symm y ∈ tsupport φ := L.inside hφ k hy
    rw [← e] at hmem
    apply mem_closure_iff_frequently.mp hmem
    filter_upwards [hc x hx] with t ht
    exact fun hn => hn (by simp [φ,ht])
  · intro x hx
    filter_upwards [h x hx] with y hy
    simp [φ,hy]

theorem mapReads {U : Set A.Base} {i : A.Index} {d : TestSpace (patch A i)}
    {u : α → DistributionSection D} {y : α → DistributionSection R}
    (hp : Proper m P) (act : ∀ x, Acts P (u x) (y x))
    (hV : IsOpen V) (hd : Inside (A := A) V i d)
    (ho : IsOpen U) (hs : inputs P i d ⊆ U)
    (near : Records u B V s)
    (far : ∀ j c, Inside (A := A) U j c → ∃ r, Reads u B j c r) :
    Reads y B i d (s-m) := by
  intro a
  obtain ⟨c,hi,hc⟩ := liftInside hV hd
  obtain ⟨φ,L,hφ,hsep,h⟩ := farCompact (inputsCompact hp.1 i d) i d c ho hs hc
  let J : Option (Fin L.count) → (Σ j, TestSpace (patch A j)) := fun
    | none => ⟨i,c⟩
    | some k => ⟨L.idx k,L.cut k⟩
  refine boundedByTerms (j := fun k => (J k).1) (c := fun k => (J k).2) ?_ u ?_
    (fun x v => (act x).value i a (clip d v))
  · intro x hx
    filter_upwards [h x hx] with y hy
    rw [Fintype.sum_option]
    exact (congrArg (liftCut A i c y + ·) (L.total y)).trans hy
  · rintro (_|k)
    · obtain ⟨θ,hθ,he⟩ := insideCut hV hi
      exact boundedTerm (fun x hx => (he x hx).self_of_nhds)
        (fun b => by rw [sub_sub_cancel]; exact diagonalBlock (hp.2.2 i a b) d c)
        u (near i θ hθ)
    · obtain ⟨θ,hθ,he⟩ := insideCut ho (L.inside hφ k)
      obtain ⟨r,hr⟩ := far _ θ hθ
      exact boundedTerm (fun x hx => (he x hx).self_of_nhds)
        (fun b => offBlock hp.2.1 (hsep k) a b _) u hr

lemma recordsSingle (h : Local V s u) : Records (fun _ : Unit => u) (fun _ => 1) V s := by
  intro i c hc a
  refine ⟨|localSobolevSeminorm s c (u.val i a)|,abs_nonneg _,fun _ =>
    realized_iff.mpr ⟨h i a c hc,?_⟩⟩
  rw [mul_one]
  exact le_abs_self _

lemma Records.localAt {u : α → DistributionSection D} (h : Records u B V s) (x : α) :
    Local V s (u x) := by
  intro i a c hc
  obtain ⟨_,_,he⟩ := h i c hc a
  exact (realized_iff.mp (he x)).1

theorem smoothImage (hp : Proper m P) (act : Acts P u y) (hV : IsOpen V)
    (hu : SmoothOn V u) : SmoothOn V y := by
  apply smooth_of_local
  intro t
  have h : Records (fun _ : Unit => y) (fun _ => 1) V (t+m-m) := by
    intro i d hd
    refine mapReads hp (fun _ => act) hV hd isOpen_univ (Set.subset_univ _)
      (recordsSingle (hu.localAll (t+m))) ?_
    intro j c _
    obtain ⟨N,hN⟩ := CompactOrder.patches (ι := Fin q) (n := fun _ => n)
      (Ω := fun _ => patch A j) (u.val j) (fun _ => c)
    refine ⟨-N,fun a => ?_⟩
    obtain ⟨_,_,ht⟩ := hN a
    refine ⟨|localSobolevSeminorm (-N) c (u.val j a)|,abs_nonneg _,fun _ =>
      realized_iff.mpr ⟨(ht N le_rfl).1.1,?_⟩⟩
    rw [mul_one]
    exact le_abs_self _
  rw [add_sub_cancel_right] at h
  exact h.localAt ()

end Mapping

section Change
open P102.U4 (WholeTests testToSchwartz coefficientTestProduct)
variable {α : Type} {B : α → ℝ}

lemma pullReads {i j : A.Index} {c : TestSpace (patch A j)}
    {u : α → DistributionSection D} (hc : Reads u B j c s)
    (d : TestSpace (patch A i)) (a : Fin q) :
    Bounded s B (fun x v => (u x).val i a (restrictBy A i j c (clip d v))) := by
  let r := restrictBy A i j c d
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (U := common A j i)
    r.hasCompactSupport (restrictBy_support i j c d)
  let p : TestSpace (common A j i) := coefficientTestProduct ⟨d,d.contDiff.contDiffOn⟩ η
  let btest := fun (v : WholeTests n ℂ) =>
    moveDensity D i j a _ (restrictBy_support i j c (clip d v))
  have he (b : Fin q) : Bounded s B (fun x v => (u x).val j b (btest v b)) := by
    obtain ⟨C,hC,h⟩ := (CoordinateSobolev.coordinates n _ _ (frameChart A i j) s).1
      p _ (D.smooth i j a b)
    obtain ⟨K,hK,hk⟩ := hc b
    refine ⟨C*K,mul_nonneg hC hK,fun x => ?_⟩
    obtain ⟨t,ht,et⟩ := hk x
    obtain ⟨w,hw,ew⟩ := h t
    refine ⟨w,hw.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht hC),fun v => ?_⟩
    obtain ⟨ψ,hψ,eψ⟩ := ew (testToSchwartz n ℂ v)
    obtain ⟨_,_,T,hT,_⟩ := CompactTransform.localized ((u x).val j b) c
    have eq : t.val = T := by
      apply ContinuousLinearMap.ext
      intro g
      exact congrFun ((P102.U4.testToSchwartz_denseRange n ℂ).equalizer
        t.val.continuous T.continuous (funext fun v => (et v).trans
          (hT (testToSchwartz n ℂ v)).symm)) g
    rw [eψ,eq,hT]
    apply congrArg ((u x).val j b)
    ext y
    change ψ y * c y = moveDensity D i j a _ (restrictBy_support i j c (clip d v)) b y
    rw [hψ,moveDensity_eq]
    change D.S i j y a b * (overlap A i j).indicator (fun z =>
      absJacobian (transition A i j) z • (p (transition A i j z) * v (transition A i j z))) y *
      c y = _
    by_cases hy : y ∈ overlap A i j
    · have lift : liftCut A j c ((A.chart i).symm (transition A i j y)) = c y := by
        rw [transition,(A.chart i).left_inv hy.2,liftCut,
          Set.indicator_of_mem ((A.chart j).map_target hy.1),(A.chart j).right_inv hy.1]
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,Complex.real_smul,
        restrictBy_apply,lift,clip_apply]
      let z := transition A i j y
      have ep : p z * c y = d z * c y := by
        change d z * η z * c y = _
        by_cases hz : z ∈ tsupport r
        · rw [(hη z hz).self_of_nhds,mul_one]
        have hr : liftCut A j c ((A.chart i).symm z) * d z = 0 :=
          show r z = 0 from image_eq_zero_of_notMem_tsupport hz
        rw [lift] at hr
        linear_combination (η z - 1) * hr
      unfold z at ep
      linear_combination (D.S i j y a b * (absJacobian (transition A i j) y : ℂ) *
        v (transition A i j y)) * ep
    · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,mul_zero,zero_mul]
  apply (Bounded.sum _ he).congr
  intro x v
  obtain ⟨w,hw,ew⟩ := (u x).glue i j a _ (restrictBy_support i j c (clip d v))
  rw [ew]
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg ((u x).val j b)
  ext y
  exact congrFun ((moveDensity_eq D i j a _ (restrictBy_support i j c (clip d v)) b).trans (hw b).symm) y

theorem recordsOfNorm (L : Pieces A φ) (hφ : ∀ x ∈ V, φ x = 1)
    {u : α → DistributionSection D} (hu : ∀ x, FiniteNorm L s (u x))
    (hb : ∀ x, cutNorm L s (u x) ≤ B x) : Records u B V s := by
  have hc (k : Fin L.count) : Reads u B (L.idx k) (L.cut k) s := by
    intro a
    refine ⟨1,zero_le_one,fun x => realized_iff.mpr ⟨hu x k a,?_⟩⟩
    rw [one_mul]
    apply le_trans _ (hb x)
    apply Real.le_sqrt_of_sq_le
    let g := fun l b => localSobolevSeminorm s (L.cut l) ((u x).val (L.idx l) b) ^ 2
    exact (Finset.single_le_sum (f := g k) (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun l => ∑ b, g l b)
        (fun l _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)) (Finset.mem_univ k))
  intro i d hd a
  apply (Bounded.sum _ (fun k => pullReads (hc k) d a)).congr
  intro x v
  unfold observe
  rw [← map_sum]
  apply congrArg ((u x).val i a)
  ext t
  change FunLike.coeAddMonoidHom (TestSpace (patch A i)) (E n) ℂ
    (∑ k, restrictBy A i (L.idx k) (L.cut k) (clip d v)) t = _
  rw [map_sum,Finset.sum_apply]
  change ∑ k, liftCut A (L.idx k) (L.cut k) ((A.chart i).symm t) * clip d v t = _
  rw [← Finset.sum_mul,L.total,clip_apply]
  by_cases ht : t ∈ tsupport d
  · rw [hφ _ (hd ht),one_mul]
  · rw [image_eq_zero_of_notMem_tsupport ht,mul_zero,mul_zero]

theorem normOfReads (L : Pieces A φ) (u : α → DistributionSection D)
    (hb : ∀ x, 0 ≤ B x) (h : ∀ k, Reads u B (L.idx k) (L.cut k) s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, FiniteNorm L s (u x) ∧ cutNorm L s (u x) ≤ C * B x := by
  unfold Reads Bounded at h
  choose C hC he using h
  refine ⟨Real.sqrt (∑ k, ∑ a, C k a ^ 2),Real.sqrt_nonneg _,fun x =>
    ⟨fun k a => (realized_iff.mp (he k a x)).1,?_⟩⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (hb x),?_⟩
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _) lpNorm_nonneg)
    (realized_iff.mp (he k a x)).2 _

lemma supportClosed (P : BundleKernel D R) : IsClosed (bundleKernelSupport P) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,h⟩ := not_not.mp hz
  have ht : ContinuousAt (fun p : A.Base × A.Base => (A.chart i p.1,A.chart j p.2)) z :=
    ((A.chart i).continuousAt hi |>.comp continuousAt_fst).prodMk
      ((A.chart j).continuousAt hj |>.comp continuousAt_snd)
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd.preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj),
    ht.preimage_mem_nhds (ho.mem_nhds hw)] with p h₁ h₂ h₃
  exact fun hn => hn ⟨i,j,W,h₁,h₂,ho,h₃,hs,h⟩

theorem compactMapping (A : SmoothAtlas n) (q : ℕ) [CompactSpace A.Base] : MapsClosed A q := by
  intro D R m P hp L s
  have proper : Proper m P := ⟨⟨fun C hC =>
    ((supportClosed P).inter (hC.isClosed.preimage continuous_fst)).isCompact,
    fun C hC => ((supportClosed P).inter (hC.isClosed.preimage continuous_snd)).isCompact⟩,hp⟩
  choose y hy using fun x : ClosedSobolev D s => (action_conditional proper x.val).exists
  let B := fun x : ClosedSobolev D s => closedSobolevNorm L x
  have h : Records (fun x : ClosedSobolev D s => x.val) B Set.univ s :=
    recordsOfNorm (wholePieces L) (fun _ _ => rfl) (fun x k a => x.property _ _ _) (fun x => le_rfl)
  have hr : Records y B Set.univ (s-m) := fun i d hd =>
    mapReads proper hy isOpen_univ hd isOpen_univ (Set.subset_univ _) h
      (fun j c hc => ⟨s,h j c hc⟩)
  obtain ⟨C,hC,hb⟩ := normOfReads (wholePieces L) y (B := B) (fun _ => Real.sqrt_nonneg _)
    (fun k => hr _ _ (fun _ _ => Set.mem_univ _))
  exact ⟨C,hC,fun x => ⟨⟨y x,fun i a f => hr.localAt x i a f (fun _ _ => Set.mem_univ _)⟩,
    hy x,(hb x).2⟩⟩

theorem closedEstimate_conditional (param : Parametrix.Expected.globalInverse) :
    Expected.closedEstimate := by
  intro n q A inst D R m P hp he
  exact ⟨closedLocalization A,closedOfMapping param (compactMapping A q) hp he⟩

end Change

section Remainder
open MicrolocalInverse Parametrix
open P102.U4 (WholeTests coefficientTestProduct)

def projection (P : BundleKernel D R) (W : Set A.Base) :=
  Prod.snd '' (bundleKernelSupport P ∩ Prod.fst ⁻¹' W)

lemma projectionCompact (hp : BundleProperlySupported P) {W : Set A.Base} (hw : IsCompact W) :
    IsCompact (projection P W) := (hp.1 W hw).image continuous_snd

lemma inputsSubset {i : A.Index} {d : TestSpace (patch A i)}
    (hd : Inside (A := A) V i d) (P : BundleKernel D R) :
    inputs P i d ⊆ projection P V :=
  Set.image_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.image_subset_iff.mpr hd)))

def weightTests (h : BaseSmooth A φ) (i : A.Index) (v : Tests A i q) : Tests A i q :=
  fun a => coefficientTestProduct ⟨_,h i⟩ (v a)

theorem weightedPair (h : BaseSmooth A φ) (i j : A.Index) (v : Tests A i q) (f : Tests A j q) :
    dualPair D i j v (weightTests h j f) = dualPair D i j (weightTests h i v) f := by
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with x
  change components D i j (weightTests h j f) x a * v a x =
    components D i j f x a * (φ ((A.chart i).symm x) * v a x)
  by_cases hx : x ∈ overlap A j i
  · rw [components,components,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ * (φ ((A.chart j).symm (transition A j i x)) * f b (transition A j i x)) * _ = _
    rw [transition,(A.chart j).left_inv hx.2]
    ring
  · rw [components,components,Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]
    simp

theorem weightEq (h : BaseSmooth A φ) {i : A.Index} {v : Tests A i q}
    (hv : ∀ a, Inside (A := A) V i (v a)) (he : ∀ x ∈ V, φ x = 1) :
    weightTests h i v = v := by
  funext a
  ext x
  change φ ((A.chart i).symm x) * v a x = _
  by_cases hx : x ∈ tsupport (v a)
  · rw [he _ (hv a hx),one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

theorem weightInside (h : BaseSmooth A φ) (i : A.Index) (v : Tests A i q) (a : Fin q) :
    Inside (A := A) (tsupport φ) i (weightTests h i v a) := by
  intro x hx
  apply ((A.chart i).continuousAt_symm ((weightTests h i v a).tsupport_subset hx)).continuousWithinAt.mem_closure hx
  intro t ht
  exact left_ne_zero_of_mul (show φ ((A.chart i).symm t) * v a t ≠ 0 from ht)

def Captures (P : BundleKernel D R) (W H : Set A.Base) : Prop :=
  ∀ i v, (∀ a, Inside (A := A) W i (v a)) →
    ∀ φ, ∀ h : BaseSmooth A φ, (∀ x ∈ H, ∀ᶠ y in 𝓝 x, φ y = 1) →
    ∀ j f, bundleKernelAction P i j f v = bundleKernelAction P i j (weightTests h j f) v

lemma captureProjection (P : BundleKernel D R) (W : Set A.Base) :
    Captures P W (projection P W) := by
  intro i v hv φ h he j f
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (v a).hasCompactSupport (v a).tsupport_subset
  have eq : times (v a) η = v a := by
    ext x
    change v a x * η x = _
    by_cases hx : x ∈ tsupport (v a)
    · rw [(hη x hx).self_of_nhds,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hz := vanishInput P i j a b (v a) η (f b - weightTests h j f b) (by
    intro x hx
    filter_upwards [he x (inputsSubset (hv a) P hx)] with y hy
    rintro t _ rfl
    change f b t - φ ((A.chart j).symm t) * f b t = 0
    rw [hy,one_mul,sub_self])
  rw [eq,show productTest (v a) (f b - weightTests h j f b) =
       productTest (v a) (f b) - productTest (v a) (weightTests h j f b) by
        ext z
        exact mul_sub (v a z.1) (f b z.2) (weightTests h j f b z.2),
      map_sub,sub_eq_zero] at hz
  exact hz

variable {Q : BundleKernel R D} {E₀ S : BundleKernel D D} {W : Set A.Base}
    {β : A.Base → ℂ}

lemma captureError (hp : Proper (-m) Q) (he : Error Q P E₀) (hs : ErrorOn W E₀ S)
    (hβ : BaseSmooth A β) (hb : ∀ x ∈ projection Q W, ∀ᶠ y in 𝓝 x, β y = 1)
    (y : DistributionSection R) :
    Captures S W (W ∪ projection P (tsupport β)) := by
  intro i v hv φ h hc j f
  obtain ⟨M,prod,err⟩ := he
  obtain ⟨z,hz,_⟩ := action_conditional hp y
  obtain ⟨N,l,w,hw⟩ := (hz i v).1
  have ht : Transpose Q i v N l (fun k => weightTests hβ (l k) (w k)) := by
    intro j g
    rw [captureProjection Q W i v hv β hβ hb,hw]
    exact Finset.sum_congr rfl (fun k _ => weightedPair hβ _ _ _ _)
  rw [hs i v hv,hs i v hv,err,err,productTranspose prod ht,productTranspose prod ht]
  change _ - dualPair D i j v f = _ - dualPair D i j v (weightTests h j f)
  rw [weightedPair,weightEq h hv (fun x hx => (hc x (.inl hx)).self_of_nhds)]
  exact congrArg (· - _) (Finset.sum_congr rfl (fun k _ =>
    captureProjection P _ _ _ (weightInside hβ _ _) φ h (fun x hx => hc x (.inr hx)) j f))
theorem errorValue {B : BundleKernel R D} {E S : BundleKernel D D}
    {z : DistributionSection D} (h : Error B P E)
    (actP : Acts P u y) (actB : Acts B y z)
    (i : A.Index) (v v' : Tests A i q)
    (hs : ∀ j f, bundleKernelAction S i j f v = bundleKernelAction E i j f v') :
    Value S u i v (evaluate z i v' - evaluate u i v') := by
  classical
  obtain ⟨M,prod,err⟩ := h
  obtain ⟨N,s,w,hw⟩ := (actB i v').1
  choose l t g hg using fun k => (actP (s k) (w k)).1
  let I := Σ k, Fin (l k)
  let d : Option I → (Σ j, Tests A j q) := fun
    | none => ⟨i,-v'⟩
    | some p => ⟨t p.1 p.2,g p.1 p.2⟩
  have hd (j) (f : Tests A j q) :
      bundleKernelAction S i j f v = ∑ k, dualPair D (d k).1 j (d k).2 f := by
    rw [hs,err,productTranspose prod hw,Fintype.sum_option]
    change (∑ k, bundleKernelAction P (s k) j f (w k)) - dualPair D i j v' f =
      dualPair D i j (-v') f + ∑ p : (Σ k, Fin (l k)), dualPair D (t p.1 p.2) j (g p.1 p.2) f
    rw [dualPair_neg,Fintype.sum_sigma,sub_eq_add_neg,add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun k _ => hg k j f))
  apply Value.ofFamily (fun k => (d k).1) (fun k => (d k).2) hd
  symm
  rw [Fintype.sum_option]
  change evaluate u i (-v') + (∑ p : (Σ k, Fin (l k)), evaluate u (t p.1 p.2) (g p.1 p.2)) = _
  have hn : evaluate u i (-v') = -evaluate u i v' := by simp [evaluate]
  rw [hn,Fintype.sum_sigma,sub_eq_add_neg,add_comm]
  exact congrArg (· + _) ((Finset.sum_congr rfl
    (fun k _ => ((actP (s k) (w k)).2 _ _ _ (hg k)).symm)).trans
      ((actB i v').2 N s w hw).symm)

lemma singleInside {i : A.Index} {d : TestSpace (patch A i)} (hd : Inside (A := A) W i d)
    (a : Fin q) (v : WholeTests n ℂ) (b : Fin q) :
    Inside (A := A) W i ((Pi.single a (clip d v) : Tests A i q) b) := by
  by_cases hb : b = a
  · rw [hb,Pi.single_eq_same]
    exact tsupport_mul_subset_right.trans hd
  · simp [Inside,Pi.single_eq_of_ne hb]

lemma captureInsert {H : Set A.Base} (h : Captures S W H)
    {i : A.Index} {d : TestSpace (patch A i)} (hd : Inside (A := A) W i d)
    {ι : Type} [Fintype ι] (j : ι → A.Index) (c : ∀ k, TestSpace (patch A (j k)))
    (hc : ∀ x ∈ H, ∀ᶠ y in 𝓝 x, ∑ k, liftCut A (j k) (c k) y = 1)
    (a : Fin q) (v : WholeTests n ℂ) (l : A.Index) (f : Tests A l q) :
    bundleKernelAction S i l f (Pi.single a (clip d v)) =
      ∑ k, bundleKernelAction S i l (fun b => restrictBy A l (j k) (c k) (f b))
        (Pi.single a (clip d v)) := by
  let ψ := fun y => ∑ k, liftCut A (j k) (c k) y
  have hψ : BaseSmooth A ψ := fun r => ContDiffOn.sum
    (fun k _ => lift_smooth (A := A) (j k) (c k) r)
  rw [h i _ (singleInside hd a v) ψ hψ hc]
  simp only [actionSingle]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_congr rfl
  intro b _
  have eq : weightTests hψ l f b = ∑ k, restrictBy A l (j k) (c k) (f b) := by
    ext t
    change ψ ((A.chart l).symm t) * f b t = FunLike.coeAddMonoidHom
      (TestSpace (patch A l)) (E n) ℂ (∑ k, restrictBy A l (j k) (c k) (f b)) t
    rw [map_sum,Finset.sum_apply]
    unfold ψ
    rw [Finset.sum_mul]
    rfl
  rw [eq,product_sum,map_sum]

variable {α : Type} {B : α → ℝ}

theorem boundError {U H : Set A.Base} {i : A.Index} {d : TestSpace (patch A i)}
    {u : α → DistributionSection D} {y : α → DistributionSection R}
    {z : α → DistributionSection D} (he : Error Q P E₀) (hs : ErrorOn W E₀ S)
    (act : ∀ x, Acts P (u x) (y x)) (aq : ∀ x, Acts Q (y x) (z x))
    (hp : IsBundlePsi m S) (cap : Captures S W H) (hcpt : IsCompact H)
    (hd : Inside (A := A) W i d) (ho : IsOpen U) (hsu : H ⊆ U) (hw : W ⊆ U)
    (hu : Records u B U s) (a : Fin q) :
    Bounded (s-m) B (fun x v => observe d ((z x).val i a) v - observe d ((u x).val i a) v) := by
  obtain ⟨c,hi,hc⟩ := liftInside ho (hd.trans (Set.preimage_mono hw))
  obtain ⟨φ,L,hφ,hsep,h⟩ := farCompact hcpt i d c ho hsu hc
  let J : Option (Fin L.count) → (Σ j, TestSpace (patch A j)) := fun
    | none => ⟨i,c⟩
    | some k => ⟨L.idx k,L.cut k⟩
  have parts (k : Option (Fin L.count)) : ∃ w, Term S i (J k).1 a d (J k).2 w ∧
      Bounded (s-m) B (fun x v => evaluate (u x) (J k).1 (w v)) := by
    cases k with
    | none =>
      obtain ⟨θ,hθ,he⟩ := insideCut ho hi
      exact boundedTerm (fun x hx => (he x hx).self_of_nhds)
        (fun b => by rw [sub_sub_cancel]; exact diagonalBlock (hp.2 i a b) d c) u (hu i θ hθ)
    | some k =>
      obtain ⟨θ,hθ,he⟩ := insideCut ho (L.inside hφ k)
      exact boundedTerm (fun x hx => (he x hx).self_of_nhds)
        (fun b => offBlock hp.1 (hsep k) a b _) u (hu _ θ hθ)
  choose w hw hb using parts
  apply (Bounded.sum _ hb).congr
  intro x v
  have val := errorValue he (act x) (aq x) i _ _ (hs i _ (singleInside hd a v))
  simp only [evaluateSingle] at val
  refine Value.congr ?_ val (fun _ _ => rfl)
  apply Value.ofFamily (fun k => (J k).1) (fun k => w k v) _ rfl
  intro l f
  refine (captureInsert cap hd (fun k => (J k).1) (fun k => (J k).2) ?_ a v l f).trans
    (Finset.sum_congr rfl (fun k _ => hw k v l f))
  intro x hx
  filter_upwards [h x hx] with y hy
  rw [Fintype.sum_option]
  exact (congrArg (liftCut A i c y + ·) (L.total y)).trans hy

lemma oneRegion {f : A.Base → ℂ} (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = 1) :
    W ⊆ interior {x | f x = 1} := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)

lemma oneSupport {f : A.Base → ℂ} :
    interior {x | f x = 1} ⊆ tsupport f := by
  intro x hx
  exact subset_tsupport f (show f x ≠ 0 from (show f x = 1 from interior_subset (s := {x | f x = 1}) hx).trans_ne one_ne_zero)

theorem localEstimate (param : Parametrix.Expected.localized) (hp : Proper m P)
    (hV : IsOpen V) (hell : ∀ z : PuncturedCotangent A, z.val.1 ∈ V → BundleEllipticAt m P z) :
    Estimate V m P := by
  intro φ hφ
  refine ⟨piecesOfCut hφ,fun L => ?_⟩
  let W := tsupport φ
  have hw : IsCompact W := hφ.1
  obtain ⟨ψ,hψ,h₁⟩ := cutoffNear A hV hw hφ.2.1
  obtain ⟨Q,hQ,E₀,he,hL⟩ := (param hp V hV hell ψ hψ.1 hψ.2.1 hψ.2.2).1
  obtain ⟨S,hS,hs⟩ := errorOnOfLocalized (fun x hx => (h₁ x hx).self_of_nhds) hL
  obtain ⟨β,hβ,h₂⟩ := cutoffNear A isOpen_univ (projectionCompact hQ.1 hw) (Set.subset_univ _)
  let H := W ∪ projection P (tsupport β)
  have hH : IsCompact H := hw.union (projectionCompact hp.1 hβ.1)
  obtain ⟨χ,hχ,h₃⟩ := cutoffNear A isOpen_univ (hH.union hβ.1) (Set.subset_univ _)
  obtain ⟨J⟩ := piecesOfCut hψ
  obtain ⟨K⟩ := piecesOfCut hχ
  refine ⟨ψ,χ,hψ,hχ,J,K,fun N s => ?_⟩
  let X := {p : DistributionSection D × DistributionSection R //
    Acts P p.1 p.2 ∧ FiniteNorm J s p.2 ∧ FiniteNorm K (-N) p.1}
  let u := fun x : X => x.val.1
  let y := fun x : X => x.val.2
  let B := fun x : X => cutNorm J s (y x) + cutNorm K (-N) (u x)
  have act : ∀ x, Acts P (u x) (y x) := fun x => x.property.1
  choose z aq using fun x => (action_conditional hQ (y x)).exists
  let U := interior {x | χ x = 1}
  let T := interior {x | β x = 1}
  let O := interior {x | ψ x = 1}
  have sub : H ∪ tsupport β ⊆ U := oneRegion h₃
  have su : W ⊆ U := fun _ hx => sub (.inl (.inl hx))
  have hu : Records u B U (-N) :=
    recordsOfNorm (u := u) (s := -N) (B := B) (V := U) K (fun _ hx => interior_subset (s := {x | χ x = 1}) hx) (fun x => x.property.2.2)
      (fun x => le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hy : Records y B O s :=
    recordsOfNorm (u := y) (s := s) (B := B) (V := O) J (fun _ hx => interior_subset (s := {x | ψ x = 1}) hx) (fun x => x.property.2.1)
      (fun x => le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have coarse : Records y B T (-N-m) := by
    intro i d hd
    have hd' : Inside (A := A) (tsupport β) i d := hd.trans (Set.preimage_mono oneSupport)
    have hd'' : Inside (A := A) U i d := fun x hx => sub (.inr (hd' hx))
    exact mapReads hp act isOpen_interior hd'' isOpen_interior
      (fun _ hx => sub (.inl (.inr (inputsSubset hd' P hx)))) hu
      (fun j c hc => ⟨_,hu j c hc⟩)
  have out (k : Fin L.count) : Reads u B (L.idx k) (L.cut k) (s+m) := by
    have hd : Inside (A := A) W (L.idx k) (L.cut k) :=
      L.inside (V := W) ⟨hφ.1,Set.Subset.rfl,hφ.2.2⟩ k
    have hd' : Inside (A := A) O (L.idx k) (L.cut k) :=
      hd.trans (Set.preimage_mono (oneRegion h₁))
    have hz := mapReads hQ aq isOpen_interior hd' isOpen_interior
      ((inputsSubset hd Q).trans (oneRegion h₂)) hy (fun j c hc => ⟨_,coarse j c hc⟩)
    rw [sub_neg_eq_add] at hz
    intro a
    by_cases hx : Nonempty X
    · obtain ⟨x⟩ := hx
      have cap := captureError hQ he hs hβ.2.2 h₂ (y x)
      have hr := boundError he hs act aq (smoothKernelOrders hS (-N-(s+m))) cap hH hd
        isOpen_interior (fun _ hx => sub (.inl hx)) su hu a
      rw [sub_sub_cancel] at hr
      exact ((hz a).sub hr).congr (fun _ _ => sub_sub_cancel _ _)
    · exact ⟨0,le_rfl,fun x => False.elim (hx ⟨x⟩)⟩
  obtain ⟨C,hC,hb⟩ := normOfReads L u (B := B)
    (fun x => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) out
  exact ⟨C,hC,fun u y act hy hu => hb ⟨(u,y),act,hy,hu⟩⟩

theorem regularity_conditional (param : Parametrix.Expected.localized) : Expected.regularity := by
  intro n q A D R m P hp V hv he
  have est := localEstimate param hp hv he
  exact ⟨est,fun _ _ h => ⟨fun _ => est.localGain h,
    est.smoothGain h,smoothImage hp h hv⟩⟩

end Remainder
end JointExpansions.AN19.Regularity

theorem _root_.«JointExpansions».«AN19».«Regularity».«action» : _root_.«JointExpansions».«AN19».«Regularity».«Expected».«action» :=
  @_root_.«JointExpansions».«AN19».«Regularity».«action_conditional»
theorem _root_.«JointExpansions».«AN19».«Regularity».«closedEstimate» : _root_.«JointExpansions».«AN19».«Regularity».«Expected».«closedEstimate» :=
  @_root_.«JointExpansions».«AN19».«Regularity».«closedEstimate_conditional» (@_root_.«JointExpansions».«AN19».«Parametrix».«globalInverse»)
theorem _root_.«JointExpansions».«AN19».«Regularity».«regularity» : _root_.«JointExpansions».«AN19».«Regularity».«Expected».«regularity» :=
  @_root_.«JointExpansions».«AN19».«Regularity».«regularity_conditional» (@_root_.«JointExpansions».«AN19».«Parametrix».«localized»)
