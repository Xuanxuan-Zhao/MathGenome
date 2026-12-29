import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_BOUNDARY_RECTIFIABILITY
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GeometricBoundaryAverage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodBallRestrictions
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology Set Metric
open scoped ENNReal NNReal
namespace A056.Flat
open GoodBallRestrictions GridSweep
attribute [local instance] group uniform topology compatible
set_option maxHeartbeats 1200000
variable {N : ℕ} {m : ℤ} {U : Opens (E N)}

/-- Apply the mean estimate to ε times geometric boundary mass plus flat error.
No positivity assumption on the boundary mass is needed. -/
private lemma pickShift {μ : Measure (E N)} [IsProbabilityMeasure μ]
    {e b : E N → ℝ≥0∞} {p : E N → Prop} {C ε : ℝ≥0∞}
    (hp : ∀ᵐ v ∂μ, p v) (hc : C < ∞) (hf : ε < ∞)
    (he : (∫⁻ v, e v ∂μ) < ε) (hm : Measurable b) (hb : (∫⁻ v, b v ∂μ) ≤ C) :
    ∃ v, p v ∧ e v ≤ ε * (C + 1) ∧ b v ≤ C + 1 := by
  have hi : (∫⁻ v, ε * b v + e v ∂μ) < ε * (C + 1) := by
    rw [lintegral_add_left (f := fun v => ε * b v) (measurable_const.mul hm), lintegral_const_mul _ hm,
      mul_add, mul_one]
    exact (add_le_add (mul_le_mul_right hb ε) le_rfl).trans_lt
      (ENNReal.add_lt_add_left (ENNReal.mul_ne_top hf.ne hc.ne) he)
  by_contra! h
  apply hi.not_ge
  calc
    _ = ∫⁻ _v, ε * (C + 1) ∂μ := by rw [lintegral_const,measure_univ,mul_one]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hp] with v hv
      by_cases h1 : e v ≤ ε * (C + 1)
      · exact (mul_le_mul_right (h v hv h1).le ε).trans le_self_add
      · exact (le_of_not_ge h1).trans le_add_self

private lemma decay : ∃ ε : ℕ → ℝ≥0∞, (∀ i, 0 < ε i ∧ ε i < ∞) ∧
    Tendsto ε atTop (𝓝 0) := by
  refine ⟨fun i => ENNReal.ofReal (1 / ((i:ℝ)+1)), fun i => ⟨by positivity, by finiteness⟩, ?_⟩
  simpa using ENNReal.tendsto_ofReal
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma flatLimit [Fact IntegerFlatMetric.Spec.laws]
    (A : Chain N m) (Q : ℕ → PolyhedralChain N m) {C : ℝ≥0∞} (hc : C < ∞)
    {ε : ℕ → ℝ≥0∞} (ht : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, norm (A - embed (Q i)) ≤ ε i * C) :
    Tendsto (fun i => embed (Q i)) atTop (𝓝 A) := by
  have h := ENNReal.Tendsto.mul_const ht (Or.inr hc.ne)
  rw [zero_mul] at h
  refine EMetric.tendsto_nhds.mpr fun r hr => ?_
  filter_upwards [h.eventually (gt_mem_nhds hr)] with i hi
  rw [edist_comm, edist_dist, dist_eq_norm_sub]
  exact (he i).trans_lt hi

open private meanLimit estimate shifts_ae from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatInjectivity
open private enlarged from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GRID
open private compactBox from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation

/-- Approximate in one box. Use normal mass only on fixed polyhedral comparison
chains in the mean limit argument. -/
private lemma approximate (T : AmbientCurrent N m) (ht : CompactNormal T)
    (hi : IsIntegerRectifiable T) :
    ∃ (K : Set (E N)) (C : ℝ≥0∞) (Q : ℕ → PolyhedralChain N m),
      IsCompact K ∧ C < ∞ ∧ (∀ i, currentSupport (Q i).val ⊆ K) ∧
      (∀ i, currentMass (currentBoundary (Q i).val) ≤ C) ∧
      currentWeaklyConverges atTop (fun i => (Q i).val) T := by
  classical
  obtain ⟨_,_,hr⟩ := rectifiableEmbedding
  obtain ⟨R,hR⟩ := hr N
  obtain ⟨he,hc,_,hreal⟩ := hR m
  obtain ⟨K,hK,_,A,ha,hA,_⟩ := hreal T ht.1 hi ht.2.1
  obtain ⟨J,hJ,hsub⟩ := enlarged hK (show (0:ℝ) ≤ 2*N by positivity)
  obtain ⟨_,_,hb⟩ := geometricBoundaryAverage
  obtain ⟨b,_,hbf,hbound⟩ := hb N
  let C := b * currentMass (currentBoundary T)
  have hC : C < ∞ := ENNReal.mul_lt_top hbf ht.2.2
  obtain ⟨_,_,hg⟩ := grid
  obtain ⟨c,d,_,hcf,_,hdf,hgrid⟩ := hg N
  choose! F H G data using fun δ (hd : 0 < δ) => (hgrid hd).2
  let g := fun δ => G δ m A
  have hlim : Tendsto (fun δ => ∫⁻ v, norm (A - g δ v) ∂gridLaw N δ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply meanLimit (max_lt hcf hdf) A
    intro δ hd D
    have : IsProbabilityMeasure (gridLaw N δ) := (hgrid hd).1
    obtain ⟨hf,hs⟩ := data δ hd
    obtain ⟨_,_,_,_,hsep⟩ := hf (1/8) (by constructor <;> norm_num)
    have := (hsep m).1
    obtain ⟨hm,_,hl,_,_,hu,_⟩ := hs m
    exact estimate (le_max_left c d) (le_max_right c d) (G δ m) hm hl hu A (embed D)
  obtain ⟨ε,hε,hεt⟩ := decay
  have step (i : ℕ) : ∃ Q : PolyhedralChain N m, currentSupport Q.val ⊆ J ∧
      currentMass (currentBoundary Q.val) ≤ C + 1 ∧ norm (A - embed Q) ≤ ε i * (C + 1) := by
    have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
    have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hd,hu,hsmall⟩ := (pos.and (small.and (hlim.eventually (gt_mem_nhds (hε i).1)))).exists
    change 0 < δ at hd
    have : IsProbabilityMeasure (gridLaw N δ) := (hgrid hd).1
    obtain ⟨hf,hs⟩ := data δ hd
    obtain ⟨hm,_,_,_,hl,_,hq⟩ := hs m
    obtain ⟨Q,_,hsupp,heq,_⟩ := hq K hK A ha
    have hnormal : CompactNormal (R m A) := hA.symm ▸ ht
    have havg := hbound hd hK (R m) he hc A ha hnormal
      (fun η => F δ η m A) (g δ) (by
        intro η hw
        obtain ⟨P,S,_,hp,hp'⟩ := hf η hw
        refine ⟨(hp' m).2.1.1 A,?_⟩
        filter_upwards [shifts_ae,((hp' m).2.2.2 A).1] with v hv hv'
        obtain ⟨L,U,hU⟩ := hp v hv
        exact ⟨L,P v N,U,hU,hv' L U hU⟩) (hm A) (hl A)
    obtain ⟨hmeas,havg'⟩ := havg.2
    simp only [hA] at havg'
    obtain ⟨v,hv,err,massBound⟩ := pickShift heq hC (hε i).2 hsmall hmeas havg'
    refine ⟨Q v,?_,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,hdist⟩ := (hsupp v).2 hy
      exact hsub ⟨x,hx,hdist.trans (mul_le_of_le_one_right (by positivity) hu.le)⟩
    · change currentMass (currentBoundary (R m (G δ m A v))) ≤ C + 1 at massBound
      rwa [hv, he] at massBound
    · change norm (A - G δ m A v) ≤ _ at err
      rwa [hv] at err
  choose Q hs hm he' using step
  have hfin := ENNReal.add_lt_top.mpr ⟨hC,ENNReal.one_lt_top⟩
  refine ⟨J,C+1,Q,compactBox hJ,hfin,hs,hm,fun α => ?_⟩
  have hl := ((hc α).tendsto A).comp (flatLimit A Q hfin hεt he')
  simpa only [Function.comp_def, he, hA] using hl

/- The tangent plane of a polytope is its direction space almost everywhere.
Rectifiability gives positive upper density, and all chords lie in that space. -/
private lemma cellRect {k : ℕ} (hk : 1 ≤ k) (p : PolyhedralOperations.Piece N k) :
    IsIntegerRectifiable p.act := by
  let L := vectorSpan ℝ p.cell
  have hd : Module.finrank ℝ L = k := by
    rw [show L = _ from p.span, LinearMap.finrank_range_of_inj p.chart.linearIsometry.injective]
    simp [E]
  have hn : k ≤ N := by simpa [hd,E] using L.finrank_le
  let P : G N k := ⟨L.starProjection,isStarProjection_starProjection,
    by rw [Submodule.range_starProjection,hd]⟩
  have hf : Orthonormal ℝ p.frame :=
    (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.comp_linearIsometry p.chart.linearIsometry
  have hor : OrientsPlane (m := k) (frameVector p.frame) P := by
    refine ⟨orthonormal_unit hf,p.frame,?_,rfl⟩
    change Submodule.span ℝ (range p.frame) = LinearMap.range L.starProjection.toLinearMap
    rw [Submodule.range_starProjection]
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [show L = _ from p.span]
      exact ⟨_,rfl⟩
    · rw [finrank_span_eq_card hf.linearIndependent,Fintype.card_fin,hd]
  have hr : CountablyRectifiable k p.cell := by
    refine ⟨fun _ => p.domain,fun _ => p.chart,fun _ => ⟨1,p.chart.isometry.lipschitzWith.lipschitzOnWith⟩,?_⟩
    rw [iUnion_const, PolyhedralOperations.Piece.cell, sdiff_self, measure_empty]
  have hme := p.compact.measurableSet
  have : IsFiniteMeasure ((H k).restrict p.cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact fullPolytope_measure_lt_top p.chart p.full⟩
  have : IsLocallyFiniteMeasure ((H (exteriorArity N k)).restrict p.cell) :=
    inferInstanceAs (IsLocallyFiniteMeasure ((H k).restrict p.cell))
  obtain ⟨Q,_,_,_,_,ht⟩ := OrientedSuperposition.orientation (m := k)
    (by omega) (by omega) hme.nullMeasurableSet hr
  have tang : ∀ᵐ x ∂(H k).restrict p.cell, HasApproxTangent p.cell x P := by
    filter_upwards [ae_restrict_mem hme,ht inferInstance] with x hx hq
    refine ⟨hq.1,fun a ha => ?_⟩
    have hz (r : ℝ) : (p.cell ∩ ball x r) \ (X x P a ∪ {x}) = ∅ := by
      apply sdiff_eq_empty.mpr
      intro y hy
      by_cases e : y = x
      · exact Or.inr e
      have hh : y-x ∈ L := vsub_mem_vectorSpan ℝ hy.1 hx
      refine Or.inl ⟨e,?_⟩
      change ‖(y-x) - L.starProjection (y-x)‖ < _
      rw [Submodule.starProjection_eq_self_iff.mpr hh,sub_self,norm_zero]
      exact mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr e))
    simp only [hz,measure_empty,mul_zero]
    exact tendsto_const_nhds
  have hcar : OrientedCarrier true ⊤ k p.cell (fun _ => 1) (fun _ => frameVector p.frame) :=
    ⟨by omega,by omega,subset_univ _,hme.nullMeasurableSet,hr,locallyIntegrableOn_const _,
      aestronglyMeasurable_const,fun _ => Eventually.of_forall fun _ => ⟨1,by norm_num,by simp⟩,
      fun _ => P,tang,Eventually.of_forall fun _ => hor⟩
  refine .inr (.inr ⟨_,_,_,hcar,ContinuousLinearMap.ext fun α => ?_⟩)
  rw [p.eval,orientedCurrent_apply hcar]
  simp only [one_mul]
  rfl

private lemma atomRect (x : E N) : IsIntegerRectifiable (pointCurrent x) := by
  classical
  let w := fun y => if y = x then (1:ℝ) else 0
  have hs : Function.support w = {x} := by ext y; simp [w, Function.mem_support]
  refine .inr (.inl ⟨rfl,w,subset_univ _,hs.symm ▸ countable_singleton x,?_,?_⟩)
  · simp only [ite_true]
    refine ⟨fun y => ⟨if y = x then 1 else 0,by simp [w]⟩,fun K _ _ => ?_⟩
    rw [hs]
    exact (finite_singleton x).subset inter_subset_right
  · intro α
    rw [pointCurrent_apply]
    convert hasSum_ite_eq x (α x (fun _ => 0)) using 1
    ext y
    by_cases hy : y = x <;> simp [w,hy]
    exact congrArg (α x) (funext fun i => Fin.elim0 i)

open private flip_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition

private lemma negMeasurable {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (h : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => -f x) μ := h.neg

private lemma negInteger {T : Current U m} (h : IsIntegerRectifiable T) :
    IsIntegerRectifiable (-T) := by
  rcases h with rfl | ⟨hm,w,hs,hc,hw,he⟩ | ⟨M,w,ξ,h,rfl⟩
  · exact .inl neg_zero
  · simp only [ite_true] at hw
    refine .inr (.inl ⟨hm,-w,by simpa,by simpa,?_,fun α => ?_⟩)
    · simp only [ite_true,Function.support_neg]
      refine ⟨fun x => ?_,hw.2⟩
      obtain ⟨n,hn⟩ := hw.1 x
      exact ⟨-n,by simp [hn]⟩
    · simpa only [Pi.neg_apply,neg_mul,neg_apply] using (he α).neg
  · have hm := h.1
    cases m with
    | negSucc _ => omega
    | ofNat k =>
      have hn : OrientedCarrier true U (Int.ofNat k) M w (fun x => -ξ x) := by
        obtain ⟨a,b,c,d,e,f,g,i,P,p,q⟩ := h
        exact ⟨a,b,c,d,e,f,negMeasurable (F := ExteriorVector N (Int.ofNat k)) g,i,P,p,q.mono fun x hx => flip_plane (k := k) (by change 1 ≤ (k : ℤ) at hm; omega) hx⟩
      refine .inr (.inr ⟨M,w,_,hn,ContinuousLinearMap.ext fun α => ?_⟩)
      rw [neg_apply,orientedCurrent_apply h,orientedCurrent_apply hn]
      simp [integral_neg]

private lemma polyRect {T : AmbientCurrent N m} (ht : T ∈ polyhedralIn univ m) :
    IsIntegerRectifiable T := by
  induction ht using AddSubgroup.closure_induction with
  | zero => exact .inl rfl
  | neg _ _ ih => exact negInteger ih
  | add _ _ _ _ ha hb => exact integer_add _ _ ha hb
  | mem S h =>
    cases m with
    | negSucc k => exact (notMem_empty _ h).elim
    | ofNat k =>
      cases k with
      | zero =>
        obtain ⟨x,_,rfl|rfl⟩ := h
        · exact atomRect x
        · exact negInteger (atomRect x)
      | succ k =>
        obtain ⟨f,P,hp,_,rfl|rfl⟩ := h
        · exact cellRect (k := k+1) (by omega) ⟨f,P,hp⟩
        · exact negInteger (cellRect (k := k+1) (by omega) ⟨f,P,hp⟩)

private lemma compactCase (gc : Spec.geometricCompactness)
    (T : AmbientCurrent N m) (ht : CompactNormal T) (hi : IsIntegerRectifiable T) :
    IsIntegerRectifiable (currentBoundary T) := by
  obtain ⟨K,C,Q,hk,hc,hs,hb,hw⟩ := approximate T ht hi
  let S := fun i => currentBoundary (Q i).val
  have hz (i) : currentBoundary (S i) = 0 := currentBoundary_square _
  have hb' (i) : currentMass (currentBoundary (S i)) ≤ C := by
    rw [hz]
    simp [currentMass,currentMassOn]
  have hint (i) : IsIntegralCurrent (S i) := by
    have a := (hb i).trans_lt hc
    have b := (hb' i).trans_lt hc
    exact ⟨⟨⟨finite_local _ a,finite_local _ b⟩,polyRect (PolyhedralOperations.boundary
      (Q i).property),.inl (hz i)⟩,a,b⟩
  obtain ⟨_,_,hgc⟩ := gc
  obtain ⟨_,h⟩ := hgc N
  obtain ⟨φ,B,hφ,hB,_,hl,_⟩ := (h (m-1)).2.2 K S C hk
    (fun i => (CurrentMeasure.boundarySupport _).trans (hs i)) hint hc fun i => ⟨hb i,hb' i⟩
  have e : B = currentBoundary T := ContinuousLinearMap.ext fun α =>
    tendsto_nhds_unique (hl α) ((hw (boundaryD _ _ α)).comp hφ.tendsto_atTop)
  exact e ▸ hB.1.2.1

/- Recover the absolute point mass on compact sets for use with countable
superposition. The signed sum alone would not give the required bound. -/
private lemma pointData (T : Current U 0) (ht : HasLocallyFiniteMass T)
    (hi : IsIntegerRectifiable T) :
    ∃ w : E N → ℝ, Function.support w ⊆ U ∧ (Function.support w).Countable ∧
      (∀ y, ∃ z : ℤ, w y = z) ∧
      (∀ α : TestForm U 0, HasSum (fun y => w y * α y (fun _ => 0)) (T α)) ∧
      ∀ K : Set (E N), IsCompact K → K ⊆ U →
        (∑' x : K, ENNReal.ofReal |w x|) = currentMeasure T ht (Subtype.val ⁻¹' K) := by
  classical
  have hp : IsPointSum true T := by
    rcases hi with rfl | h | ⟨_,_,_,h,_⟩
    · exact ⟨rfl,0,by simp,by simp,by simp; exact ⟨0,by simp⟩,by simp⟩
    · exact h
    · exact (by have := h.1; omega)
  obtain ⟨_,w,hs,hc,hz,he⟩ := hp
  simp only [ite_true] at hz
  refine ⟨w,hs,hc,hz.1,he,?_⟩
  let a := fun i : ℕ => if i = 0 then w else 0
  have ha (i) : Function.support (a i) ⊆ U ∧ (Function.support (a i)).Countable := by
    by_cases hi : i = 0
    · simpa [a,hi] using And.intro hs hc
    · simp [a,hi]
  have zi : true = true → ∀ i x, ∃ z : ℤ, a i x = z := by
    intro _ i x
    by_cases hi : i = 0
    · simpa [a,hi] using hz.1 x
    · exact ⟨0,by simp [a,hi]⟩
  have fin (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
      (∑' i, ∑' x : K, ENNReal.ofReal |a i x|) < ∞ := by
    rw [tsum_eq_single 0 (fun i hi => by simp [a,hi])]
    have hf := (hz.2 K hk hu).preimage (Subtype.val_injective.injOn
      (s := (Subtype.val : K → E N) ⁻¹' (K ∩ Function.support w)))
    rw [tsum_eq_sum (s := hf.toFinset) (by
      intro x hx
      have hx' : w x = 0 := by simpa [Function.mem_support,x.property] using hx
      simp [a,hx'])]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  obtain ⟨v,R,hv,_,hr,hR,hm⟩ := OrientedSuperposition.points a ha zi fin
  have e : v = w := by
    funext x
    rw [← (hv x).tsum_eq,tsum_eq_single 0 (fun i hi => by simp [a,hi])]
    simp [a]
  subst v
  have e : R = T := ContinuousLinearMap.ext fun α => (hr α).1.unique (he α)
  subst R
  intro K hk _
  rw [← Measure.map_apply measurable_subtype_coe hk.measurableSet,hm,
    Measure.sum_apply _ hk.measurableSet]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ hk.measurableSet,smul_eq_mul,
    Set.indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]
  exact tsum_subtype K (fun x => ENNReal.ofReal |w x|)

private lemma sumRect (T : Current U m) (S : ℕ → Current U m)
    (hs : ∀ i, HasLocallyFiniteMass (S i)) (hi : ∀ i, IsIntegerRectifiable (S i))
    (hsum : ∀ α, HasSum (fun i => S i α) (T α))
    (hf : ∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, currentMeasure (S i) (hs i) (Subtype.val ⁻¹' K)) < ∞) :
    IsIntegerRectifiable T := by
  classical
  by_cases hz : m = 0
  · subst m
    choose w hw hc hn he hm using fun i => pointData (S i) (hs i) (hi i)
    obtain ⟨v,R,_,hp,hr,_⟩ := OrientedSuperposition.points (U := U) (b := true) w
      (fun i => ⟨hw i,hc i⟩) (fun _ => hn) (fun K hk hu => by
        simp_rw [fun i => hm i K hk hu]; exact hf K hk hu)
    have e : T = R := by
      apply ContinuousLinearMap.ext
      intro α
      exact (hsum α).unique (by simpa only [fun i => (he i α).tsum_eq] using (hr α).2)
    exact e.symm ▸ (show IsIntegerRectifiable R from .inr (.inl hp))
  by_cases hall : ∀ i, S i = 0
  · exact .inl (ContinuousLinearMap.ext fun α => by rw [← (hsum α).tsum_eq]; simp [hall])
  push Not at hall
  obtain ⟨j,hj⟩ := hall
  obtain ⟨M,w,ξ,hc,_⟩ := ((hi j).resolve_left hj).resolve_left (fun h => hz h.1)
  have data (i) : ∃ A u η, OrientedCarrier true U m A u η ∧ S i = orientedCurrent U m A u η := by
    rcases hi i with he|hp|h
    · have hem := carrier_open (V := U) hc isOpen_empty (by simp) (by simp) (empty_subset _)
      refine ⟨_,_,_,hem,ContinuousLinearMap.ext fun α => ?_⟩
      rw [he,orientedCurrent_apply hem]
      simp
    · exact (hz hp.1).elim
    · exact h
  choose A u η ha he using data
  have bound (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
      (∑' i, orientedMassMeasure (exteriorArity N m) (A i) (u i) K) < ∞ := by
    refine lt_of_eq_of_lt (tsum_congr fun i => ?_) (hf K hk hu)
    obtain ⟨h,hm⟩ := OrientedSuperposition.mass (ha i)
    rw [← hm,Measure.map_apply measurable_subtype_coe hk.measurableSet]
    have hEq {X Y : Current U m} (hX : HasLocallyFiniteMass X) (hY : HasLocallyFiniteMass Y)
        (e : X = Y) : currentMeasure X hX = currentMeasure Y hY := by subst Y; rfl
    rw [hEq h (hs i) (he i).symm]
  obtain ⟨B,v,ζ,hb,_,_,_,heval⟩ := OrientedSuperposition.superposition A u η ha bound
  refine .inr (.inr ⟨_,_,_,hb,ContinuousLinearMap.ext fun α => ?_⟩)
  exact (hsum α).unique (by simpa only [he] using heval α)

open private compactPre from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
open private polar from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice

private lemma glueOpen (T : Current U m) (h : HasLocallyFiniteMass T)
    (W : ℕ → Set (E N)) (ho : ∀ i, IsOpen (W i))
    (hd : Pairwise (fun i j => Disjoint (W i) (W j)))
    (hc : ∀ᵐ x : U ∂currentMeasure T h, (x : E N) ∈ ⋃ i, W i)
    (hi : ∀ i, IsIntegerRectifiable (restrictCurrent T h (W i) (ho i).measurableSet)) :
    IsIntegerRectifiable T := by
  let V := fun i => (Subtype.val : U → E N) ⁻¹' W i
  have hm (i) : MeasurableSet (V i) := (ho i).measurableSet.preimage measurable_subtype_coe
  have hd' : Pairwise (fun i j => Disjoint (V i) (V j)) :=
    fun _ _ hij => (hd hij).preimage _
  obtain ⟨hl,τ,_,he⟩ := polar T h
  choose hs hs' using fun i => (CurrentMeasure.restriction T h (W i) (ho i).measurableSet).2
  refine sumRect T _ hs hi ?_ ?_
  · intro α
    have ha : ∀ᵐ x ∂currentMeasure T h, x ∈ ⋃ i, V i := by
      unfold V
      rw [← preimage_iUnion]
      exact hc
    have hh := hasSum_integral_iUnion hm hd' (he α).2.1.integrableOn
    rw [Measure.restrict_eq_self_of_ae_mem ha] at hh
    simp_rw [(he α).2.2.2,(he α).2.2.1]
    exact hh
  · intro K hk hu
    simp_rw [hs', Measure.restrict_apply (hk.measurableSet.preimage measurable_subtype_coe)]
    let B := (Subtype.val : U → E N) ⁻¹' K
    change (∑' i, currentMeasure T h (B ∩ V i)) < ∞
    rw [← measure_iUnion (fun i j hij => (hd' hij).mono inter_subset_right inter_subset_right)
      (fun i => (hk.measurableSet.preimage measurable_subtype_coe).inter (hm i))]
    exact (measure_mono (iUnion_subset fun i => inter_subset_left)).trans_lt
      (compactPre hk hu).measure_lt_top

/-- Shrink each ball to a radius with null sphere, take a countable subcover,
and remove the preceding closed balls. The resulting open pieces cover almost
everywhere for the mass measure of the current being glued. -/
private lemma localRect (T : Current U m) (h : HasLocallyFiniteMass T)
    (pieces : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧
      ∀ W : Set (E N), ∀ hw : IsOpen W, closure W ⊆ ball x r →
        IsIntegerRectifiable (restrictCurrent T h W hw.measurableSet)) :
    IsIntegerRectifiable T := by
  classical
  by_cases hu : Nonempty ↥U
  case neg =>
    refine .inl (ContinuousLinearMap.ext fun α => ?_)
    have e : α = 0 := by
      apply TestFunction.ext
      intro x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hu ⟨⟨x,α.tsupport_subset hx⟩⟩)
    rw [e,map_zero,map_zero]
  let μ := currentMeasure T h
  have : IsLocallyFiniteMeasure μ := (polar T h).1
  choose r hr he using fun x : U => pieces x x.property
  have inner (x : U) : ∃ t : ℝ, t ∈ Ioo 0 (r x) ∧
      ∀ᵐ y : U ∂μ, dist (y : E N) x ≠ t := by
    have hz := (Measure.countable_meas_level_set_pos (μ := μ)
      (continuous_subtype_val.dist (continuous_const (y := (x : E N)))).measurable).measure_zero
        (volume : Measure ℝ)
    have ha : ∀ᵐ t ∂(volume : Measure ℝ), ¬ 0 < μ {y : U | dist (y : E N) x = t} :=
      ae_iff.mpr (by simpa only [not_not] using hz)
    obtain ⟨t,ht,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (hr x))).ne' (ae_restrict_of_ae ha)
    exact ⟨t,ht,ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp (not_lt.mp hz'))⟩
  choose t ht hn using inner
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set (E N))).indexed_countable_subcover
    (fun x : U => ball (x : E N) (t x)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (ht _).1⟩)
  let V := fun i => ball (f i : E N) (t (f i))
  let B := fun i => closedBall (f i : E N) (t (f i))
  let W := fun i => V i \ ⋃ j ∈ Finset.range i, B j
  have ho (i) : IsOpen (W i) :=
    isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
  have dis {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) := by
    rw [disjoint_left]
    exact fun _ hi hj => hj.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,ball_subset_closedBall hi.1⟩)
  refine glueOpen T h W ho (fun i j hij => (lt_or_gt_of_ne hij).elim dis (fun h => (dis h).symm)) ?_ ?_
  · filter_upwards [ae_all_iff.mpr (fun i => hn (f i))] with y hy
    have ex : ∃ i, (y : E N) ∈ V i := mem_iUnion.mp (hf y.property)
    refine mem_iUnion.mpr ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    intro hbad
    obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.mp hbad
    exact Nat.find_min ex (Finset.mem_range.mp hj)
      (mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hmem) (hy j)))
  · intro i
    exact he (f i) _ (ho i) ((closure_mono (show W i ⊆ V i from sdiff_subset)).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (ht _).2)))

/- Transfer the boundary of an ambient extension back to the original domain,
testing strictly inside the ball to avoid the slice on its sphere. -/
open private support_closed from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_REALIZATION
open private cast_support from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

private lemma restrictAgreement {W : Set (E N)} (hw : IsOpen W)
    (hc : IsCompact (closure W)) (hu : W ⊆ U)
    (T : Current U m) (ht : HasLocallyFiniteMass T)
    (B : AmbientCurrent N m) (hb : HasLocallyFiniteMass B) (hi : IsIntegerRectifiable B)
    (he : ∀ (α : TestForm U m) (β : AmbientTest N m),
      (∀ y, α y = β y) → tsupport α ⊆ closure W → T α = B β) :
    IsIntegerRectifiable (restrictCurrent T ht W hw.measurableSet) := by
  obtain ⟨R,hr,her⟩ := integer_transfer hw hc (subset_univ _) hu B hb hi
  let D := restrictCurrent B hb W hw.measurableSet
  obtain ⟨hd,hmd⟩ := (CurrentMeasure.restriction B hb W hw.measurableSet).2
  have hs : ∀ᵐ y : (⊤ : Opens (E N)) ∂currentMeasure D hd, (y : E N) ∈ W := by
    rw [hmd]
    exact ae_restrict_mem (hw.measurableSet.preimage measurable_subtype_coe)
  have eq (α : TestForm U m) (β : AmbientTest N m)
      (e : ∀ y, α y = β y) (ha : ∀ y ∉ W, α y = 0) : T α = D β := by
    have sub : Function.support (⇑α) ⊆ W := fun y hy => by
      by_contra hn
      exact hy (ha y hn)
    rw [he α β e (closure_mono sub)]
    obtain ⟨_,_,_,hp⟩ := polar B hb
    unfold D
    rw [(hp β).2.2.2,(hp β).2.2.1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [← e,ha y hy,map_zero]
  have e : restrictCurrent T ht W hw.measurableSet = R := by
    apply ContinuousLinearMap.ext
    intro α
    let β : AmbientTest N m := ⟨α,α.contDiff,α.hasCompactSupport,subset_univ _⟩
    exact (transfer hw T ht D hd hs eq α β (fun _ _ => rfl)).trans
      (her β α (fun _ _ => rfl))
  rwa [e]

private lemma ballPiece (gc : Spec.geometricCompactness)
    (T : Current U m) (ht : IsLocallyNormal T) (hi : IsIntegerRectifiable T)
    (x : E N) (r : ℝ) (hs : closedBall x r ⊆ U)
    (hn : IsLocallyNormal (cut T ht.1 x r))
    (W : Set (E N)) (hw : IsOpen W) (hws : closure W ⊆ ball x r) :
    IsIntegerRectifiable (restrictCurrent (currentBoundary T) ht.2 W hw.measurableSet) := by
  have hk := isCompact_closedBall x r
  have hc := hk.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hu := closure_ball_subset_closedBall.trans hs
  obtain ⟨R,hr,he⟩ := integer_transfer (V := ⊤) isOpen_ball hc hu (subset_univ _) T ht.1 hi
  have he' (α : TestForm U (m-1)) (β : AmbientTest N (m-1)) (ha : EqOn α β (ball x r)) :
      currentBoundary (cut T ht.1 x r) α = currentBoundary R β :=
    he _ _ (derivative_agree isOpen_ball (sub_add_cancel m 1) α β ha)
  have hcut := cut_support T ht.1 x r
  have hf : IsNormalCurrent R :=
    ⟨(mass_transfer hc hu _ _ he).trans_lt (compact_mass _ hn.1 hk hs hcut),
     (mass_transfer hc hu _ _ he').trans_lt (compact_mass _ hn.2 hk hs
       ((CurrentMeasure.boundarySupport _).trans hcut))⟩
  have hsupp : currentSupport R ⊆ closedBall x r := by
    intro y hy
    by_contra hy'
    apply hy.2 ⟨_,isClosed_closedBall.isOpen_compl⟩ hy'
    intro β hβ
    rw [← he 0 β (by
      intro z hz
      exact (image_eq_zero_of_notMem_tsupport (fun h => hβ h (ball_subset_closedBall hz))).symm)]
    exact map_zero _
  have hcompact : CompactNormal R := ⟨hk.of_isClosed_subset (support_closed R) hsupp,hf⟩
  have hsub := hws.trans ball_subset_closedBall
  refine restrictAgreement hw (hk.of_isClosed_subset isClosed_closure hsub)
    (subset_closure.trans (hsub.trans hs)) _ ht.2 _ (finite_local _ hf.2)
    (compactCase gc R hcompact hr) ?_
  intro α β e hα
  rw [← he' α β (fun y _ => e y)]
  exact (CurrentMeasure.restriction_of_support_subset ht.1 measurableSet_ball
    ((cast_support (sub_add_cancel m 1) α).trans (hα.trans hws))).symm

/-- The only outstanding premise is compactness in the geometric realization. -/
theorem boundaryRectifiability_conditional :
    Spec.geometricCompactness → Spec.boundaryRectifiability := by
  intro gc N U m T hi ht hb
  have hn : IsLocallyNormal T := ⟨ht,hb⟩
  refine ⟨hn,hi,?_⟩
  by_cases hm : 1 ≤ m
  · refine localRect _ hb ?_
    intro x hx
    obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
    obtain ⟨r,hr,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hd)).ne'
      (ae_restrict_of_ae (NormalSlice.normal hm T hn _ (lip U x)))
    have hs := (closedBall_subset_closedBall hr.2.le).trans hsub
    have hcut := hgood.2
    simp only [sub_eq x hs] at hcut
    exact ⟨r,hr.1,ballPiece gc T hn hi x r hs hcut⟩
  · have := current_outside (U := U) (m := m-1) (.inl (by omega))
    exact .inl (Subsingleton.elim _ _)

end A056.Flat

theorem _root_.«A056».«Flat».«boundaryRectifiability» : _root_.«A056».«Flat».«Spec».«boundaryRectifiability» :=
  @_root_.«A056».«Flat».«boundaryRectifiability_conditional» (@_root_.«A056».«Flat».«geometricCompactness»)
