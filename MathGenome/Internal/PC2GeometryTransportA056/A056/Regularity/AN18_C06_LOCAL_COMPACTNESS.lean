import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_LOCAL_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodBallRestrictions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
noncomputable section
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056.Flat
open GoodBallRestrictions
variable {N : ℕ} {U : Opens (E N)} {m : ℤ}
open private polar from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice
open private cast_support compactPre from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

private lemma subBound {S : ℕ → Current U m} (h : bounded S) (φ : ℕ → ℕ) :
    bounded (S ∘ φ) := by
  intro V hc hs
  exact lt_of_le_of_lt (iSup_le fun i => le_iSup (fun j => currentMassOn (S j) V) (φ i))
    (h V hc hs)

private def liftTest (α : TestForm U m) : AmbientTest N m :=
  ⟨α, α.contDiff, α.hasCompactSupport, subset_univ _⟩

private lemma onBall (geo : Spec.geometricCompactness)
    (S : ℕ → Current U m) (T : Current U m) (h : ∀ i, IsLocallyIntegral (S i))
    (ht : HasLocallyFiniteMass T)
    (x : E N) {r : ℝ} (hs : closedBall x r ⊆ U)
    (hw : currentWeaklyConverges atTop (fun i => cut (S i) (h i).1.1 x r) (cut T ht x r))
    (hi : let R := fun i => cut (S i) (h i).1.1 x r
          (∀ i, IsIntegralCurrent (R i) ∧ currentSupport (R i) ⊆ closedBall x r) ∧
          (⨆ i, currentMass (R i)) < ∞ ∧
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (⨆ i, currentMass (currentBoundary (R (ψ i)))) < ∞) :
    ∃ R : AmbientCurrent N m, IsIntegralCurrent R ∧
      ∀ α : TestForm U m, tsupport α ⊆ ball x r → R (liftTest α) = T α := by
  let Q := fun i => cut (S i) (h i).1.1 x r
  obtain ⟨hq,hm,ψ,hψ,hb⟩ := hi
  choose P hp hk he hd ha using fun i => extension (Q (ψ i)) _ (hq _).1
    (isCompact_closedBall x r) hs (hq _).2
  obtain ⟨_,_,g⟩ := geo
  obtain ⟨_,gg⟩ := g N
  obtain ⟨φ,R,hφ,hR,_,hc,_⟩ := (gg m).2.2 _ P _ (isCompact_closedBall x r)
    hk hp (max_lt hm hb) (fun i => by
      rw [he,hd]
      exact ⟨(le_iSup (fun j => currentMass (Q j)) (ψ i)).trans (le_max_left _ _),
        (le_iSup (fun j => currentMass (currentBoundary (Q (ψ j)))) i).trans (le_max_right _ _)⟩)
  refine ⟨R,hR,fun α hα => ?_⟩
  have l := (hw α).comp (hψ.comp hφ).tendsto_atTop
  unfold cut at l
  rw [CurrentMeasure.restriction_of_support_subset ht _ hα] at l
  exact tendsto_nhds_unique (hc (liftTest α)) (l.congr' (Eventually.of_forall
    fun i => (ha (φ i) α (liftTest α) (fun _ => rfl)).symm))

/-- Remove earlier closed balls from each open ball. The discarded spheres are null. -/
private lemma partition (μ : Measure ↥U)
    (P : Set (E N) → Prop) (h : ∀ x : U, ∃ r : ℝ, 0 < r ∧ closedBall (x:E N) r ⊆ U ∧
      μ (Subtype.val ⁻¹' sphere (x:E N) r) = 0 ∧
      ∀ W, IsOpen W → W ⊆ ball (x:E N) r → P W) [Nonempty ↥U] :
    ∃ W : ℕ → Set (E N), (∀ i, IsOpen (W i) ∧ P (W i)) ∧
      Pairwise (Function.onFun Disjoint W) ∧
      ∀ᵐ y ∂μ, y ∈ ⋃ i, Subtype.val ⁻¹' W i := by
  classical
  choose r hr hs hz hp using h
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set (E N))).indexed_countable_subcover
    (fun x : U => ball (x:E N) (r x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let B := fun i => ball (f i : E N) (r (f i))
  let C := fun i => closedBall (f i : E N) (r (f i))
  let W := fun i => B i \ ⋃ j ∈ Finset.range i, C j
  have ho (i) : IsOpen (W i) :=
    isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
  refine ⟨W,fun i => ⟨ho i,hp (f i) _ (ho i) sdiff_subset⟩,?_,?_⟩
  · have dis {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) :=
      disjoint_left.mpr fun _ hi hj => hj.2 (mem_iUnion₂.mpr
        ⟨i,Finset.mem_range.mpr hij,ball_subset_closedBall hi.1⟩)
    exact fun _ _ hij => (lt_or_gt_of_ne hij).elim dis fun h' => (dis h').symm
  · have ha : ∀ᵐ y : U ∂μ, ∀ i, (y : E N) ∉ sphere (f i : E N) (r (f i)) := by
      apply ae_all_iff.mpr
      intro i
      rw [ae_iff]
      simp only [not_not]
      exact hz (f i)
    filter_upwards [ha] with y hy
    have e : ∃ i, (y : E N) ∈ B i := mem_iUnion.mp (hf y.property)
    refine mem_iUnion.mpr ⟨Nat.find e,Nat.find_spec e,?_⟩
    intro hh
    obtain ⟨i,hi,hc⟩ := mem_iUnion₂.mp hh
    exact Nat.find_min e (Finset.mem_range.mp hi)
      (mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hc) (fun he => hy i (mem_sphere.mpr he))))

private lemma massSum (T : Current U m) (h : HasLocallyFiniteMass T)
    (W : ℕ → Set (E N)) (ho : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W))
    (hf : ∀ K : Set (E N), IsCompact K → K ⊆ U → currentMeasure T h (Subtype.val ⁻¹' K) < ⊤)
    (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
    (∑' i, currentMeasure T h ((Subtype.val ⁻¹' K) ∩ (Subtype.val ⁻¹' W i))) < ⊤ := by
  rw [← measure_iUnion]
  · exact lt_of_le_of_lt (measure_mono (iUnion_subset fun i => inter_subset_left)) (hf K hk hu)
  · exact fun i j hij => (hd hij).preimage Subtype.val |>.mono inter_subset_right inter_subset_right
  · exact fun i => (hk.measurableSet.preimage measurable_subtype_coe).inter
      ((ho i).measurableSet.preimage measurable_subtype_coe)

/-- Recover the counting mass on each compact set from the point representation. -/
private lemma pointData (T : Current U 0) (h : HasLocallyFiniteMass T)
    (hi : IsIntegerRectifiable T) :
    ∃ w : E N → ℝ, (Function.support w ⊆ U ∧ (Function.support w).Countable) ∧
      (∀ x, ∃ z : ℤ, w x = z) ∧
      (∀ α : TestForm U 0, HasSum (fun x => w x * α x (fun _ => 0)) (T α)) ∧
      ∀ K : Set (E N), IsCompact K → K ⊆ U →
        (∑' x : K, ENNReal.ofReal |w x|) = currentMeasure T h (Subtype.val ⁻¹' K) := by
  classical
  have hp : IsPointSum true T := by
    rcases hi with rfl | hp | ⟨_,_,_,hc,_⟩
    · exact ⟨rfl,0,by simp,by simp,by simp; exact ⟨0,by simp⟩,by simp⟩
    · exact hp
    · exact False.elim (by have := hc.1; omega)
  obtain ⟨_,w,hs,hc,hz,ha⟩ := hp
  simp only [ite_true] at hz
  refine ⟨w,⟨hs,hc⟩,hz.1,ha,?_⟩
  let a := fun i : ℕ => if i = 0 then w else 0
  have hu (i) : Function.support (a i) ⊆ U ∧ (Function.support (a i)).Countable := by
    by_cases e : i = 0 <;> simp [a,e,hs,hc]
  have hl (K : Set (E N)) (hk : IsCompact K) (hU : K ⊆ U) :
      (∑' i, ∑' x : K, ENNReal.ofReal |a i x|) < ⊤ := by
    rw [tsum_eq_single 0 (fun i e => by simp [a,e])]
    have hf : (Subtype.val ⁻¹' Function.support w : Set K).Finite :=
      ((hz.2 K hk hU).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.property,hx⟩
    rw [tsum_eq_sum (s := hf.toFinset) (fun x hx => by
      have e : w x = 0 := not_not.mp (fun h' => hx (hf.mem_toFinset.mpr h'))
      simp [a,e])]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  obtain ⟨v,R,hv,_,hr,ht,hm⟩ := OrientedSuperposition.points (b := true) a hu (by
    intro _ i x
    by_cases e : i = 0
    · simpa [a,e] using hz.1 x
    · exact ⟨0,by simp [a,e]⟩) hl
  have ev : v = w := by
    funext x
    rw [← (hv x).tsum_eq,tsum_eq_single 0 (fun i e => by simp [a,e])]
    simp [a]
  subst v
  have er : R = T := ContinuousLinearMap.ext fun β => (hr β).1.unique (ha β)
  subst R
  intro K hk _
  rw [← Measure.map_apply measurable_subtype_coe hk.measurableSet,hm,
    Measure.sum_apply _ hk.measurableSet,tsum_subtype K (fun x => ENNReal.ofReal |w x|)]
  exact tsum_congr fun x => by
    by_cases hx : x ∈ K <;> simp [Measure.smul_apply,Measure.dirac_apply' _ hk.measurableSet,hx]

private lemma sumInteger (T : Current U m) (Q : ℕ → Current U m)
    (h : ∀ i, HasLocallyFiniteMass (Q i)) (hi : ∀ i, IsIntegerRectifiable (Q i))
    (hm : ∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, currentMeasure (Q i) (h i) (Subtype.val ⁻¹' K)) < ⊤)
    (he : ∀ α : TestForm U m, HasSum (fun i => Q i α) (T α)) :
    IsIntegerRectifiable T := by
  classical
  by_cases hz : m = 0
  · subst m
    choose w hw ha hb hc using fun i => pointData (Q i) (h i) (hi i)
    obtain ⟨v,R,_,hr,hR,_⟩ := OrientedSuperposition.points (b := true) w hw (fun _ => ha)
      (fun K hk hu => by simp_rw [fun i => hc i K hk hu]; exact hm K hk hu)
    have e : T = R := ContinuousLinearMap.ext fun α => (he α).unique (by
      have hh := (hR α).2
      simp_rw [fun i => (hb i α).tsum_eq] at hh
      exact hh)
    exact .inr (.inl (e.symm ▸ hr))
  by_cases ht : T = 0
  · exact .inl ht
  have ex : ∃ i, Q i ≠ 0 := by
    by_contra! ha
    apply ht
    exact ContinuousLinearMap.ext fun α => (he α).unique (by simp [ha])
  obtain ⟨j,hj⟩ := ex
  obtain ⟨A,u,η,hA,_⟩ := ((hi j).resolve_left hj).resolve_left (fun hp => hz hp.1)
  have emp : OrientedCarrier true U m ∅ u η := by
    simpa using carrier_open (V := U) hA isOpen_empty (by simp) (by simp) (empty_subset _)
  have data (i) : ∃ M θ ξ, OrientedCarrier true U m M θ ξ ∧ Q i = orientedCurrent U m M θ ξ := by
    rcases hi i with heq | hp | hc
    · refine ⟨_,_,_,emp,ContinuousLinearMap.ext fun α => ?_⟩
      rw [heq,orientedCurrent_apply emp]
      simp
    · exact (hz hp.1).elim
    · exact hc
  choose M θ ξ hc eq using data
  have mass (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
      (∑' i, orientedMassMeasure (exteriorArity N m) (M i) (θ i) K) < ⊤ := by
    apply lt_of_eq_of_lt _ (hm K hk hu)
    apply tsum_congr
    intro i
    obtain ⟨ht',he'⟩ := OrientedSuperposition.mass (hc i)
    rw [← he',Measure.map_apply measurable_subtype_coe hk.measurableSet]
    have aux (R S : Current U m) (hr : HasLocallyFiniteMass R) (hs : HasLocallyFiniteMass S) (e : R = S) :
        currentMeasure R hr = currentMeasure S hs := by subst R; rfl
    rw [aux _ _ ht' (h i) (eq i).symm]
  obtain ⟨B,w,ζ,hc',_,_,_,hb⟩ := OrientedSuperposition.superposition M θ ξ hc mass
  refine .inr (.inr ⟨B,w,ζ,hc',ContinuousLinearMap.ext fun α => ?_⟩)
  have ha := he α
  simp_rw [eq] at ha
  exact ha.unique (hb α)

private def LocalModel (T : Current U m) : Prop :=
  ∀ x : U, ∃ r : ℝ, 0 < r ∧ closedBall (x:E N) r ⊆ U ∧
    ∃ R : AmbientCurrent N m, HasLocallyFiniteMass R ∧ IsIntegerRectifiable R ∧
      ∀ α : TestForm U m, tsupport α ⊆ ball (x:E N) r → R (liftTest α) = T α

private lemma thin (T : Current U m) (h : HasLocallyFiniteMass T)
    (l : LocalModel T) (x : U) :
    ∃ t : ℝ, 0 < t ∧ closedBall (x:E N) t ⊆ U ∧
      currentMeasure T h (Subtype.val ⁻¹' sphere (x:E N) t) = 0 ∧
      ∀ W, IsOpen W → W ⊆ ball (x:E N) t →
        ∃ hw : MeasurableSet W, IsIntegerRectifiable (restrictCurrent T h W hw) := by
  obtain ⟨r,hr,hu,R,hR,hi,he⟩ := l x
  have := (polar T h).1
  have hz := (Measure.countable_meas_level_set_pos (μ := currentMeasure T h)
    (show Measurable (fun y : U => dist (y:E N) (x:E N)) from
      (continuous_subtype_val.dist continuous_const).measurable)).measure_zero (volume : Measure ℝ)
  have ha : ∀ᵐ t ∂(volume : Measure ℝ),
      ¬ 0 < currentMeasure T h {y : U | dist (y:E N) (x:E N) = t} :=
    ae_iff.mpr (by simpa only [not_not] using hz)
  obtain ⟨t,⟨ht,ht'⟩,ht0⟩ := (Measure.dense_of_ae ha).inter_open_nonempty _
    isOpen_Ioo (nonempty_Ioo.mpr hr)
  refine ⟨t,ht,(closedBall_subset_closedBall ht'.le).trans hu,
    nonpos_iff_eq_zero.mp (not_lt.mp ht0),fun W hw hs => ⟨hw.measurableSet,?_⟩⟩
  have sub := closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall
  have hc := (isCompact_closedBall (x:E N) t).of_isClosed_subset isClosed_closure sub
  have hsub := sub.trans (closedBall_subset_ball ht')
  have hwU := (subset_closure.trans hsub).trans (ball_subset_closedBall.trans hu)
  obtain ⟨Q,hq,eq⟩ := integer_transfer hw hc (subset_univ _) hwU R hR hi
  let S := restrictCurrent T h W hw.measurableSet
  obtain ⟨hS,hm⟩ := (CurrentMeasure.restriction T h W hw.measurableSet).2
  have hs' : ∀ᵐ y : U ∂currentMeasure S hS, (y:E N) ∈ W := by
    dsimp [S]
    rw [hm]
    exact ae_restrict_mem (hw.measurableSet.preimage measurable_subtype_coe)
  have agree (α : AmbientTest N m) (β : TestForm U m)
      (e : ∀ y, α y = β y) (out : ∀ y ∉ W, α y = 0) : R α = S β := by
    have outside (y) (hy : y ∉ W) : β y = 0 := (e y).symm.trans (out y hy)
    have hβ : tsupport β ⊆ closure W := closure_mono fun y hy =>
      Classical.byContradiction fun hn => hy (outside y hn)
    have eq' : α = liftTest β := TestFunction.ext e
    rw [eq',he β (hβ.trans hsub)]
    obtain ⟨_,τ,_,hp⟩ := polar T h
    unfold S
    rw [(hp β).2.2.2,(hp β).2.2.1]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      by rw [outside y hy,map_zero]).symm
  have eqS : S = Q := ContinuousLinearMap.ext fun β =>
    (transfer hw R hR S hS hs' agree (liftTest β) β (fun _ _ => rfl)).symm.trans
      (eq (liftTest β) β (fun _ _ => rfl))
  change IsIntegerRectifiable S
  rwa [eqS]

private lemma glue (T : Current U m) (h : HasLocallyFiniteMass T)
    (l : LocalModel T) : IsIntegerRectifiable T := by
  classical
  cases isEmpty_or_nonempty ↥U with
  | inl he =>
    obtain ⟨_,_,_,hp⟩ := polar T h
    exact .inl (ContinuousLinearMap.ext fun α => by rw [(hp α).2.2.1, integral_of_isEmpty]; rfl)
  | inr he =>
    obtain ⟨W,hW,hd,ha⟩ := partition (currentMeasure T h)
      (fun W => ∃ hw : MeasurableSet W, IsIntegerRectifiable (restrictCurrent T h W hw))
      (thin T h l)
    let hw := fun i => (hW i).1.measurableSet
    let Q := fun i => restrictCurrent T h (W i) (hw i)
    choose hq hm using fun i => (CurrentMeasure.restriction T h (W i) (hw i)).2
    apply sumInteger T Q hq (fun i => (hW i).2.choose_spec)
    · intro K hk hu
      unfold Q
      simp_rw [hm, Measure.restrict_apply (hk.measurableSet.preimage measurable_subtype_coe)]
      refine massSum T h W (fun i => (hW i).1) hd ?_ K hk hu
      intro A hA hs
      have := (polar T h).1
      exact (compactPre hA hs).measure_lt_top
    · intro α
      obtain ⟨_,τ,_,hp⟩ := polar T h
      have hh := hasSum_integral_iUnion (fun i => (hw i).preimage
        (measurable_subtype_coe (p := fun y => y ∈ U)))
        (fun i j hij => (hd hij).preimage Subtype.val) (hp α).2.1.integrableOn
      rw [Measure.restrict_eq_self_of_ae_mem ha,← (hp α).2.2.1] at hh
      unfold Q
      simp_rw [(hp α).2.2.2]
      exact hh

/-- The compactness premise is used only after extension of each good-ball
restriction to the ambient space. The further subsequences can depend on the ball. -/
theorem localCompactness_conditional (geo : Spec.geometricCompactness) :
    Spec.localCompactness := by
  intro N U m S h a b
  obtain ⟨φ,T,hφ,ht,hw,_⟩ := Currents.compactness S
    (fun V hc hu => ⟨a V hc hu,b V hc hu⟩)
  obtain ⟨ψ,ν,hψ,_,_,_,hg⟩ := extraction (S ∘ φ) T (fun i => (h (φ i)).1.1)
    ht.1 (subBound a φ) hw
  let σ := φ ∘ ψ
  let Q := S ∘ σ
  have hi : ∀ i, IsLocallyIntegral (Q i) := fun i => h (σ i)
  have ha : bounded Q := subBound a σ
  have hb : bounded (fun i => currentBoundary (Q i)) := subBound b σ
  have models (x : U) : ∃ r : ℝ, 0 < r ∧ closedBall (x:E N) r ⊆ U ∧
      ∃ R : AmbientCurrent N m, IsIntegralCurrent R ∧
        ∀ α : TestForm U m, tsupport α ⊆ ball (x:E N) r → R (liftTest α) = T α := by
    obtain ⟨d,hd,hdU⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds x.property)
    have good := (hg x).and (GoodBallRestrictions.integral Q hi ha hb x)
    obtain ⟨r,⟨hr,hrd⟩,hw',hi'⟩ := (Measure.dense_of_ae good).inter_open_nonempty _
      isOpen_Ioo (nonempty_Ioo.mpr hd)
    have hu := (closedBall_subset_closedBall hrd.le).trans hdU
    exact ⟨r,hr,hu,onBall geo Q T hi ht.1 x hu (hw' hr hu).2 (hi' hr hu)⟩
  refine ⟨σ,T,hφ.comp hψ,⟨ht,glue T ht.1 ?_,glue _ ht.2 ?_⟩,
    fun α => (hw α).comp hψ.tendsto_atTop⟩
  · intro x
    obtain ⟨r,hr,hu,R,hR,he⟩ := models x
    exact ⟨r,hr,hu,R,hR.1.1.1,hR.1.2.1,he⟩
  · intro x
    obtain ⟨r,hr,hu,R,hR,he⟩ := models x
    refine ⟨r,hr,hu,currentBoundary R,hR.1.1.2,hR.1.2.2,fun α hα => ?_⟩
    have e : boundaryD ⊤ m (liftTest α) = liftTest (boundaryD U m α) :=
      TestFunction.ext fun y => derivative_agree isOpen_univ (sub_add_cancel m 1)
        (liftTest α) α (fun _ _ => rfl) (mem_univ y)
    change R (boundaryD ⊤ m (liftTest α)) = T (boundaryD U m α)
    rw [e]
    exact he _ ((cast_support (sub_add_cancel m 1) α).trans hα)

end A056.Flat

theorem _root_.«A056».«Flat».«localCompactness» : _root_.«A056».«Flat».«Spec».«localCompactness» :=
  @_root_.«A056».«Flat».«localCompactness_conditional» (@_root_.«A056».«Flat».«geometricCompactness»)
