import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelWallComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstRelative
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimAlignment

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair
variable {k q : ℕ}

def normal (k q : ℕ) : Unit → Point k q →L[ℝ] ℝ :=
  fun _ => (ContinuousLinearMap.fst ℝ ℝ (V q)).comp
    (ContinuousLinearMap.snd ℝ (V k) (ℝ × V q))

def positive (f : Point k q → Point k q) (x : Point k q) :=
  if 0 < x.2.1 then f x else x

lemma positive_cont {f : Point k q → Point k q} (hc : Continuous f)
    (hz : ∀ x, x.2.1 = 0 → f x = x) : Continuous (positive f) := by
  unfold positive
  simp only [← not_le, ite_not]
  apply Continuous.if_le (f := fun x : Point k q => x.2.1) (g := fun _ => 0)
    (f' := id) (g' := f) continuous_id hc continuous_snd.fst continuous_const
  exact fun x hx => (hz x hx).symm

structure Change (V : Set (Point k q)) where
  f : Point k q ≃ₜ Point k q
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ f.symm
  signs : ∀ x, Patching.sameFaces (normal k q) x (f x)
  plane : ∀ x, x.2.1 = 0 → f x = x
  fixed : ∀ x ∉ V, f x = x

namespace Change
variable {V : Set (Point k q)} (T : Change V)

def symm : Change V where
  f := T.f.symm
  smooth := T.inverse
  inverse := T.smooth
  signs x := by
    have h := T.signs (T.f.symm x)
    rw [T.f.apply_symm_apply] at h
    exact fun i => ⟨(h i).1.symm,(h i).2.symm⟩
  plane x hx := T.f.injective (by rw [T.f.apply_symm_apply,T.plane x hx])
  fixed x hx := T.f.injective (by rw [T.f.apply_symm_apply,T.fixed x hx])

lemma pos (x : Point k q) : 0 < (T.f x).2.1 ↔ 0 < x.2.1 :=
  by simpa only [not_le] using not_congr (show (T.f x).2.1 ≤ 0 ↔ x.2.1 ≤ 0 from (T.signs x ()).2.symm)

lemma left (x : Point k q) : positive T.f.symm (positive T.f x) = x := by
  by_cases h : 0 < x.2.1
  · simp [positive,h,(T.pos x).2 h]
  simp [positive,h]

def half : Point k q ≃ₜ Point k q where
  toFun := positive T.f
  invFun := positive T.f.symm
  left_inv := T.left
  right_inv := T.symm.left
  continuous_toFun := positive_cont T.f.continuous T.plane
  continuous_invFun := positive_cont T.f.symm.continuous T.symm.plane

lemma maps : MapsTo T.f V V := by
  intro x hx
  by_contra h
  exact h ((T.f.injective (T.fixed _ h)).symm ▸ hx)

lemma half_eq (x : Point k q) : T.half x = positive T.f x := rfl

lemma off (x : Point k q) (h : x ∉ V) : T.half x = x := by
  simp [half_eq,positive,T.fixed x h]

lemma invariant {U : Set (Point k q)} (hu : V ⊆ U) (x : Point k q) :
    x ∈ U ↔ T.half x ∈ U := by
  by_cases h : x ∈ V
  · refine iff_of_true (hu h) ?_
    rw [half_eq,positive]
    split
    · exact hu (T.maps h)
    exact hu h
  rw [T.off x h]

lemma derivative (x : Point k q) : Function.Injective (fderiv ℝ T.f x) := by
  have h := fderiv_comp x (T.inverse.differentiable (by simp) (T.f x))
    (T.smooth.differentiable (by simp) x)
  rw [show T.f.symm ∘ T.f = id from funext T.f.symm_apply_apply, fderiv_id] at h
  intro a b he
  have hh := congrArg (fderiv ℝ T.f.symm (T.f x)) he
  change (ContinuousLinearMap.comp _ (fderiv ℝ T.f x)) a =
    (ContinuousLinearMap.comp _ (fderiv ℝ T.f x)) b at hh
  rwa [← h] at hh

end Change
/-- Extend the inverse-coordinate germ first. This gives a single inverse on
the whole positive side and prevents distant plots mapping into the seam. -/
theorem realize (ext : Patching.extendFacesType)
    {K U V : Set (Point k q)} {h : Point k q → Point k q}
    (hk : IsCompact K) (hp : K ⊆ {x | x.2.1 = 0})
    (hu : IsOpen U) (hv : IsOpen V) (hkv : K ⊆ V) (hvu : V ⊆ U)
    (hd : ContDiffOn ℝ ∞ h U) (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ h x))
    (hf : ∀ x ∈ U, x.2.1 = 0 → h x = x)
    (hc : ∀ x ∈ U, Patching.sameFaces (normal k q) x (h x))
    (hr : ∀ x ∈ U, x.2.1 = 0 → x ∉ K → h =ᶠ[𝓝 x] id) :
    ∃ T : Change V, (∀ x ∈ K, T.f =ᶠ[𝓝 x] h) ∧
      ∀ x ∈ V, x.2.1 = 0 → x ∉ K → T.f.symm =ᶠ[𝓝 x] id := by
  obtain ⟨F,hF,hI,hs,hsg,hfix,he⟩ := ext (normal k q) hk hv hkv
    (fun _ hx _ => hp hx) hu (hkv.trans hvu) hd hi (fun x hx hz => hf x hx (hz ())) hc
  have off (x) (hx : x ∉ V) : F x = x := by
    by_contra hne
    exact hx (hs (subset_tsupport (fun y => F y - y) (show F x - x ≠ 0 from sub_ne_zero.mpr hne)))
  have plane (x : Point k q) (hx : x.2.1 = 0) : F x = x := by
    by_cases hy : x ∈ V
    · exact hfix x (hf x (hvu hy) hx)
    exact off x hy
  refine ⟨⟨F,hF,hI,hsg,plane,off⟩,he,?_⟩
  intro x hx hz hn
  filter_upwards [hr x (hvu hx) hz hn] with y hy
  exact F.injective ((F.apply_symm_apply y).trans (hfix y hy).symm)


variable [NeZero k] [NeZero q] {d : ℕ} {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition)
  {e : Width} {c : Collared C}
open RimCoordinates.Reduction

lemma extend_at (f : w.main ≃ₜ w.main) (x : w.main) :
    ContinuousAt (extend G f) (G.chart x) := by
  rw [ContinuousAt,← G.chartOpen.map_nhds_eq,tendsto_map'_iff]
  simp only [Function.comp_def,extend_chart]
  exact (G.chartOpen.continuous.comp f.continuous).continuousAt

lemma extend_test {m : ℕ} {s : Set (ModelData.Euclidean m)} {z : s}
    (f : w.main ≃ₜ w.main) (t : s → G.Z) (x : w.main) (hx : t z = G.chart x) :
    ContinuousAt (extend G f ∘ t) z ↔ ContinuousAt t z := by
  constructor
  · intro h
    have h' := (extend_at G f.symm (f x)).comp_of_eq h
      (by rw [Function.comp_apply,hx,extend_chart])
    rwa [← Function.comp_assoc, (extend_left G f).id,Function.id_comp] at h'
  exact fun h => (extend_at G f x).comp_of_eq h hx

lemma extend_region {V : Set (Point k q)} (T : Change V)
    (hv : V ⊆ w.main ∩ {x | 0 < H p.r e x}) :
    MapsTo (extend G (T.half.subtype (T.invariant (hv.trans inter_subset_left))))
      (region G e) (region G e) := by
  intro z hz
  by_cases hm : z ∈ range G.chart
  · obtain ⟨x,rfl⟩ := hm
    rw [extend_chart,region_chart]
    rw [region_chart] at hz
    exact (T.invariant (U := {x | 0 ≤ H p.r e x}) (fun y h => show 0 ≤ H p.r e y from (hv h).2.le) x.val).mp hz
  rwa [outside_chart G _ hm]

variable {G}

/-- Test the inverse coordinates on continuous lifts. The extension is
only used for positive heights. -/
def Reads (R : Relative S p G c e) (h : Point k q → Point k q)
    (x : w.main) : Prop :=
  ∀ {n} (s : Set (ModelData.Euclidean n)) (t : s → region G e) (z : s),
    (t z).val = G.chart x → ContinuousAt (Subtype.val ∘ t) z →
      (Good z (fun y => positive h (modelRead G (t y).val).val) ↔
        charts D.W.smooth s (R.put ∘ Subtype.val ∘ t) z)

lemma corrected_test {V : Set (Point k q)} (T : Change V)
    (hv : V ⊆ w.main ∩ {x | 0 < H p.r e x}) (R : Relative S p G c e)
    (x : w.main) (hx : x.val.2.1 = 0) (hz : G.chart x ∈ region G e)
    {h : Point k q → Point k q} (he : T.f =ᶠ[𝓝 x.val] h) (hr : Reads R h x) :
    matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
      ((region G e).domRestrict (R.put ∘ extend G
        (T.symm.half.subtype (T.symm.invariant (hv.trans inter_subset_left)))))
      ⟨G.chart x,hz⟩ := by
  intro n s t z ht
  let a : w.main ≃ₜ w.main :=
    T.symm.half.subtype (T.symm.invariant (hv.trans inter_subset_left))
  let b := Subtype.val ∘ t
  let u : s → region G e :=
    fun y => ⟨extend G a (b y),extend_region G T.symm hv (t y).property⟩
  have hb : b z = G.chart x := congrArg Subtype.val ht
  have ha : a x = x := by
    apply Subtype.ext
    change positive T.f.symm x.val = x.val
    simp [positive,hx]
  have hu : (u z).val = G.chart x := by
    change extend G a (b z) = _
    rw [hb,extend_chart,ha]
  change plots G s b z ↔ charts D.W.smooth s (R.put ∘ Subtype.val ∘ u) z
  have hc : ContinuousAt (Subtype.val ∘ u) z ↔ ContinuousAt b z := extend_test G a b x hb
  have hm : b z ∈ (modelRead G).source := by rw [model_source,hb]; exact mem_range_self _
  have iff (hc' : ContinuousAt b z) :
      plots G s b z ↔ charts D.W.smooth s (R.put ∘ Subtype.val ∘ u) z := by
    refine Iff.trans ?_ (hr s u z hu (hc.mpr hc'))
    have hm' : (u z).val ∈ (modelRead G).source := by rw [model_source,hu]; exact mem_range_self _
    have hd : ContinuousAt (fun y => (modelRead G (u y).val).val) z :=
      continuous_subtype_val.continuousAt.comp
        (((modelRead G).continuousAt hm').comp_of_eq (hc.mpr hc') rfl)
    have htend : Tendsto (fun y => (modelRead G (u y).val).val) (𝓝 z) (𝓝 x.val) := by
      unfold ContinuousAt at hd
      simpa only [hu,model_chart] using hd
    have heq : (fun y => (modelRead G (b y)).val) =ᶠ[𝓝 z]
        (fun y => positive h (modelRead G (u y).val).val) := by
      filter_upwards [hc'.eventually ((modelRead G).open_source.eventually_mem hm),
        htend.eventually he] with y hy hy'
      change T.f (modelRead G (u y).val).val = h (modelRead G (u y).val).val at hy'
      unfold positive
      rw [← hy']
      change (modelRead G (b y)).val =
        T.half (modelRead G (extend G a (b y))).val
      conv_rhs => rw [← model_inv G hy,extend_chart,model_chart]
      exact (T.half.apply_symm_apply _).symm
    refine Iff.trans ?_ (goodCongr heq)
    exact ⟨fun h => h.2.1 hm,fun h => ⟨hc',fun _ => h,fun ho =>
      (overlap_test G hc' hm ho).mp h⟩⟩
  constructor
  · exact fun h => (iff h.1).mp h
  intro hchart
  have cu : ContinuousAt u z := R.emb.isInducing.continuousAt_iff.mpr hchart.1
  exact (iff (hc.mp (continuous_subtype_val.continuousAt.comp cu))).mpr hchart

/-- Sufficient local coordinate data before inverting or cutting off the germ. -/
theorem wallRepair_of_reads (ext : Patching.extendFacesType) (R : Relative S p G c e)
    (axis : ∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r e x.val = 0 →
      -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
        R.put (G.chart x) = D.outgoing.map y)
    (disk : ∀ b : band p.T p.ρ, p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
      ‖(FramedFilling.flat p.T p.ρ b).2‖ ≤ p.δ.val →
      ∀ x : w.main, x.val = ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2) →
        R.put (G.chart x) = D.outgoing.map (p.N.a b.val))
    {K U : Set (Point k q)} {h : Point k q → Point k q}
    (hk : IsCompact K) (hp : K ⊆ {x | x.2.1 = 0})
    (hu : IsOpen U) (hku : K ⊆ U) (hs : U ⊆ w.main ∩ {x | 0 < H p.r e x})
    (hd : ContDiffOn ℝ ∞ h U) (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ h x))
    (hf : ∀ x ∈ U, x.2.1 = 0 → h x = x)
    (hc : ∀ x ∈ U, Patching.sameFaces (normal k q) x (h x))
    (hr : ∀ x ∈ U, x.2.1 = 0 → x ∉ K → h =ᶠ[𝓝 x] id)
    (good : ∀ z : region G e, z.val ∉ G.chart '' {x : w.main | x.val ∈ K} →
      matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
        ((region G e).domRestrict R.put) z)
    (read : ∀ x : w.main, x.val ∈ K → Reads R h x) : WallRepair R := by
  obtain ⟨L',hl,hkl,hlu⟩ := exists_compact_between hk hu hku
  let V := interior L'
  have hv : V ⊆ U := interior_subset.trans hlu
  have hm := hv.trans hs
  obtain ⟨T,he,ht⟩ := realize ext hk hp hu isOpen_interior hkl hv hd hi hf hc hr
  let a : w.main ≃ₜ w.main :=
    T.symm.half.subtype (T.symm.invariant (hm.trans inter_subset_left))
  refine ⟨axis,disk,K,V,T.f.symm,hk,hp,isOpen_interior,hl.isBounded.subset interior_subset,
    hkl,(closure_minimal interior_subset hl.isClosed).trans (hlu.trans hs),
    T.inverse.contDiffOn,T.symm.maps.mono_right hm,fun x _ => T.symm.derivative x,
    fun x _ => T.symm.plane x,fun x _ => (T.symm.signs x ()).2.mp,
    fun x _ => (T.symm.signs x ()).1.mp,ht,good,R.put ∘ extend G a,?_,?_,?_⟩
  · intro y _ hy hy'
    rw [Function.comp_apply,extend_chart]
    apply congrArg R.put
    apply congrArg G.chart
    apply Subtype.ext
    change positive T.f.symm y.val = T.f.symm y.val
    simp [positive,hy]
  · intro z hn
    rw [Function.comp_apply]
    apply congrArg R.put
    by_cases hz : z ∈ range G.chart
    · obtain ⟨y,rfl⟩ := hz
      rw [extend_chart]
      apply congrArg G.chart
      apply Subtype.ext
      change T.symm.half y.val = y.val
      by_cases hy : y.val ∈ V
      · have hneg : ¬0 < y.val.2.1 := fun hp => hn ⟨y,⟨hy,hp⟩,rfl⟩
        simp [Change.half_eq,positive,hneg]
      exact T.symm.off y.val hy
    exact outside_chart G _ hz
  · intro x hx
    have hmain := (hs (hku hx)).1
    let y : w.main := ⟨x,hmain⟩
    have hz := (region_chart G e y).mpr (hs (hku hx)).2.le
    exact ⟨hmain,hz,corrected_test T hm R y (hp hx) hz (he x hx) (read y hx)⟩


/-- An inverse chart can be tested before or after a smooth coordinate
change with injective differential. No openness of the plot domain is needed. -/
lemma good_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n} {s : Set (ModelData.Euclidean n)} {z : s}
    {f : s → E} (hf : ContinuousAt f z) {a : E → E} {U : Set E} (hu : IsOpen U)
    (hd : ContDiffOn ℝ ∞ a U) (hz : f z ∈ U)
    (hi : Function.Injective (fderiv ℝ a (f z))) :
    Good z (a ∘ f) ↔ Good z f := by
  obtain ⟨j,hj,ha,hs⟩ := Surgery.Radial.smoothInverse hu hd hz hi
  subst a
  constructor
  · intro h
    have h₁ : Good z (j.symm ∘ j ∘ f) :=
      Surgery.Radial.ambient_comp (i := id) (g := j.symm) h j.open_target (j.map_source hj) hs
    refine (goodCongr ?_).mp h₁
    filter_upwards [hf.eventually (j.open_source.eventually_mem hj)] with y hy
    exact j.left_inv hy
  intro h
  exact Surgery.Radial.ambient_comp (i := id) (g := j) h hu hz hd

/-- In a signed chart, continue the inverse coordinates from negative
height. On the positive side they must be evaluated on the positive
coordinate transition. Only agreement of germs on each half is used. -/
lemma reads_of_signed {R : Relative S p G c e} {x : w.main}
    {a h : Point k q → Point k q} {U : Set (Point k q)}
    (r : G.Z → Point k q) (hr : ContinuousAt r (G.chart x))
    (hu : IsOpen U) (hd : ContDiffOn ℝ ∞ a U) (hx : r (G.chart x) ∈ U)
    (hi : Function.Injective (fderiv ℝ a (r (G.chart x))))
    (neg : ∀ᶠ y in 𝓝 x, y.val.2.1 ≤ 0 → a (r (G.chart y)) = y.val)
    (pos : ∀ᶠ y in 𝓝 x, 0 < y.val.2.1 → a (r (G.chart y)) = h y.val)
    (chart : ∀ {n} (s : Set (ModelData.Euclidean n)) (t : s → region G e) (z : s),
      (t z).val = G.chart x → ContinuousAt (Subtype.val ∘ t) z →
      (Good z (r ∘ Subtype.val ∘ t) ↔ charts D.W.smooth s (R.put ∘ Subtype.val ∘ t) z)) :
    Reads R h x := by
  intro n s t z ht hc
  have hc' := hr.comp_of_eq hc ht
  have hx' : (r ∘ Subtype.val ∘ t) z = r (G.chart x) := congrArg r ht
  refine Iff.trans ?_ (chart s t z ht hc)
  refine Iff.trans ?_ (good_inverse hc' hu hd (hx'.symm ▸ hx) (by rw [hx']; exact hi))
  apply goodCongr
  have hm : (t z).val ∈ (modelRead G).source := by rw [model_source,ht]; exact mem_range_self _
  have hm' : Tendsto (modelRead G ∘ Subtype.val ∘ t) (𝓝 z) (𝓝 x) := by
    have h₁ := ((modelRead G).continuousAt hm).comp_of_eq hc rfl
    unfold ContinuousAt at h₁
    simpa only [Function.comp_apply,ht,model_chart] using h₁
  filter_upwards [hc.eventually ((modelRead G).open_source.eventually_mem hm),
    hm'.eventually neg,hm'.eventually pos] with y hy hn hp
  simp only [Function.comp_apply] at hn hp ⊢
  change (t y).val ∈ (modelRead G).source at hy
  rw [model_inv G hy] at hn hp
  unfold positive
  split
  · exact (hp ‹_›).symm
  exact (hn (le_of_not_gt ‹_›)).symm


section Positive
omit [NeZero k] [NeZero q] in
lemma half_unique : UniqueDiffOn ℝ {y : Point k q | 0 ≤ y.2.1} := by
  apply uniqueDiffOn_convex (convex_halfSpace_ge (f := normal k q ()) ⟨map_add _,map_smul _⟩ 0)
  refine ⟨(0,1,0),mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset ((isOpen_lt continuous_const
    (normal k q ()).continuous).mem_nhds (show (0:ℝ) < normal k q () (0,1,0) from zero_lt_one))
    (fun y h => show 0 ≤ normal k q () y from le_of_lt h)

/- A smooth continuation across height zero retains the signs of a local
diffeomorphism if the two maps agree on the closed positive half. -/
omit [NeZero k] [NeZero q] in
lemma signs_of_agreement {x : Point k q} (hx : x.2.1 = 0)
    {f g : Point k q → Point k q} {U : Set (Point k q)}
    (ho : IsOpen U) (hu : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g)
    (hi : Function.Injective (fderiv ℝ f x))
    (hs : ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (f y))
    (he : ∀ᶠ y in 𝓝 x, 0 ≤ y.2.1 → g y = f y) :
    Function.Injective (fderiv ℝ g x) ∧
      ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (g y) := by
  have hz := he.self_of_nhds hx.ge
  have he' : g =ᶠ[𝓝[{y : Point k q | 0 ≤ y.2.1}] x] f :=
    eventually_nhdsWithin_iff.mpr he
  have hd := ((hf.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have eq := (half_unique x hx.ge).eq
    (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (hd.hasFDerivWithinAt.congr_of_eventuallyEq he' hz)
  have hj : Function.Injective (fderiv ℝ g x) := eq.symm ▸ hi
  obtain ⟨j,hxj,hjf,_⟩ := Surgery.Radial.smoothInverse ho hf hu hi
  obtain ⟨b,hxb,hbg,_⟩ := Surgery.Radial.smoothInverse isOpen_univ hg.contDiffOn (mem_univ x) hj
  subst f
  subst g
  have ht : Tendsto (j.symm ∘ b) (𝓝 x) (𝓝 x) := by
    have h := (j.symm.continuousAt (j.map_source hxj)).comp_of_eq (b.continuousAt hxb)
      hz
    simpa only [ContinuousAt,Function.comp_apply,hz,j.left_inv hxj] using h
  refine ⟨hj,?_⟩
  filter_upwards [hs,he,b.open_source.eventually_mem hxb,
    ht.eventually hs,ht.eventually he,ht.eventually (b.open_source.eventually_mem hxb),
    (b.continuousAt hxb).eventually (j.open_target.eventually_mem (hz.symm ▸ j.map_source hxj))]
    with y hy hey hby hys hye hb' hyj
  rcases le_or_gt 0 y.2.1 with h|h
  · rw [hey h]
    exact hy
  have hn : (b y).2.1 < 0 := by
    by_contra! hn
    have ht' : 0 ≤ (j.symm (b y)).2.1 := (hys ()).1.mpr (by
      rw [Function.comp_apply,j.right_inv hyj]; exact hn)
    have e : b (j.symm (b y)) = b y := (hye ht').trans (j.right_inv hyj)
    exact h.not_ge ((b.injOn hb' hby e) ▸ ht')
  exact fun _ => ⟨iff_of_false h.not_ge hn.not_ge,iff_of_true h.le hn.le⟩
end Positive

/- Glue local continuations on a closed set. The unconstrained side
only enters through the freedom to choose different extensions. -/
omit [NeZero k] [NeZero q] in
lemma patch_near {K A : Set (Point k q)} (hk : IsCompact K) (ha : IsClosed A)
    (h : Point k q → Point k q)
    (localData : ∀ x ∈ K, ∃ U : Set (Point k q), IsOpen U ∧ x ∈ U ∧
      ∃ f : Point k q → Point k q, ContDiffOn ℝ ∞ f U ∧ EqOn f h (A ∩ U)) :
    ∃ g : Point k q → Point k q, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ A → g y = h y := by
  let W := {x | ∃ U : Set (Point k q), IsOpen U ∧ x ∈ U ∧
      ∃ f : Point k q → Point k q, ContDiffOn ℝ ∞ f U ∧ EqOn f h (A ∩ U)}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U,ho,hx,f,hf,he⟩
    exact mem_of_superset (ho.mem_nhds hx) fun y hy => ⟨U,ho,hy,f,hf,he⟩
  obtain ⟨L',hl,hkl,hlw⟩ := exists_compact_between hk hw localData
  obtain ⟨g,hg,he⟩ := Surgery.Radial.patch (ha.inter hl.isClosed)
    (h ∘ Subtype.val) (fun x => by
      obtain ⟨U,ho,hx,f,hf,he⟩ := hlw x.property.2
      refine ⟨U,ho,hx,f,hf,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (ho.eventually_mem hx)] with y hy
      exact he ⟨y.property.1,hy⟩)
  refine ⟨g,hg,fun x hx => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hkl hx)] with y hy ha'
  exact he ⟨y,ha',hy⟩

/- Patch the positive coordinate transitions near a compact part of the
wall. The closed set A includes the positive side and a margin around all
plane points outside the chosen compact set. -/
omit [NeZero k] [NeZero q] in
theorem continue_positive {K A U : Set (Point k q)}
    (hk : IsCompact K) (hp : K ⊆ {x | x.2.1 = 0})
    (hu : IsOpen U) (hku : K ⊆ U) (ha : IsClosed A)
    (hpos : {x : Point k q | 0 ≤ x.2.1} ⊆ A)
    (h : Point k q → Point k q)
    (hfix : ∀ x ∈ U, x.2.1 = 0 → h x = x)
    (hoff : ∀ x ∈ U, x.2.1 = 0 → x ∉ K → ∀ᶠ y in 𝓝 x, y ∈ A ∧ h y = y)
    (data : ∀ x ∈ K, ∃ W : Set (Point k q), IsOpen W ∧ x ∈ W ∧
      ∃ f : Point k q → Point k q, ContDiffOn ℝ ∞ f W ∧ EqOn f h (A ∩ W) ∧
        Function.Injective (fderiv ℝ f x) ∧ ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (f y)) :
    ∃ (V : Set (Point k q)) (g : Point k q → Point k q),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ContDiff ℝ ∞ g ∧
      (∀ x ∈ K, Function.Injective (fderiv ℝ g x)) ∧
      (∀ x ∈ V, x.2.1 = 0 → g x = x) ∧
      (∀ x ∈ V, Patching.sameFaces (normal k q) x (g x)) ∧
      (∀ x ∈ V, x.2.1 = 0 → x ∉ K → g =ᶠ[𝓝 x] id) ∧
      ∀ x ∈ V, positive g x = positive h x := by
  obtain ⟨g,hg,he⟩ := patch_near hk ha h fun x hx => by
    obtain ⟨W,ho,hw,f,hf,eq,_⟩ := data x hx
    exact ⟨W,ho,hw,f,hf,eq⟩
  have reg (x) (hx : x ∈ K) : Function.Injective (fderiv ℝ g x) ∧
      ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (g y) := by
    obtain ⟨W,ho,hw,f,hf,eq,hi,hs⟩ := data x hx
    refine signs_of_agreement (hp hx) ho hw hf hg hi hs ?_
    filter_upwards [he x hx,ho.eventually_mem hw] with y hy hyw hnonneg
    exact (hy (hpos hnonneg)).trans (eq ⟨hpos hnonneg,hyw⟩).symm
  let V := interior {y | y ∈ U ∧ (y ∈ A → g y = h y) ∧ Patching.sameFaces (normal k q) y (g y)}
  have mem (x) (hx : x ∈ V) : x ∈ U ∧ (x ∈ A → g x = h x) ∧
      Patching.sameFaces (normal k q) x (g x) := by
    unfold V at hx
    have hm := interior_subset hx
    exact hm
  refine ⟨V,g,isOpen_interior,?_,fun _ hx => (mem _ hx).1,hg,fun x hx => (reg x hx).1,
    ?_,fun _ hx => (mem _ hx).2.2,?_,?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu.eventually_mem (hku hx),he x hx,(reg x hx).2] with y hy hy' hy''
    exact ⟨hy,hy',hy''⟩
  · intro x hx hz
    exact ((mem x hx).2.1 (hpos hz.ge)).trans (hfix x (mem x hx).1 hz)
  · intro x hx hz hn
    filter_upwards [isOpen_interior.eventually_mem hx,hoff x (mem x hx).1 hz hn] with y hy hy'
    exact ((mem y hy).2.1 hy'.1).trans hy'.2
  intro x hx
  by_cases hlt : 0 < x.2.1
  · simp [positive,hlt,(mem x hx).2.1 (hpos hlt.le)]
  simp [positive,hlt]

lemma Reads.congr {R : Relative S p G c e} {x : w.main} {g h : Point k q → Point k q}
    (hr : Reads R h x) (he : positive g =ᶠ[𝓝 x.val] positive h) : Reads R g x := by
  intro n s t z ht hc
  have hm : (t z).val ∈ (modelRead G).source := by rw [model_source,ht]; exact mem_range_self _
  have hm' : Tendsto (fun y => (modelRead G (t y).val).val) (𝓝 z) (𝓝 x.val) := by
    have h₁ := ((modelRead G).continuousAt hm).comp_of_eq hc rfl
    have h₂ := continuous_subtype_val.continuousAt.comp h₁
    unfold ContinuousAt at h₂
    simpa only [Function.comp_def,ht,model_chart] using h₂
  refine Iff.trans ?_ (hr s t z ht hc)
  apply goodCongr
  filter_upwards [hm'.eventually he] with y hy
  exact hy

end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

end

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000


namespace Repair

variable {n r : ℕ} {B : Body.{u} n} {s : Set (ModelData.Euclidean r)} {z : s}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma weightPlot {χ : B.X → ℝ} (h : PartitionData.ScalarSmooth B.smooth.smoothStructure.val χ)
    {t : s → B.X} (ht : charts B.smooth s t z) : Good z (χ ∘ t) := by
  obtain ⟨j,hj,hy⟩ := B.smooth.smoothStructure.property.1.1 (t z)
  obtain ⟨U,ho,hu,C,hc,ec⟩ := (h (t z)).2 j hj hy
  have he := ht.1.tendsto.eventually ec
  have ha := ht.2 j hj hy
  have hG : Good z (fun y => C (j (t y)).val) :=
    Surgery.Radial.ambient_comp ha ho hu hc
  refine (goodCongr ?_).mp (goodMap hG (fun v => v 0) (contDiff_apply ℝ _ 0))
  exact he.mono fun y h => congrFun h 0

lemma goodSum {ι : Type*} (F : Finset ι) (v : ι → s → E) (hv : ∀ i ∈ F, Good z (v i)) :
    Good z (fun y => ∑ i ∈ F, v i y) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
  | @insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact goodMap ((goodPair (fun y => (v i y,∑ j ∈ F, v j y))).mpr ⟨hv i (Finset.mem_insert_self _ _),
      ih fun j hj => hv j (Finset.mem_insert_of_mem hj)⟩)
      (fun z : E × E => z.1 + z.2) (contDiff_fst.add contDiff_snd)

def InPlots (B : Body.{u} n) (h : B.X → E) (x : B.X) : Prop :=
  ∀ {r : ℕ} (s : Set (ModelData.Euclidean r)) (t : s → B.X) (z : s), t z = x →
    charts B.smooth s t z → Good z (h ∘ t)

lemma mulPlot {χ : B.X → ℝ} (h : PartitionData.ScalarSmooth B.smooth.smoothStructure.val χ)
    {t : s → B.X} (ht : charts B.smooth s t z)
    (g : B.X → E) (hg : t z ∈ tsupport χ → InPlots B g (t z)) :
    Good z (fun y => χ (t y) • g (t y)) := by
  by_cases hχ : t z ∈ tsupport χ
  · exact goodMap ((goodPair (fun y => (χ (t y), g (t y)))).mpr ⟨weightPlot (B:=B) h ht,hg hχ s t z rfl ht⟩)
      (fun v : ℝ × E => v.1 • v.2) (contDiff_fst.smul contDiff_snd)
  have he := ht.1.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hχ)
  refine ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,?_⟩
  exact he.mono fun y h => by change (0 : E) = χ (t y) • g (t y);rw [h,Pi.zero_apply,zero_smul]


theorem patchOnBody (B : Body.{u} n) [CompactSpace B.X] (A : Set B.X)
    (f : B.X → E) (h : ∀ x : B.X, ∃ U : Set B.X, IsOpen U ∧ x ∈ U ∧
      ∃ g : B.X → E, EqOn g f (U ∩ A) ∧ ∀ y ∈ U, InPlots B g y) :
    ∃ g : B.X → E, EqOn g f A ∧ ∀ y, InPlots B g y := by
  classical
  choose U ho hm v hv hp using h
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  obtain ⟨ρ,hρ,_,_,h1,hs⟩ := Partition.smoothPartition B.smooth
    (fun i : t => U i.val) (fun i => ho i.val) (by
      intro x
      obtain ⟨i,hx⟩ := mem_iUnion.mp (ht (mem_univ x))
      obtain ⟨hi,hm⟩ := mem_iUnion.mp hx
      exact ⟨⟨i,hi⟩,hm⟩)
  refine ⟨fun x => ∑ i : t, ρ i x • v i.val x,?_,?_⟩
  · intro x hx
    change ∑ i : t, ρ i x • v i.val x = f x
    have h1' : ∑ i : t, ρ i x = 1 := by rw [←finsum_eq_sum_of_fintype];exact h1 x
    refine Eq.trans ?_ (show (∑ i : t, ρ i x) • f x = f x by rw [h1',one_smul])
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h0 : ρ i x = 0
    · rw [h0,zero_smul,zero_smul]
    rw [hv i.val (show x ∈ U i.val ∩ A from ⟨hs i (subset_tsupport _ h0),hx⟩)]
  · intro y d s t' z _ hchart
    exact goodSum Finset.univ (fun i : t => fun w => ρ i (t' w) • v i.val (t' w))
      (fun i _ => mulPlot (B:=B) (hρ i) hchart _ (fun hi => hp i.val _ (hs i hi)))
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

end

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair
variable {k q : ℕ}


open StepCompare.WallChange (readGood)
open Surgery.TraceCharts.Prepared (germContinuous)
variable {n : ℕ} {B : Body.{u} n}

structure LocalAt (B : Body.{u} n) (J : OpenPartialHomeomorph (Point k q) B.X)
    (x : Point k q) where
  c : OpenPartialHomeomorph B.X (Point k q)
  mem : J x ∈ c.source
  test : ∀ {r} (s : Set (ModelData.Euclidean r)) (p : s → B.X) (z : s),
    p z ∈ c.source → ContinuousAt p z → (charts B.smooth s p z ↔ Good z (c ∘ p))
  lift : Point k q → Point k q
  smooth : ContDiff ℝ ∞ lift
  regular : Function.Injective (fderiv ℝ lift x)
  faces : ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (lift y)
  fix : ∀ᶠ y in 𝓝 x, y.2.1 = 0 → lift y = y
  eq : ∀ᶠ y in 𝓝 x, c (J y) = positive lift y

lemma positive_local {f : Point k q → Point k q} {y : Point k q}
    (hf : ∀ᶠ z in 𝓝 y, z.2.1 = 0 → f z = z) :
    ∀ᶠ z in 𝓝 y, 0 ≤ z.2.1 → positive f z = f z := by
  filter_upwards [hf] with z hz he
  rcases he.eq_or_lt with h|h
  · simp only [positive,ite_eq_right h.symm.le.not_gt,hz h.symm]
  · exact ite_eq_left h

lemma positive_normal {f : Point k q → Point k q} {y : Point k q}
    (hy : y.2.1 ≤ 0) : positive f y = y := ite_eq_right hy.not_gt

lemma neg_id {x : Point k q} (hx : x.2.1 = 0) {f : Point k q → Point k q}
    (hf : ContDiff ℝ ∞ f) (he : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → f y = y) :
    Function.Injective (fderiv ℝ f x) ∧
      ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (f y) := by
  have uniq : UniqueDiffOn ℝ {y : Point k q | y.2.1 ≤ 0} := by
    apply uniqueDiffOn_convex (convex_halfSpace_le (f := normal k q ()) ⟨map_add _,map_smul _⟩ 0)
    refine ⟨(0,-1,0),mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_lt (normal k q ()).continuous
      continuous_const).mem_nhds (show normal k q () (0,-1,0) < (0:ℝ) from neg_one_lt_zero))
      (fun y h => show _ ≤ (0:ℝ) from le_of_lt h)
  have hz := he.self_of_nhds hx.le
  have he' : f =ᶠ[𝓝[{y : Point k q | y.2.1 ≤ 0}] x] id :=
    eventually_nhdsWithin_iff.mpr he
  have eq := (uniq x hx.le).eq
    (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜:=ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq he' hz)
  have hi : Function.Injective (fderiv ℝ f x) := by rw [eq]; exact Function.injective_id
  obtain ⟨c,hc,hcf,_⟩ := Surgery.Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) hi
  refine ⟨hi,?_⟩
  have ht : Tendsto f (𝓝 x) (𝓝 x) := by
    have h := hf.continuous.tendsto x
    rwa [hz] at h
  filter_upwards [he,c.open_source.eventually_mem hc,
    ht.eventually he,ht.eventually (c.open_source.eventually_mem hc)] with y hy hc' hem hcm
  by_cases h : y.2.1 ≤ 0
  · rw [hy h]; exact fun _ => ⟨Iff.rfl,Iff.rfl⟩
  have h' : ¬(f y).2.1 ≤ 0 := by
    intro he
    have h_eq : c (f y) = c y := by rw [hcf]; exact hem he
    exact h ((c.injOn hcm hc' h_eq) ▸ he)
  exact fun _ => ⟨iff_of_true (lt_of_not_ge h).le (lt_of_not_ge h').le,iff_of_false h h'⟩

variable {J : OpenPartialHomeomorph (Point k q) B.X} {x : Point k q}

lemma negative_match (P : LocalAt B J x) (hx : x.2.1 = 0) : P.c (J x) = x :=
  (P.eq.self_of_nhds).trans (positive_normal hx.le)

lemma read_extension (P : LocalAt B J x) (hx : x.2.1 = 0)
    (g : B.X → Point k q) (hg : InPlots B g (J x)) :
    ∃ f : Point k q → Point k q, ContDiff ℝ ∞ f ∧ ∀ᶠ y in 𝓝 x, f y = g (P.c.symm y) := by
  have h := negative_match P hx
  have hx' : x ∈ P.c.target := (congrArg (fun u => u ∈ P.c.target) h).mp (P.c.map_source P.mem)
  obtain ⟨f,hf,he⟩ := readGood (mem_univ x) (g ∘ P.c.symm) (by
    intro m s t z hz ht _
    have hc : ContinuousAt t z := germContinuous ht
    have ht' : t z ∈ P.c.target := hz ▸ hx'
    have hct := (P.c.continuousAt_symm ht').comp hc
    have eq : (P.c.symm ∘ t) z = J x := by
      exact (congrArg P.c.symm (hz.trans h.symm)).trans (P.c.left_inv P.mem)
    apply hg s (P.c.symm ∘ t) z eq
    apply (P.test _ _ _ (eq.symm ▸ P.mem) hct).mpr
    apply (goodCongr _).mpr ht
    filter_upwards [hc.preimage_mem_nhds (P.c.open_target.mem_nhds ht')] with y hy using P.c.right_inv hy)
  exact ⟨f,hf,he.mono fun y h => h (mem_univ y)⟩

lemma smooth_read (P : LocalAt B J x) (hx : x.2.1 = 0) (hx' : x ∈ J.source)
    (g : B.X → Point k q) (hg : InPlots B g (J x))
    (hn : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → g (J y) = y) :
    (∀ {r} (s : Set (ModelData.Euclidean r)) (t : s → B.X) (z : s),
      t z = J x → ContinuousAt t z → (Good z (g ∘ t) ↔ charts B.smooth s t z)) ∧
    ∃ f : Point k q → Point k q, ContDiff ℝ ∞ f ∧ Function.Injective (fderiv ℝ f x) ∧
      (∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (f y)) ∧
      ∀ᶠ y in 𝓝 x, 0 ≤ y.2.1 → f y = g (J y) := by
  obtain ⟨f,hf,he⟩ := read_extension P hx g hg
  have hv := negative_match P hx
  have ht : Tendsto (P.c ∘ J) (𝓝 x) (𝓝 x) :=
    by
      have h := (P.c.continuousAt P.mem).tendsto.comp (J.continuousAt hx').tendsto
      rw [hv] at h
      exact h
  have hJ := (J.continuousAt hx').eventually (P.c.open_source.eventually_mem P.mem)
  have hfg : ∀ᶠ y in 𝓝 x, f (positive P.lift y) = g (J y) := by
    filter_upwards [P.eq,hJ,ht.eventually he] with y hy hj hy'
    rw [←hy]
    exact hy'.trans (congrArg g (P.c.left_inv hj))
  have he0 : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → f y = y := by
    filter_upwards [hn,hfg] with y hy h le
    rw [positive_normal le] at h
    exact h.trans (hy le)
  obtain ⟨hfi,hfaces⟩ := neg_id hx hf he0
  refine ⟨?_,f ∘ P.lift,hf.comp P.smooth,?_,?_,?_⟩
  · intro r s t z heq hc
    have hm : t z ∈ P.c.source := heq.symm ▸ P.mem
    have hc' := (P.c.continuousAt hm).comp hc
    have htz : (P.c ∘ t) z = x := (congrArg P.c heq).trans hv
    refine Iff.trans (goodCongr (g:=f ∘ P.c ∘ t) ?_) ?_
    · have ht' := hc'.tendsto
      rw [htz] at ht'
      filter_upwards [ht'.eventually he,hc.eventually (P.c.open_source.eventually_mem hm)]
        with y hy hy'
      exact ((congrArg g (P.c.left_inv hy')).symm.trans hy.symm)
    · exact (good_inverse hc' isOpen_univ hf.contDiffOn (mem_univ _) (by rw [htz];exact hfi)).trans
        (P.test s t z hm hc).symm
  · rw [fderiv_comp x (hf.differentiable (by simp) _) (P.smooth.differentiable (by simp) x),
      P.fix.self_of_nhds hx]
    exact hfi.comp P.regular
  · have ht' := P.smooth.continuous.tendsto x
    rw [P.fix.self_of_nhds hx] at ht'
    filter_upwards [P.faces,ht'.eventually hfaces] with y a b i
    exact ⟨(a i).1.trans (b i).1,(a i).2.trans (b i).2⟩
  filter_upwards [hfg,positive_local P.fix] with y hy hey h
  rw [hey h] at hy
  exact hy

lemma through_negative (P : LocalAt B J x)
    (y : B.X) (hy : y ∈ P.c.source) : InPlots B P.c y := by
  intro r s t z eq h
  exact (P.test s t z (eq.symm ▸ hy) h.1).mp h

lemma zeroPlot (x : B.X) : InPlots B (fun _ => (0 : Point k q)) x :=
  fun _ _ _ _ _ => ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩

theorem extend_negative [CompactSpace B.X] [T2Space B.X]
    {K U L : Set (Point k q)}
    (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U)
    (hkl : K ⊆ L) (hl : IsCompact L) (hlj : L ⊆ J.source)
    (chart : ∀ x ∈ K, Nonempty (LocalAt B J x))
    (off : ∀ x ∈ J.source, x ∉ K → InPlots B J.symm (J x)) :
    ∃ g : B.X → Point k q, (∀ x, InPlots B g x) ∧
      ∀ x ∈ L, x.2.1 ≤ 0 ∨ x ∉ U → g (J x) = x := by
  let A := {x : Point k q | x.2.1 ≤ 0} ∪ Uᶜ
  have ha : IsClosed A := (isClosed_le continuous_snd.fst continuous_const).union hu.isClosed_compl
  have hc : IsCompact (J '' (L ∩ A)) :=
    (hl.inter_right ha).image_of_continuousOn (J.continuousOn.mono (inter_subset_left.trans hlj))
  have hf : IsCompact (J '' (L ∩ K)) :=
    (hl.inter_right hk.isClosed).image_of_continuousOn (J.continuousOn.mono (inter_subset_left.trans hlj))
  obtain ⟨g,hg,hp'⟩ := patchOnBody B (J '' (L ∩ A)) J.symm (by
    intro z
    by_cases h : z ∈ J '' (L ∩ A)
    · obtain ⟨x,⟨hx,hA⟩,rfl⟩ := h
      have hs := hlj hx
      by_cases h₀ : x ∈ K
      · obtain ⟨P⟩ := chart x h₀
        obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (P.eq.and (hu.eventually_mem (hku h₀)))
        refine ⟨P.c.source ∩ (J.target ∩ J.symm ⁻¹' V),P.c.open_source.inter
          (J.symm.isOpen_inter_preimage ho),⟨P.mem,J.map_source hs,?_⟩,P.c,?_,?_⟩
        · exact show J.symm (J x) ∈ V by rwa [J.left_inv hs]
        · rintro _ ⟨⟨_,_,hy⟩,y,⟨hyl,hya⟩,rfl⟩
          change J.symm (J y) ∈ V at hy
          rw [J.left_inv (hlj hyl)] at hy
          obtain ⟨hy',hyu⟩ := hV hy
          have h0 : y.2.1 ≤ 0 := hya.resolve_right (notMem_compl_iff.mpr hyu)
          exact hy'.trans ((positive_normal h0).trans (J.left_inv (hlj hyl)).symm)
        · exact fun y hy => through_negative P y hy.1
      refine ⟨J.target ∩ (J '' (L ∩ K))ᶜ,J.open_target.inter hf.isClosed.isOpen_compl,
        ⟨J.map_source hs,?_⟩,J.symm,fun _ _ => rfl,?_⟩
      · rintro ⟨y,⟨hy,hk'⟩,e⟩
        exact h₀ ((J.injOn (hlj hy) hs e) ▸ hk')
      · intro y hy
        have ht := J.map_target hy.1
        have e := J.right_inv hy.1
        have hh : J.symm y ∉ K := fun hh => hy.2 ⟨_,⟨hkl hh,hh⟩,e⟩
        have ho : InPlots B J.symm (J (J.symm y)) := off _ ht hh
        rwa [e] at ho
    exact ⟨_,hc.isClosed.isOpen_compl,h,fun _ => 0,fun _ h => False.elim (h.1 h.2),fun y _ => zeroPlot y⟩)
  exact ⟨g,hp',fun x hx ha => (hg ⟨x,⟨hx,ha⟩,rfl⟩).trans (J.left_inv (hlj hx))⟩

def RegularAt (J : OpenPartialHomeomorph (Point k q) B.X) (x : Point k q) : Prop :=
  ∀ {r} (s : Set (ModelData.Euclidean r)) (t : s → B.X) (z : s), t z = J x →
    ContinuousAt t z → (Good z (J.symm ∘ t) ↔ charts B.smooth s t z)

lemma regularLocal {K : Set (Point k q)} (hk : IsClosed K)
    (ho : ∀ y ∈ J.source, y ∉ K → RegularAt (B:=B) J y) (hx : x ∈ J.source) (h : x ∉ K) :
    Nonempty (LocalAt B J x) := by
  let U := J.target ∩ J.symm ⁻¹' Kᶜ
  have hu : IsOpen U := J.symm.isOpen_inter_preimage hk.isOpen_compl
  let c := J.symm.restr U
  have mem : J x ∈ c.source := by
    rw [show c.source = J.target ∩ interior U from rfl,hu.interior_eq]
    exact ⟨J.map_source hx,J.map_source hx,show J.symm (J x) ∉ K by rwa [J.left_inv hx]⟩
  refine ⟨⟨c,mem,?_,id,contDiff_id,?_,?_,?_,?_⟩⟩
  · intro r s p z hp hc
    have hz : p z ∈ J.target := hp.1
    have hK : J.symm (p z) ∉ K := (show p z ∈ U from interior_subset hp.2).2
    exact (ho _ (J.map_target hz) hK s p z (J.right_inv hz).symm hc).symm
  · rw [fderiv_id];exact Function.injective_id
  · exact Eventually.of_forall fun _ _ => ⟨Iff.rfl,Iff.rfl⟩
  · exact Eventually.of_forall fun _ _ => rfl
  filter_upwards [J.open_source.eventually_mem hx] with y hy
  exact (J.left_inv hy).trans (by simp [positive])

lemma localEverywhere {K : Set (Point k q)} (hk : IsClosed K)
    (chart : ∀ x ∈ K, Nonempty (LocalAt B J x))
    (off : ∀ x ∈ J.source, x ∉ K → RegularAt (B:=B) J x)
    (x : Point k q) (hx : x ∈ J.source) : Nonempty (LocalAt B J x) := by
  by_cases h : x ∈ K
  · exact chart x h
  exact regularLocal hk off hx h

def ReadAt (J : OpenPartialHomeomorph (Point k q) B.X) (h : Point k q → Point k q)
    (x : Point k q) : Prop :=
  ∀ {r} (s : Set (ModelData.Euclidean r)) (t : s → B.X) (z : s), t z = J x →
    ContinuousAt t z → (Good z (positive h ∘ J.symm ∘ t) ↔ charts B.smooth s t z)

lemma readAtOfTest (g : B.X → Point k q) (hx : x ∈ J.source)
    (hn : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → g (J y) = y)
    (htest : ∀ {r} (s : Set (ModelData.Euclidean r)) (t : s → B.X) (z : s),
      t z = J x → ContinuousAt t z → (Good z (g ∘ t) ↔ charts B.smooth s t z)) :
    ReadAt (B:=B) J (g ∘ J) x := by
  intro r s t z eq hc
  refine (goodCongr ?_).trans (htest s t z eq hc)
  have hz : t z ∈ J.target := eq.symm ▸ J.map_source hx
  have htc := ((J.continuousAt_symm hz).comp hc).tendsto
  rw [Function.comp_apply,eq,J.left_inv hx] at htc
  filter_upwards [hc.eventually (J.open_target.eventually_mem hz),htc.eventually hn] with y hy he
  change positive (g ∘ J) (J.symm (t y)) = g (t y)
  by_cases hp : 0 < (J.symm (t y)).2.1
  · simp only [positive,ite_eq_left hp,Function.comp_apply,J.right_inv hy]
  · rw [positive_normal (le_of_not_gt hp)]
    exact (he (le_of_not_gt hp)).symm.trans (congrArg g (J.right_inv hy))

theorem repair_compact [CompactSpace B.X] [T2Space B.X]
    {K₀ : Set (Point k q)} (h₀ : IsCompact K₀)
    (hp₀ : K₀ ⊆ {x | x.2.1 = 0}) (hj : K₀ ⊆ J.source)
    (chart : ∀ x ∈ K₀, Nonempty (LocalAt B J x))
    (off : ∀ x ∈ J.source, x ∉ K₀ → RegularAt (B:=B) J x) :
    ∃ (K V : Set (Point k q)) (f : Point k q → Point k q), K₀ ⊆ K ∧
      IsCompact K ∧ K ⊆ {x | x.2.1 = 0} ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ J.source ∧
      ContDiff ℝ ∞ f ∧ (∀ x ∈ K, Function.Injective (fderiv ℝ f x)) ∧
      (∀ x ∈ V, x.2.1 = 0 → f x = x) ∧
      (∀ x ∈ V, Patching.sameFaces (normal k q) x (f x)) ∧
      (∀ x ∈ V, x.2.1 = 0 → x ∉ K → f =ᶠ[𝓝 x] id) ∧
      ∀ x ∈ K, ReadAt (B:=B) J f x := by
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between h₀ J.open_source hj
  obtain ⟨D,hD,h₃,h₄⟩ := exists_compact_between h₀ isOpen_interior h₁
  obtain ⟨W,hW,h₅,h₆⟩ := exists_compact_between h₀ isOpen_interior h₃
  obtain ⟨g,hg,he⟩ := extend_negative (B:=B) (J:=J)
    h₀ isOpen_interior h₅ (h₁.trans interior_subset) hL h₂ chart (by
      intro x hx hn r s t z eq ht
      exact (off _ hx hn s t z eq ht.1).mpr ht)
  let K := D ∩ {x : Point k q | x.2.1 = 0}
  let A := {x : Point k q | 0 ≤ x.2.1} ∪ (interior D)ᶜ
  have hk : IsCompact K := hD.inter_right (isClosed_eq continuous_snd.fst continuous_const)
  have hk' : K ⊆ interior L := inter_subset_left.trans h₄
  have ha : IsClosed A := (isClosed_le continuous_const continuous_snd.fst).union
    isOpen_interior.isClosed_compl
  have hl : interior L ⊆ J.source := interior_subset.trans h₂
  have hn (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → g (J y) = y := by
    filter_upwards [isOpen_interior.eventually_mem (hk' hx)] with y h hy
    exact he y (interior_subset h) (.inl hy)
  have hh (x) (hx : x ∈ K) := smooth_read
    (localEverywhere h₀.isClosed chart off x (hl (hk' hx))).some hx.2 (hl (hk' hx)) g (hg _) (hn _ hx)
  have hi (x) (hx : x ∈ interior L) (hd : x ∉ interior D) :
      ∀ᶠ y in 𝓝 x, g (J y) = y := by
    have hw : x ∈ Wᶜ := fun h => hd (h₆ h)
    filter_upwards [isOpen_interior.eventually_mem hx,hW.isClosed.isOpen_compl.eventually_mem hw]
      with y h hy
    exact he y (interior_subset h) (.inr (fun h => hy (interior_subset h)))
  obtain ⟨V,f,hv,hkv,hvl,hd,hfi,hfix,hfc,hfr,hfe⟩ :=
    continue_positive hk inter_subset_right isOpen_interior hk' ha subset_union_left (g ∘ J)
      (fun x hx h => he x (interior_subset hx) (.inl h.le)) (by
        intro x hx hp hnk
        have h : x ∈ Dᶜ := fun hx => hnk ⟨hx,hp⟩
        filter_upwards [hi x hx (fun h' => h (interior_subset h')),hD.isClosed.isOpen_compl.eventually_mem h]
          with y hy h'
        exact ⟨.inr (fun v => h' (interior_subset v)),hy⟩) (by
        intro x hx
        by_cases h : x ∈ interior D
        · obtain ⟨f,hf,hreg,hface,heq⟩ := (hh x hx).2
          obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp (heq.and (isOpen_interior.eventually_mem h))
          exact ⟨U,ho,hx',f,hf.contDiffOn,fun y hy =>
            (hu hy.2).1 (hy.1.resolve_right (not_not.mpr (hu hy.2).2)),hreg,hface⟩
        obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp (hi x (hk' hx) h)
        refine ⟨U,ho,hx',id,contDiff_id.contDiffOn,fun _ hy => (hu hy.2).symm,?_,?_⟩
        · rw [fderiv_id]; exact Function.injective_id
        exact Eventually.of_forall fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  refine ⟨K,V,f,fun _ h => ⟨interior_subset (h₃ h),hp₀ h⟩,hk,inter_subset_right,hv,hkv,
    hvl.trans hl,hd,hfi,hfix,hfc,hfr,?_⟩
  intro x hx r s t z eq hc
  have hs := hl (hk' hx)
  refine (goodCongr ?_).trans (readAtOfTest g hs (hn x hx) (hh x hx).1 s t z eq hc)
  have hz : t z ∈ J.target := eq.symm ▸ J.map_source hs
  have htc := ((J.continuousAt_symm hz).comp hc).tendsto
  rw [Function.comp_apply,eq,J.left_inv hs] at htc
  exact (htc.eventually (hv.eventually_mem (hkv hx))).mono fun y hy => hfe _ hy

section RelativeRegion
variable [NeZero k] [NeZero q] {d : ℕ} {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C}
open RimCoordinates.Reduction

def core (w : B.WidthChoice) (e : Width) := w.main ∩ {x | 0 < H p.r e x}

lemma core_open : IsOpen (core w e) := by
  have hc : Continuous (@H k q _ _ p.r e) :=
    (p.r e.val e.property).choose_spec.2.2.2.1.continuous.comp
      (show Continuous (fun x : Point k q => (-x.2.1,P x)) by unfold P Y; fun_prop)
  exact w.mainOpen.inter (isOpen_lt continuous_const hc)

def includeCore (G : UnionSpace w.transition) (e : Width) (x : core w e) : region G e :=
  ⟨G.chart ⟨x.val,x.property.1⟩,(region_chart G e _).mpr (le_of_lt x.property.2)⟩

lemma includeCore_open : IsOpenEmbedding (includeCore G e) := by
  let i := fun x : core w e => (⟨x.val,x.property.1⟩ : w.main)
  have he : IsOpenEmbedding i := IsOpenEmbedding.of_comp i w.mainOpen.isOpenEmbedding_subtypeVal
    core_open.isOpenEmbedding_subtypeVal
  have hj := G.chartOpen.comp he
  have ho : IsEmbedding (includeCore G e) :=
    .of_comp (hj.continuous.subtype_mk _) continuous_subtype_val hj.isEmbedding
  refine ⟨ho,?_⟩
  have eq : range (includeCore G e) = Subtype.val ⁻¹' range (G.chart ∘ i) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x,rfl⟩
    rintro ⟨x,hx⟩; exact ⟨x,Subtype.ext hx⟩
  rw [eq]
  exact hj.isOpen_range.preimage continuous_subtype_val

variable (R : Relative S p G c e)
def intoTarget := ((region G e).domRestrict R.put) ∘ includeCore G e
lemma intoTarget_open : IsOpenEmbedding (intoTarget R) := R.emb.comp includeCore_open
variable [Nonempty (core w e)]
def faceCoord : OpenPartialHomeomorph (Point k q) D.W.X :=
  (core_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
    ((intoTarget_open R).toOpenPartialHomeomorph (intoTarget R))

lemma face_source : (faceCoord R).source = core w e := by
  simp [faceCoord]

lemma face_value (x : w.main) (hx : x.val ∈ core w e) :
    faceCoord R x.val = R.put (G.chart x) := by
  let v : core w e := ⟨x.val,hx⟩
  let f := core_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : core w e → Point k q)
  change intoTarget R (f.symm (f v)) = _
  rw [f.left_inv (show v ∈ (univ : Set (core w e)) from mem_univ v)]
  rfl

lemma face_read {r} (s : Set (ModelData.Euclidean r)) (t : s → region G e) (z : s)
    (x : w.main) (hx : x.val ∈ core w e) (eq : (t z).val = G.chart x)
    (hc : ContinuousAt (Subtype.val ∘ t) z) :
    (faceCoord R).symm ∘ R.put ∘ Subtype.val ∘ t =ᶠ[𝓝 z]
      fun y => (modelRead G (t y).val).val := by
  have hm : (t z).val ∈ (modelRead G).source := by rw [model_source,eq]; exact mem_range_self _
  have hd : ContinuousAt (fun y => (modelRead G (t y).val).val) z :=
    continuous_subtype_val.continuousAt.comp (((modelRead G).continuousAt hm).comp_of_eq hc rfl)
  have ht : Tendsto (fun y => (modelRead G (t y).val).val) (𝓝 z) (𝓝 x.val) := by
    unfold ContinuousAt at hd
    simpa only [eq,model_chart] using hd
  filter_upwards [hc.eventually ((modelRead G).open_source.eventually_mem hm),
    ht.eventually (core_open.eventually_mem hx)] with y hy hy'
  have h := face_value R _ hy'
  change (t y).val ∈ (modelRead G).source at hy
  rw [model_inv G hy] at h
  exact (congrArg (faceCoord R).symm h.symm).trans ((faceCoord R).left_inv
    (by rw [face_source]; exact hy'))

lemma face_reads (x : w.main) (hx : x.val ∈ core w e) (f : Point k q → Point k q)
    (h : ReadAt (B:=D.W) (faceCoord R) f x.val) : Reads R f x := by
  intro r s t z eq hc
  have hc' : ContinuousAt t z := IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hc
  refine (goodCongr ?_).trans (h s (R.put ∘ Subtype.val ∘ t) z
    (by simp only [Function.comp_apply,eq,face_value R x hx])
    (R.emb.continuous.continuousAt.comp hc'))
  exact (face_read R s t z x hx eq hc).symm.fun_comp (positive f)


lemma regular_of_match (x : w.main) (hx : x.val ∈ core w e)
    (hz : G.chart x ∈ region G e)
    (h : matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
      ((region G e).domRestrict R.put) ⟨G.chart x,hz⟩) :
    RegularAt (B:=D.W) (faceCoord R) x.val := by
  intro r s t z eq hc
  let : Nonempty (region G e) := ⟨⟨G.chart x,hz⟩⟩
  let E := R.emb.toOpenPartialHomeomorph ((region G e).domRestrict R.put)
  let v : region G e := ⟨G.chart x,hz⟩
  have ev : t z = E v := eq.trans (face_value R x hx)
  have hv : v ∈ E.source := mem_univ v
  have ht : t z ∈ E.target := ev.symm ▸ E.map_source hv
  let b := E.symm ∘ t
  have hb : b z = v := (congrArg E.symm ev).trans (E.left_inv hv)
  have hb' : (b z).val = G.chart x := congrArg Subtype.val hb
  have cb : ContinuousAt b z := (E.continuousAt_symm ht).comp hc
  have cu := continuous_subtype_val.continuousAt.comp cb
  have he : R.put ∘ Subtype.val ∘ b =ᶠ[𝓝 z] t :=
    (hc.eventually (E.open_target.eventually_mem ht)).mono fun y hy => E.right_inv hy
  have hm : (b z).val ∈ (modelRead G).source := by rw [model_source,hb']; exact mem_range_self _
  have hp : Good z (fun y => (modelRead G (b y).val).val) ↔ plots G s (Subtype.val ∘ b) z :=
    ⟨fun u => ⟨cu,fun _ => u,fun ho => (overlap_test G cu hm ho).mp u⟩,fun u => u.2.1 hm⟩
  refine (goodCongr ((he.symm.fun_comp (faceCoord R).symm).trans
    (face_read R s b z x hx hb' cu))).trans (hp.trans ((h r s b z hb).trans ?_))
  exact ⟨fun l => CollarComparison.charts_congr l he,fun l => CollarComparison.charts_congr l he.symm⟩


theorem repair_from_charts
    (axis : ∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r e x.val = 0 →
      -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
        R.put (G.chart x) = D.outgoing.map y)
    (disk : ∀ b : band p.T p.ρ, p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
      ‖(FramedFilling.flat p.T p.ρ b).2‖ ≤ p.δ.val →
      ∀ x : w.main, x.val = ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2) →
        R.put (G.chart x) = D.outgoing.map (p.N.a b.val))
    {K₀ : Set (Point k q)}
    (hk : IsCompact K₀) (hp : K₀ ⊆ {x | x.2.1 = 0}) (hj : K₀ ⊆ core w e)
    (chart : ∀ x ∈ K₀, Nonempty (LocalAt D.W (faceCoord R) x))
    (off : ∀ z : region G e, z.val ∉ G.chart '' {x : w.main | x.val ∈ K₀} →
      matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
        ((region G e).domRestrict R.put) z) : WallRepair R := by
  have := D.compact
  have := D.W.smooth.topologicalManifold.hausdorff
  have hs := face_source R
  obtain ⟨K,V,f,hsub,hk',hp',hv,hkv,hvs,hd,hi,hf,hc,hr,ht⟩ :=
    repair_compact (B:=D.W) (J:=faceCoord R) hk hp (hs.symm ▸ hj) chart (by
      intro x hx hn
      rw [hs] at hx
      let v : w.main := ⟨x,hx.1⟩
      have h : G.chart v ∈ region G e := (region_chart G e v).mpr (le_of_lt hx.2)
      intro r
      refine regular_of_match R v hx h (off _ ?_) (r:=r)
      rintro ⟨u,hu,hu'⟩
      exact hn (show v.val ∈ K₀ by rwa [← G.chartOpen.injective hu'])
    )
  rw [hs] at hvs
  have ext : Patching.extendFacesType := by
    intro E a' b' c' K U ι l
    exact @Patching.extend_faces E a' b' c' K U ι l
  refine wallRepair_of_reads ext R axis disk hk' hp' hv hkv hvs hd.contDiffOn hi hf hc hr ?_ ?_
  · intro z hz
    exact off _ fun ⟨x,hx,hx'⟩ => hz ⟨x,hsub hx,hx'⟩
  exact fun x hx => face_reads R x (hvs (hkv hx)) f (ht _ hx)

theorem repair_from_marked (he : e.val ≤ p.w.val)
    (marked : ∀ (x : w.main) (y : Marking.markedSet p e), x.val = y.val →
      R.put (G.chart x) = D.outgoing.map (Marking.boundaryMap he y))
    {K₀ : Set (Point k q)}
    (hk : IsCompact K₀) (hp : K₀ ⊆ {x | x.2.1 = 0}) (hj : K₀ ⊆ core w e)
    (chart : ∀ x ∈ K₀, Nonempty (LocalAt D.W (faceCoord R) x))
    (off : ∀ z : region G e, z.val ∉ G.chart '' {x : w.main | x.val ∈ K₀} →
      matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
        ((region G e).domRestrict R.put) z) : WallRepair R := by
  obtain ⟨axis,disk⟩ := Marking.extension_markings he G R.put marked
  exact repair_from_charts R axis (fun b _ => disk b) hk hp hj chart off
end RelativeRegion
end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

end

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair
variable {k q : ℕ}


open StepCompare.WallChange (readGood)
open Surgery.TraceCharts.Prepared (germContinuous)
variable {n : ℕ} {B : Body.{u} n}

variable {J : OpenPartialHomeomorph (Point k q) B.X} {x : Point k q}

def HalfSmooth (J : OpenPartialHomeomorph (Point k q) B.X) (x : Point k q)
    (A : Set (Point k q)) : Prop :=
  ∀ {r} (s : Set (ModelData.Euclidean r)) (t : s → Point k q) (z : s), t z = x →
    ContinuousAt t z → (∀ᶠ y in 𝓝 z, t y ∈ A) →
    (Good z t ↔ charts B.smooth s (J ∘ t) z)

structure Adapter (B : Body.{u} n)
    (J : OpenPartialHomeomorph (Point k q) B.X) (x : Point k q) where
  c : OpenPartialHomeomorph B.X (Point k q)
  mem : J x ∈ c.source
  test : ∀ {r} (s : Set (ModelData.Euclidean r)) (p : s → B.X) (z : s),
    p z ∈ c.source → ContinuousAt p z → (charts B.smooth s p z ↔ Good z (c ∘ p))

lemma germ_regular {A : Set (Point k q)} (ha : UniqueDiffOn ℝ A) (hx : x ∈ A)
    {b f : Point k q → Point k q} (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ y in 𝓝 x, y ∈ A → b (f y) = y) :
    Function.Injective (fderiv ℝ f x) ∧ Function.Injective (fderiv ℝ b (f x)) := by
  have he' : b ∘ f =ᶠ[𝓝[A] x] id := eventually_nhdsWithin_iff.mpr he
  have eq := (ha x hx).eq
    ((hb.comp hf).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜:=ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq he' (he.self_of_nhds hx))
  rw [fderiv_comp x (hb.differentiable (by simp) _) (hf.differentiable (by simp) x)] at eq
  have h : Function.LeftInverse (fderiv ℝ b (f x)) (fderiv ℝ f x) :=
    fun v => DFunLike.congr_fun eq v
  exact ⟨h.injective, (LinearMap.injective_iff_surjective (f := (fderiv ℝ b (f x)).toLinearMap)).mpr
    h.surjective⟩

lemma use_adapter (P : Adapter B J x) (hx : x ∈ J.source)
    {A : Set (Point k q)} (ha : UniqueDiffOn ℝ A) (h : x ∈ A)
    (H : HalfSmooth (B:=B) J x A) :
    ∃ (f b : Point k q → Point k q), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ b ∧
      Function.Injective (fderiv ℝ f x) ∧ Function.Injective (fderiv ℝ b (P.c (J x))) ∧
      ∀ᶠ y in 𝓝 x, y ∈ A → f y = P.c (J y) ∧ b (P.c (J y)) = y := by
  let F := P.c ∘ J
  have hc := (P.c.continuousAt P.mem).comp (J.continuousAt hx)
  obtain ⟨f,hf,ef⟩ := readGood h F (by
    intro m s t z hz ht he
    have hct := germContinuous ht
    have hm : J (t z) ∈ P.c.source := hz.symm ▸ P.mem
    have h' : t z ∈ J.source := hz.symm ▸ hx
    exact (P.test s (J ∘ t) z hm ((J.continuousAt h').comp hct)).mp
      ((H s t z hz hct (Eventually.of_forall he)).mp ht))
  let L := J.symm ∘ P.c.symm
  have hi : ∀ᶠ y in 𝓝 x, L (F y) = y := by
    filter_upwards [J.open_source.eventually_mem hx,
      (J.continuousAt hx).eventually (P.c.open_source.eventually_mem P.mem)] with y hy hy'
    simp only [L,F,Function.comp_apply,P.c.left_inv hy',J.left_inv hy]
  have hm : F x ∈ L ⁻¹' A := by
    change L (F x) ∈ A
    rwa [hi.self_of_nhds]
  obtain ⟨b,hb,eb⟩ := readGood hm L (by
    intro m s t z hz ht he
    have hct := germContinuous ht
    have h' : t z ∈ P.c.target := hz.symm ▸ P.c.map_source P.mem
    have h₁ : P.c.symm (t z) ∈ J.target := by
      rw [hz,show F x = P.c (J x) from rfl,P.c.left_inv P.mem]
      exact J.map_source hx
    have hlc := (P.c.continuousAt_symm h').comp hct
    have e : (L ∘ t) z = x := (congrArg L hz).trans hi.self_of_nhds
    refine (H s (L ∘ t) z e ((J.continuousAt_symm h₁).comp_of_eq hlc rfl)
      (Eventually.of_forall he)).mpr ?_
    have hj : J ∘ L ∘ t =ᶠ[𝓝 z] P.c.symm ∘ t :=
      (hlc.eventually (J.open_target.eventually_mem h₁)).mono fun _ hy => J.right_inv hy
    refine CollarComparison.charts_congr ((P.test s (P.c.symm ∘ t) z
      (P.c.map_target h') hlc).mpr ((goodCongr ?_).mpr ht)) hj.symm
    exact (hct.eventually (P.c.open_target.eventually_mem h')).mono fun _ hy => P.c.right_inv hy)
  have e : ∀ᶠ y in 𝓝 x, y ∈ A → f y = P.c (J y) ∧ b (P.c (J y)) = y := by
    filter_upwards [ef,hc.eventually eb,hi] with y hy hy' hy'' hyA
    have hv : F y ∈ L ⁻¹' A := by change L (F y) ∈ A; rwa [hy'']
    exact ⟨hy hyA,(hy' hv).trans hy''⟩
  have reg := germ_regular ha h hb hf (e.mono fun y hy hy' =>
    (congrArg b (hy hy').1).trans (hy hy').2)
  rw [(e.self_of_nhds h).1] at reg
  exact ⟨f,b,hf,hb,reg.1,reg.2,e⟩





lemma side_signs (hx : x.2.1 = 0) {f : Point k q → Point k q} (hf : ContDiff ℝ ∞ f)
    (hi : Function.Injective (fderiv ℝ f x))
    (he : ∀ᶠ y in 𝓝 x, y.2.1 = 0 → f y = y)
    (j : OpenPartialHomeomorph (Point k q) (Point k q)) (hj : x ∈ j.source)
    (hn : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → j y = y)
    (hp : ∀ᶠ y in 𝓝 x, 0 ≤ y.2.1 → j y = f y) :
    ∀ᶠ y in 𝓝 x, Patching.sameFaces (normal k q) y (f y) := by
  obtain ⟨c,hc,hcf,_⟩ := Surgery.Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) hi
  subst f
  have eq := he.self_of_nhds hx
  have ej := hn.self_of_nhds hx.le
  have ht := (c.continuousAt hc).tendsto
  rw [eq] at ht
  have hv : c x ∈ j.target := eq.symm ▸ (show x ∈ j.target by
    exact (congrArg (· ∈ j.target) ej).mp (j.map_source hj))
  have htc := ((j.continuousAt_symm hv).comp (c.continuousAt hc)).tendsto
  rw [Function.comp_apply,eq,show j.symm x = x from
    (congrArg j.symm ej.symm).trans (j.left_inv hj)] at htc
  filter_upwards [he, hp, j.open_source.eventually_mem hj,c.open_source.eventually_mem hc,
    ht.eventually hn,ht.eventually (j.open_source.eventually_mem hj),
    htc.eventually hn,htc.eventually hp,htc.eventually (c.open_source.eventually_mem hc),
    (c.continuousAt hc).eventually (j.open_target.eventually_mem hv)] with y
    hy hyp hjy hcy hyn hjc hzn hzp hcz hz i
  rcases lt_trichotomy y.2.1 0 with h|h|h
  · have hg : (c y).2.1 < 0 := by
      by_contra! hg
      let z := j.symm (c y)
      have hpz : 0 ≤ z.2.1 := by
        by_contra! hneg
        have e : z = c y := (hzn hneg.le).symm.trans (j.right_inv hz)
        exact hneg.not_ge (e.symm ▸ hg)
      have e : c z = c y := (hzp hpz).symm.trans (j.right_inv hz)
      exact h.not_ge ((c.injOn hcz hcy e) ▸ hpz)
    exact ⟨iff_of_false h.not_ge hg.not_ge,iff_of_true h.le hg.le⟩
  · rw [hy h]; exact ⟨Iff.rfl,Iff.rfl⟩
  have hg : 0 < (c y).2.1 := by
    by_contra! hg
    have e : j (c y) = j y := (hyn hg).trans (hyp h.le).symm
    exact h.not_ge ((j.injOn hjc hjy e) ▸ hg)
  exact ⟨iff_of_true h.le hg.le,iff_of_false h.not_ge hg.not_ge⟩

lemma local_from_halves (P : Adapter B J x) (hx : x ∈ J.source) (hz : x.2.1 = 0)
    (hn : HalfSmooth (B:=B) J x {y | y.2.1 ≤ 0})
    (hp : HalfSmooth (B:=B) J x {y | 0 ≤ y.2.1}) : Nonempty (LocalAt B J x) := by
  have uniq : UniqueDiffOn ℝ {y : Point k q | y.2.1 ≤ 0} := by
    apply uniqueDiffOn_convex (convex_halfSpace_le (f := normal k q ()) ⟨map_add _,map_smul _⟩ 0)
    refine ⟨(0,-1,0),mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_lt (normal k q ()).continuous
      continuous_const).mem_nhds (show normal k q () (0,-1,0) < (0:ℝ) from neg_one_lt_zero))
      (fun y h => show _ ≤ (0:ℝ) from le_of_lt h)
  obtain ⟨_,b,_,hb,_,hbi,eb⟩ := use_adapter P hx uniq hz.le hn
  obtain ⟨f,_,hf,_,hfi,_,ef⟩ := use_adapter P hx half_unique hz.ge hp
  have hz' : f x = P.c (J x) := (ef.self_of_nhds hz.ge).1
  have hi : Function.Injective (fderiv ℝ (b ∘ f) x) := by
    rw [fderiv_comp x (hb.differentiable (by simp) _) (hf.differentiable (by simp) x),hz']
    exact hbi.comp hfi
  obtain ⟨d,hd,hdb,hds⟩ := Surgery.Radial.smoothInverse isOpen_univ hb.contDiffOn (mem_univ _) hbi
  subst b
  let c := P.c.trans d
  have hm : J x ∈ c.source := ⟨P.mem,hd⟩
  let j := J.trans c
  have hj : x ∈ j.source := ⟨hx,hm⟩
  have e₁ : ∀ᶠ y in 𝓝 x, y.2.1 ≤ 0 → j y = y := eb.mono fun _ h ha => (h ha).2
  have e₂ : ∀ᶠ y in 𝓝 x, 0 ≤ y.2.1 → j y = d (f y) :=
    ef.mono fun _ h ha => congrArg d (h ha).1.symm
  have eh : ∀ᶠ y in 𝓝 x, y.2.1 = 0 → (d ∘ f) y = y :=
    (e₁.and e₂).mono fun _ h he => (h.2 he.ge).symm.trans (h.1 he.le)
  have hs := side_signs hz (hb.comp hf) hi eh j hj e₁ e₂
  refine ⟨⟨c,hm,?_,d ∘ f,hb.comp hf,hi,hs,eh,?_⟩⟩
  · intro r s t z hem hc
    refine (P.test s t z hem.1 hc).trans ?_
    have hcm : P.c (t z) ∈ d.source := hem.2
    have hct := (P.c.continuousAt hem.1).comp hc
    constructor
    · exact fun h => Surgery.Radial.ambient_comp (i:=id) (g:=d) h isOpen_univ
        (mem_univ _) hb.contDiffOn
    intro h
    have h' : Good z (d.symm ∘ c ∘ t) :=
      Surgery.Radial.ambient_comp (i:=id) (g:=d.symm) h d.open_target (d.map_source hcm) hds
    refine (goodCongr ?_).mp h'
    exact (hct.eventually (d.open_source.eventually_mem hcm)).mono fun _ h => d.left_inv h
  filter_upwards [e₁,e₂] with y hn' hp'
  by_cases h : 0 < y.2.1
  · rw [positive,ite_eq_left h]
    exact hp' h.le
  rw [positive_normal (le_of_not_gt h)]
  exact hn' (le_of_not_gt h)



open InteriorInverse

lemma adapter_exists {d : ℕ} [NeZero k] [NeZero q] {B : Body.{u} (d+1)}
    {J : OpenPartialHomeomorph (Point k q) B.X} (dim : k + (q+1) = d + 1)
    (hx : x ∈ J.source) : Nonempty (Adapter B J x) := by
  let f : Point k q ≃L[ℝ] ModelData.Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Point,V,Module.finrank_prod]
      omega)
  obtain ⟨c,hc,hz⟩ := B.smooth.smoothStructure.property.1.1 (J x)
  let U := J.source ∩ J ⁻¹' c.source
  have hu : U ∈ 𝓝 x := (J.isOpen_inter_preimage c.open_source).mem_nhds ⟨hx,hz⟩
  let F := fun y => (c (J y)).val
  have cf : ContinuousOn F U := continuous_subtype_val.comp_continuousOn
    (c.continuousOn.comp (J.continuousOn.mono inter_subset_left) (fun _ h => h.2))
  have hi : InjOn F U := fun _ ha _ hb he =>
    J.injOn ha.1 hb.1 (c.injOn ha.2 hb.2 (Subtype.ext he))
  have hs : F '' U ⊆ ModelData.modelSet (d+1) B.kind := by
    rintro _ ⟨y,_,rfl⟩
    exact (c (J y)).property
  have hm : J x ∈ (ambientChart c).source :=
    ⟨hz,interior_mono hs (FaceTest.interior_image f.toHomeomorph.toOpenPartialHomeomorph
      (mem_univ x) hu cf hi)⟩
  let j := (ambientChart c).trans f.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨⟨j,⟨hm,mem_univ _⟩,?_⟩⟩
  intro r s t z hz' ht
  have hz₁ : t z ∈ c.source := hz'.1.1
  have he : j ∘ t = f.symm ∘ Subtype.val ∘ c ∘ t := rfl
  rw [he]
  constructor
  · exact fun h => goodMap (h.2 c hc hz₁) f.symm f.symm.contDiff
  intro h
  have hg : Good z (Subtype.val ∘ c ∘ t) := by
    refine (goodCongr ?_).mp (goodMap h f f.contDiff)
    exact Eventually.of_forall fun y => f.apply_symm_apply _
  have hc' := CollarComparison.chart_symm_plot hc (q:=c ∘ t) hg (c.map_source hz₁)
  exact CollarComparison.charts_congr hc'
    ((ht.eventually (c.open_source.eventually_mem hz₁)).mono fun _ h' => c.left_inv h')

theorem local_from_plots {d : ℕ} [NeZero k] [NeZero q] {B : Body.{u} (d+1)}
    {J : OpenPartialHomeomorph (Point k q) B.X} (dim : k + (q+1) = d + 1)
    (hx : x ∈ J.source) (hz : x.2.1 = 0)
    (hn : HalfSmooth (B:=B) J x {y | y.2.1 ≤ 0})
    (hp : HalfSmooth (B:=B) J x {y | 0 ≤ y.2.1}) : Nonempty (LocalAt B J x) :=
  local_from_halves (adapter_exists dim hx).some hx hz hn hp



section ReduceToPieces
open FirstChart RimCoordinates.Reduction
variable [NeZero k] [NeZero q] {d : ℕ} {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C}

lemma handle_test {r} (s : Set (ModelData.Euclidean r)) (t : s → Handle k (q+1)) (z : s)
    (p : Prepared S.endMap N) :
    Good z (handlePoint S p ∘ t) ↔ handlePlots k (q+1) s t z := by
  let b := fun x : s => ((t x).1.val,(t x).2.val)
  let V' := {v : V k × V (q+1) | 0 < 3 + (p.axes.split v.2).1}
  have ho : IsOpen V' := isOpen_lt continuous_const
    (continuous_const.add (p.axes.split.continuous.comp continuous_snd).fst)
  have hm : b z ∈ V' := by
    change 0 < 3 + (p.axes.split (t z).2.val).1
    linarith [(t z).2.property,firstBound p.axes (t z).2.val]
  let W := {x : Point k q | 0 < Y x}
  have hy : ContDiff ℝ ∞ (@Y k q _ _) :=
    (contDiff_fst.norm_sq ℝ).add contDiff_snd.fst
  have hw : IsOpen W := isOpen_lt continuous_const hy.continuous
  have hwm : handlePoint S p (t z) ∈ W := ((handleChart p.axes).2.1 _ (handle_mem S p (t z)).2).1
  constructor
  · intro h
    have hs : ContDiffOn ℝ ∞ (back p.axes (k:=k)) W := by
      intro y h'
      apply ContDiffAt.contDiffWithinAt
      have hp : 0 < Y y := h'
      exact (((hy.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul
        contDiffAt_fst).prodMk (p.axes.split.symm.contDiff.comp
          ((hy.sub contDiff_const).prodMk contDiff_snd.snd)).contDiffAt
    have he : back p.axes ∘ handlePoint S p ∘ t = b :=
      funext fun y => ((handleChart p.axes).1 (b y) (t y).2.property).2.2.2.1
    change Good z b
    rw [← he]
    exact Surgery.Radial.ambient_comp (i:=id) (g:=back p.axes) h hw hwm hs
  intro h
  have hs : ContDiffOn ℝ ∞ (block p.axes (k:=k)) V' := by
    intro y h'
    apply ContDiffAt.contDiffWithinAt
    have hh : 0 < 3 + (p.axes.split y.2).1 := h'
    have hf : ContDiffAt ℝ ∞ (fun v : V k × V (q+1) => 3 + (p.axes.split v.2).1) y :=
      contDiffAt_const.add (p.axes.split.contDiff.comp contDiff_snd).fst.contDiffAt
    exact ((hf.sqrt hh.ne').smul contDiffAt_fst).prodMk
      ((hf.mul (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ))).prodMk
        (p.axes.split.contDiff.comp contDiff_snd).snd.contDiffAt)
  exact Surgery.Radial.ambient_comp (g:=block p.axes) h ho hm hs

lemma lift_eventually {r} {s : Set (ModelData.Euclidean r)} {z : s}
    {T : Type u} {P : s → T → Prop} (h : ∀ᶠ y in 𝓝 z, ∃ t, P y t) :
    ∃ b : s → T, ∀ᶠ y in 𝓝 z, P y (b y) := by
  classical
  let b := fun y => if h' : ∃ t, P y t then h'.choose else h.self_of_nhds.choose
  refine ⟨b,?_⟩
  filter_upwards [h] with y hy
  simp only [b,dite_eq_left hy]
  exact hy.choose_spec

variable [Nonempty (core w e)] (R : Relative S p G c e)
lemma lower_half (v : w.main) (hv : v.val ∈ core w e)
    (test : ∀ t : CollarDom c.right, inward G c.right t = G.chart v →
      matchesAt (fun s f z => charts C.W.smooth s (c.right.j ∘ f) z) (charts D.W.smooth)
        (R.put ∘ inward G c.right) t) :
    HalfSmooth (B:=D.W) (faceCoord R) v.val {y | y.2.1 ≤ 0} := by
  intro r s t z eq hc h
  have hm : ∀ᶠ y in 𝓝 z, t y ∈ core w e :=
    hc.eventually (core_open.eventually_mem (eq.symm ▸ hv))
  have h₁ : ∀ᶠ y in 𝓝 z, ∃ b : CollarDom c.right, ∃ u : w.main,
      u.val = t y ∧ u.val ∈ core w e ∧ inward G c.right b = G.chart u := by
    filter_upwards [h,hm] with y hy hy'
    let u : w.main := ⟨t y,hy'.1⟩
    obtain ⟨b,hb⟩ := (lower_range S p G c (G.chart u)).mpr (by rw [height_chart]; exact hy)
    exact ⟨b,u,rfl,hy',hb⟩
  obtain ⟨b,hb⟩ := lift_eventually h₁
  have he : t =ᶠ[𝓝 z] (fun y => (modelRead G (inward G c.right (b y))).val) := by
    filter_upwards [hb] with y hy
    obtain ⟨u,hu,_,hu'⟩ := hy
    rw [hu',model_chart,hu]
  have hj : faceCoord R ∘ t =ᶠ[𝓝 z] R.put ∘ inward G c.right ∘ b := by
    filter_upwards [hb] with y hy
    obtain ⟨u,hu,hcore,hu'⟩ := hy
    simp only [Function.comp_apply,hu',← hu,face_value R u hcore]
  obtain ⟨u,hu,_,hu'⟩ := hb.self_of_nhds
  have hz : inward G c.right (b z) = G.chart v :=
    hu'.trans (congrArg G.chart (Subtype.ext (hu.trans eq)))
  let g := inward G c.right ∘ b
  have hx : g z ∈ (modelRead G).source := by rw [model_source];exact ⟨_,hz.symm⟩
  have hg : Good z t ↔ plots G s g z := by
    constructor
    · intro ht
      have hcg : ContinuousAt g z := by
        let r := fun y => (modelRead G (g y))
        have hcr : ContinuousAt r z :=
          IsInducing.subtypeVal.continuousAt_iff.mpr ((continuousAt_congr he).mp hc)
        apply (G.chartOpen.continuous.continuousAt.comp hcr).congr
        filter_upwards [hb] with y hy
        obtain ⟨u,_,_,hu'⟩ := hy
        change G.chart (modelRead G (inward G c.right (b y))) = inward G c.right (b y)
        rw [hu',model_chart]
      have hm' := (goodCongr he).mp ht
      exact ⟨hcg,fun _ => hm',fun ho => (overlap_test G hcg hx ho).mp hm'⟩
    exact fun ht => (goodCongr he).mpr (ht.2.1 hx)
  exact hg.trans ((lower_test S p G c s b z).trans
    ((test _ hz r s b z rfl).trans (DGlue.chartsCongr _ hj.symm)))

lemma upper_half (v : w.main) (hv : v.val ∈ core w e) (hp : 0 < P v.val)
    (test : ∀ t : Handle k (q+1), handleIn S p G t = G.chart v →
      matchesAt (handlePlots k (q+1)) (charts D.W.smooth)
        (R.put ∘ handleIn S p G) t) :
    HalfSmooth (B:=D.W) (faceCoord R) v.val {y | 0 ≤ y.2.1} := by
  intro r s t z eq hc h
  have hm : ∀ᶠ y in 𝓝 z, t y ∈ core w e :=
    hc.eventually (core_open.eventually_mem (eq.symm ▸ hv))
  have hP : Continuous (@P k q _ _) := by unfold P Y; fun_prop
  have hp' : ∀ᶠ y in 𝓝 z, 0 < P (t y) :=
    (hP.continuousAt.comp hc).eventually (lt_mem_nhds (by rw [Function.comp_apply,eq]; exact hp))
  have h₁ : ∀ᶠ y in 𝓝 z, ∃ b : Handle k (q+1), handlePoint S p b = t y := by
    filter_upwards [h,hp'] with y hy hy'
    exact (show t y ∈ range (fun w : Handle k (q+1) => block p.axes (w.1.val,w.2.val)) by
      rw [(handleChart p.axes).2.2];exact ⟨hy,hy'.le⟩)
  obtain ⟨b,hb⟩ := lift_eventually h₁
  have he : handlePoint S p ∘ b =ᶠ[𝓝 z] t := hb
  have hj : faceCoord R ∘ t =ᶠ[𝓝 z] R.put ∘ handleIn S p G ∘ b := by
    filter_upwards [hb,hm] with y hy hy'
    simp only [Function.comp_apply,← hy]
    have hy'' : handlePoint S p (b y) ∈ core w e := hy.symm ▸ hy'
    exact face_value R ⟨_,hy''.1⟩ hy''
  have hz : handleIn S p G (b z) = G.chart v :=
    congrArg G.chart (Subtype.ext (hb.self_of_nhds.trans eq))
  exact (goodCongr he.symm).trans ((handle_test s b z p).trans
    ((test _ hz r s b z rfl).trans (DGlue.chartsCongr _ hj.symm)))

omit [Nonempty (core w e)] in
theorem repair_from_pieces (he : e.val ≤ p.w.val)
    (marked : ∀ (x : w.main) (y : Marking.markedSet p e), x.val = y.val →
      R.put (G.chart x) = D.outgoing.map (Marking.boundaryMap he y))
    {K : Set (Point k q)} (hk : IsCompact K) (hp : K ⊆ {x | x.2.1 = 0})
    (hj : K ⊆ core w e) (hpos : ∀ x ∈ K, 0 < P x) (hK : K.Nonempty)
    (left : ∀ v : w.main, v.val ∈ K → ∀ t : CollarDom c.right, inward G c.right t = G.chart v →
      matchesAt (fun s f z => charts C.W.smooth s (c.right.j ∘ f) z) (charts D.W.smooth)
        (R.put ∘ inward G c.right) t)
    (right : ∀ v : w.main, v.val ∈ K → ∀ t : Handle k (q+1), handleIn S p G t = G.chart v →
      matchesAt (handlePlots k (q+1)) (charts D.W.smooth) (R.put ∘ handleIn S p G) t)
    (off : ∀ z : region G e, z.val ∉ G.chart '' {x : w.main | x.val ∈ K} →
      matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
        ((region G e).domRestrict R.put) z) : WallRepair R := by
  let : Nonempty (core w e) := (hK.mono hj).to_subtype
  refine repair_from_marked R he marked hk hp hj ?_ off
  intro x hx
  let v : w.main := ⟨x,(hj hx).1⟩
  exact local_from_plots a.dim (by rw [face_source]; exact hj hx) (hp hx)
    (lower_half R v (hj hx) (left v hx)) (upper_half R v (hj hx) (hpos _ hx) (right v hx))



open RimCoordinates

def wallSet (p : Prepared S.endMap N) (r : ℝ) :=
  handlePoint S p '' {v : Handle k (q+1) | (handlePoint S p v).2.1 = 0 ∧ r ≤ P (handlePoint S p v)}

omit [Nonempty (core w e)] in
lemma wall_basic {r : ℝ} (hr : r < 1/4) (he : 2 * e.val < r) :
    IsCompact (wallSet p r) ∧ wallSet p r ⊆ {x | x.2.1 = 0} ∧
      wallSet p r ⊆ core w e ∧ (∀ x ∈ wallSet p r, 0 < P x) ∧ (wallSet p r).Nonempty := by
  have hP : Continuous (@P k q _ _) := by unfold P Y; fun_prop
  let i : Handle k (q+1) → V k × V (q+1) := fun v => (v.1.val,v.2.val)
  have hc : Continuous (handlePoint S p) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (blockFacts p.axes (i v) v.2.property).1.continuousAt.comp
      (show Continuous i by unfold i; fun_prop).continuousAt
  have hr' : 0 < r := by linarith [e.property]
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  refine ⟨(IsClosed.isCompact ((isClosed_eq hc.snd.fst continuous_const).inter
    (isClosed_le continuous_const (hP.comp hc)))).image hc,?_ ,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact hv.1
  · rintro _ ⟨v,hv,rfl⟩
    have hh := handle_mem S p v
    refine ⟨w.patchMain ⟨hh.1,.inl ((neg_nonpos.mpr p.w.property.le).trans hh.2)⟩,?_⟩
    change 0 < H p.r e (handlePoint S p v)
    have hy : e.val ≤ |- (handlePoint S p v).2.1 - P (handlePoint S p v)| := by
      rw [hv.1,neg_zero,zero_sub,abs_neg,abs_of_nonneg hh.2]
      linarith [hv.2,e.property]
    unfold H CancelData.M
    rw [((p.r e.val e.property).choose_spec.2.2.2.2 _ _).2.2.1 hy]
    exact lt_of_lt_of_le (hr'.trans_le hv.2) (le_max_right _ _)
  · rintro _ ⟨v,hv,rfl⟩
    exact hr'.trans_le hv.2
  obtain ⟨v⟩ := StepCompare.RimAlignment.rimPoint (k:=k)
  let t : Handle k (q+1) := (⟨v.val,v.property.le⟩,⟨0,by simp⟩)
  have h := (handleChart p.axes).1 (i t) t.2.property
  refine ⟨_,t,⟨h.2.2.2.2.1.mpr v.property,?_⟩,rfl⟩
  change r ≤ P (block p.axes (i t))
  rw [h.2.2.1,show (i t).2 = 0 from rfl,norm_zero]
  linarith

omit [Nonempty (core w e)] in
lemma wall_away {r : ℝ} (h : Room w r) (v : w.main) (hv : v.val ∈ wallSet p r) :
    G.chart v ∉ range (Subtype.val ∘ modelTube (e:=e) G h) := by
  rintro ⟨t,he⟩
  have ht : t.val = v.val := congrArg Subtype.val (G.chartOpen.injective he)
  have ha : |P t.val| < r := t.property.1.2
  obtain ⟨u,hu,hu'⟩ := hv
  rw [ht,← hu'] at ha
  exact ha.not_ge (hu.2.trans (le_abs_self _))

omit [Nonempty (core w e)] in
lemma outer_approach {r : ℝ} (h : Room w r) (he : 2 * e.val < r)
    (z : region G e) (hz : z.val ∉ range (Subtype.val ∘ modelTube (e:=e) G h)) :
    ∀ᶠ y in 𝓝 z, y.val ∈ range (inward G c.right) ∪ range (handleIn S p G) := by
  let b := (r + 2*e.val) / 2
  have h₁ : 2*e.val < b := by unfold b; linarith
  have h₂ : b < r := by unfold b; linarith
  let h' : Room w b := ⟨h₂.trans h.small,fun x hx => h.inside x (square_mono h₂.le hx),
    h₂.trans h.shallow⟩
  let U := {x : Point k q | ‖normals x‖ ≤ b}
  have hs (x) (hx : x ∈ U) : normals x ∈ square r := by
    have ha : ‖normals x‖ < r := lt_of_le_of_lt hx h₂
    rwa [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at ha
  have hu : IsCompact U := by
    refine (isCompact_closedBall (0 : Point k q) 6).of_isClosed_subset
      (isClosed_le Cut.norm_smooth.continuous.norm continuous_const) ?_
    exact fun x hx => bounded (square_mono h.small.le (hs x hx))
  have um : U ⊆ w.main := fun x hx => h.inside x (hs x hx)
  let V := G.chart '' {x : w.main | x.val ∈ U}
  have pre : IsCompact {x : w.main | x.val ∈ U} := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    rw [show Subtype.val '' {x : w.main | x.val ∈ U} = U by
      exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩;exact hx)
        (fun x hx => ⟨⟨x,um hx⟩,hx,rfl⟩)]
    exact hu
  have hv : IsCompact V := pre.image G.chartOpen.continuous
  have ht : z.val ∈ Vᶜ := by
    rintro ⟨x,hx,hxz⟩
    exact hz ⟨⟨x.val,hs x.val hx,(region_chart G e x).mp (hxz.symm ▸ z.property)⟩,hxz⟩
  have := G.haus
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (hv.isClosed.isOpen_compl.eventually_mem ht)] with y hy
  have hy' := y.property
  have hy' := (congrArg (fun V : Set G.Z => y.val ∈ V) (region_cover S p G c h' h₁)).mp hy'
  rcases hy' with h₀|⟨t,ht⟩
  · exact h₀
  exfalso
  apply hy
  refine ⟨⟨t.val,in_main h' t⟩,?_,ht⟩
  change ‖normals t.val‖ ≤ b
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_lt t.property.1.1 t.property.1.2).le



omit [Nonempty (core w e)] in
lemma show_plots {r} {s : Set (ModelData.Euclidean r)} {z : s} {t u : s → G.Z}
    (he : t =ᶠ[𝓝 z] u) : plots G s t z ↔ plots G s u z := by
  unfold plots stripPlots HandleData.pair
  rw [continuousAt_congr he,he.eq_of_nhds]
  refine and_congr_right fun _ => and_congr (imp_congr_right fun _ =>
    goodCongr (he.fun_comp (fun a => (modelRead G a).val))) (imp_congr_right fun _ => ?_)
  exact and_congr (DGlue.chartsCongr _ (he.fun_comp (Prod.fst ∘ oldRead G)))
    (goodCongr (he.fun_comp (fun a => (oldRead G a).2.val)))

universe v
omit [Nonempty (core w e)] in
lemma transfer_match {T : Type v} {j : T → G.Z} {x : region G e}
    (hr : ∀ᶠ y in 𝓝 x, y.val ∈ range j)
    (test : ∀ t : T, j t = x.val → ∀ r (s : Set (ModelData.Euclidean r)) (f : s → T) (z : s),
      f z = t → (plots G s (j ∘ f) z ↔ charts D.W.smooth s (R.put ∘ j ∘ f) z)) :
    matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
      ((region G e).domRestrict R.put) x := by
  intro r s f z hz
  by_cases hc : ContinuousAt f z
  · have h₁ : Tendsto f (𝓝 z) (𝓝 x) := by rw [← hz];exact hc
    have hl : ∀ᶠ y in 𝓝 z, ∃ t, j t = (f y).val := h₁.eventually hr
    obtain ⟨b,hb⟩ := lift_eventually hl
    have he : j ∘ b =ᶠ[𝓝 z] Subtype.val ∘ f := hb
    exact (show_plots he.symm).trans ((test _ (hb.self_of_nhds.trans
      (congrArg Subtype.val hz)) r s b z rfl).trans (DGlue.chartsCongr _ (he.fun_comp R.put)))
  exact iff_of_false (fun h => hc (IsInducing.subtypeVal.continuousAt_iff.mpr h.1))
    (fun h => hc (R.emb.isInducing.continuousAt_iff.mpr h.1))

omit [Nonempty (core w e)] in
lemma handle_plots {r} (s : Set (ModelData.Euclidean r)) (t : s → Handle k (q+1)) (z : s)
    (G : UnionSpace w.transition) :
    plots G s (handleIn S p G ∘ t) z ↔ handlePlots k (q+1) s t z := by
  let b := handleIn S p G ∘ t
  have hm : b z ∈ (modelRead G).source := by rw [model_source];exact ⟨_,rfl⟩
  have he : (fun y => (modelRead G (b y)).val) = handlePoint S p ∘ t :=
    funext fun y => congrArg Subtype.val (model_chart G _)
  refine Iff.trans ?_ (handle_test s t z p)
  rw [← he]
  constructor
  · exact fun h => h.2.1 hm
  intro h
  have ht : ContinuousAt t z := by
    have hv : ContinuousAt (handlePoint S p ∘ t) z := he ▸ germContinuous h
    have hm' : ContinuousAt b z := G.chartOpen.continuous.continuousAt.comp
      (IsInducing.subtypeVal.continuousAt_iff.mpr hv)
    exact (handle_closed S p G).isEmbedding.isInducing.continuousAt_iff.mpr hm'
  have hb := (handle_closed S p G).continuous.continuousAt.comp ht
  exact ⟨hb,fun _ => h,fun ho => (overlap_test G hb hm ho).mp h⟩

omit [Nonempty (core w e)] in
lemma off_or_pair {r : ℝ} (h : Room w r) (he : 2 * e.val < r)
    (z : region G e) (hz : z.val ∉ range (Subtype.val ∘ modelTube (e:=e) G h))
    (hoff : z.val ∉ G.chart '' {x : w.main | x.val ∈ wallSet p r}) :
    (∀ᶠ y in 𝓝 z, y.val ∈ range (inward G c.right)) ∨
    (∀ᶠ y in 𝓝 z, y.val ∈ range (handleIn S p G)) := by
  have h₀ := outer_approach (c:=c) h he z hz
  by_cases hm : z.val ∈ range (handleIn S p G)
  · have hn : z.val ∈ (range (inward G c.right))ᶜ := by
      intro hin
      obtain ⟨v,hv⟩ := hm
      have ht : 0 ≤ (handlePoint S p v).2.1 := (handle_mem S p v).1
      have hc := (lower_range S p G c z.val).mp hin
      rw [← hv,handleIn,height_chart] at hc
      have heq : (handlePoint S p v).2.1 = 0 := le_antisymm hc ht
      let u : w.main := ⟨handlePoint S p v,w.patchMain ⟨ht,.inl
        ((neg_nonpos.mpr p.w.property.le).trans (handle_mem S p v).2)⟩⟩
      apply hoff
      refine ⟨u,⟨v,⟨heq,?_⟩,rfl⟩,hv⟩
      by_contra! hsmall
      have hr : 0 < r := by linarith [e.property]
      have hy : normals (handlePoint S p v) ∈ square r := by
        change |- (handlePoint S p v).2.1| < r ∧ |P (handlePoint S p v)| < r
        rw [heq,neg_zero,abs_zero,abs_of_nonneg (handle_mem S p v).2]
        exact ⟨hr,hsmall⟩
      have hu : G.chart u ∈ region G e := (show handleIn S p G v ∈ region G e from hv.symm ▸ z.property)
      exact hz ⟨⟨u.val,hy,(region_chart G e u).mp hu⟩,hv⟩
    right
    filter_upwards [h₀,continuous_subtype_val.continuousAt.eventually
      ((lower_closed S p G c).isClosed_range.isOpen_compl.eventually_mem hn)] with y hy hn'
    exact hy.resolve_left hn'
  left
  have hn : z.val ∈ (range (handleIn S p G))ᶜ := hm
  filter_upwards [h₀,continuous_subtype_val.continuousAt.eventually
    ((handle_closed S p G).isClosed_range.isOpen_compl.eventually_mem hn)] with y hy hn'
  exact hy.resolve_right hn'



omit [Nonempty (core w e)] in
theorem repair_from_tube (he : e.val ≤ p.w.val)
    (marked : ∀ (x : w.main) (y : Marking.markedSet p e), x.val = y.val →
      R.put (G.chart x) = D.outgoing.map (Marking.boundaryMap he y))
    {r : ℝ} (h : Room w r) (hr : 2 * e.val < r)
    (left : ∀ t : CollarDom c.right,
      inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
      matchesAt (fun s f z => charts C.W.smooth s (c.right.j ∘ f) z) (charts D.W.smooth)
        (R.put ∘ inward G c.right) t)
    (right : ∀ t : Handle k (q+1), handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
      matchesAt (handlePlots k (q+1)) (charts D.W.smooth) (R.put ∘ handleIn S p G) t)
    (rim : ∀ t : tube p e r, matchesAt (ambient Subtype.val) (charts D.W.smooth)
      (R.put ∘ Subtype.val ∘ modelTube G h) t) : WallRepair R := by
  obtain ⟨hk,hp,hj,hpos,hK⟩ := wall_basic (p:=p) (w:=w) h.small hr
  refine repair_from_pieces R he marked hk hp hj hpos hK ?_ ?_ ?_
  · intro v hv t ht
    exact left t (ht.symm ▸ wall_away (e:=e) (G:=G) h v hv)
  · intro v hv t ht
    exact right t (ht.symm ▸ wall_away (e:=e) (G:=G) h v hv)
  intro z hoff
  by_cases hz : z.val ∈ range (Subtype.val ∘ modelTube (e:=e) G h)
  · have hm : z ∈ range (modelTube (e:=e) G h) := by
      obtain ⟨t,ht⟩ := hz
      exact ⟨t,Subtype.ext ht⟩
    have he₁ : ∀ᶠ y in 𝓝 z, y.val ∈ range (Subtype.val ∘ modelTube (e:=e) G h) := by
      filter_upwards [modelTube_open G h |>.isOpen_range.eventually_mem hm] with y hy
      obtain ⟨t,rfl⟩ := hy
      exact ⟨t,rfl⟩
    refine transfer_match R he₁ ?_
    intro t _ n s f u hu
    exact (modelTube_test G h t n s f u hu).symm.trans (rim t n s f u hu)
  rcases off_or_pair (c:=c) h hr z hz hoff with hl|hb
  · refine transfer_match R hl ?_
    intro t ht n s f u hu
    exact (lower_test S p G c s f u).trans (left t (ht.symm ▸ hz) n s f u hu)
  refine transfer_match R hb ?_
  intro t ht n s f u hu
  exact (handle_plots s f u G).trans (right t (ht.symm ▸ hz) n s f u hu)

end ReduceToPieces

end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
