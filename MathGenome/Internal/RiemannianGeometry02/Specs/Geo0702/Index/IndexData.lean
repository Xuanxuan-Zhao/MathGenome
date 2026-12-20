import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FormIndex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.IndexLemma
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace Specs.Geo0702.Index.IndexData

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.FrameData SmoothManifolds.BundleData P202.ConnectionData P202.MetricData P202.GeodesicData
  P202.CurvatureData P202.CurveConnectionData P202.FirstVariationData
open Set Filter
open scoped Topology ContDiff

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {a b : ℝ}

local notation "Segment" => Specs.Geo0702.Core.Geodesics.Segment

/-- The underlying curve is clamped at the two endpoints. -/
noncomputable abbrev baseCurve (γ : Segment C a b) (t : ℝ) : M :=
  (γ.phaseRepresentative t).1

/-- For use in the total-function integral, the field is extended by zero. -/
noncomputable def extendField (γ : Segment C a b) (V : γ.Field) (t : ℝ) :
    TangentSpace S (baseCurve γ t) :=
  if a ≤ t ∧ t ≤ b then γ.fieldRepresentative V t else 0

@[simp] private theorem extend_zero (γ : Segment C a b) :
    extendField γ (0 : γ.Field) = 0 := by
  funext t
  by_cases h : a ≤ t ∧ t ≤ b
  · rw [extendField, ite_eq_left h]
    rfl
  · rw [extendField, ite_eq_right h]
    rfl

@[simp] private theorem extend_add (γ : Segment C a b) (V W : γ.Field) :
    extendField γ (V + W) = fun t => extendField γ V t + extendField γ W t := by
  funext t
  by_cases h : a ≤ t ∧ t ≤ b
  · simp only [extendField, ite_eq_left h]
    rfl
  · simp only [extendField, ite_eq_right h, zero_add]

@[simp] private theorem extend_smul (γ : Segment C a b) (c : ℝ) (V : γ.Field) :
    extendField γ (c • V) = fun t => c • extendField γ V t := by
  funext t
  by_cases h : a ≤ t ∧ t ≤ b
  · simp only [extendField, ite_eq_left h]
    rfl
  · simp only [extendField, ite_eq_right h, smul_zero]

private theorem base_smooth (γ : Segment C a b) :
    SmoothVariationOn S (fun z => baseCurve γ z.2) 1 a b := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hb : EqOn (baseCurve γ) (fun t => (q t).1) (Icc a b) := by
    intro t ht
    change (γ.phase (projIcc a b γ.ordered.le t)).1 = (q t).1
    rw [projIcc_of_mem γ.ordered.le ht]
    exact congrArg (fun x : Phase S => x.1) (heq ⟨t, ht⟩).symm
  have h := P202.Geometry.IndexLemma.geodesic_smoothVariation C I q hq hsub
  refine ⟨h.1.congr (fun z hz => hb hz.2), ?_⟩
  intro z hz
  obtain ⟨e, he, hp, f, hf, hval, hloc⟩ := h.2 z hz
  have hEq : (fun w : ℝ × ℝ => (e (baseCurve γ w.2)).val) =ᶠ[𝓝[Ioo (-1 : ℝ) 1 ×ˢ Icc a b] z]
      fun w => (e (q w.2).1).val := by
    filter_upwards [self_mem_nhdsWithin] with w hw using congrArg (fun p => (e p).val) (hb hw.2)
  refine ⟨e, he, ?_, f, hf, ?_, hEq.trans hloc⟩
  · change baseCurve γ z.2 ∈ e.source
    rw [hb hz.2]
    exact hp
  · change f z = (e (baseCurve γ z.2)).val
    rw [hb hz.2]
    exact hval

/-- A strict, finite subdivision of the nondegenerate compact interval. -/
structure Partition (a b : ℝ) where
  interiorNodes : ℕ
  node : Fin (interiorNodes + 2) → ℝ
  strictMono : StrictMono node
  first : node 0 = a
  last : node (Fin.last (interiorNodes + 1)) = b

def Partition.piece (P : Partition a b) (i : Fin (P.interiorNodes + 1)) : Set ℝ :=
  Icc (P.node i.castSucc) (P.node i.succ)

theorem Partition.piece_subset (P : Partition a b) (i : Fin (P.interiorNodes + 1)) :
    P.piece i ⊆ Icc a b := by
  apply Icc_subset_Icc
  · simpa only [P.first] using P.strictMono.monotone (Fin.zero_le i.castSucc)
  · simpa only [P.last] using P.strictMono.monotone (Fin.le_last i.succ)

private def singlePartition (hab : a < b) : Partition a b where
  interiorNodes := 0
  node := ![a, b]
  strictMono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  first := rfl
  last := rfl

private theorem partition_union (P Q : Partition a b) :
    ∃ T : Partition a b, ∀ i, (∃ j, T.piece i ⊆ P.piece j) ∧
      (∃ j, T.piece i ⊆ Q.piece j) := by
  classical
  let N := (Finset.univ.image P.node) ∪ (Finset.univ.image Q.node)
  have hP (i) : P.node i ∈ N := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hQ (i) : Q.node i ∈ N := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ha : a ∈ N := P.first ▸ hP 0
  have hb : b ∈ N := P.last ▸ hP _
  have hab : a < b := by
    simpa only [P.first, P.last] using P.strictMono (show 0 < Fin.last (P.interiorNodes + 1) from Nat.succ_pos _)
  have hsize : 2 ≤ N.card := by
    have hs : {a,b} ⊆ N := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab.ne] using Finset.card_le_card hs
  let k := N.card - 2
  have hcard : N.card = k + 2 := by dsimp [k]; omega
  let e := N.orderEmbOfFin hcard
  have he (x) (hx : x ∈ N) : ∃ i, e i = x := by
    change x ∈ Set.range e
    simpa [e, Finset.range_orderEmbOfFin] using hx
  have hN (x) (hx : x ∈ N) : x ∈ Icc a b := by
    have hbounds (R : Partition a b) (i) : R.node i ∈ Icc a b := by
      exact ⟨by simpa only [R.first] using R.strictMono.monotone (Fin.zero_le i),
        by simpa only [R.last] using R.strictMono.monotone (Fin.le_last i)⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hbounds P i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hbounds Q i
  let T : Partition a b := ⟨k, e, e.strictMono, by
    obtain ⟨i, hi⟩ := he a ha
    exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (hN _ (N.orderEmbOfFin_mem hcard 0)).1,
    by
      obtain ⟨i, hi⟩ := he b hb
      exact le_antisymm (hN _ (N.orderEmbOfFin_mem hcard _)).2
        (hi ▸ e.monotone (Fin.le_last i))⟩
  refine ⟨T, fun i => ?_⟩
  have href (P' : Partition a b) (hP' : ∀ j, P'.node j ∈ N) :
      ∃ j, T.piece i ⊆ P'.piece j := by
    let l := e i.castSucc
    let r := e i.succ
    have hlr : l < r := e.strictMono (Fin.castSucc_lt_succ)
    have hgap (x : ℝ) (hx : x ∈ N) : ¬ (l < x ∧ x < r) := by
      obtain ⟨j, rfl⟩ := he x hx
      intro hj
      have hl := e.strictMono.lt_iff_lt.mp hj.1
      have hr := e.strictMono.lt_iff_lt.mp hj.2
      change i.val < j.val at hl
      change j.val < i.val + 1 at hr
      omega
    have hm : (l+r)/2 ∈ Icc a b := by
      have h₀ := hN l (N.orderEmbOfFin_mem hcard i.castSucc)
      have h₁ := hN r (N.orderEmbOfFin_mem hcard i.succ)
      exact ⟨by linarith [h₀.1], by linarith [h₁.2]⟩
    obtain ⟨j, hj⟩ := P202.Geometry.IndexLemma.exists_closed_piece P'.node P'.strictMono.monotone
      (by simpa only [P'.first, P'.last] using hm)
    refine ⟨j, Icc_subset_Icc ?_ ?_⟩
    · change P'.node j.castSucc ≤ l
      exact le_of_not_gt fun h => hgap _ (hP' _) ⟨h, by linarith [hj.1]⟩
    · change r ≤ P'.node j.succ
      exact le_of_not_gt fun h => hgap _ (hP' _) ⟨by linarith [hj.2], h⟩
  exact ⟨href P hP, href Q hQ⟩


/-- On each closed piece the coefficients in a smooth local frame admit
ambient extensions of order `m`. Quantification over frames expresses
regularity independently of the chosen local coordinates. -/
def FieldRegularOn (m : ℕ∞) (γ : Segment C a b) (V : γ.Field) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ (O : Set M) (hO : IsOpen O)
    (e : LocalFrame (tangentBundle S) O hO), baseCurve γ t ∈ O →
      ∃ f : ℝ → Euclidean n, ContDiffAt ℝ m f t ∧
        coefficientsAlong e (baseCurve γ) (extendField γ V) =ᶠ[𝓝[J] t] f

def IsPiecewiseRegular (m : ℕ∞) (γ : Segment C a b) (V : γ.Field) : Prop :=
  ∃ P : Partition a b, ∀ i, FieldRegularOn m γ V (P.piece i)

private theorem fieldRegular_mono {m : ℕ∞} {γ : Segment C a b} {V : γ.Field}
    {J K : Set ℝ} (h : FieldRegularOn m γ V K) (hJK : J ⊆ K) :
    FieldRegularOn m γ V J := by
  intro t ht O hO e hp
  obtain ⟨f, hf, heq⟩ := h t (hJK ht) O hO e hp
  exact ⟨f, hf, heq.filter_mono (nhdsWithin_mono _ hJK)⟩

private theorem fieldRegular_c1 {m : ℕ∞} (hm : 1 ≤ m) {γ : Segment C a b} {V : γ.Field}
    {J : Set ℝ} (h : FieldRegularOn m γ V J) :
    C1FieldOn (B := tangentBundle S) (baseCurve γ) (extendField γ V) J := by
  intro t ht
  obtain ⟨O, hO, hp, ⟨e⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (baseCurve γ t)
  obtain ⟨f, hf, heq⟩ := h t ht O hO e hp
  exact ⟨O, hO, e, hp, f, hf.of_le (show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) from WithTop.coe_le_coe.mpr hm), heq.eq_of_nhdsWithin ht, heq⟩

/-- The restricted field space, with its pointwise vector space operations. -/
def piecewiseFields (m : ℕ∞) (γ : Segment C a b) : Submodule ℝ γ.Field where
  carrier := {V | IsPiecewiseRegular m γ V}
  zero_mem' := by
    refine ⟨singlePartition γ.ordered, ?_⟩
    intro i t ht O hO e hp
    refine ⟨0, contDiffAt_const, Filter.EventuallyEq.of_eq ?_⟩
    rw [extend_zero]
    funext s
    classical
    simp [coefficientsAlong]
  add_mem' := by
    rintro V W ⟨P, hP⟩ ⟨Q, hQ⟩
    obtain ⟨T, hT⟩ := partition_union P Q
    refine ⟨T, ?_⟩
    intro i
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hT i
    intro t ht O hO e hp
    obtain ⟨f, hf, hv⟩ := fieldRegular_mono (hP j) hj t ht O hO e hp
    obtain ⟨g, hg, hw⟩ := fieldRegular_mono (hQ k) hk t ht O hO e hp
    refine ⟨fun s => f s + g s, hf.add hg, ?_⟩
    rw [extend_add, P202.Geometry.CurveCovariantDerivative.coefficients_add]
    filter_upwards [hv, hw] with s hsV hsW using congrArg₂ (· + ·) hsV hsW
  smul_mem' := by
    rintro c V ⟨P, hP⟩
    refine ⟨P, ?_⟩
    intro i t ht O hO e hp
    obtain ⟨f, hf, hv⟩ := hP i t ht O hO e hp
    refine ⟨fun s => c • f s, hf.const_smul c, ?_⟩
    rw [extend_smul, P202.Geometry.CurveCovariantDerivative.coefficients_smul]
    filter_upwards [hv] with s hs using congrArg (c • ·) hs

abbrev piecewiseSmoothFields (γ : Segment C a b) := piecewiseFields ⊤ γ

abbrev piecewiseC1Fields (γ : Segment C a b) := piecewiseFields 1 γ

/-- The order-one space is exactly the P202 closed-piece regularity class. -/
theorem mem_piecewiseC1Fields (γ : Segment C a b) (V : γ.Field) :
    V ∈ piecewiseC1Fields γ ↔
      P202.IndexLemmaData.PiecewiseC1FieldOn (baseCurve γ) (extendField γ V) a b := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.interiorNodes, P.node, P.strictMono, P.first, P.last,
      fun i => fieldRegular_c1 le_rfl (hP i)⟩
  · rintro ⟨k, node, hmono, ha, hb, hV⟩
    let P : Partition a b := ⟨k, node, hmono, ha, hb⟩
    have hγ := base_smooth γ
    have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    refine ⟨P, fun i t ht O hO e hp => ?_⟩
    have hsub := P.piece_subset i
    have hcoord := P202.Geometry.FirstVariation.variation_coordinateC1On_slice hγ hzero
    have hcont := P202.Geometry.FirstVariation.variation_continuousOn_slice hγ hzero
    exact P202.Geometry.IndexLemma.c1_coefficients_in_frame
      (P202.Geometry.PiecewiseCurves.CoordinateC1On.mono hcoord hsub) (hcont.mono hsub)
      (hV i) e ht hp

/-- Endpoint constraints can be imposed on any subspace of fields. -/
def fixedEndpoints (γ : Segment C a b) (W : Submodule ℝ γ.Field) :
    Submodule ℝ W where
  carrier := {V | V.val γ.left = 0 ∧ V.val γ.right = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro V W ⟨hVl, hVr⟩ ⟨hWl, hWr⟩
    change V.val γ.left + W.val γ.left = 0 ∧ V.val γ.right + W.val γ.right = 0
    simp [hVl, hVr, hWl, hWr]
  smul_mem' := by
    rintro c V ⟨hl, hr⟩
    change c • V.val γ.left = 0 ∧ c • V.val γ.right = 0
    simp [hl, hr]

/-- The ordinary index integral for restricted fields. -/
noncomputable def indexIntegral (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (V W : γ.Field) : ℝ :=
  P202.SecondVariationData.indexForm g C R (baseCurve γ) a b
    (extendField γ V) (extendField γ W)


private theorem integral_rules (g : RiemannianMetric S) (R : CurvatureTensor S)
    {γ : Segment C a b} {m : ℕ∞} (hm : 1 ≤ m) (U V W : piecewiseFields m γ) :
    (indexIntegral g R γ (U.val + V.val) W.val =
      indexIntegral g R γ U.val W.val + indexIntegral g R γ V.val W.val) ∧
    (indexIntegral g R γ U.val (V.val + W.val) =
      indexIntegral g R γ U.val V.val + indexIntegral g R γ U.val W.val) ∧
    (∀ c : ℝ,
      indexIntegral g R γ (c • U.val) W.val = c * indexIntegral g R γ U.val W.val ∧
      indexIntegral g R γ U.val (c • W.val) = c * indexIntegral g R γ U.val W.val) := by
  obtain ⟨P, hP⟩ := U.property
  obtain ⟨Q, hQ⟩ := V.property
  obtain ⟨L, hL⟩ := W.property
  obtain ⟨T, hT⟩ := partition_union P Q
  obtain ⟨N, hN⟩ := partition_union T L
  have hsmall (i) : (∃ j, N.piece i ⊆ P.piece j) ∧
      (∃ j, N.piece i ⊆ Q.piece j) ∧ (∃ j, N.piece i ⊆ L.piece j) := by
    obtain ⟨⟨j, hj⟩, hk⟩ := hN i
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hT j
    exact ⟨⟨p, hj.trans hp⟩, ⟨q, hj.trans hq⟩, hk⟩
  have adapted {Z : γ.Field} {A : Partition a b}
      (hA : ∀ i, FieldRegularOn m γ Z (A.piece i))
      (h : ∀ i, ∃ j, N.piece i ⊆ A.piece j) :
      ∀ i, C1FieldOn (B := tangentBundle S) (baseCurve γ) (extendField γ Z) (N.piece i) := by
    intro i
    obtain ⟨j, hj⟩ := h i
    exact fieldRegular_c1 hm (fieldRegular_mono (hA j) hj)
  have h := P202.Geometry.SecondVariation.indexForm_bilinear
    g C R (baseCurve γ) a b γ.ordered (base_smooth γ)
    N.node N.strictMono N.first N.last (extendField γ U.val) (extendField γ V.val)
    (extendField γ W.val) (adapted hP fun i => (hsmall i).1)
    (adapted hQ fun i => (hsmall i).2.1) (adapted hL fun i => (hsmall i).2.2)
  simpa only [indexIntegral, extend_add, extend_smul] using h

/-- The bilinear index form on the space of piecewise regular fields. -/
noncomputable def indexForm (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) : LinearMap.BilinForm ℝ (piecewiseFields m γ) where
  toFun U := {
    toFun W := indexIntegral g R γ U.val W.val
    map_add' V W := (integral_rules g R hm U V W).2.1
    map_smul' c W := (integral_rules g R hm U U W).2.2 c |>.2 }
  map_add' U V := LinearMap.ext fun W => (integral_rules g R hm U V W).1
  map_smul' c U := LinearMap.ext fun W => (integral_rules g R hm U U W).2.2 c |>.1

noncomputable def fixedIndexForm (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) :
    LinearMap.BilinForm ℝ (fixedEndpoints γ (piecewiseFields m γ)) :=
  (indexForm g R γ m hm).domRestrict₁₂ _ _

private noncomputable def submoduleIndex {E : Type u} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (B : LinearMap.BilinForm ℝ W) : ℕ∞ :=
  @Specs.Geo0702.Index.FormIndex.index W (Submodule.addCommGroup W) (Submodule.module W) B

private noncomputable def submoduleNullity {E : Type u} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (B : LinearMap.BilinForm ℝ W) : Cardinal.{u} :=
  @Specs.Geo0702.Index.FormIndex.nullity W (Submodule.addCommGroup W) (Submodule.module W) B

private noncomputable def restrictedIndex {E : Type u} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (X : Submodule ℝ W) (B : LinearMap.BilinForm ℝ X) : ℕ∞ :=
  @submoduleIndex W (Submodule.addCommGroup W) (Submodule.module W) X B

private noncomputable def restrictedNullity {E : Type u} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (X : Submodule ℝ W) (B : LinearMap.BilinForm ℝ X) : Cardinal.{u} :=
  @submoduleNullity W (Submodule.addCommGroup W) (Submodule.module W) X B

noncomputable def index (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) : ℕ∞ :=
  @submoduleIndex γ.Field inferInstance inferInstance (piecewiseFields m γ) (indexForm g R γ m hm)

noncomputable def nullity (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) : Cardinal.{u} :=
  @submoduleNullity γ.Field inferInstance inferInstance (piecewiseFields m γ) (indexForm g R γ m hm)

noncomputable def fixedIndex (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) : ℕ∞ :=
  @restrictedIndex γ.Field inferInstance inferInstance (piecewiseFields m γ)
    (fixedEndpoints γ (piecewiseFields m γ)) (fixedIndexForm g R γ m hm)

noncomputable def fixedNullity (g : RiemannianMetric S) (R : CurvatureTensor S)
    (γ : Segment C a b) (m : ℕ∞) (hm : 1 ≤ m) : Cardinal.{u} :=
  @restrictedNullity γ.Field inferInstance inferInstance (piecewiseFields m γ)
    (fixedEndpoints γ (piecewiseFields m γ)) (fixedIndexForm g R γ m hm)

private theorem zero_derivative (γ : Segment C a b) {t : ℝ} (ht : t ∈ Icc a b) :
    HasCovariantDerivativeWithinAt C (baseCurve γ) (fun _ => 0) (Icc a b) t 0 := by
  have hv := P202.Geometry.FirstVariation.segmentVelocity_spec (base_smooth γ) (by norm_num) ht
  obtain ⟨O, hO, hp, ⟨e⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (baseCurve γ t)
  have hcoeff : coefficientsAlong e (baseCurve γ) (fun _ => 0) = 0 := by
    classical
    funext s
    simp [coefficientsAlong]
  refine ⟨_, hv, O, hO, e, hp, 0, ?_, ?_⟩
  · rw [hcoeff]
    exact hasDerivWithinAt_const t (Icc a b) (0 : Euclidean n)
  · simp [frameDerivative]

private noncomputable def jacobiOperator (γ : Segment C a b) (R : CurvatureTensor S) (t : ℝ) :
    TangentSpace S (baseCurve γ t) →ₗ[ℝ] TangentSpace S (baseCurve γ t) :=
  let p := baseCurve γ t
  let T := (γ.phaseRepresentative t).2
  letI : AddCommGroup (TangentSpace S p) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation S p))
  Neg.neg ((LinearMap.applyₗ T).comp ((LinearMap.applyₗ T).comp (R.val p)))

set_option maxHeartbeats 500000 in
/-- Jacobi fields as a linear subspace of sections on the closed interval.
The witnesses for the first covariant derivative are eliminated from the
underlying vectors. -/
def jacobiFields (γ : Segment C a b) (R : CurvatureTensor S) : Submodule ℝ γ.Field where
  carrier := {J | γ.IsJacobi R J}
  zero_mem' := by
    refine ⟨0, fun t ht => ⟨zero_derivative γ ht, ?_⟩⟩
    change HasCovariantDerivativeWithinAt C (baseCurve γ) (fun _ => 0) (Icc a b) t
      (jacobiOperator γ R t 0)
    rw [map_zero]
    exact zero_derivative γ ht
  add_mem' := by
    rintro J K ⟨U, hU⟩ ⟨V, hV⟩
    refine ⟨U + V, fun t ht => ?_⟩
    have hdet := uniqueDiffOn_Icc γ.ordered t ht
    refine ⟨P202.Geometry.CurveCovariantDerivative.derivative_add C ht hdet (hU t ht).1 (hV t ht).1, ?_⟩
    change HasCovariantDerivativeWithinAt C (baseCurve γ)
      (fun s => γ.fieldRepresentative U s + γ.fieldRepresentative V s) (Icc a b) t
      (jacobiOperator γ R t (γ.fieldRepresentative J t + γ.fieldRepresentative K t))
    rw [map_add]
    exact P202.Geometry.CurveCovariantDerivative.derivative_add C ht hdet (hU t ht).2 (hV t ht).2
  smul_mem' := by
    rintro c J ⟨U, hU⟩
    refine ⟨c • U, fun t ht => ?_⟩
    refine ⟨P202.Geometry.CurveCovariantDerivative.derivative_const_smul C (hU t ht).1 c, ?_⟩
    change HasCovariantDerivativeWithinAt C (baseCurve γ)
      (fun s => c • γ.fieldRepresentative U s) (Icc a b) t
      (jacobiOperator γ R t (c • γ.fieldRepresentative J t))
    rw [map_smul]
    exact P202.Geometry.CurveCovariantDerivative.derivative_const_smul C (hU t ht).2 c

/-- The dimension before any finiteness theorem, for the endpoints 0 and t. -/
noncomputable def multiplicity {t : ℝ} (γ : Segment C 0 t) (R : CurvatureTensor S) :
    Cardinal.{u} :=
  Module.rank ℝ (fixedEndpoints γ (jacobiFields γ R))

/-- There exists a nonzero Jacobi field vanishing at the two specified endpoints. -/
def conjugate {t : ℝ} (γ : Segment C 0 t) (R : CurvatureTensor S) : Prop :=
  ∃ J : fixedEndpoints γ (jacobiFields γ R), J ≠ 0

-- Binding types

def baseCurveType := type_of% (@baseCurve.{u})
def extendFieldType := type_of% (@extendField.{u})
abbrev partitionValue := @Partition
def PartitionType := type_of% (@partitionValue)
def Partition_pieceType := type_of% (@Partition.piece)
def FieldRegularOnType := type_of% (@FieldRegularOn.{u})
def IsPiecewiseRegularType := type_of% (@IsPiecewiseRegular.{u})
def piecewiseFieldsType := type_of% (@piecewiseFields.{u})
def piecewiseSmoothFieldsType := type_of% (@piecewiseSmoothFields.{u})
def piecewiseC1FieldsType := type_of% (@piecewiseC1Fields.{u})
def fixedEndpointsType := type_of% (@fixedEndpoints.{u})
def indexIntegralType := type_of% (@indexIntegral.{u})
def indexFormType := type_of% (@indexForm.{u})
def fixedIndexFormType := type_of% (@fixedIndexForm.{u})
def indexType := type_of% (@index.{u})
def nullityType := type_of% (@nullity.{u})
def fixedIndexType := type_of% (@fixedIndex.{u})
def fixedNullityType := type_of% (@fixedNullity.{u})
def jacobiFieldsType := type_of% (@jacobiFields.{u})
def multiplicityType := type_of% (@multiplicity.{u})
def conjugateType := type_of% (@conjugate.{u})
def mem_piecewiseC1FieldsType := type_of% (@mem_piecewiseC1Fields.{u})

end Specs.Geo0702.Index.IndexData
